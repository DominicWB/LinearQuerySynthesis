import LinearQuerySynthesis.Consistency.Candidates.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aPatch2
set_option autoImplicit false

/-!
`GateFields.decode m g w` reads `g` radix digits of the number `N = bitsNatFast w`. The twin divides by
the radix `R` bit by bit, high bit first; round `i` pushes the block `blk i`: a `0` (the remainder
before the first bit), then per bit `t = K-1, …, 0` the quotient bit `qv` and the remainder `rv` of
`N / R^i / 2^t` by `R`. The quotient bits of round `i` are the bits of `N / R^(i+1)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-! ## The code number -/

theorem bnf_succ {K : ℕ} (w : Fin (K + 1) → ZMod 2) :
    bitsNatFast w = (w 0).val + 2 * bitsNatFast (fun i : Fin K => w i.succ) := by
  simp only [bitsNatFast, List.finRange_succ, List.foldr_cons, List.foldr_map]

theorem bnf_zero (w : Fin 0 → ZMod 2) : bitsNatFast w = 0 := rfl

theorem bnf_lt : ∀ {K : ℕ} (w : Fin K → ZMod 2), bitsNatFast w < 2 ^ K
  | 0, w => by simp [bnf_zero]
  | K + 1, w => by
    rw [bnf_succ, pow_succ]
    have h1 := bnf_lt (fun i : Fin K => w i.succ)
    have h2 : (w 0).val < 2 := ZMod.val_lt _
    omega

theorem bnf_bit : ∀ {K : ℕ} (w : Fin K → ZMod 2) (t : ℕ) (ht : t < K),
    bitsNatFast w / 2 ^ t % 2 = (w ⟨t, ht⟩).val
  | 0, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | K + 1, w, 0, _ => by
    rw [bnf_succ]
    have h2 : (w 0).val < 2 := ZMod.val_lt _
    simp only [pow_zero, Nat.div_one]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    rfl
  | K + 1, w, t + 1, ht => by
    rw [bnf_succ]
    have h2 : (w 0).val < 2 := ZMod.val_lt _
    have e : ((w 0).val + 2 * bitsNatFast (fun i : Fin K => w i.succ)) / 2 ^ (t + 1) =
        bitsNatFast (fun i : Fin K => w i.succ) / 2 ^ t := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      congr 1
      omega
    rw [e, bnf_bit (fun i : Fin K => w i.succ) t (by omega)]
    rfl

/-! ## Digits -/

theorem wordDigits_eq (R : ℕ) : ∀ (g N : ℕ), Screen.wordDigits R g N = (List.range g).map (fun i => N / R ^ i % R)
  | 0, _ => rfl
  | g + 1, N => by
    rw [Screen.wordDigits, wordDigits_eq R g (N / R), List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · refine List.map_congr_left (fun i _ => ?_)
      simp only [Function.comp, Nat.div_div_eq_div_mul, pow_succ']

/-- The words of the gate decoded from digit `d`. -/
def gOut (m d : ℕ) : List ℤ :=
  match GateFields.localGate m d with
  | some e => IBC.LP.encG (e.map Fin.val)
  | none => []

theorem encC_filterMap {m : ℕ} (f : ℕ → Option (EG (Fin m))) : ∀ l : List ℕ,
    encC ((l.filterMap f).map (EG.map Fin.val)) =
      l.flatMap (fun x => match f x with | some e => IBC.LP.encG (e.map Fin.val) | none => [])
  | [] => rfl
  | x :: l => by
    rw [List.filterMap_cons, List.flatMap_cons]
    cases f x with
    | none => exact encC_filterMap f l
    | some e => simp only [List.map_cons, encC, List.flatMap_cons]; rw [← encC, encC_filterMap f l]

theorem encGs_decode (m g : ℕ) {K : ℕ} (w : Fin K → ZMod 2) :
    encGs (GateFields.decode m g w) =
      (List.range g).flatMap (fun i => gOut m (bitsNatFast w / GateFields.radix m ^ i % GateFields.radix m)) := by
  rw [encGs, GateFields.decode, encC_filterMap, wordDigits_eq, List.flatMap_map]
  rfl

theorem gOut_eq (m d : ℕ) : gOut m d =
    if d / 9 + 1 < m then
      (if d % 9 < 6 then [((d % 9 / 2 : ℕ) : ℤ), ((d / 9 + d % 9 % 2 : ℕ) : ℤ), 0]
       else if d % 9 = 6 then [3, ((d / 9 : ℕ) : ℤ), ((d / 9 + 1 : ℕ) : ℤ)]
       else if d % 9 = 7 then [3, ((d / 9 + 1 : ℕ) : ℤ), ((d / 9 : ℕ) : ℤ)] else [])
    else [] := by
  unfold gOut GateFields.localGate
  by_cases h : d / 9 + 1 < m
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    have hk : d % 9 < 9 := Nat.mod_lt _ (by norm_num)
    obtain ⟨k, hk'⟩ : ∃ k, d % 9 = k := ⟨_, rfl⟩
    rw [hk'] at hk ⊢
    interval_cases k <;> simp [EG.map, IBC.LP.encG]
  · simp [h]

/-! ## Radix division, bit by bit -/

theorem radix_pos (m : ℕ) : 0 < GateFields.radix m := by
  unfold GateFields.radix; omega


theorem radix_le (m : ℕ) : GateFields.radix m ≤ 9 * m + 1 := by
  unfold GateFields.radix; omega

theorem div_core (R c r b : ℕ) (hR : 0 < R) (hr : r < R) (hb : b < 2) :
    (2 * (R * c + r) + b) / R % 2 = (if R ≤ 2 * r + b then 1 else 0) ∧
      (2 * (R * c + r) + b) % R = 2 * r + b - (if R ≤ 2 * r + b then 1 else 0) * R := by
  have e : 2 * (R * c + r) + b = (2 * r + b) + R * (2 * c) := by ring
  rw [e, Nat.add_mul_div_left _ _ hR, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  by_cases hv : R ≤ 2 * r + b
  · have hd : (2 * r + b) / R = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hm : (2 * r + b) % R = 2 * r + b - R := by
      rw [Nat.mod_eq_sub_mod hv, Nat.mod_eq_of_lt (by omega)]
    rw [hd, hm]
    simp only [hv, ↓reduceIte]
    exact ⟨trivial, by rw [one_mul]⟩
  · have hd : (2 * r + b) / R = 0 := Nat.div_eq_of_lt (by omega)
    have hm : (2 * r + b) % R = 2 * r + b := Nat.mod_eq_of_lt (by omega)
    rw [hd, hm]
    simp only [hv, ↓reduceIte]
    exact ⟨trivial, by rw [zero_mul, Nat.sub_zero]⟩

/-- The quotient bit of `x / 2^t` by `R`. -/
def qv (R x t : ℕ) : ℕ := x / 2 ^ t / R % 2

/-- The remainder of `x / 2^t` by `R`. -/
def rv (R x t : ℕ) : ℕ := x / 2 ^ t % R

theorem step_div (R x t : ℕ) (hR : 0 < R) :
    qv R x t = (if R ≤ 2 * rv R x (t + 1) + x / 2 ^ t % 2 then 1 else 0) ∧
      rv R x t = 2 * rv R x (t + 1) + x / 2 ^ t % 2 -
        (if R ≤ 2 * rv R x (t + 1) + x / 2 ^ t % 2 then 1 else 0) * R := by
  have h1 : x / 2 ^ (t + 1) = x / 2 ^ t / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  unfold qv rv
  rw [h1]
  generalize x / 2 ^ t = y
  have hc := div_core R (y / 2 / R) (y / 2 % R) (y % 2) hR (Nat.mod_lt _ hR) (Nat.mod_lt _ (by norm_num))
  have e : 2 * (R * (y / 2 / R) + y / 2 % R) + y % 2 = y := by
    have := Nat.div_add_mod (y / 2) R
    omega
  rw [e] at hc
  exact hc

theorem rv_top (R x K : ℕ) (hx : x < 2 ^ K) : rv R x K = 0 := by
  unfold rv; rw [Nat.div_eq_of_lt hx]; simp

theorem qv_shift (R x t : ℕ) : qv R x t = x / R / 2 ^ t % 2 := by
  unfold qv; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-! ## The pushed stream -/

/-- The quotient bit and remainder of round `i` at step `s` (bit `K-1-s`). -/
def pr (R N K i s : ℕ) : List ℤ :=
  [((qv R (N / R ^ i) (K - 1 - s) : ℕ) : ℤ), ((rv R (N / R ^ i) (K - 1 - s) : ℕ) : ℤ)]

/-- The cells pushed by round `i`. -/
def blk (R N K i : ℕ) : List ℤ := [0] ++ (List.range K).flatMap (pr R N K i)

/-- The cells pushed by rounds `0, …, i - 1`. -/
def strP (R N K i : ℕ) : List ℤ := (List.range i).flatMap (blk R N K)

/-- The cells pushed by rounds `0, …, i - 1` and the first `s` steps of round `i`. -/
def strS (R N K i s : ℕ) : List ℤ := strP R N K i ++ ([0] ++ (List.range s).flatMap (pr R N K i))


theorem prs_length (R N K i s : ℕ) : ((List.range s).flatMap (pr R N K i)).length = s * 2 :=
  flatMap_range_length _ 2 s (fun _ _ => rfl)

theorem blk_length (R N K i : ℕ) : (blk R N K i).length = 2 * K + 1 := by
  rw [blk, List.length_append, prs_length]; simp; ring

theorem strP_length (R N K i : ℕ) : (strP R N K i).length = i * (2 * K + 1) :=
  flatMap_range_length _ _ i (fun j _ => blk_length R N K j)

theorem strS_length (R N K i s : ℕ) : (strS R N K i s).length = i * (2 * K + 1) + 1 + 2 * s := by
  rw [strS, List.length_append, strP_length, List.length_append, prs_length]; simp; ring

theorem strS_zero (R N K i : ℕ) : strS R N K i 0 = strP R N K i ++ [0] := by simp [strS]

theorem strS_succ (R N K i s : ℕ) : strS R N K i (s + 1) = strS R N K i s ++ pr R N K i s := by
  simp [strS, List.range_succ, List.flatMap_append]

theorem strS_K (R N K i : ℕ) : strS R N K i K = strP R N K (i + 1) := by
  simp [strS, strP, blk, List.range_succ, List.flatMap_append]

/-- The remainder before step `s` of round `i` (the last cell pushed). -/
theorem strS_last (R N K i s : ℕ) (hs : s ≤ K) (hN : N < 2 ^ K) :
    (strS R N K i s).getD (i * (2 * K + 1) + 2 * s) 0 = ((rv R (N / R ^ i) (K - s) : ℕ) : ℤ) := by
  rw [strS, show i * (2 * K + 1) + 2 * s = (strP R N K i).length + 2 * s by rw [strP_length], getD_app_len]
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · have hx : N / R ^ i < 2 ^ K := lt_of_le_of_lt (Nat.div_le_self _ _) hN
    simp [rv_top R _ K hx]
  · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [show 2 * (s' + 1) = (s' * 2 + 1) + 1 by ring, List.singleton_append, List.getD_cons_succ,
      flatMap_range_getD _ 2 0 (s' + 1) (fun _ _ => rfl) s' 1 (by omega) (by norm_num)]
    simp [pr, show K - 1 - s' = K - (s' + 1) + 0 by omega]

/-- The quotient bit of round `i - 1` at step `s`, a bit of `N / R^i`. -/
theorem strP_q (R N K i s : ℕ) (hi : 0 < i) (hs : s < K) :
    (strP R N K i).getD ((i - 1) * (2 * K + 1) + (1 + 2 * s)) 0 =
      ((N / R ^ i / 2 ^ (K - 1 - s) % 2 : ℕ) : ℤ) := by
  rw [strP, flatMap_range_getD _ (2 * K + 1) 0 i (fun j _ => blk_length R N K j) (i - 1) (1 + 2 * s)
    (by omega) (by omega), blk, List.singleton_append, show 1 + 2 * s = s * 2 + 0 + 1 by ring,
    List.getD_cons_succ]
  have e := flatMap_range_getD (pr R N K (i - 1)) 2 0 K (fun _ _ => rfl) s 0 hs (by norm_num)
  rw [Nat.add_zero] at e
  rw [e]
  simp only [pr, List.getD_cons_zero]
  rw [qv_shift, Nat.div_div_eq_div_mul N (R ^ (i - 1)) R, ← pow_succ, Nat.sub_add_cancel hi]


end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
