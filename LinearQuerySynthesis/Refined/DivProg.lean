/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ChainWord

set_option autoImplicit false

/-!
# Division of a long binary number by a constant, with short words

The address number of the refined oracle has `O(n² log(n/ε))` bits, far more than the word length
`O(n + p)` of the evaluator. Its fields are decoded with short words by schoolbook division, one
bit at a time from the top: with the remainder `r` of the bits above, the step reads the next bit
`b`, forms `t = 2r + b < 2R`, the quotient bit `q = [t ≥ R]` (a sign test) and the new remainder
`t - qR`.

* `divP W R A o bp`: the `3A` entries of the division of the number with bits at the positions
  `bp k` (`k < A`) by `R`; `divV`: their values.
* **`div_parts`**: for `N < 2^A`, `1 ≤ R` and `2R < 2^{W-1}`, the values `divV` are a fixed point in
  range; the remainder is `N mod R` (`div_rem`) and the quotient bits are the bits of `⌊N/R⌋`
  (`div_quo`).
* `mixP`: the divisions by `R_0, …, R_{F-1}`, each of the quotient of the one before;
  **`mix_parts`**: digit `f` is `⌊N/(R_0 ⋯ R_{f-1})⌋ mod R_f`, and the last quotient bits are those
  of `⌊N/(R_0 ⋯ R_{F-1})⌋`. `mixP_size`: at most `15 A F`, so decoding all fields of an `A`-bit
  address costs `O(A F W²)` gates.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace DivC

open SLC XC

section Prog

variable (W R A o : ℕ) (bp : ℕ → ℕ)

/-- The entry `p` of the division: at `3j` the number `t_j = 2r_{j-1} + b_{A-1-j}`, at `3j + 1` the
quotient bit `[t_j ≥ R]`, at `3j + 2` the remainder `t_j - q_j R`. -/
def divE (p : ℕ) : XE :=
  if p % 3 = 0 then
    (if p / 3 = 0 then .e (.var (bp (A - 1)))
     else .e (.add (.mul (.cst 2) (.var (o + 3 * (p / 3 - 1) + 2))) (.var (bp (A - 1 - p / 3)))))
  else if p % 3 = 1 then .e (.add (.cst 1) (.sar (.sub (.var (o + 3 * (p / 3))) (.cst R)) (W - 1)))
  else .e (.sub (.var (o + 3 * (p / 3))) (.mul (.var (o + 3 * (p / 3) + 1)) (.cst R)))

/-- **The program of the division.** -/
def divP : List XE := List.ofFn fun p : Fin (3 * A) => divE W R A o bp p

theorem divP_length : (divP W R A o bp).length = 3 * A := List.length_ofFn

end Prog

section Values

variable (N R : ℕ)

/-- The number formed when bit `k` is read. -/
def Tv (k : ℕ) : ℕ := 2 * (N / 2 ^ (k + 1) % R) + N / 2 ^ k % 2

/-- The quotient bit of step `k`: bit `k` of `⌊N/R⌋`. -/
def Qv (k : ℕ) : ℕ := N / 2 ^ k / R % 2

/-- The remainder after bit `k`. -/
def Rv (k : ℕ) : ℕ := N / 2 ^ k % R

/-- The values of the division. -/
def divV (A p : ℕ) : ℤ :=
  if p % 3 = 0 then (Tv N R (A - 1 - p / 3) : ℤ)
  else if p % 3 = 1 then (Qv N R (A - 1 - p / 3) : ℤ)
  else (Rv N R (A - 1 - p / 3) : ℤ)

variable {N R}

theorem split2 (k : ℕ) : N / 2 ^ k = 2 * (N / 2 ^ (k + 1)) + N / 2 ^ k % 2 := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod (N / 2 ^ k) 2).symm

theorem Tv_lt (hR : 1 ≤ R) (k : ℕ) : Tv N R k < 2 * R := by
  unfold Tv
  have h1 := Nat.mod_lt (N / 2 ^ (k + 1)) (show 0 < R by omega)
  have h2 := Nat.mod_lt (N / 2 ^ k) (show 0 < 2 by omega)
  omega

theorem decomp (_hR : 1 ≤ R) (k : ℕ) :
    N / 2 ^ k = 2 * R * (N / 2 ^ (k + 1) / R) + Tv N R k := by
  have h := split2 (N := N) k
  have h2 := Nat.div_add_mod (N / 2 ^ (k + 1)) R
  unfold Tv
  nlinarith [h, h2]

theorem Qv_eq (hR : 1 ≤ R) (k : ℕ) : Qv N R k = if R ≤ Tv N R k then 1 else 0 := by
  have hd := decomp (N := N) hR k
  have hT := Tv_lt (N := N) hR k
  unfold Qv
  rw [hd]
  have e : (2 * R * (N / 2 ^ (k + 1) / R) + Tv N R k) / R =
      2 * (N / 2 ^ (k + 1) / R) + Tv N R k / R := by
    rw [show 2 * R * (N / 2 ^ (k + 1) / R) = R * (2 * (N / 2 ^ (k + 1) / R)) by ring,
      Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.add_comm]
  rw [e]
  split_ifs with h
  · have : Tv N R k / R = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [this]; omega
  · have : Tv N R k / R = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]; omega

theorem Rv_eq (hR : 1 ≤ R) (k : ℕ) :
    (Rv N R k : ℤ) = Tv N R k - (Qv N R k : ℤ) * R := by
  have hd := decomp (N := N) hR k
  have hT := Tv_lt (N := N) hR k
  have hq := Qv_eq (N := N) hR k
  unfold Rv
  rw [hd, show 2 * R * (N / 2 ^ (k + 1) / R) + Tv N R k =
    Tv N R k + R * (2 * (N / 2 ^ (k + 1) / R)) by ring, Nat.add_mul_mod_self_left]
  rw [hq]
  split_ifs with h
  · rw [show Tv N R k % R = Tv N R k - R by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]]
    push_cast [h]; ring
  · rw [Nat.mod_eq_of_lt (by omega)]; push_cast; ring

theorem Tv_succ (k : ℕ) : Tv N R k = 2 * Rv N R (k + 1) + N / 2 ^ k % 2 := rfl

theorem Tv_top {A : ℕ} (hN : N < 2 ^ A) (hA : 1 ≤ A) : Tv N R (A - 1) = N / 2 ^ (A - 1) % 2 := by
  unfold Tv
  rw [show A - 1 + 1 = A by omega, Nat.div_eq_of_lt hN, Nat.zero_mod]
  ring

end Values

section Fix

variable {W R A o : ℕ} {bp : ℕ → ℕ} {N : ℕ} {G : ℕ → ℤ}

theorem div_ok (hbp : ∀ k < A, bp k < o) : XLetsOK (divP W R A o bp) o := by
  refine xLetsOK_ofFn.2 fun p => ?_
  have hp := p.2
  have h1 := hbp (A - 1) (by omega)
  have h2 := hbp (A - 1 - (p : ℕ) / 3) (by omega)
  unfold divE
  split_ifs <;> simp only [XE.VarsLt, WExp.VarsLt, true_and, and_true] <;> omega

/-- **The division as a program.** If the words `bp k` hold the bits of `N < 2^A` and the block
holds `divV`, the block is a fixed point whose entries are in range. -/
theorem div_parts (hR : 1 ≤ R) (hW : 2 * R < 2 ^ (W - 1)) (hN : N < 2 ^ A)
    (hb : ∀ k < A, G (bp k) = ((N / 2 ^ k % 2 : ℕ) : ℤ))
    (hv : ∀ p < 3 * A, G (o + p) = divV N R A p) :
    XIsFix (divP W R A o bp) G o ∧ ∀ y ∈ divP W R A o bp, y.AllIn W G ∧ y.Pre G := by
  have hW' : (2 : ℤ) * R < 2 ^ (W - 1) := by exact_mod_cast hW
  have hR' : (1 : ℤ) ≤ R := by exact_mod_cast hR
  have hbit : ∀ k, N / 2 ^ k % 2 ≤ 1 := fun k => by have := Nat.mod_lt (N / 2 ^ k) (by omega : 0 < 2); omega
  -- the values at the three slots of step `j`
  have vT : ∀ j < A, G (o + 3 * j) = (Tv N R (A - 1 - j) : ℤ) := fun j hj => by
    rw [hv _ (by omega), divV, ite_eq_left (by omega), show (3 * j) / 3 = j by omega]
  have vQ : ∀ j < A, G (o + 3 * j + 1) = (Qv N R (A - 1 - j) : ℤ) := fun j hj => by
    rw [show o + 3 * j + 1 = o + (3 * j + 1) by omega, hv _ (by omega), divV,
      ite_eq_right (by omega), ite_eq_left (by omega), show (3 * j + 1) / 3 = j by omega]
  have vR : ∀ j < A, G (o + 3 * j + 2) = (Rv N R (A - 1 - j) : ℤ) := fun j hj => by
    rw [show o + 3 * j + 2 = o + (3 * j + 2) by omega, hv _ (by omega), divV,
      ite_eq_right (by omega), ite_eq_right (by omega), show (3 * j + 2) / 3 = j by omega]
  have hTlt : ∀ k, (Tv N R k : ℤ) < 2 * R := fun k => by exact_mod_cast Tv_lt hR k
  have hRlt : ∀ k, (Rv N R k : ℤ) < R := fun k => by
    unfold Rv; exact_mod_cast Nat.mod_lt _ (by omega)
  have hQle : ∀ k, (Qv N R k : ℤ) ≤ 1 := fun k => by
    unfold Qv; have := Nat.mod_lt (N / 2 ^ k / R) (by omega : 0 < 2); omega
  have hsign : ∀ k, (Tv N R k - R : ℤ) / 2 ^ (W - 1) =
      if 0 ≤ (Tv N R k - R : ℤ) then 0 else -1 := fun k =>
    SelC.sign_div (by have := hTlt k; have : (0 : ℤ) ≤ Tv N R k := Nat.cast_nonneg _; linarith)
      (by have := hTlt k; linarith)
  have hqeval : ∀ k, 1 + (Tv N R k - R : ℤ) / 2 ^ (W - 1) = (Qv N R k : ℤ) := fun k => by
    rw [hsign, Qv_eq hR]
    split_ifs with h1 h2 h2 <;> push_cast at * <;> omega
  refine ⟨xIsFix_ofFn.2 fun p => ?_, fun y hy => ?_⟩
  · have hp := p.2
    obtain ⟨j, c, hc, hpj⟩ : ∃ j c, c < 3 ∧ (p : ℕ) = 3 * j + c :=
      ⟨(p : ℕ) / 3, (p : ℕ) % 3, Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
    have hj : j < A := by omega
    have hd3 : (p : ℕ) / 3 = j := by omega
    have hm3 : (p : ℕ) % 3 = c := by omega
    rw [show o + (p : ℕ) = o + 3 * j + c by omega]
    unfold divE
    rw [hd3, hm3]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
    · rw [ite_eq_left rfl, Nat.add_zero, vT j hj]
      by_cases h0 : j = 0
      · subst h0
        rw [ite_eq_left rfl]
        show _ = G (bp (A - 1))
        rw [hb _ (by omega), Nat.sub_zero, Tv_top hN (by omega)]
      · rw [ite_eq_right h0]
        show _ = 2 * G (o + 3 * (j - 1) + 2) + G (bp (A - 1 - j))
        rw [vR _ (by omega), hb _ (by omega), show A - 1 - (j - 1) = A - 1 - j + 1 by omega,
          Tv_succ]
        push_cast; ring
    · rw [ite_eq_right (by omega), ite_eq_left rfl, vQ j hj]
      show _ = 1 + (G (o + 3 * j) - R) / 2 ^ (W - 1)
      rw [vT j hj, hqeval]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), vR j hj]
      show _ = G (o + 3 * j) - G (o + 3 * j + 1) * R
      rw [vT j hj, vQ j hj, Rv_eq hR]
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    have hp := p.2
    obtain ⟨j, c, hc, hpj⟩ : ∃ j c, c < 3 ∧ (p : ℕ) = 3 * j + c :=
      ⟨(p : ℕ) / 3, (p : ℕ) % 3, Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
    have hj : j < A := by omega
    have hd3 : (p : ℕ) / 3 = j := by omega
    have hm3 : (p : ℕ) % 3 = c := by omega
    unfold divE
    rw [hd3, hm3]
    have hP : (0 : ℤ) < 2 ^ (W - 1) := by positivity
    have hdq : ∀ k, (Tv N R k - R : ℤ) / 2 ^ (W - 1) = (Qv N R k : ℤ) - 1 := fun k => by
      have := hqeval k; linarith
    have hT0 : ∀ k, (0 : ℤ) ≤ Tv N R k := fun k => Nat.cast_nonneg _
    have hR0 : ∀ k, (0 : ℤ) ≤ Rv N R k := fun k => Nat.cast_nonneg _
    have hQ0 : ∀ k, (0 : ℤ) ≤ Qv N R k := fun k => Nat.cast_nonneg _
    have hQR : ∀ k, (0 : ℤ) ≤ (Qv N R k : ℤ) * R ∧ (Qv N R k : ℤ) * R ≤ R := fun k => by
      have := hQle k; have := hQ0 k
      constructor <;> nlinarith
    have hb0 : ∀ k, (0 : ℤ) ≤ ((N / 2 ^ k % 2 : ℕ) : ℤ) := fun k => Nat.cast_nonneg _
    have hb1 : ∀ k, ((N / 2 ^ k % 2 : ℕ) : ℤ) ≤ 1 := fun k => by exact_mod_cast hbit k
    refine ⟨?_, ?_⟩
    · rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
      · rw [ite_eq_left rfl]
        by_cases h0 : j = 0
        · rw [ite_eq_left h0]
          simp only [XE.AllIn, WExp.AllIn, InRange]
          rw [hb _ (by omega)]
          have := hb0 (A - 1); have := hb1 (A - 1)
          constructor <;> linarith
        · rw [ite_eq_right h0]
          simp only [XE.AllIn, WExp.AllIn, WExp.eval, InRange]
          rw [vR _ (by omega), hb _ (by omega)]
          have := hb0 (A - 1 - j); have := hb1 (A - 1 - j)
          have := hR0 (A - 1 - (j - 1)); have := hRlt (A - 1 - (j - 1))
          constructorm* _ ∧ _ <;> linarith
      · rw [ite_eq_right (by omega), ite_eq_left rfl]
        simp only [XE.AllIn, WExp.AllIn, WExp.eval, InRange]
        rw [vT j hj, hdq]
        have := hT0 (A - 1 - j); have := hTlt (A - 1 - j)
        have := hQ0 (A - 1 - j); have := hQle (A - 1 - j)
        constructorm* _ ∧ _ <;> linarith
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [XE.AllIn, WExp.AllIn, WExp.eval, InRange]
        rw [vT j hj, vQ j hj]
        have := hT0 (A - 1 - j); have := hTlt (A - 1 - j)
        have := hQ0 (A - 1 - j); have := hQle (A - 1 - j)
        have := hQR (A - 1 - j)
        have hr := Rv_eq (N := N) hR (A - 1 - j)
        have := hR0 (A - 1 - j); have := hRlt (A - 1 - j)
        constructorm* _ ∧ _ <;> linarith
    · split_ifs <;> trivial

theorem div_rem (hA : 1 ≤ A) (hv : ∀ p < 3 * A, G (o + p) = divV N R A p) :
    G (o + 3 * (A - 1) + 2) = ((N % R : ℕ) : ℤ) := by
  rw [show o + 3 * (A - 1) + 2 = o + (3 * (A - 1) + 2) by omega, hv _ (by omega), divV,
    ite_eq_right (by omega), ite_eq_right (by omega), show (3 * (A - 1) + 2) / 3 = A - 1 by omega,
    Nat.sub_self, Rv, pow_zero, Nat.div_one]

theorem div_quo (hv : ∀ p < 3 * A, G (o + p) = divV N R A p) {k : ℕ} (hk : k < A) :
    G (o + 3 * (A - 1 - k) + 1) = ((N / R / 2 ^ k % 2 : ℕ) : ℤ) := by
  rw [show o + 3 * (A - 1 - k) + 1 = o + (3 * (A - 1 - k) + 1) by omega, hv _ (by omega), divV,
    ite_eq_right (by omega), ite_eq_left (by omega),
    show (3 * (A - 1 - k) + 1) / 3 = A - 1 - k by omega, show A - 1 - (A - 1 - k) = k by omega, Qv,
    Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

end Fix

/-! ### Mixed-radix decoding -/

section Mix

variable (W A o : ℕ) (Rs : ℕ → ℕ) (bp : ℕ → ℕ)

/-- The positions of the bits read by division `f`: the input bits, then the quotient bits of the
division before. -/
def qpos : ℕ → ℕ → ℕ
  | 0, k => bp k
  | f + 1, k => o + 3 * A * f + 3 * (A - 1 - k) + 1

/-- **The program of the mixed-radix decoding**: the divisions by `Rs 0, …, Rs (F-1)`, each of the
quotient of the one before. -/
def mixP : ℕ → List XE
  | 0 => []
  | F + 1 => mixP F ++ divP W (Rs F) A (o + 3 * A * F) (qpos A o bp F)

theorem mixP_length : ∀ F, (mixP W A o Rs bp F).length = 3 * A * F
  | 0 => rfl
  | F + 1 => by rw [mixP, List.length_append, mixP_length F, divP_length]; ring

variable (N : ℕ)

/-- The number divided by division `f`: `⌊N / (R_0 ⋯ R_{f-1})⌋`. -/
def Nf : ℕ → ℕ
  | 0 => N
  | f + 1 => Nf f / Rs f

/-- The values of the mixed-radix decoding. -/
def mixV (p : ℕ) : ℤ := divV (Nf Rs N (p / (3 * A))) (Rs (p / (3 * A))) A (p % (3 * A))

theorem Nf_le : ∀ f, Nf Rs N f ≤ N
  | 0 => le_rfl
  | f + 1 => (Nat.div_le_self _ _).trans (Nf_le f)

variable {W A o Rs bp N} {G : ℕ → ℤ}

/-- **The mixed-radix decoding as a program.** If the words `bp k` hold the bits of `N < 2^A`
(`A ≥ 1`), every radix is at least `1` with `2 R_f < 2^{W-1}`, and the block holds `mixV`, the
program is well formed, a fixed point in range, and digit `f` is `⌊N / (R_0 ⋯ R_{f-1})⌋ mod R_f`;
the quotient bits of the last division are the bits of `⌊N / (R_0 ⋯ R_{F-1})⌋`. -/
theorem mix_parts (hA : 1 ≤ A) (hN : N < 2 ^ A) (hbp : ∀ k < A, bp k < o)
    (hb : ∀ k < A, G (bp k) = ((N / 2 ^ k % 2 : ℕ) : ℤ)) : ∀ F,
    (∀ f < F, 1 ≤ Rs f ∧ 2 * Rs f < 2 ^ (W - 1)) →
    (∀ p < 3 * A * F, G (o + p) = mixV A Rs N p) →
    XLetsOK (mixP W A o Rs bp F) o ∧ XIsFix (mixP W A o Rs bp F) G o ∧
      (∀ y ∈ mixP W A o Rs bp F, y.AllIn W G ∧ y.Pre G) ∧
      (∀ f < F, G (o + 3 * A * f + 3 * (A - 1) + 2) = ((Nf Rs N f % Rs f : ℕ) : ℤ)) ∧
      (∀ k < A, G (qpos A o bp F k) = ((Nf Rs N F / 2 ^ k % 2 : ℕ) : ℤ))
  | 0, _, _ => ⟨fun j hj => absurd hj (by simp [mixP]), fun j hj => absurd hj (by simp [mixP]),
      fun y hy => absurd hy (by simp [mixP]), fun f hf => absurd hf (by omega), fun k hk => hb k hk⟩
  | F + 1, hR, hv => by
    obtain ⟨ok, fix, all, dig, quo⟩ := mix_parts hA hN hbp hb F (fun f hf => hR f (by omega))
      (fun p hp => hv p (by nlinarith))
    obtain ⟨hR1, hRW⟩ := hR F (by omega)
    have hl := mixP_length W A o Rs bp F
    have hvF : ∀ p < 3 * A, G (o + 3 * A * F + p) = divV (Nf Rs N F) (Rs F) A p := by
      intro p hp
      rw [Nat.add_assoc, hv _ (by nlinarith), mixV,
        show (3 * A * F + p) / (3 * A) = F by
          rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hp, zero_add],
        show (3 * A * F + p) % (3 * A) = p by
          rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]]
    have hqp : ∀ k < A, qpos A o bp F k < o + 3 * A * F := by
      intro k hk
      cases F with
      | zero => simp only [qpos]; have := hbp k hk; omega
      | succ F =>
        simp only [qpos]
        rw [show 3 * A * (F + 1) = 3 * A * F + 3 * A by ring]
        generalize 3 * A * F = X
        omega
    have hNF : Nf Rs N F < 2 ^ A := lt_of_le_of_lt (Nf_le Rs N F) hN
    obtain ⟨dfix, dall⟩ := div_parts (W := W) (bp := qpos A o bp F) hR1 hRW hNF quo hvF
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [mixP]
      refine xLetsOK_append.2 ⟨ok, ?_⟩
      rw [hl]
      exact div_ok hqp
    · rw [mixP]
      refine xIsFix_append.2 ⟨fix, ?_⟩
      rw [hl]
      exact dfix
    · intro y hy
      rw [mixP, List.mem_append] at hy
      rcases hy with hy | hy
      · exact all y hy
      · exact dall y hy
    · intro f hf
      rcases Nat.lt_succ_iff_lt_or_eq.1 hf with hf | rfl
      · exact dig f hf
      · exact div_rem hA hvF
    · intro k hk
      show G (o + 3 * A * F + 3 * (A - 1 - k) + 1) = _
      rw [div_quo hvF hk]
      rfl

theorem divE_size (W R A o : ℕ) (bp : ℕ → ℕ) (p : ℕ) : (divE W R A o bp p).size ≤ 5 := by
  unfold divE; split_ifs <;> simp [XE.size, WExp.size]

theorem divP_size (W R A o : ℕ) (bp : ℕ → ℕ) : xletsSize (divP W R A o bp) ≤ 15 * A := by
  unfold divP
  rw [xletsSize_ofFn]
  calc ∑ p : Fin (3 * A), (divE W R A o bp p).size ≤ ∑ _p : Fin (3 * A), 5 :=
        Finset.sum_le_sum fun p _ => divE_size W R A o bp p
    _ = 15 * A := by simp; ring

/-- **The size of the mixed-radix decoding**: at most `15 A F`. -/
theorem mixP_size (W A o : ℕ) (Rs bp : ℕ → ℕ) : ∀ F, xletsSize (mixP W A o Rs bp F) ≤ 15 * A * F
  | 0 => by simp [mixP, xletsSize]
  | F + 1 => by
    rw [mixP, xletsSize_append]
    have := mixP_size W A o Rs bp F
    have := divP_size W (Rs F) A (o + 3 * A * F) (qpos A o bp F)
    nlinarith

end Mix

section Circuit

open SLC XC

/-- The values of the decoder on the bits of `N`: the bits, then the divisions. -/
def decG (A : ℕ) (Rs : ℕ → ℕ) (N u : ℕ) : ℤ :=
  if u < A then ((N / 2 ^ u % 2 : ℕ) : ℤ) else mixV A Rs N (u - A)

/-- **The decoder as a Boolean circuit.** On the bits of `N < 2^A` (one bit per input word), the
circuit of the mixed-radix decoding by `R_0, …, R_{F-1}` (`F ≥ 1`, `1 ≤ R_f`, `2R_f < 2^{W-1}`) is
well formed, has at most `2 + 32 W² · 15 A F` gates, and holds digit `f`,
`⌊N/(R_0 ⋯ R_{f-1})⌋ mod R_f`, for every `f < F`. -/
theorem mix_circuit {W A F : ℕ} {Rs : ℕ → ℕ} {N : ℕ} (hA : 1 ≤ A) (hN : N < 2 ^ A) (hF : 0 < F)
    (hR : ∀ f < F, 1 ≤ Rs f ∧ 2 * Rs f < 2 ^ (W - 1)) :
    WF (A * W) (xwcirc W A (xletsProg A (mixP W A A Rs id F))) ∧
      (xwcirc W A (xletsProg A (mixP W A A Rs id F))).length ≤ 2 + 32 * W ^ 2 * (15 * A * F) ∧
      ∀ f < F,
        Holds (run (inBits W A (decG A Rs N)) (A * W) (xwcirc W A (xletsProg A (mixP W A A Rs id F))))
          (xwout W A (xletsProg A (mixP W A A Rs id F))
            (xletsReg A (mixP W A A Rs id F) (A + 3 * A * f + 3 * (A - 1) + 2))) W
          ((Nf Rs N f % Rs f : ℕ) : ℤ) := by
  obtain ⟨hR1, hRW⟩ := hR 0 hF
  have hW2 : 2 < 2 ^ (W - 1) := by omega
  have hb : ∀ k < A, decG A Rs N (id k) = ((N / 2 ^ k % 2 : ℕ) : ℤ) := fun k hk => by
    simp only [decG, id, ite_eq_left hk]
  have hv : ∀ p < 3 * A * F, decG A Rs N (A + p) = mixV A Rs N p := fun p _ => by
    simp only [decG, ite_eq_right (show ¬ (A + p < A) by omega), Nat.add_sub_cancel_left]
  obtain ⟨ok, fix, all, dig, -⟩ := mix_parts (W := W) (o := A) (bp := id) hA hN
    (fun k hk => hk) hb F hR hv
  have hin : ∀ u < A, InRange W (decG A Rs N u) := fun u hu => by
    simp only [decG, ite_eq_left hu]
    have h0 : (0 : ℤ) ≤ ((N / 2 ^ u % 2 : ℕ) : ℤ) := Nat.cast_nonneg _
    have h1 : ((N / 2 ^ u % 2 : ℕ) : ℤ) ≤ 1 := by
      have := Nat.mod_lt (N / 2 ^ u) (show 0 < 2 by omega); omega
    have : (2 : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hW2
    exact ⟨by linarith, by linarith⟩
  have hW1 : 1 ≤ W := by
    rcases Nat.eq_zero_or_pos W with h | h
    · subst h; simp at hW2
    · exact h
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW1 ok (fun u _ => rfl) hin fix all
  refine ⟨c1, c3.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (mixP_size W A A Rs id F)) _), fun f hf => ?_⟩
  have hlt : A + 3 * A * f + 3 * (A - 1) + 2 < A + (mixP W A A Rs id F).length := by
    rw [mixP_length]
    have : 3 * A * f + 3 * A ≤ 3 * A * F := by
      rw [show 3 * A * f + 3 * A = 3 * A * (f + 1) by ring]
      exact Nat.mul_le_mul_left _ hf
    omega
  have := c2 _ hlt
  rwa [dig f hf] at this

end Circuit

end DivC

end Refined

end LinearQuerySynthesis
