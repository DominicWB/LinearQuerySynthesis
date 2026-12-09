/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Block C of Theorem F.1: the entry and its word (`Spec_C_entry`)

the computed entry
`ŷ_a = Â_{aj} ⊞ ⊞_i g(B̂_{ai}, ŵ_i)` is within `poly(d, C_w) 2^{-P}` of
`y_a = Ā_{aj} + B̄_{a,:} w` (stored words within `2^{-P}`, products within `2 · 2^{-P}`, the error
of `ŵ`), the word of `γ√k'` is within `2^{-P}` of `γ√k'`, and one more product gives the scaled
entry; on the success event of block D the ideal amplitude has modulus at most `1/2`, so no word
overflows and the low `P + 2` bits hold the value. The precision `P = c₀(⌈L⌉ + 1)` makes
`2^{-P} poly(d, C_w)` at most `ε / (12(2q+1))` once `c₀` is large in terms of `C_w`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

namespace Col

open Matrix Gates

namespace CEntry

/-! ### Two's complement words -/

theorem sum_range_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℤ) ^ i = 2 ^ n - 1 := by
  have := geom_sum_mul (2 : ℤ) n
  norm_num at this
  exact this

/-- An `n + 1`-bit two's complement value lies in `[-2^n, 2^n)`. -/
theorem twos_bounds {n : ℕ} (v : Fin (n + 1) → Bool) :
    -(2 : ℤ) ^ n ≤ twos v ∧ twos v < 2 ^ n := by
  rw [twos, Fin.sum_univ_castSucc]
  have hc : ∀ i : Fin n, ((i : ℕ) + 1 = n + 1) = False := fun i => by
    simp only [eq_iff_iff, iff_false]; omega
  simp only [Fin.val_castSucc, hc, ite_false, Fin.val_last, ite_true]
  have h0 : 0 ≤ ∑ i : Fin n, (if v (Fin.castSucc i) then (2 : ℤ) ^ (i : ℕ) else 0) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have h1 : ∑ i : Fin n, (if v (Fin.castSucc i) then (2 : ℤ) ^ (i : ℕ) else 0) ≤ 2 ^ n - 1 := by
    calc _ ≤ ∑ i : Fin n, (2 : ℤ) ^ (i : ℕ) :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; positivity]
      _ = 2 ^ n - 1 := by
          rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℤ) ^ i) n, sum_range_two_pow]
  have hp : (0 : ℤ) < 2 ^ n := by positivity
  split_ifs <;> constructor <;> linarith

/-- Sign extension of a `P + 2`-bit word to `2P + 2` bits preserves its value. -/
theorem twos_sext (P : ℕ) (v : Fin (P + 2) → Bool) :
    twos (fun i : Fin (2 * P + 2) => v ⟨min (i : ℕ) (P + 1), by omega⟩) = twos v := by
  set vv : ℕ → Bool := fun i => v ⟨min i (P + 1), by omega⟩ with hvv
  have hF : twos (fun i : Fin (2 * P + 2) => v ⟨min (i : ℕ) (P + 1), by omega⟩) =
      ∑ i ∈ Finset.range ((P + 1) + (P + 1)),
        (if vv i then (if i + 1 = 2 * P + 2 then -(2 : ℤ) ^ i else 2 ^ i) else 0) := by
    rw [show (P + 1) + (P + 1) = 2 * P + 2 by ring, ← Fin.sum_univ_eq_sum_range
      (fun i => if vv i then (if i + 1 = 2 * P + 2 then -(2 : ℤ) ^ i else 2 ^ i) else 0)]
    rfl
  have hG : twos v = ∑ i ∈ Finset.range ((P + 1) + 1),
        (if vv i then (if i + 1 = P + 2 then -(2 : ℤ) ^ i else 2 ^ i) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => if vv i then (if i + 1 = P + 2 then -(2 : ℤ) ^ i else 2 ^ i) else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : vv i = v i := by
      simp only [hvv]; congr 1; ext; simp only; omega
    rw [this]
  have htop : ∀ i, P + 1 ≤ i → vv i = vv (P + 1) := fun i hi => by
    simp only [hvv]; congr 1; ext; simp only; omega
  have hlow : ∑ i ∈ Finset.range (P + 1),
        (if vv i then (if i + 1 = 2 * P + 2 then -(2 : ℤ) ^ i else 2 ^ i) else 0) =
      ∑ i ∈ Finset.range (P + 1),
        (if vv i then (if i + 1 = P + 2 then -(2 : ℤ) ^ i else 2 ^ i) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [ite_eq_right (by omega : ¬ i + 1 = 2 * P + 2), ite_eq_right (by omega : ¬ i + 1 = P + 2)]
  have hmid : ∑ x ∈ Finset.range (P + 1),
        (if vv (P + 1 + x) then (if P + 1 + x + 1 = 2 * P + 2 then -(2 : ℤ) ^ (P + 1 + x)
          else 2 ^ (P + 1 + x)) else 0) =
      if vv (P + 1) then -2 ^ (P + 1) else 0 := by
    rw [Finset.sum_range_succ, htop _ (by omega)]
    have hs : ∑ x ∈ Finset.range P,
          (if vv (P + 1 + x) then (if P + 1 + x + 1 = 2 * P + 2 then -(2 : ℤ) ^ (P + 1 + x)
            else 2 ^ (P + 1 + x)) else 0) =
        if vv (P + 1) then 2 ^ (P + 1) * (2 ^ P - 1) else 0 := by
      rw [← sum_range_two_pow, Finset.mul_sum]
      split_ifs with hs
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hx' := Finset.mem_range.1 hx
        rw [htop _ (by omega), ite_eq_left hs, ite_eq_right (by omega), pow_add]
      · refine Finset.sum_eq_zero fun x hx => ?_
        rw [htop _ (by omega), ite_eq_right hs]
    rw [hs, ite_eq_left (by omega : P + 1 + P + 1 = 2 * P + 2)]
    split_ifs
    · rw [pow_add]; ring
    · simp
  rw [hF, hG, Finset.sum_range_add, hlow, hmid, Finset.sum_range_succ _ (P + 1)]
  simp

/-- The value of an integer pair with `P` fractional bits (the unreduced value of a product). -/
noncomputable def toC (P : ℕ) (u : ℤ × ℤ) : ℂ := ⟨(u.1 : ℝ) / 2 ^ P, (u.2 : ℝ) / 2 ^ P⟩

theorem cwVal_eq_toC (n P : ℕ) (x : CWord n → Bool) : cwVal n P x = toC P (cwInt x) := rfl

theorem toC_add (P : ℕ) (u v : ℤ × ℤ) : toC P (u + v) = toC P u + toC P v := by
  apply Complex.ext <;> simp [toC, add_div]

theorem int_range_of_abs {z : ℤ} {e : ℕ} (h : |(z : ℝ)| < 2 ^ e) :
    -(2 : ℤ) ^ e ≤ z ∧ z < 2 ^ e := by
  rw [abs_lt] at h
  constructor
  · have : (-(2 : ℝ) ^ e) ≤ z := h.1.le
    exact_mod_cast this
  · exact_mod_cast h.2

/-- A pair of value `< 2^a` has both integer components in `[-2^(a+P), 2^(a+P))`. -/
theorem comp_range {P a : ℕ} {u : ℤ × ℤ} (h : ‖toC P u‖ < 2 ^ a) :
    (-(2 : ℤ) ^ (a + P) ≤ u.1 ∧ u.1 < 2 ^ (a + P)) ∧
      (-(2 : ℤ) ^ (a + P) ≤ u.2 ∧ u.2 < 2 ^ (a + P)) := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have h1 : |(u.1 : ℝ)| < 2 ^ (a + P) := by
    have := (Complex.abs_re_le_norm (toC P u)).trans_lt h
    rw [show (toC P u).re = (u.1 : ℝ) / 2 ^ P from rfl, abs_div, abs_of_pos hp,
      div_lt_iff₀ hp, ← pow_add] at this
    exact this
  have h2 : |(u.2 : ℝ)| < 2 ^ (a + P) := by
    have := (Complex.abs_im_le_norm (toC P u)).trans_lt h
    rw [show (toC P u).im = (u.2 : ℝ) / 2 ^ P from rfl, abs_div, abs_of_pos hp,
      div_lt_iff₀ hp, ← pow_add] at this
    exact this
  exact ⟨int_range_of_abs h1, int_range_of_abs h2⟩

/-- **One accumulation step without overflow**: if the exact sum has value `< 2^(P+1)`, the
modular word `x ⊞ u` holds it. -/
theorem cwVal_cwAdd (P : ℕ) (x : CWord (wl P) → Bool) (u : ℤ × ℤ)
    (h : ‖cwVal (wl P) P x + toC P u‖ < 2 ^ (P + 1)) :
    cwVal (wl P) P (cwAdd (wl P) x u) = cwVal (wl P) P x + toC P u := by
  rw [cwVal_eq_toC, cwVal_eq_toC, ← toC_add] at *
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := comp_range h
  have hw : wl P - 1 = P + 1 + P := by simp only [wl]; omega
  have e : cwInt (cwAdd (wl P) x u) = cwInt x + u := by
    refine Prod.ext ?_ ?_
    · simp only [cwInt, cwAdd, Bool.false_eq_true, ite_false, Prod.fst_add]
      exact twos_intWord (by simp only [wl]; omega) (by rw [hw]; exact h1) (by rw [hw]; exact h2)
    · simp only [cwInt, cwAdd, ite_true, Prod.snd_add]
      exact twos_intWord (by simp only [wl]; omega) (by rw [hw]; exact h3) (by rw [hw]; exact h4)
  rw [e]

/-- **The accumulation fold without overflow.** -/
theorem cwVal_foldl {ι : Type*} (P : ℕ) (G : ι → ℤ × ℤ) :
    ∀ (L : List ι) (acc : CWord (wl P) → Bool),
      ‖cwVal (wl P) P acc‖ + (L.map fun i => ‖toC P (G i)‖).sum < 2 ^ (P + 1) →
      cwVal (wl P) P (L.foldl (fun a i => cwAdd (wl P) a (G i)) acc) =
        cwVal (wl P) P acc + (L.map fun i => toC P (G i)).sum
  | [], acc, _ => by simp
  | i :: L, acc, h => by
    simp only [List.map_cons, List.sum_cons, List.foldl_cons] at h ⊢
    have hL : 0 ≤ (L.map fun i => ‖toC P (G i)‖).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _
    have h1 : ‖cwVal (wl P) P acc + toC P (G i)‖ < 2 ^ (P + 1) :=
      lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    have e := cwVal_cwAdd P acc (G i) h1
    rw [cwVal_foldl P G L _ (by rw [e]; linarith [norm_add_le (cwVal (wl P) P acc) (toC P (G i))]),
      e, add_assoc]

/-- The low `p` bits of an `n`-bit word of `z` are the `p`-bit word of `z`. -/
theorem intWord_castLE {p n : ℕ} (hpn : p ≤ n) (z : ℤ) :
    (fun i : Fin p => intWord n z (Fin.castLE hpn i)) = intWord p z := by
  funext i
  simp only [intWord, Fin.val_castLE]
  have hp : (0 : ℤ) < 2 ^ p := by positivity
  have hn : (0 : ℤ) < 2 ^ n := by positivity
  have key : (z % 2 ^ p).toNat = (z % 2 ^ n).toNat % 2 ^ p := by
    have h1 : ((z % 2 ^ p).toNat : ℤ) = z % 2 ^ p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
    have h2 : (((z % 2 ^ n).toNat % 2 ^ p : ℕ) : ℤ) = z % 2 ^ p := by
      push_cast
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'),
        Int.emod_emod_of_dvd _ (pow_dvd_pow 2 hpn)]
    exact_mod_cast h1.trans h2.symm
  rw [key, Nat.testBit_mod_two_pow]
  simp [i.isLt]

/-- **The low bits of the scaled entry**: if the product has value `< 2`, the low `P + 2` bits of
`0 ⊞ u` hold it. -/
theorem cwVal_lowBits (P : ℕ) (u : ℤ × ℤ) (h : ‖toC P u‖ < 2) :
    cwVal (P + 2) P (lowBits (cwAdd (wl P) (zw _) u)) = toC P u := by
  have hz1 : (twos fun i => zw (wl P) (false, i)) = 0 := by simp [zw, zeros, twos]
  have hz2 : (twos fun i => zw (wl P) (true, i)) = 0 := by simp [zw, zeros, twos]
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := comp_range (a := 1) (by simpa using h)
  rw [cwVal_eq_toC]
  congr 1
  have hw : P + 2 - 1 = 1 + P := by omega
  refine Prod.ext ?_ ?_
  · simp only [cwInt, lowBits, cwAdd, Bool.false_eq_true, ite_false, hz1, zero_add]
    rw [congrArg twos (intWord_castLE _ u.1)]
    exact twos_intWord (by omega) (by rw [hw]; exact h1) (by rw [hw]; exact h2)
  · simp only [cwInt, lowBits, cwAdd, ite_true, hz2, zero_add]
    rw [congrArg twos (intWord_castLE _ u.2)]
    exact twos_intWord (by omega) (by rw [hw]; exact h3) (by rw [hw]; exact h4)

/-- The sign-extended stored word has the value of the stored word. -/
theorem cwVal_mWord {k s h m P : ℕ} (mem : ColMem k s h m P → Bool) (e : ColEntry k s h m) :
    cwVal (wl P) P (mWord mem e) = cwVal (P + 2) P (memWord mem e) := by
  simp only [cwVal, cwInt, mWord, mBit, sx, memWord]
  rw [twos_sext P (fun c => mem (Sum.inl (e, (false, c)))),
    twos_sext P (fun c => mem (Sum.inl (e, (true, c))))]

/-- A stored `P + 2`-bit word has value of norm at most `4` (components in `[-2, 2)`). -/
theorem norm_cwVal_le (P : ℕ) (x : CWord (P + 2) → Bool) : ‖cwVal (P + 2) P x‖ ≤ 4 := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have key : ∀ v : Fin (P + 2) → Bool, |((twos v : ℤ) : ℝ) / 2 ^ P| ≤ 2 := by
    intro v
    obtain ⟨h1, h2⟩ := twos_bounds (n := P + 1) v
    have h1' : -(2 : ℝ) ^ (P + 1) ≤ (twos v : ℝ) := by exact_mod_cast h1
    have h2' : (twos v : ℝ) < 2 ^ (P + 1) := by exact_mod_cast h2
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
    rw [pow_succ] at h1' h2'
    constructor <;> linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 := key (fun i => x (false, i))
  have e2 := key (fun i => x (true, i))
  have h3 : (cwVal (P + 2) P x).re = ((twos fun i => x (false, i) : ℤ) : ℝ) / 2 ^ P := rfl
  have h4 : (cwVal (P + 2) P x).im = ((twos fun i => x (true, i) : ℤ) : ℝ) / 2 ^ P := rfl
  rw [h3, h4]
  linarith

/-- **The word of a constant**: `round(2^P c) / 2^P` when the rounded value fits. -/
theorem cwVal_cstWord (P : ℕ) (c : ℝ) (h1 : -(2 : ℤ) ^ (P + 1 + P) ≤ round ((2 : ℝ) ^ P * c))
    (h2 : round ((2 : ℝ) ^ P * c) < 2 ^ (P + 1 + P)) :
    cwVal (wl P) P (cstWord P c) = (((round ((2 : ℝ) ^ P * c) : ℤ) : ℝ) / 2 ^ P : ℝ) := by
  have hw : wl P - 1 = P + 1 + P := by simp only [wl]; omega
  have e1 : (cwInt (cstWord P c)).1 = round ((2 : ℝ) ^ P * c) := by
    simp only [cwInt, cstWord, Bool.false_eq_true, ite_false]
    exact twos_intWord (by simp only [wl]; omega) (by rw [hw]; exact h1) (by rw [hw]; exact h2)
  have e2 : (cwInt (cstWord P c)).2 = 0 := by simp [cwInt, cstWord, twos]
  apply Complex.ext
  · simp only [cwVal, e1, Complex.ofReal_re]
  · simp only [cwVal, e2, Complex.ofReal_im, Int.cast_zero, zero_div]

/-! ### The parameters -/

theorem two_pow_clog_le {k : ℕ} (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k ≤ 2 * k := by
  rcases Nat.lt_or_ge 1 k with hk1 | hk1
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hk1
    have h2 := Nat.clog_pos (b := 2) (by norm_num) hk1
    calc 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k).pred := by
          rw [← pow_succ']; congr 1; rw [Nat.pred_eq_sub_one]; omega
      _ ≤ 2 * k := by omega
  · obtain rfl : k = 1 := by omega
    simp

/-- **The precision** `P = c₀(⌈L⌉ + 1)`: `2^P ≥ (2 · 2^L)^{c₀} ≥ 2^{c₀} (d+1)^5 (B_λ+1)/ε` for
`c₀ ≥ 5`. -/
theorem two_pow_colP_ge {c₀ k s b : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hc₀ : 5 ≤ c₀) :
    (2 : ℝ) ^ c₀ * (((k + s : ℝ) + 1) ^ 5 * ((Blam b k δ + 1) * (1 / ε))) ≤
      (2 : ℝ) ^ colP c₀ k s b δ ε := by
  set D : ℝ := (k + s : ℝ) + 1 with hD
  set B := Blam b k δ with hB
  set L := colL k s b δ ε with hL
  have hD1 : 1 ≤ D := by
    have : (0 : ℝ) ≤ k + s := by positivity
    linarith
  have hB1 : 1 ≤ B := one_le_Blam (k := k) b hδ (by linarith)
  have hy1 : 1 ≤ (B + 1) * (1 / ε) := by
    have : 1 ≤ 1 / ε := (one_le_div hε).mpr hε1
    nlinarith
  have hx1 : 1 ≤ D * ((B + 1) * (1 / ε)) := by nlinarith
  have h2L : (2 : ℝ) ^ L = D * ((B + 1) * (1 / ε)) := by
    rw [hL, colL, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    ring
  have hceil : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (⌈L⌉₊) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil L)
  have hP : (2 : ℝ) ^ colP c₀ k s b δ ε = ((2 : ℝ) ^ (⌈L⌉₊ + 1)) ^ c₀ := by
    rw [colP, ← pow_mul, mul_comm]
  rw [hP]
  set x := D * ((B + 1) * (1 / ε)) with hx
  calc (2 : ℝ) ^ c₀ * (D ^ 5 * ((B + 1) * (1 / ε))) ≤ 2 ^ c₀ * x ^ 5 := by
        gcongr
        rw [hx, mul_pow]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ hy1 (by norm_num)) (by positivity)
    _ ≤ 2 ^ c₀ * x ^ c₀ := by gcongr
    _ = (2 * x) ^ c₀ := (mul_pow 2 x c₀).symm
    _ ≤ ((2 : ℝ) ^ (⌈L⌉₊ + 1)) ^ c₀ := by
        have hx2 : x ≤ (2 : ℝ) ^ ⌈L⌉₊ := by rw [← h2L]; exact hceil
        gcongr
        rw [pow_succ]
        linarith

/-- `γ = sin(π/(4q+2))` with `q = ⌈8√B_λ⌉`: `0 ≤ γ ≤ 1` and `γ · 4√B_λ ≤ 1/2`. -/
theorem colGam_bounds (b k : ℕ) (δ : ℝ) :
    0 ≤ colGam (colQ b k δ) ∧ colGam (colQ b k δ) ≤ 1 ∧
      colGam (colQ b k δ) * (4 * Real.sqrt (Blam b k δ)) ≤ 1 / 2 := by
  set q := colQ b k δ with hq
  have hsq : 0 ≤ Real.sqrt (Blam b k δ) := Real.sqrt_nonneg _
  have hq8 : 8 * Real.sqrt (Blam b k δ) ≤ q := Nat.le_ceil _
  have hden : (0 : ℝ) < 4 * q + 2 := by positivity
  have hx0 : 0 ≤ Real.pi / (4 * q + 2) := by positivity
  have hxpi : Real.pi / (4 * q + 2) ≤ Real.pi := by
    rw [div_le_iff₀ hden]; nlinarith [Real.pi_pos]
  have hγ : colGam q ≤ Real.pi / (4 * q + 2) := Real.sin_le hx0
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi, Real.sin_le_one _, ?_⟩
  calc colGam q * (4 * Real.sqrt (Blam b k δ)) ≤
        Real.pi / (4 * q + 2) * (4 * Real.sqrt (Blam b k δ)) := by gcongr
    _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith [Real.pi_lt_four]

/-- `12(2q+1) ≤ 228(B_λ + 1)`. -/
theorem colQ_le (b k : ℕ) {δ : ℝ} (hB : 1 ≤ Blam b k δ) :
    12 * (2 * (colQ b k δ : ℝ) + 1) ≤ 228 * (Blam b k δ + 1) := by
  have hsq : 0 ≤ Real.sqrt (Blam b k δ) := Real.sqrt_nonneg _
  have hq : (colQ b k δ : ℝ) ≤ 8 * Real.sqrt (Blam b k δ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hsB : Real.sqrt (Blam b k δ) ≤ Blam b k δ := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  linarith

/-! ### The entry `ŷ_a` (F.9) -/

/-- **The entry error**: with the stored words within `2^{-P}` (stored values
of norm at most `4`), the products within `2 · 2^{-P}`, and `ŵ` within `C (d+1)^3 2^{-P}` of `w`
and bounded by `C`, no partial sum overflows and the computed entry is within
`9 (C+1) (d+1)^4 2^{-P}` of `Ā_{aj} + B̄_{a,:} w`, and bounded by `10 (C+1)(d+1)`. -/
theorem entry_bound {b k s h m P : ℕ} (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)
    (mem : ColMem k s h m P → Bool) (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool)
    (t : ℕ) (l : Fin b → Bool) (j : Fin k) (a : Fin m → Bool)
    (Aaj : ℂ) (Ba : Fin s → ℂ) (w : Fin s → ℂ) {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hsD : (s : ℝ) ≤ D)
    (hA : ‖cwVal (P + 2) P (memWord mem (eA a j)) - Aaj‖ ≤ 1 / 2 ^ P)
    (hB : ∀ i, ‖cwVal (P + 2) P (memWord mem (eB a i)) - Ba i‖ ≤ 1 / 2 ^ P)
    (hmul : MulErr P g)
    (hw1 : ∀ i, ‖cwVal (wl P) P (wHat g mem yph t l j i) - w i‖ ≤ C * D ^ 3 / 2 ^ P)
    (hw2 : ∀ i, ‖cwVal (wl P) P (wHat g mem yph t l j i)‖ ≤ C)
    (hN : 10 * (C + 1) * D ≤ 2 ^ P) :
    ‖cwVal (wl P) P (yHat g mem yph t l j a) - (Aaj + ∑ i, Ba i * w i)‖ ≤
        9 * (C + 1) * D ^ 4 / 2 ^ P ∧
      ‖cwVal (wl P) P (yHat g mem yph t l j a)‖ ≤ 10 * (C + 1) * D := by
  set N : ℝ := 2 ^ P with hNdef
  have hN0 : 0 < N := by positivity
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  set G : Fin s → ℤ × ℤ := fun i => g (mWord mem (eB a i)) (wHat g mem yph t l j i) with hG
  set Ah := cwVal (wl P) P (mWord mem (eA a j)) with hAh
  set Bh : Fin s → ℂ := fun i => cwVal (wl P) P (mWord mem (eB a i)) with hBh
  set wv : Fin s → ℂ := fun i => cwVal (wl P) P (wHat g mem yph t l j i) with hwv
  have hAh1 : ‖Ah‖ ≤ 4 := by rw [hAh, cwVal_mWord]; exact norm_cwVal_le P _
  have hAh2 : ‖Ah - Aaj‖ ≤ 1 / N := by rw [hAh, cwVal_mWord]; exact hA
  have hBh1 : ∀ i, ‖Bh i‖ ≤ 4 := fun i => by
    simp only [hBh]; rw [cwVal_mWord]; exact norm_cwVal_le P _
  have hBh2 : ∀ i, ‖Bh i - Ba i‖ ≤ 1 / N := fun i => by
    simp only [hBh]; rw [cwVal_mWord]; exact hB i
  have hG1 : ∀ i, ‖toC P (G i) - Bh i * wv i‖ ≤ 2 / N := fun i => hmul _ _
  have h2N : 2 / N ≤ 2 := by rw [div_le_iff₀ hN0]; linarith
  have h1N : 1 / N ≤ 1 := by rw [div_le_iff₀ hN0]; linarith
  have hG2 : ∀ i, ‖toC P (G i)‖ ≤ 6 * (C + 1) := fun i => by
    have h1 := norm_sub_norm_le (toC P (G i)) (Bh i * wv i)
    have h2 : ‖Bh i * wv i‖ ≤ 4 * C := by
      rw [norm_mul]; exact mul_le_mul (hBh1 i) (hw2 i) (norm_nonneg _) (by norm_num)
    linarith [hG1 i]
  have hD3 : 1 ≤ D ^ 3 := one_le_pow₀ hD
  have hG3 : ∀ i, ‖toC P (G i) - Ba i * w i‖ ≤ 8 * (C + 1) * D ^ 3 / N := fun i => by
    have e : toC P (G i) - Ba i * w i =
        (toC P (G i) - Bh i * wv i) + (Bh i - Ba i) * wv i + Ba i * (wv i - w i) := by ring
    have hBa : ‖Ba i‖ ≤ 5 := by
      have e' : Ba i = Bh i - (Bh i - Ba i) := by ring
      rw [e']
      linarith [norm_sub_le (Bh i) (Bh i - Ba i), hBh1 i, hBh2 i]
    rw [e]
    calc _ ≤ ‖toC P (G i) - Bh i * wv i‖ + ‖(Bh i - Ba i) * wv i‖ + ‖Ba i * (wv i - w i)‖ :=
          norm_add₃_le
      _ ≤ 2 / N + 1 / N * C + 5 * (C * D ^ 3 / N) := by
          rw [norm_mul, norm_mul]
          exact add_le_add (add_le_add (hG1 i)
            (mul_le_mul (hBh2 i) (hw2 i) (norm_nonneg _) (by positivity)))
            (mul_le_mul hBa (hw1 i) (norm_nonneg _) (by norm_num))
      _ = (2 + C + 5 * (C * D ^ 3)) / N := by ring
      _ ≤ 8 * (C + 1) * D ^ 3 / N := by
          apply div_le_div_of_nonneg_right _ hN0.le
          have : C ≤ C * D ^ 3 := le_mul_of_one_le_right hC hD3
          nlinarith
  have hsum : ∑ i, ‖toC P (G i)‖ ≤ s * (6 * (C + 1)) := by
    calc _ ≤ ∑ _i : Fin s, 6 * (C + 1) := Finset.sum_le_sum fun i _ => hG2 i
      _ = s * (6 * (C + 1)) := by simp [Finset.sum_const, Finset.card_univ]
  have hbound : ‖Ah‖ + ∑ i, ‖toC P (G i)‖ ≤ 10 * (C + 1) * D := by
    have h1 : (s : ℝ) * (6 * (C + 1)) ≤ D * (6 * (C + 1)) :=
      mul_le_mul_of_nonneg_right hsD (by positivity)
    have h2 : 4 ≤ 4 * ((C + 1) * D) := by nlinarith
    nlinarith
  have hcond : ‖Ah‖ + ((List.finRange s).map fun i => ‖toC P (G i)‖).sum < 2 ^ (P + 1) := by
    rw [← Fin.sum_univ_def, pow_succ]
    linarith
  have hyv : cwVal (wl P) P (yHat g mem yph t l j a) = Ah + ∑ i, toC P (G i) := by
    rw [Fin.sum_univ_def]
    exact cwVal_foldl P G (List.finRange s) (mWord mem (eA a j)) hcond
  rw [hyv]
  constructor
  · have e : Ah + ∑ i, toC P (G i) - (Aaj + ∑ i, Ba i * w i) =
        (Ah - Aaj) + ∑ i, (toC P (G i) - Ba i * w i) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [e]
    calc _ ≤ ‖Ah - Aaj‖ + ‖∑ i, (toC P (G i) - Ba i * w i)‖ := norm_add_le _ _
      _ ≤ 1 / N + ∑ i, ‖toC P (G i) - Ba i * w i‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ 1 / N + ∑ _i : Fin s, 8 * (C + 1) * D ^ 3 / N := by
          gcongr with i; exact hG3 i
      _ = (1 + s * (8 * (C + 1) * D ^ 3)) / N := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 9 * (C + 1) * D ^ 4 / N := by
          apply div_le_div_of_nonneg_right _ hN0.le
          have hD4 : 1 ≤ D ^ 4 := one_le_pow₀ hD
          have h1 : (s : ℝ) * ((C + 1) * D ^ 3) ≤ D * ((C + 1) * D ^ 3) :=
            mul_le_mul_of_nonneg_right hsD (by positivity)
          have h2 : 1 ≤ (C + 1) * D ^ 4 := by nlinarith
          have h3 : D * ((C + 1) * D ^ 3) = (C + 1) * D ^ 4 := by ring
          nlinarith
  · calc _ ≤ ‖Ah‖ + ‖∑ i, toC P (G i)‖ := norm_add_le _ _
      _ ≤ ‖Ah‖ + ∑ i, ‖toC P (G i)‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ 10 * (C + 1) * D := hbound

/-- `(W · pad · F(Z_λ))_{aj} = Ā_{aj} + B̄_{a,:} w` with `w = Z_λ (I - D Z_λ)⁻¹ C_j` (F.9). -/
theorem entry_eq {b k s m : ℕ} (σ : (Fin m → Bool) → Bool)
    (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (z : (Fin b → Bool) → Fin s → ℂ)
    (l : Fin b → Bool) (j : Fin k) (a : Fin m → Bool) :
    (walshSigned σ * padRows m k * feedback V (diagonal (z l))) a j =
      (walshSigned σ * padRows m k * blkA V) a j +
        ∑ i, (walshSigned σ * padRows m k * blkB V) a i * wIdeal V z l j i := by
  rw [feedback, Matrix.mul_add, Matrix.add_apply]
  congr 1
  rw [show walshSigned σ * padRows m k *
        (blkB V * diagonal (z l) * (1 - blkD V * diagonal (z l))⁻¹ * blkC V) =
      walshSigned σ * padRows m k * blkB V *
        (diagonal (z l) * ((1 - blkD V * diagonal (z l))⁻¹ * blkC V)) by
    simp only [Matrix.mul_assoc], Matrix.mul_apply]
  rfl

/-! ### The constant word and the scaled entry -/

/-- **The word of `γ√k'`** is within `2^{-P}` of it when `2^P ≥ 2(d+1) + 1 > γ√k'`. -/
theorem cst_close (P : ℕ) {c D : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 2 * D) (hN : 2 * D + 1 ≤ 2 ^ P) :
    ‖cwVal (wl P) P (cstWord P c) - c‖ ≤ 1 / 2 ^ P := by
  have hN0 : (0 : ℝ) < 2 ^ P := by positivity
  have hN1 : (1 : ℝ) ≤ 2 ^ P := one_le_pow₀ (by norm_num)
  have habs := abs_sub_round ((2 : ℝ) ^ P * c)
  have hr : |((round ((2 : ℝ) ^ P * c) : ℤ) : ℝ)| < 2 ^ (P + 1 + P) := by
    rw [abs_le] at habs
    rw [abs_lt]
    have hD0 : 0 ≤ D := by linarith
    have h1 : 0 ≤ (2 : ℝ) ^ P * c := mul_nonneg hN0.le hc0
    have h2 : (2 : ℝ) ^ P * c ≤ 2 ^ P * (2 * D) := mul_le_mul_of_nonneg_left hc hN0.le
    have h3 : (2 : ℝ) ^ (P + 1 + P) = 2 * (2 ^ P * 2 ^ P) := by rw [pow_add, pow_succ]; ring
    have h4 : (2 : ℝ) ^ P * (2 * D + 1) ≤ 2 ^ P * 2 ^ P := mul_le_mul_of_nonneg_left hN hN0.le
    have h5 : 0 ≤ (2 : ℝ) ^ P * D := mul_nonneg hN0.le hD0
    rw [h3]
    constructor <;> nlinarith
  obtain ⟨h1, h2⟩ := int_range_of_abs hr
  rw [cwVal_cstWord P c h1 h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have e : ((round ((2 : ℝ) ^ P * c) : ℤ) : ℝ) / 2 ^ P - c =
      -((2 : ℝ) ^ P * c - round ((2 : ℝ) ^ P * c)) / 2 ^ P := by
    field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos hN0]
  exact div_le_div_of_nonneg_right (by linarith) hN0.le

/-- **The scaled entry and the budget**: from the entry error, the constant
error and the product error, the unreduced scaled entry `pv` is within `30 (C+1)(d+1)^5 2^{-P}`
of `γ√k' y_a`; this is at most `ε/(12(2q+1))` and `|pv| < 2`. -/
theorem scale_bound {C D B ε N c qR : ℝ} {yv y cv pv : ℂ} (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hB : 1 ≤ B) (hε1 : ε ≤ 1) (hN0 : 0 < N)
    (hεN : 8192 * (C + 1) * (D ^ 5 * (B + 1)) ≤ ε * N)
    (hq : 12 * (2 * qR + 1) ≤ 228 * (B + 1)) (hq0 : 0 ≤ qR) (hc0 : 0 ≤ c) (hc2D : c ≤ 2 * D)
    (hy1 : ‖yv - y‖ ≤ 9 * (C + 1) * D ^ 4 / N) (hy2 : ‖yv‖ ≤ 10 * (C + 1) * D)
    (hcv : ‖cv - c‖ ≤ 1 / N) (hpv : ‖pv - cv * yv‖ ≤ 2 / N) (hcy : ‖(c : ℂ) * y‖ ≤ 1 / 2) :
    ‖pv‖ < 2 ∧ ‖pv - (c : ℂ) * y‖ ≤ ε / (12 * (2 * qR + 1)) := by
  have hD0 : 0 < D := by linarith
  have hC1 : 0 < C + 1 := by linarith
  have hD5 : D ≤ D ^ 5 := le_self_pow₀ hD (by norm_num)
  have h1D5 : 1 ≤ D ^ 5 := one_le_pow₀ hD
  have hCD5 : 0 ≤ (C + 1) * D ^ 5 := by positivity
  have hCDB : 0 ≤ (C + 1) * (D ^ 5 * (B + 1)) := by
    have : 0 ≤ B + 1 := by linarith
    positivity
  have hN : 8192 * (C + 1) * D ^ 5 ≤ N := by
    have h1 : 8192 * (C + 1) * D ^ 5 ≤ 8192 * (C + 1) * (D ^ 5 * (B + 1)) := by nlinarith
    have h2 : ε * N ≤ N := by nlinarith
    linarith
  have herr : ‖pv - (c : ℂ) * y‖ ≤ 30 * (C + 1) * D ^ 5 / N := by
    have e : pv - (c : ℂ) * y = (pv - cv * yv) + (cv - c) * yv + (c : ℂ) * (yv - y) := by ring
    rw [e]
    calc _ ≤ ‖pv - cv * yv‖ + ‖(cv - c) * yv‖ + ‖(c : ℂ) * (yv - y)‖ := norm_add₃_le
      _ ≤ 2 / N + 1 / N * (10 * (C + 1) * D) + 2 * D * (9 * (C + 1) * D ^ 4 / N) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
          exact add_le_add (add_le_add hpv
            (mul_le_mul hcv hy2 (norm_nonneg _) (by positivity)))
            (mul_le_mul hc2D hy1 (norm_nonneg _) (by linarith))
      _ = (2 + 10 * ((C + 1) * D) + 18 * ((C + 1) * D ^ 5)) / N := by ring
      _ ≤ 30 * (C + 1) * D ^ 5 / N := by
          apply div_le_div_of_nonneg_right _ hN0.le
          have h1 : (C + 1) * D ≤ (C + 1) * D ^ 5 := mul_le_mul_of_nonneg_left hD5 hC1.le
          have h2 : 1 ≤ (C + 1) * D ^ 5 := by nlinarith
          linarith
  have hsmall : 30 * (C + 1) * D ^ 5 / N ≤ 1 := by
    rw [div_le_one hN0]; linarith
  refine ⟨?_, ?_⟩
  · have := norm_sub_norm_le pv ((c : ℂ) * y)
    linarith
  · refine herr.trans ?_
    rw [div_le_div_iff₀ hN0 (by positivity)]
    calc 30 * (C + 1) * D ^ 5 * (12 * (2 * qR + 1)) ≤
          30 * (C + 1) * D ^ 5 * (228 * (B + 1)) := by gcongr
      _ ≤ 8192 * (C + 1) * (D ^ 5 * (B + 1)) := by linarith
      _ ≤ ε * N := hεN

end CEntry

open CEntry in
/-- **Block C (the entry and its word)**, along the paper's argument:
the entry `ŷ_a = Â_{aj} ⊞ ⊞_i g(B̂_{ai}, ŵ_i)` of (F.9) is within `poly(d, C_w) 2^{-P}` of
`y_a = Ā_{aj} + B̄_{a,:} w = (W F(Z_λ))_{aj}` (`entry_bound`, `entry_eq`); the word of `γ√k'` is
within `2^{-P}` (`cst_close`); one more product gives the scaled entry, within
`ε/(12(2q+1))` of `γ√k' y_a` and of modulus `< 2` (`scale_bound`, using `|γ√k' y_a| ≤ 1/2` on
the success event of block D), so the low `P + 2` bits hold it (`cwVal_lowBits`). -/
theorem Spec_C_entry_holds : Spec_C_entry := by
  intro Cw
  refine ⟨⌈8192 * (max Cw 0 + 1)⌉₊ + 5, ?_⟩
  intro c₀ hc₀ k s h b hk _hhs δ ε hδ hδ2 hε hε1 m P t hm hP _ht σ V X Y z g yph mem _hV hmem
    hmul hDev hw l j a
  have hC : 0 ≤ max Cw 0 := le_max_right _ _
  have hD1 : (1 : ℝ) ≤ (k + s : ℝ) + 1 := by
    have : (0 : ℝ) ≤ k + s := by positivity
    linarith
  have hsD : (s : ℝ) ≤ (k + s : ℝ) + 1 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hkD : (k : ℝ) ≤ (k + s : ℝ) + 1 := by
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  have hB1 : 1 ≤ Blam b k δ := one_le_Blam (k := k) b hδ (by linarith)
  have hN0 : (0 : ℝ) < 2 ^ P := by positivity
  -- the precision
  have hprec : (2 : ℝ) ^ c₀ * (((k + s : ℝ) + 1) ^ 5 * ((Blam b k δ + 1) * (1 / ε))) ≤ 2 ^ P := by
    rw [hP]; exact two_pow_colP_ge hδ hδ2 hε hε1 (by omega)
  have hK : 8192 * (max Cw 0 + 1) ≤ (2 : ℝ) ^ c₀ := by
    have h1 : 8192 * (max Cw 0 + 1) ≤ (⌈8192 * (max Cw 0 + 1)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈8192 * (max Cw 0 + 1)⌉₊ : ℕ) : ℝ) ≤ c₀ := by
      exact_mod_cast (by omega : ⌈8192 * (max Cw 0 + 1)⌉₊ ≤ c₀)
    have h3 : (c₀ : ℝ) < 2 ^ c₀ := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hεN : 8192 * (max Cw 0 + 1) * (((k + s : ℝ) + 1) ^ 5 * (Blam b k δ + 1)) ≤ ε * 2 ^ P := by
    have hX : 0 ≤ ((k + s : ℝ) + 1) ^ 5 * (Blam b k δ + 1) := by
      have : 0 ≤ Blam b k δ + 1 := by linarith
      positivity
    have e : (2 : ℝ) ^ c₀ * (((k + s : ℝ) + 1) ^ 5 * (Blam b k δ + 1)) =
        ε * ((2 : ℝ) ^ c₀ * (((k + s : ℝ) + 1) ^ 5 * ((Blam b k δ + 1) * (1 / ε)))) := by
      field_simp
    calc _ ≤ (2 : ℝ) ^ c₀ * (((k + s : ℝ) + 1) ^ 5 * (Blam b k δ + 1)) :=
          mul_le_mul_of_nonneg_right hK hX
      _ ≤ ε * 2 ^ P := by rw [e]; exact mul_le_mul_of_nonneg_left hprec hε.le
  have hK0 : 0 ≤ max Cw 0 + 1 := by linarith
  have hD5 : ((k + s : ℝ) + 1) ≤ ((k + s : ℝ) + 1) ^ 5 := le_self_pow₀ hD1 (by norm_num)
  have hD50 : 0 ≤ ((k + s : ℝ) + 1) ^ 5 := by positivity
  have hKD5 : ((k + s : ℝ) + 1) ^ 5 ≤ (max Cw 0 + 1) * ((k + s : ℝ) + 1) ^ 5 :=
    le_mul_of_one_le_left hD50 (by linarith)
  have hNbig : 8192 * (max Cw 0 + 1) * ((k + s : ℝ) + 1) ^ 5 ≤ 2 ^ P := by
    have h1 : 8192 * (max Cw 0 + 1) * ((k + s : ℝ) + 1) ^ 5 ≤
        8192 * (max Cw 0 + 1) * (((k + s : ℝ) + 1) ^ 5 * (Blam b k δ + 1)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hD50 (by linarith)) (by positivity)
    have h2 : ε * 2 ^ P ≤ (2 : ℝ) ^ P := mul_le_of_le_one_left hN0.le hε1
    linarith
  have hN10 : 10 * (max Cw 0 + 1) * ((k + s : ℝ) + 1) ≤ 2 ^ P := by
    have h1 : (max Cw 0 + 1) * ((k + s : ℝ) + 1) ≤ (max Cw 0 + 1) * ((k + s : ℝ) + 1) ^ 5 :=
      mul_le_mul_of_nonneg_left hD5 hK0
    have h2 : 0 ≤ (max Cw 0 + 1) * ((k + s : ℝ) + 1) ^ 5 := mul_nonneg hK0 hD50
    linarith
  -- the entry `ŷ_a`
  obtain ⟨hA, hB, -⟩ := hmem
  obtain ⟨hy1, hy2⟩ := entry_bound g mem yph t l j a ((walshSigned σ * padRows m k * blkA V) a j)
    (fun i => (walshSigned σ * padRows m k * blkB V) a i) (fun i => wIdeal V z l j i) hC hD1 hsD
    (hA a j) (fun i => hB a i) hmul
    (fun i => (hw l j i).1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) 3)) hN0.le))
    (fun i => (hw l j i).2.trans (le_max_left _ _)) hN10
  rw [← entry_eq σ V z l j a] at hy1
  -- the scale `γ√k'`
  obtain ⟨hγ0, hγ1, hγB⟩ := colGam_bounds b k δ
  have hc0 : 0 ≤ colCst (colQ b k δ) m := mul_nonneg hγ0 (Real.sqrt_nonneg _)
  have h2m : (2 : ℝ) ^ m ≤ 2 * ((k + s : ℝ) + 1) := by
    have h := two_pow_clog_le hk
    rw [← hm] at h
    have h' : ((2 ^ m : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hc2D : colCst (colQ b k δ) m ≤ 2 * ((k + s : ℝ) + 1) := by
    have h1m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hsq : Real.sqrt (2 ^ m) ≤ 2 ^ m := by
      rw [Real.sqrt_le_left (by positivity), sq]; exact le_mul_of_one_le_left (by positivity) h1m
    calc colCst (colQ b k δ) m = colGam (colQ b k δ) * Real.sqrt (2 ^ m) := rfl
      _ ≤ 1 * Real.sqrt (2 ^ m) := by gcongr
      _ ≤ 2 * ((k + s : ℝ) + 1) := by linarith
  have hcy : ‖(colCst (colQ b k δ) m : ℂ) *
      (walshSigned σ * padRows m k * feedback V (diagonal (z l))) a j‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
    calc colCst (colQ b k δ) m * ‖(walshSigned σ * padRows m k * feedback V (diagonal (z l))) a j‖
          = colGam (colQ b k δ) * (Real.sqrt (2 ^ m) *
            ‖(walshSigned σ * padRows m k * feedback V (diagonal (z l))) a j‖) := by
          rw [colCst]; ring
      _ ≤ colGam (colQ b k δ) * (4 * Real.sqrt (Blam b k δ)) :=
          mul_le_mul_of_nonneg_left (hDev l j a) hγ0
      _ ≤ 1 / 2 := hγB
  have hcv := cst_close P hc0 hc2D (by linarith)
  -- the scaled entry and the budget
  obtain ⟨hlt, herr⟩ := scale_bound hC hD1 hB1 hε1 hN0 hεN (colQ_le b k hB1)
    (Nat.cast_nonneg _) hc0 hc2D hy1 hy2 hcv (hmul _ _) hcy
  have hamp : ampHat g mem yph (cstWord P (colCst (colQ b k δ) m)) t l j a =
      toC P (g (cstWord P (colCst (colQ b k δ) m)) (yHat g mem yph t l j a)) :=
    cwVal_lowBits P _ hlt
  rw [hamp]
  exact herr


end Col

end Sec6

end LinearQuerySynthesis
