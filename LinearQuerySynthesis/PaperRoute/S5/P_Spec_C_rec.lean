/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Appendix F, Theorem F.1, block C: the fixed-point error analysis of the recurrence

`Spec_C_rec` (`S5/Build.lean`) along the argument of the corrected
manuscript: iterating `v ← C_j + X(Yᴴ Z v)` from zero computes `v* = (I - DZ)⁻¹ C_j` to error
`r^t/(1-r)` in `t` steps; with finite precision every step adds an error of order
`poly(d) 2^{-P} (1 + ‖v‖)`, so the computed iterates stay within
`r^τ/(1-r) + poly(d) 2^{-P}/(1-r)` of `v*`; `t = c₀(P+1)` steps make `r^t ≤ 2^{-P}`, and
`P ≥ c₀ log₂(d+1)` rules out every modular overflow ("for fixed `r`, logarithmically many
Neumann terms and polynomially many bits in the logarithmic parameters suffice").

* Word arithmetic: sign extension preserves the value (`cwVal_sx`); without overflow the modular
  sum is the true sum (`cwVal_cwAdd`, `cwVal_foldl_fin`).
* One product, one scaled phase, one dot product (`gv_err`, `zv_val`, `dot_val`).
* One step of the recurrence (`rec_step`): `v' = C_j + DZ v + ρ`, `‖ρ‖ ≤ 16 (M+1)(s+1)³ 2^{-P}`
  for `|v_i| ≤ M`.
* The contraction (`rec_core`) and the choice of `c₁, C_w` (`Spec_C_rec_holds`).

This file adds no hypothesis.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Gates

namespace Col

open Matrix

/-! ### Fixed-point words -/

section Words

/-- **Sign extension** preserves the two's complement value. -/
theorem twos_sext {n : ℕ} (v : Fin (n + 1) → Bool) (m : ℕ) (hm : n ≤ m) :
    twos (fun i : Fin (m + 1) => v ⟨min (i : ℕ) n, by omega⟩) = twos v := by
  induction m, hm using Nat.le_induction with
  | base =>
    congr 1
    funext i
    congr 1
    ext
    simp only
    omega
  | succ m hm ih =>
    rw [← ih, twos_eq, twos_eq, Fin.sum_univ_castSucc]
    have e1 : min (m + 1) n = n := by omega
    have e2 : min m n = n := by omega
    simp only [Fin.val_castSucc, Fin.val_last, e1, e2]
    split_ifs <;> ring

/-- The value of a sign-extended word (`sx`, the extension used by `mWord` and `sextW`). -/
theorem cwVal_sx {P : ℕ} (w : CWord (P + 2) → Bool) :
    cwVal (wl P) P (fun c => w (sx c)) = cwVal (P + 2) P w := by
  have key : ∀ b : Bool, twos (fun i : Fin (wl P) => w (sx (b, i))) =
      twos (fun i : Fin (P + 2) => w (b, i)) := fun b =>
    twos_sext (n := P + 1) (fun i => w (b, i)) (2 * P + 1) (by omega)
  simp only [cwVal, cwInt, key]

/-- The complex value of an integer pair at `P` fractional bits. -/
noncomputable def gvOf (P : ℕ) (u : ℤ × ℤ) : ℂ := ⟨(u.1 : ℝ) / 2 ^ P, (u.2 : ℝ) / 2 ^ P⟩

theorem cwVal_zw (P : ℕ) : cwVal (wl P) P (zw (wl P)) = 0 := by
  simp [cwVal, cwInt, twos, zw, zeros, Complex.ext_iff]

/-- Two's complement decoding of an integer whose value is below `2^{P+1}` in modulus. -/
theorem twos_intWord_wl {P : ℕ} (a : ℤ) (ha : |(a : ℝ) / 2 ^ P| < 2 ^ (P + 1)) :
    twos (intWord (wl P) a) = a := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp, ← pow_add] at ha
  have ha' : |a| < 2 ^ (2 * P + 1) := by
    have e : P + 1 + P = 2 * P + 1 := by ring
    rw [e] at ha
    exact_mod_cast ha
  have hn : wl P - 1 = 2 * P + 1 := by simp only [wl]; omega
  apply twos_intWord (by simp only [wl]; omega)
  · rw [hn]; linarith [(abs_lt.1 ha').1]
  · rw [hn]; exact (abs_lt.1 ha').2

/-- **No overflow**: when the true sum is below `2^{P+1}` in modulus, the modular sum
`acc ⊞ u` has the value of the true sum. -/
theorem cwVal_cwAdd {P : ℕ} (acc : CWord (wl P) → Bool) (u : ℤ × ℤ)
    (h : ‖cwVal (wl P) P acc + gvOf P u‖ < 2 ^ (P + 1)) :
    cwVal (wl P) P (cwAdd (wl P) acc u) = cwVal (wl P) P acc + gvOf P u := by
  have hre : |(((cwInt acc).1 + u.1 : ℤ) : ℝ) / 2 ^ P| < 2 ^ (P + 1) := by
    refine lt_of_le_of_lt ?_ h
    refine le_of_eq_of_le ?_ (Complex.abs_re_le_norm _)
    simp only [Complex.add_re, cwVal, gvOf]
    push_cast
    rw [add_div]
  have him : |(((cwInt acc).2 + u.2 : ℤ) : ℝ) / 2 ^ P| < 2 ^ (P + 1) := by
    refine lt_of_le_of_lt ?_ h
    refine le_of_eq_of_le ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.add_im, cwVal, gvOf]
    push_cast
    rw [add_div]
  have hc : cwInt (cwAdd (wl P) acc u) = ((cwInt acc).1 + u.1, (cwInt acc).2 + u.2) := by
    have e1 : (fun i => cwAdd (wl P) acc u (false, i)) = intWord (wl P) ((cwInt acc).1 + u.1) := by
      funext i; simp only [cwAdd, Bool.false_eq_true, ite_false]
    have e2 : (fun i => cwAdd (wl P) acc u (true, i)) = intWord (wl P) ((cwInt acc).2 + u.2) := by
      funext i; simp only [cwAdd, ite_true]
    show (twos fun i => cwAdd (wl P) acc u (false, i), twos fun i => cwAdd (wl P) acc u (true, i)) = _
    rw [e1, e2, twos_intWord_wl _ hre, twos_intWord_wl _ him]
  apply Complex.ext
  · simp only [cwVal, gvOf, Complex.add_re, hc]
    push_cast
    rw [add_div]
  · simp only [cwVal, gvOf, Complex.add_im, hc]
    push_cast
    rw [add_div]

/-- No overflow along a list of additions. -/
theorem cwVal_foldl {P : ℕ} {ι : Type*} (f : ι → ℤ × ℤ) :
    ∀ (L : List ι) (acc : CWord (wl P) → Bool),
      ‖cwVal (wl P) P acc‖ + (L.map fun i => ‖gvOf P (f i)‖).sum < 2 ^ (P + 1) →
      cwVal (wl P) P (L.foldl (fun a i => cwAdd (wl P) a (f i)) acc) =
        cwVal (wl P) P acc + (L.map fun i => gvOf P (f i)).sum
  | [], acc, _ => by simp
  | i :: L, acc, h => by
    simp only [List.map_cons, List.sum_cons, List.foldl_cons] at h ⊢
    have hL : 0 ≤ (L.map fun i => ‖gvOf P (f i)‖).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
        exact norm_nonneg _
    have h1 : ‖cwVal (wl P) P acc + gvOf P (f i)‖ < 2 ^ (P + 1) := by
      have := norm_add_le (cwVal (wl P) P acc) (gvOf P (f i))
      linarith
    have h2 : ‖cwVal (wl P) P (cwAdd (wl P) acc (f i))‖ +
        (L.map fun i => ‖gvOf P (f i)‖).sum < 2 ^ (P + 1) := by
      rw [cwVal_cwAdd acc (f i) h1]
      have := norm_add_le (cwVal (wl P) P acc) (gvOf P (f i))
      linarith
    rw [cwVal_foldl f L _ h2, cwVal_cwAdd acc (f i) h1, add_assoc]

/-- No overflow along the additions over `Fin n` in increasing order. -/
theorem cwVal_foldl_fin {P n : ℕ} (f : Fin n → ℤ × ℤ) (acc : CWord (wl P) → Bool)
    (h : ‖cwVal (wl P) P acc‖ + ∑ i, ‖gvOf P (f i)‖ < 2 ^ (P + 1)) :
    cwVal (wl P) P ((List.finRange n).foldl (fun a i => cwAdd (wl P) a (f i)) acc) =
      cwVal (wl P) P acc + ∑ i, gvOf P (f i) := by
  rw [Fin.sum_univ_def] at h ⊢
  exact cwVal_foldl f _ acc h

theorem eta_le_one (P : ℕ) : (1 : ℝ) / 2 ^ P ≤ 1 := by
  rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)

end Words

/-! ### Products, phases and dot products -/

section Ops

variable {P : ℕ} (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)

/-- One product `g(a, b)` against `A b` for a stored coefficient `a` within `2^{-P}` of `A`. -/
theorem gv_err (hg : MulErr P g) (a b : CWord (wl P) → Bool) (A : ℂ) (hA : ‖A‖ ≤ 1)
    (ha : ‖cwVal (wl P) P a - A‖ ≤ 1 / 2 ^ P) {B : ℝ} (hb : ‖cwVal (wl P) P b‖ ≤ B) :
    ‖gvOf P (g a b) - A * cwVal (wl P) P b‖ ≤ 1 / 2 ^ P * (B + 2) ∧
      ‖gvOf P (g a b)‖ ≤ 2 * B + 2 := by
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ P := by positivity
  have hη1 := eta_le_one P
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hb
  have e1 : ‖gvOf P (g a b) - cwVal (wl P) P a * cwVal (wl P) P b‖ ≤ 2 / 2 ^ P := hg a b
  have e2 : ‖(cwVal (wl P) P a - A) * cwVal (wl P) P b‖ ≤ 1 / 2 ^ P * B := by
    rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) hη0
  have key : gvOf P (g a b) - A * cwVal (wl P) P b =
      (gvOf P (g a b) - cwVal (wl P) P a * cwVal (wl P) P b) +
        (cwVal (wl P) P a - A) * cwVal (wl P) P b := by ring
  have h1 : ‖gvOf P (g a b) - A * cwVal (wl P) P b‖ ≤ 1 / 2 ^ P * (B + 2) := by
    rw [key]
    refine (norm_add_le _ _).trans ?_
    have : (2 : ℝ) / 2 ^ P = 2 * (1 / 2 ^ P) := by ring
    linarith
  refine ⟨h1, ?_⟩
  have h2 : ‖A * cwVal (wl P) P b‖ ≤ B := by
    rw [norm_mul]
    calc ‖A‖ * ‖cwVal (wl P) P b‖ ≤ 1 * B := mul_le_mul hA hb (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  calc ‖gvOf P (g a b)‖ = ‖A * cwVal (wl P) P b + (gvOf P (g a b) - A * cwVal (wl P) P b)‖ := by
        congr 1; ring
    _ ≤ ‖A * cwVal (wl P) P b‖ + ‖gvOf P (g a b) - A * cwVal (wl P) P b‖ := norm_add_le _ _
    _ ≤ B + 1 / 2 ^ P * (B + 2) := add_le_add h2 h1
    _ ≤ 2 * B + 2 := by nlinarith

/-- One entry of `Z v`: `0 ⊞ g(ẑ, v)`, without overflow. -/
theorem zv_val (hg : MulErr P g) (zx x : CWord (wl P) → Bool) (zc : ℂ) (hz : ‖zc‖ = 1)
    (hzx : ‖cwVal (wl P) P zx - zc‖ ≤ 1 / 2 ^ P) {M : ℝ} (hx : ‖cwVal (wl P) P x‖ ≤ M)
    (hP : 2 * M + 2 < 2 ^ (P + 1)) :
    ‖cwVal (wl P) P (cwAdd (wl P) (zw _) (g zx x)) - zc * cwVal (wl P) P x‖ ≤
        1 / 2 ^ P * (M + 2) ∧
      ‖cwVal (wl P) P (cwAdd (wl P) (zw _) (g zx x))‖ ≤ 2 * M + 2 := by
  obtain ⟨h1, h2⟩ := gv_err g hg zx x zc hz.le hzx hx
  have e : cwVal (wl P) P (cwAdd (wl P) (zw _) (g zx x)) = gvOf P (g zx x) := by
    rw [cwVal_cwAdd, cwVal_zw, zero_add]
    rw [cwVal_zw, zero_add]; linarith
  rw [e]; exact ⟨h1, h2⟩

/-- A dot product `acc ⊞ g(a_1, b_1) ⊞ … ⊞ g(a_n, b_n)`, without overflow. -/
theorem dot_val (hg : MulErr P g) {n : ℕ} (acc : CWord (wl P) → Bool)
    (a b : Fin n → CWord (wl P) → Bool) (A : Fin n → ℂ) (hA : ∀ i, ‖A i‖ ≤ 1)
    (ha : ∀ i, ‖cwVal (wl P) P (a i) - A i‖ ≤ 1 / 2 ^ P) {B : ℝ}
    (hb : ∀ i, ‖cwVal (wl P) P (b i)‖ ≤ B)
    (hov : ‖cwVal (wl P) P acc‖ + n * (2 * B + 2) < 2 ^ (P + 1)) :
    ‖cwVal (wl P) P ((List.finRange n).foldl (fun acc' i => cwAdd (wl P) acc' (g (a i) (b i))) acc) -
        (cwVal (wl P) P acc + ∑ i, A i * cwVal (wl P) P (b i))‖ ≤ n * (1 / 2 ^ P * (B + 2)) ∧
      ‖cwVal (wl P) P
          ((List.finRange n).foldl (fun acc' i => cwAdd (wl P) acc' (g (a i) (b i))) acc)‖ ≤
        ‖cwVal (wl P) P acc‖ + n * (2 * B + 2) := by
  have hs : ∑ i, ‖gvOf P (g (a i) (b i))‖ ≤ n * (2 * B + 2) := by
    calc _ ≤ ∑ _i : Fin n, (2 * B + 2) :=
          Finset.sum_le_sum fun i _ => (gv_err g hg _ _ _ (hA i) (ha i) (hb i)).2
      _ = n * (2 * B + 2) := by simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
  rw [cwVal_foldl_fin (fun i => g (a i) (b i)) acc (by linarith)]
  constructor
  · rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i, ‖gvOf P (g (a i) (b i)) - A i * cwVal (wl P) P (b i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, 1 / 2 ^ P * (B + 2) :=
          Finset.sum_le_sum fun i _ => (gv_err g hg _ _ _ (hA i) (ha i) (hb i)).1
      _ = _ := by simp
  · calc _ ≤ ‖cwVal (wl P) P acc‖ + ‖∑ i, gvOf P (g (a i) (b i))‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact (norm_sum_le _ _).trans hs

end Ops

/-! ### Columns -/

section Columns

/-- A vector as a column matrix (so that the operator norm is the Euclidean norm). -/
def colv {n : ℕ} (f : Fin n → ℂ) : Matrix (Fin n) Unit ℂ := Matrix.of fun i _ => f i

/-- A column with entries at most `a` has norm at most `n a`. -/
theorem norm_col_le {n : ℕ} {c : Matrix (Fin n) Unit ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ i, ‖c i ()‖ ≤ a) : ‖c‖ ≤ n * a := by
  refine (norm_le_frobenius c).trans ?_
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
      nlinarith
  have h1 : ∑ i, ∑ u : Unit, ‖c i u‖ ^ 2 ≤ ((n : ℝ) * a) ^ 2 := by
    calc ∑ i, ∑ u : Unit, ‖c i u‖ ^ 2 ≤ ∑ _i : Fin n, a ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
          exact pow_le_pow_left₀ (norm_nonneg _) (hc i) 2
      _ = n * a ^ 2 := by simp
      _ ≤ n ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right hn (sq_nonneg a)
      _ = ((n : ℝ) * a) ^ 2 := by ring
  calc Real.sqrt _ ≤ Real.sqrt (((n : ℝ) * a) ^ 2) := Real.sqrt_le_sqrt h1
    _ = n * a := Real.sqrt_sq (by positivity)

theorem norm_le_norm_colv {n : ℕ} (f : Fin n → ℂ) (i : Fin n) : ‖f i‖ ≤ ‖colv f‖ :=
  norm_apply_le_norm (colv f) i ()

end Columns

/-! ### One step of the recurrence -/

section Step

variable {k s h m P : ℕ} (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)

/-- **One step** `v ← C_j + X(Yᴴ Z v)` in fixed point: for computed words `v` of values at most
`M`, the words `Z v` are within `2^{-P}(M+2)` of `Z v` entrywise and at most `2M + 2`, and the
values of the next iterate are `C_j + X Yᴴ Z v + ρ` with `‖ρ‖ ≤ 16 (M+1)(s+1)³ 2^{-P}`; no word
overflows once `16 (M+1)(s+1)³ ≤ 2^P`. -/
theorem rec_step (hg : MulErr P g) (mem : ColMem k s h m P → Bool) (j : Fin k)
    (zx : Fin s → CWord (wl P) → Bool) (z : Fin s → ℂ) (X : Matrix (Fin s) (Fin h) ℂ)
    (Yh : Matrix (Fin h) (Fin s) ℂ) (C : Matrix (Fin s) (Fin k) ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (hzx : ∀ i, ‖cwVal (wl P) P (zx i) - z i‖ ≤ 1 / 2 ^ P)
    (hXe : ∀ i l, ‖X i l‖ ≤ 1) (hYe : ∀ l i, ‖Yh l i‖ ≤ 1) (hCe : ∀ i, ‖C i j‖ ≤ 1)
    (hXm : ∀ i l, ‖cwVal (wl P) P (mWord mem (eX i l)) - X i l‖ ≤ 1 / 2 ^ P)
    (hYm : ∀ l i, ‖cwVal (wl P) P (mWord mem (eY l i)) - Yh l i‖ ≤ 1 / 2 ^ P)
    (hCm : ∀ i, ‖cwVal (wl P) P (mWord mem (eC i j)) - C i j‖ ≤ 1 / 2 ^ P)
    (hX : ‖X‖ ≤ 1) (hXY : ‖X * Yh‖ ≤ 1) (hhs : h ≤ s) {M : ℝ} (hM0 : 0 ≤ M)
    (hP : 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 ≤ 2 ^ P)
    (v : Fin s → CWord (wl P) → Bool) (hv : ∀ i, ‖cwVal (wl P) P (v i)‖ ≤ M) :
    (∀ i, ‖cwVal (wl P) P (zvOf g zx v i) - z i * cwVal (wl P) P (v i)‖ ≤ 1 / 2 ^ P * (M + 2) ∧
      ‖cwVal (wl P) P (zvOf g zx v i)‖ ≤ 2 * M + 2) ∧
    ‖colv (fun i => cwVal (wl P) P (vOf g mem j (uOf g mem (zvOf g zx v)) i)) -
        (colv (fun i => C i j) + X * Yh * diagonal z * colv (fun i => cwVal (wl P) P (v i)))‖ ≤
      16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P) := by
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ P := by positivity
  have hη1 := eta_le_one P
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have hh0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have hhs' : (h : ℝ) ≤ s := by exact_mod_cast hhs
  have h2P : (2 : ℝ) ^ (P + 1) = 2 * 2 ^ P := by ring
  have hpos : (0 : ℝ) < 2 ^ P := by positivity
  -- powers of `s + 1`
  have hS1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hS3a : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ 3 := one_le_pow₀ hS1
  have hS2 : (s : ℝ) + 1 ≤ ((s : ℝ) + 1) ^ 3 := le_self_pow₀ hS1 (by norm_num)
  have hsq : ((s : ℝ) + 1) ^ 2 ≤ ((s : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hS1 (by norm_num)
  have hsS : (s : ℝ) ≤ ((s : ℝ) + 1) ^ 3 := by linarith
  have hss : (s : ℝ) * s ≤ ((s : ℝ) + 1) ^ 3 := by nlinarith
  have hsss : (s : ℝ) * s * s ≤ ((s : ℝ) + 1) ^ 3 := by nlinarith [mul_nonneg hs0 hs0]
  have hsh : (s : ℝ) * h ≤ ((s : ℝ) + 1) ^ 3 :=
    (mul_le_mul_of_nonneg_left hhs' hs0).trans hss
  have hshs : (s : ℝ) * h * s ≤ ((s : ℝ) + 1) ^ 3 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhs' hs0) hs0).trans hsss
  set S3 := ((s : ℝ) + 1) ^ 3 with hS3
  have hP' : 16 * (M + 1) * S3 < 2 ^ (P + 1) := by rw [h2P]; linarith
  -- stage 1: `ζ = Z v`
  have hz1 : ∀ i, ‖cwVal (wl P) P (zvOf g zx v i) - z i * cwVal (wl P) P (v i)‖ ≤
      1 / 2 ^ P * (M + 2) ∧ ‖cwVal (wl P) P (zvOf g zx v i)‖ ≤ 2 * M + 2 := fun i =>
    zv_val g hg (zx i) (v i) (z i) (hz i) (hzx i) (hv i) (by nlinarith)
  refine ⟨hz1, ?_⟩
  -- stage 2: `μ = Yᴴ ζ`
  have hu1 : ∀ l, ‖cwVal (wl P) P (uOf g mem (zvOf g zx v) l) -
        ∑ i, Yh l i * cwVal (wl P) P (zvOf g zx v i)‖ ≤ s * (1 / 2 ^ P * (2 * M + 2 + 2)) ∧
      ‖cwVal (wl P) P (uOf g mem (zvOf g zx v) l)‖ ≤ s * (2 * (2 * M + 2) + 2) := by
    intro l
    have H := dot_val g hg (zw _) (fun i => mWord mem (eY l i)) (zvOf g zx v) (fun i => Yh l i)
      (fun i => hYe l i) (fun i => hYm l i) (fun i => (hz1 i).2)
      (by rw [cwVal_zw, norm_zero, zero_add]; nlinarith)
    rw [cwVal_zw, zero_add, norm_zero, zero_add] at H
    exact H
  -- stage 3: `ν = C_j + X μ`
  set B := (s : ℝ) * (2 * (2 * M + 2) + 2) with hB
  have hB0 : 0 ≤ B := by positivity
  have hv1 : ∀ i, ‖cwVal (wl P) P (vOf g mem j (uOf g mem (zvOf g zx v)) i) -
        (C i j + ∑ l, X i l * cwVal (wl P) P (uOf g mem (zvOf g zx v) l))‖ ≤
      1 / 2 ^ P + h * (1 / 2 ^ P * (B + 2)) := by
    intro i
    have hc2 : ‖cwVal (wl P) P (mWord mem (eC i j))‖ ≤ 2 := by
      have := norm_sub_norm_le (cwVal (wl P) P (mWord mem (eC i j))) (C i j)
      linarith [hCm i, hCe i]
    have hov : ‖cwVal (wl P) P (mWord mem (eC i j))‖ + h * (2 * B + 2) < 2 ^ (P + 1) := by
      have e1 : (h : ℝ) * (2 * B + 2) ≤ s * (2 * B + 2) :=
        mul_le_mul_of_nonneg_right hhs' (by positivity)
      have e2 : (s : ℝ) * (2 * B + 2) = 2 * s + (s * s) * (8 * M + 12) := by rw [hB]; ring
      have e3 : (s * s : ℝ) * (8 * M + 12) ≤ S3 * (8 * M + 12) :=
        mul_le_mul_of_nonneg_right hss (by positivity)
      nlinarith
    have H : ‖cwVal (wl P) P (vOf g mem j (uOf g mem (zvOf g zx v)) i) -
        (cwVal (wl P) P (mWord mem (eC i j)) +
          ∑ l, X i l * cwVal (wl P) P (uOf g mem (zvOf g zx v) l))‖ ≤
        h * (1 / 2 ^ P * (B + 2)) :=
      (dot_val g hg (mWord mem (eC i j)) (fun l => mWord mem (eX i l))
        (uOf g mem (zvOf g zx v)) (fun l => X i l) (fun l => hXe i l) (fun l => hXm i l)
        (fun l => (hu1 l).2) hov).1
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (cwVal (wl P) P (mWord mem (eC i j)) +
        ∑ l, X i l * cwVal (wl P) P (uOf g mem (zvOf g zx v) l)) _).trans ?_
    rw [add_sub_add_right_eq_sub]
    linarith [hCm i]
  -- the vector identity and the three column bounds
  set x := colv (fun i => cwVal (wl P) P (v i)) with hx
  set ζ := colv (fun i => cwVal (wl P) P (zvOf g zx v i)) with hζ
  set μ := colv (fun l => cwVal (wl P) P (uOf g mem (zvOf g zx v) l)) with hμ
  set ν := colv (fun i => cwVal (wl P) P (vOf g mem j (uOf g mem (zvOf g zx v)) i)) with hν
  set Cj := colv (fun i => C i j) with hCj
  have decomp : ν - (Cj + X * Yh * diagonal z * x) =
      (ν - (Cj + X * μ)) + X * (μ - Yh * ζ) + X * Yh * (ζ - diagonal z * x) := by
    simp only [Matrix.mul_sub, Matrix.mul_assoc]; abel
  have n1 : ‖ν - (Cj + X * μ)‖ ≤ s * (1 / 2 ^ P + h * (1 / 2 ^ P * (B + 2))) :=
    norm_col_le (by positivity) fun i => by
      simp only [hν, hCj, hμ, Matrix.sub_apply, Matrix.add_apply, colv, Matrix.of_apply,
        Matrix.mul_apply]
      exact hv1 i
  have n2 : ‖μ - Yh * ζ‖ ≤ h * (s * (1 / 2 ^ P * (2 * M + 2 + 2))) :=
    norm_col_le (by positivity) fun l => by
      simp only [hμ, hζ, Matrix.sub_apply, colv, Matrix.of_apply, Matrix.mul_apply]
      exact (hu1 l).1
  have n3 : ‖ζ - diagonal z * x‖ ≤ s * (1 / 2 ^ P * (M + 2)) :=
    norm_col_le (by positivity) fun i => by
      simp only [hζ, hx, Matrix.sub_apply, Matrix.diagonal_mul, colv, Matrix.of_apply]
      exact (hz1 i).1
  have poly : (s : ℝ) * (1 + h * (B + 2)) + h * (s * (2 * M + 2 + 2)) + s * (M + 2) ≤
      16 * (M + 1) * S3 := by
    have e : (s : ℝ) * (1 + h * (B + 2)) + h * (s * (2 * M + 2 + 2)) + s * (M + 2) =
        (s * h * s) * (4 * M + 6) + (s * h) * (2 * M + 6) + s * (M + 3) := by rw [hB]; ring
    rw [e]
    have f1 := mul_le_mul_of_nonneg_right hshs (by positivity : (0 : ℝ) ≤ 4 * M + 6)
    have f2 := mul_le_mul_of_nonneg_right hsh (by positivity : (0 : ℝ) ≤ 2 * M + 6)
    have f3 := mul_le_mul_of_nonneg_right hsS (by positivity : (0 : ℝ) ≤ M + 3)
    have f4 : 0 ≤ (9 * M + 1) * S3 := by positivity
    nlinarith
  calc ‖ν - (Cj + X * Yh * diagonal z * x)‖
      = ‖(ν - (Cj + X * μ)) + X * (μ - Yh * ζ) + X * Yh * (ζ - diagonal z * x)‖ := by
        rw [decomp]
    _ ≤ ‖ν - (Cj + X * μ)‖ + ‖X * (μ - Yh * ζ)‖ + ‖X * Yh * (ζ - diagonal z * x)‖ :=
        norm_add₃_le
    _ ≤ s * (1 / 2 ^ P + h * (1 / 2 ^ P * (B + 2))) +
          1 * (h * (s * (1 / 2 ^ P * (2 * M + 2 + 2)))) + 1 * (s * (1 / 2 ^ P * (M + 2))) := by
        gcongr
        · exact (norm_mul_le' _ _).trans (mul_le_mul hX n2 (norm_nonneg _) zero_le_one)
        · exact (norm_mul_le' _ _).trans (mul_le_mul hXY n3 (norm_nonneg _) zero_le_one)
    _ = 1 / 2 ^ P * ((s : ℝ) * (1 + h * (B + 2)) + h * (s * (2 * M + 2 + 2)) + s * (M + 2)) := by
        ring
    _ ≤ 1 / 2 ^ P * (16 * (M + 1) * S3) := mul_le_mul_of_nonneg_left poly hη0
    _ = 16 * (M + 1) * S3 * (1 / 2 ^ P) := by ring

end Step

/-! ### The contraction -/

section Core

variable {k s h m P : ℕ} (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)

/-- **The fixed-point error analysis for one label and one column**: with
`‖DZ‖ ≤ r` (balanced factors, unit phases), the computed iterates stay within
`r^τ/(1-r) + R 2^{-P}/(1-r)` of `v* = (I - DZ)⁻¹ C_j` (`R = 16 (M+1)(s+1)³` the per-step error,
`‖v*‖ ≤ 1/(1-r)`, every iterate below `M = 3/(1-r)`), so for `r^t ≤ 2^{-P}` the computed
`w = Z v⁽ᵗ⁾` is within `2^{-P}((M+2) + (1+R)/(1-r))` of `Z(I - DZ)⁻¹ C_j` and at most `2M + 2`. -/
theorem rec_core {r M : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hM : 3 / (1 - r) ≤ M)
    (hg : MulErr P g) (mem : ColMem k s h m P → Bool) (j : Fin k)
    (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ)
    (z : Fin s → ℂ) (zx : Fin s → CWord (wl P) → Bool) (t : ℕ)
    (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) (hD : blkD V = X * Yᴴ) (hX : ‖X‖ ≤ Real.sqrt r)
    (hY : ‖Y‖ ≤ Real.sqrt r) (hz : ∀ i, ‖z i‖ = 1)
    (hzx : ∀ i, ‖cwVal (wl P) P (zx i) - z i‖ ≤ 1 / 2 ^ P)
    (hXm : ∀ i l, ‖cwVal (wl P) P (mWord mem (eX i l)) - X i l‖ ≤ 1 / 2 ^ P)
    (hYm : ∀ l i, ‖cwVal (wl P) P (mWord mem (eY l i)) - Yᴴ l i‖ ≤ 1 / 2 ^ P)
    (hCm : ∀ i, ‖cwVal (wl P) P (mWord mem (eC i j)) - blkC V i j‖ ≤ 1 / 2 ^ P)
    (hhs : h ≤ s) (hP : 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 ≤ 2 ^ P) (hrt : r ^ t ≤ 1 / 2 ^ P)
    (i : Fin s) :
    ‖cwVal (wl P) P (zvOf g zx (iterV g mem j zx t) i) -
        (diagonal z * ((1 - blkD V * diagonal z)⁻¹ * blkC V)) i j‖ ≤
      1 / 2 ^ P * ((M + 2) + (1 + 16 * (M + 1) * ((s : ℝ) + 1) ^ 3) / (1 - r)) ∧
    ‖cwVal (wl P) P (zvOf g zx (iterV g mem j zx t) i)‖ ≤ 2 * M + 2 := by
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ P := by positivity
  have h1r : 0 < 1 - r := by linarith
  have hr1' : r ≤ 1 := hr1.le
  have hM0 : 0 ≤ M := le_trans (div_nonneg (by norm_num) h1r.le) hM
  have hR0 : (0 : ℝ) ≤ 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 := by positivity
  have hRη : 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; exact hP
  -- the blocks
  have hsr : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr hr1'
  have hX1 : ‖X‖ ≤ 1 := hX.trans hsr
  have hY1 : ‖Y‖ ≤ 1 := hY.trans hsr
  have hXY : ‖X * Yᴴ‖ ≤ r := norm_mul_conjTranspose_le hr0 hX hY
  have hZu : diagonal z ∈ unitaryGroup (Fin s) ℂ := diagonal_mem_unitaryGroup fun i => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz i]; simp
  have hDZ : ‖blkD V * diagonal z‖ ≤ r := by rw [norm_mul_unitary hZu, hD]; exact hXY
  have hDZ1 : ‖blkD V * diagonal z‖ < 1 := lt_of_le_of_lt hDZ hr1
  have hXe : ∀ i l, ‖X i l‖ ≤ 1 := fun i l => (norm_apply_le_norm X i l).trans hX1
  have hYe : ∀ l i, ‖Yᴴ l i‖ ≤ 1 := fun l i =>
    (norm_apply_le_norm _ l i).trans (by rw [norm_conjTranspose']; exact hY1)
  have hCe : ∀ i, ‖blkC V i j‖ ≤ 1 := fun i => (norm_apply_le_norm _ i j).trans (norm_blkC_le hV)
  -- the column `C_j` and the fixed point `v* = (I - DZ)⁻¹ C_j`
  set ej : Matrix (Fin k) Unit ℂ := Matrix.of fun x _ => if x = j then 1 else 0 with hej
  have hejn : ‖ej‖ ≤ 1 := norm_le_one_of_isometry (by
    ext ⟨⟩ ⟨⟩; simp [hej, Matrix.mul_apply, conjTranspose_apply])
  set Cj := blkC V * ej with hCj
  have hCj_eq : Cj = colv (fun i => blkC V i j) := by
    ext i ⟨⟩; simp [hCj, hej, colv, Matrix.mul_apply]
  have hCjn : ‖Cj‖ ≤ 1 :=
    (norm_mul_le' _ _).trans (by
      have := mul_le_mul (norm_blkC_le hV) hejn (norm_nonneg _) zero_le_one
      linarith)
  set vs := (1 - blkD V * diagonal z)⁻¹ * Cj with hvs
  have hfix : vs = Cj + blkD V * diagonal z * vs := by
    have h1 : (1 - blkD V * diagonal z) * vs = Cj := by
      rw [hvs, ← Matrix.mul_assoc, one_sub_mul_inv hDZ1, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.one_mul] at h1
    exact eq_add_of_sub_eq h1
  have hinv : ‖(1 - blkD V * diagonal z)⁻¹‖ ≤ 1 / (1 - r) :=
    (norm_inv_one_sub_le hDZ1).trans (by
      rw [← one_div]; exact one_div_le_one_div_of_le h1r (by linarith))
  have hvsn : ‖vs‖ ≤ 1 / (1 - r) := by
    calc ‖vs‖ ≤ ‖(1 - blkD V * diagonal z)⁻¹‖ * ‖Cj‖ := norm_mul_le' _ _
      _ ≤ 1 / (1 - r) * 1 := mul_le_mul hinv hCjn (norm_nonneg _) (by positivity)
      _ = 1 / (1 - r) := mul_one _
  -- the iterates and the invariant
  have hbd_of : ∀ τ, ‖colv (fun i => cwVal (wl P) P (iterV g mem j zx τ i)) - vs‖ ≤
      r ^ τ / (1 - r) + 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P) / (1 - r) →
      ∀ i, ‖cwVal (wl P) P (iterV g mem j zx τ i)‖ ≤ M := by
    intro τ hτ i
    have hrt1 : r ^ τ ≤ 1 := pow_le_one₀ hr0 hr1'
    calc ‖cwVal (wl P) P (iterV g mem j zx τ i)‖
        ≤ ‖colv (fun i => cwVal (wl P) P (iterV g mem j zx τ i))‖ :=
          norm_le_norm_colv (fun i => cwVal (wl P) P (iterV g mem j zx τ i)) i
      _ ≤ ‖vs‖ + ‖colv (fun i => cwVal (wl P) P (iterV g mem j zx τ i)) - vs‖ :=
          norm_le_insert' _ _
      _ ≤ 1 / (1 - r) + (r ^ τ / (1 - r) +
            16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P) / (1 - r)) := add_le_add hvsn hτ
      _ = (1 + r ^ τ + 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P)) / (1 - r) := by ring
      _ ≤ 3 / (1 - r) := div_le_div_of_nonneg_right (by linarith) h1r.le
      _ ≤ M := hM
  have step : ∀ τ, (∀ i, ‖cwVal (wl P) P (iterV g mem j zx τ i)‖ ≤ M) →
      (∀ i, ‖cwVal (wl P) P (zvOf g zx (iterV g mem j zx τ) i) -
          z i * cwVal (wl P) P (iterV g mem j zx τ i)‖ ≤ 1 / 2 ^ P * (M + 2) ∧
        ‖cwVal (wl P) P (zvOf g zx (iterV g mem j zx τ) i)‖ ≤ 2 * M + 2) ∧
      ‖colv (fun i => cwVal (wl P) P (iterV g mem j zx (τ + 1) i)) -
          (Cj + blkD V * diagonal z * colv (fun i => cwVal (wl P) P (iterV g mem j zx τ i)))‖ ≤
        16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P) := by
    intro τ hb
    rw [hCj_eq, hD]
    exact rec_step g hg mem j zx z X Yᴴ (blkC V) hz hzx hXe hYe hCe hXm hYm hCm hX1
      (hXY.trans hr1') hhs hM0 hP (iterV g mem j zx τ) hb
  have inv : ∀ τ, ‖colv (fun i => cwVal (wl P) P (iterV g mem j zx τ i)) - vs‖ ≤
      r ^ τ / (1 - r) + 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P) / (1 - r) := by
    intro τ
    induction τ with
    | zero =>
      have h0 : colv (fun i => cwVal (wl P) P (iterV g mem j zx 0 i)) = 0 := by
        ext i ⟨⟩; simp [colv, iterV, cwVal_zw]
      rw [h0, zero_sub, norm_neg, pow_zero]
      have : 0 ≤ 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P) / (1 - r) :=
        div_nonneg (mul_nonneg hR0 hη0) h1r.le
      linarith
    | succ τ ih =>
      have hst := (step τ (hbd_of τ ih)).2
      have h2 : Cj + blkD V * diagonal z * vs - vs = 0 := by rw [← hfix, sub_self]
      have e : colv (fun i => cwVal (wl P) P (iterV g mem j zx (τ + 1) i)) - vs =
          (colv (fun i => cwVal (wl P) P (iterV g mem j zx (τ + 1) i)) -
            (Cj + blkD V * diagonal z * colv (fun i => cwVal (wl P) P (iterV g mem j zx τ i)))) +
          blkD V * diagonal z * (colv (fun i => cwVal (wl P) P (iterV g mem j zx τ i)) - vs) +
          (Cj + blkD V * diagonal z * vs - vs) := by
        simp only [Matrix.mul_sub]; abel
      rw [e, h2, add_zero]
      have hn2 : ‖blkD V * diagonal z *
          (colv (fun i => cwVal (wl P) P (iterV g mem j zx τ i)) - vs)‖ ≤
          r * (r ^ τ / (1 - r) + 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P) / (1 - r)) :=
        (norm_mul_le' _ _).trans (mul_le_mul hDZ ih (norm_nonneg _) hr0)
      have hal : 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P) +
          r * (r ^ τ / (1 - r) + 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P) / (1 - r)) =
          r ^ (τ + 1) / (1 - r) + 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P) / (1 - r) := by
        field_simp [h1r.ne']
        ring
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add hst hn2
        _ = _ := hal
  -- the computed `w = Z v⁽ᵗ⁾`
  have hT := inv t
  have hz' := (step t (hbd_of t hT)).1 i
  refine ⟨?_, hz'.2⟩
  have hw : (diagonal z * ((1 - blkD V * diagonal z)⁻¹ * blkC V)) i j = z i * vs i () := by
    rw [Matrix.diagonal_mul]
    congr 1
    rw [hvs, hCj, ← Matrix.mul_assoc]
    simp [hej, Matrix.mul_apply]
  rw [hw]
  have hent : ‖cwVal (wl P) P (iterV g mem j zx t i) - vs i ()‖ ≤
      ‖colv (fun i => cwVal (wl P) P (iterV g mem j zx t i)) - vs‖ := by
    have := norm_apply_le_norm (colv (fun i => cwVal (wl P) P (iterV g mem j zx t i)) - vs) i ()
    simpa [colv] using this
  have e2 : cwVal (wl P) P (zvOf g zx (iterV g mem j zx t) i) - z i * vs i () =
      (cwVal (wl P) P (zvOf g zx (iterV g mem j zx t) i) -
        z i * cwVal (wl P) P (iterV g mem j zx t i)) +
      z i * (cwVal (wl P) P (iterV g mem j zx t i) - vs i ()) := by ring
  have hzt : ‖z i * (cwVal (wl P) P (iterV g mem j zx t i) - vs i ())‖ ≤
      r ^ t / (1 - r) + 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P) / (1 - r) := by
    rw [norm_mul, hz i, one_mul]; exact hent.trans hT
  have hrt' : r ^ t / (1 - r) ≤ 1 / 2 ^ P / (1 - r) := div_le_div_of_nonneg_right hrt h1r.le
  calc _ = _ := by rw [e2]
    _ ≤ _ := norm_add_le _ _
    _ ≤ 1 / 2 ^ P * (M + 2) +
        (r ^ t / (1 - r) + 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P) / (1 - r)) :=
        add_le_add hz'.1 hzt
    _ ≤ 1 / 2 ^ P * (M + 2) +
        (1 / 2 ^ P / (1 - r) + 16 * (M + 1) * ((s : ℝ) + 1) ^ 3 * (1 / 2 ^ P) / (1 - r)) := by
        linarith
    _ = _ := by ring

end Core

/-! ### The constants -/

/-- **Block C of Theorem F.1 (the recurrence)**: for fixed `r < 1`, with
`M = 3/(1-r)`, take `c₁ ≥ 3` with `16(M+1) ≤ 2^{c₁}` and `r^{c₁} ≤ 1/2`. For `c₀ ≥ c₁` the
precision `P = c₀(⌈L⌉ + 1)` gives `2^P ≥ 2^{c₀}(d+1)^{c₀} ≥ 16(M+1)(d+1)³` (no overflow, step
errors below one), and `t = c₀(P+1)` gives `r^t ≤ 2^{-P}`; `rec_core` then bounds the computed
`ŵ` within `C_w (d+1)³ 2^{-P}` of `w` and by `C_w`, with `C_w = (M+2) + (1 + 16(M+1))/(1-r)`
depending on `r` only. -/
theorem Spec_C_rec_holds : Spec_C_rec := by
  intro r hr0 hr1
  have h1r : 0 < 1 - r := by linarith
  have hM0 : (0 : ℝ) ≤ 3 / (1 - r) := div_nonneg (by norm_num) h1r.le
  obtain ⟨N1, hN1⟩ := pow_unbounded_of_one_lt (16 * (3 / (1 - r) + 1)) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N2, hN2⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hr1
  refine ⟨max 3 (max N1 N2), (3 / (1 - r) + 2) + (1 + 16 * (3 / (1 - r) + 1)) / (1 - r), ?_⟩
  intro c₀ hc₀ k s h b hk hhs δ ε hδ0 hδ1 hε0 hε1 m P t hm hP ht σ V X Y z g yph mem hV hD hX hY
    hz hmem hph hmul l j i
  have hc3 : 3 ≤ c₀ := le_trans (le_max_left _ _) hc₀
  have hcN1 : N1 ≤ c₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc₀
  have hcN2 : N2 ≤ c₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc₀
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have hd1 : (1 : ℝ) ≤ (k + s : ℝ) + 1 := by linarith
  -- `2^P ≥ 16 (M+1)(d+1)³`
  have hLge : Real.logb 2 ((k + s : ℝ) + 1) ≤ colL k s b δ ε := by
    unfold colL
    have h1 : 0 ≤ Real.logb 2 (Blam b k δ + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith [one_le_Blam (k := k) b hδ0 (by linarith)])
    have h2 : 0 ≤ Real.logb 2 (1 / ε) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
    linarith
  have hdn : (k + s : ℝ) + 1 ≤ 2 ^ ⌈colL k s b δ ε⌉₊ := by
    have h := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)).1
      (hLge.trans (Nat.le_ceil _))
    rwa [Real.rpow_natCast] at h
  have hPn : P = c₀ * (⌈colL k s b δ ε⌉₊ + 1) := hP
  have hK : 16 * (3 / (1 - r) + 1) ≤ (2 : ℝ) ^ c₀ :=
    hN1.le.trans (pow_le_pow_right₀ (by norm_num) hcN1)
  have hPbig : 16 * (3 / (1 - r) + 1) * ((k + s : ℝ) + 1) ^ 3 ≤ 2 ^ P := by
    calc 16 * (3 / (1 - r) + 1) * ((k + s : ℝ) + 1) ^ 3
        ≤ 2 ^ c₀ * ((k + s : ℝ) + 1) ^ c₀ :=
          mul_le_mul hK (pow_le_pow_right₀ hd1 hc3) (by positivity) (by positivity)
      _ ≤ 2 ^ c₀ * ((2 : ℝ) ^ ⌈colL k s b δ ε⌉₊) ^ c₀ := by gcongr
      _ = 2 ^ P := by rw [hPn]; ring
  have hs3 : ((s : ℝ) + 1) ^ 3 ≤ ((k + s : ℝ) + 1) ^ 3 := by gcongr; linarith
  have hP' : 16 * (3 / (1 - r) + 1) * ((s : ℝ) + 1) ^ 3 ≤ 2 ^ P :=
    le_trans (mul_le_mul_of_nonneg_left hs3 (by positivity)) hPbig
  -- `r^t ≤ 2^{-P}`
  have hrt : r ^ t ≤ 1 / 2 ^ P := by
    have htn : t = c₀ * (P + 1) := ht
    have hrc : r ^ c₀ ≤ 1 / 2 := (pow_le_pow_of_le_one hr0 hr1.le hcN2).trans hN2.le
    calc r ^ t = (r ^ c₀) ^ (P + 1) := by rw [htn, pow_mul]
      _ ≤ (1 / 2) ^ (P + 1) := pow_le_pow_left₀ (pow_nonneg hr0 _) hrc _
      _ ≤ (1 / 2) ^ P := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ P)
      _ = 1 / 2 ^ P := by rw [_root_.one_div_pow]
  -- the computed words of the phases and of the memory
  have hzx : ∀ i, ‖cwVal (wl P) P (zxOf yph l i) - z l i‖ ≤ 1 / 2 ^ P := fun i => by
    rw [show zxOf yph l i = fun c => yph l i (sx c) from rfl, cwVal_sx]; exact hph l i
  have hXm : ∀ i a, ‖cwVal (wl P) P (mWord mem (eX i a)) - X i a‖ ≤ 1 / 2 ^ P := fun i a => by
    rw [show mWord mem (eX i a) = fun c => memWord mem (eX i a) (sx c) from rfl, cwVal_sx]
    exact hmem.2.2.2.1 i a
  have hYm : ∀ a i, ‖cwVal (wl P) P (mWord mem (eY a i)) - Yᴴ a i‖ ≤ 1 / 2 ^ P := fun a i => by
    rw [show mWord mem (eY a i) = fun c => memWord mem (eY a i) (sx c) from rfl, cwVal_sx]
    exact hmem.2.2.2.2.1 a i
  have hCm : ∀ i, ‖cwVal (wl P) P (mWord mem (eC i j)) - blkC V i j‖ ≤ 1 / 2 ^ P := fun i => by
    rw [show mWord mem (eC i j) = fun c => memWord mem (eC i j) (sx c) from rfl, cwVal_sx]
    exact hmem.2.2.1 i j
  obtain ⟨H1, H2⟩ := rec_core g hr0 hr1 le_rfl hmul mem j V X Y (z l) (zxOf yph l) t hV hD hX hY
    (hz l) hzx hXm hYm hCm hhs hP' hrt i
  -- the constants
  set M : ℝ := 3 / (1 - r) with hM
  have hKr : 1 + 16 * (M + 1) ≤ (1 + 16 * (M + 1)) / (1 - r) := by
    rw [le_div_iff₀ h1r]; nlinarith
  constructor
  · refine H1.trans ?_
    have hD3 : (1 : ℝ) ≤ ((k + s : ℝ) + 1) ^ 3 := one_le_pow₀ hd1
    have e1 : M + 2 ≤ (M + 2) * ((k + s : ℝ) + 1) ^ 3 := by nlinarith
    have e2 : (1 + 16 * (M + 1) * ((s : ℝ) + 1) ^ 3) / (1 - r) ≤
        (1 + 16 * (M + 1)) / (1 - r) * ((k + s : ℝ) + 1) ^ 3 := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ h1r.le
      nlinarith
    calc 1 / 2 ^ P * ((M + 2) + (1 + 16 * (M + 1) * ((s : ℝ) + 1) ^ 3) / (1 - r))
        ≤ 1 / 2 ^ P * (((M + 2) + (1 + 16 * (M + 1)) / (1 - r)) * ((k + s : ℝ) + 1) ^ 3) := by
          gcongr; linarith
      _ = _ := by ring
  · refine H2.trans ?_
    linarith

end Col

end Sec6

end LinearQuerySynthesis
