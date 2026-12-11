/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.HouseHH2a` (`rndQ_nonneg`, `natAbs_div_den`, `sqrtG_spec`, `abs_sqrt_sub_sqrt_le`, `hhNu_err`, `phase_comp_spec`, ...). -/
import LinearQuerySynthesis.Consistency.HouseQRDefs

/-! ## Proposition G.1: one QR step, part a (rounded square root, norm and pivot phase) -/

open scoped Matrix ComplexConjugate

namespace LinearQuerySynthesis

namespace Householder

open Exec

/-- `rndQ` keeps nonnegative numbers nonnegative. -/
theorem rndQ_nonneg (t : ℕ) {q : ℚ} (hq : 0 ≤ q) : 0 ≤ rndQ t q := by
  unfold rndQ
  have : (0 : ℤ) ≤ ⌊q * 2 ^ t⌋ := Int.floor_nonneg.2 (by positivity)
  have : (0 : ℚ) ≤ (⌊q * 2 ^ t⌋ : ℚ) := by exact_mod_cast this
  positivity

/-- The rational `|num|/den` of a nonnegative rational is the rational itself. -/
theorem natAbs_div_den {q : ℚ} (hq : 0 ≤ q) :
    ((q.num.natAbs : ℝ) / (q.den : ℝ)) = (q : ℝ) := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.2 hq
  have : ((q.num.natAbs : ℕ) : ℝ) = ((q.num : ℤ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hnum)]
  rw [this, Rat.cast_def]

/-- **The grid square root**: for `q ≥ 0`, `sqrtG t q` lies in `(√q - 2^{-t}, √q]`. -/
theorem sqrtG_spec (t : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    |(sqrtG t q : ℝ) - Real.sqrt q| ≤ (1 / 2 : ℝ) ^ t ∧ (sqrtG t q : ℝ) ≤ Real.sqrt q ∧
      0 ≤ (sqrtG t q : ℝ) := by
  have hden : 0 < q.den := q.den_pos
  have hcast : ((sqrtG t q : ℚ) : ℝ) =
      (Refined.Coeffs.sqrtRatio t q.num.natAbs q.den : ℝ) / 2 ^ t := by
    unfold sqrtG; push_cast; ring
  have h1 := Refined.Coeffs.abs_sqrtRatio_sub t q.num.natAbs q.den hden
  have h2 := (Refined.Coeffs.sqrtRatio_spec t q.num.natAbs q.den hden).1
  rw [natAbs_div_den hq] at h1 h2
  have h2t : (0 : ℝ) < 2 ^ t := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hcast]; refine h1.trans (le_of_eq ?_); rw [one_div_pow]
  · rw [hcast, div_le_iff₀ h2t]; linarith
  · rw [hcast]; positivity

/-- `|√a - √b| ≤ |a - b|/√b` for `a ≥ 0` and `b > 0` (Eq. (G.14)). -/
theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / Real.sqrt b := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have e : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
    have := Real.sq_sqrt ha; have := Real.sq_sqrt hb.le; nlinarith
  rw [le_div_iff₀ hsb, e, abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt a + Real.sqrt b)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

variable {N : ℕ}

/-- **The computed column norm** (Appendix G.1, computation before Eq. (G.8) and error bound following Eq. (G.14)): rounding each `|x_i|²` down to the
grid, summing and taking the grid square root gives `ν` with `|ν - ‖x‖| ≤ u + N u/‖x‖`. -/
theorem hhNu_err (t : ℕ) (x : Fin N → QC) {r : ℝ} (hr : r = Real.sqrt (∑ i, ‖QC.toC (x i)‖ ^ 2))
    (hr0 : 0 < r) :
    |(hhNu t x : ℝ) - r| ≤ (1 / 2 : ℝ) ^ t + N * (1 / 2 : ℝ) ^ t / r := by
  set S : ℚ := ∑ i, rndQ t (QC.normSq (x i)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => rndQ_nonneg t (by
    unfold QC.normSq; nlinarith [sq_nonneg (x i).re, sq_nonneg (x i).im])
  have hSc : (S : ℝ) = ∑ i, ((rndQ t (QC.normSq (x i)) : ℚ) : ℝ) := by rw [hS]; push_cast; rfl
  set R2 : ℝ := ∑ i, ‖QC.toC (x i)‖ ^ 2 with hR2
  have hR20 : 0 < R2 := by
    have : 0 < Real.sqrt R2 := hr ▸ hr0
    exact Real.sqrt_pos.1 this
  have hdiff : |(S : ℝ) - R2| ≤ N * (1 / 2 : ℝ) ^ t := by
    rw [hSc, hR2, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |((rndQ t (QC.normSq (x i)) : ℚ) : ℝ) - ‖QC.toC (x i)‖ ^ 2|
        ≤ ∑ _i : Fin N, (1 / 2 : ℝ) ^ t := Finset.sum_le_sum fun i _ => by
          rw [← QC.normSq_eq]; exact rndQ_err t _
      _ = N * (1 / 2 : ℝ) ^ t := by simp
  have hnu : |(hhNu t x : ℝ) - Real.sqrt S| ≤ (1 / 2 : ℝ) ^ t := (sqrtG_spec t hS0).1
  have hsq : |Real.sqrt S - r| ≤ N * (1 / 2 : ℝ) ^ t / r := by
    rw [hr]
    refine (abs_sqrt_sub_sqrt_le (by exact_mod_cast hS0) hR20).trans ?_
    rw [← hr]
    exact div_le_div_of_nonneg_right hdiff hr0.le
  calc |(hhNu t x : ℝ) - r| = |((hhNu t x : ℝ) - Real.sqrt S) + (Real.sqrt S - r)| := by ring_nf
    _ ≤ |(hhNu t x : ℝ) - Real.sqrt S| + |Real.sqrt S - r| := abs_add_le _ _
    _ ≤ _ := add_le_add hnu hsq

/-- One component of the pivot phase of Eq. (G.8): `sgn(ω)·sqrtG(ω²/n)` is within `u` of
`ω/√n` and at most `|ω|/√n` in modulus. -/
theorem phase_comp_spec (t : ℕ) (ω : ℚ) {n : ℚ} (hn : 0 < n) :
    |((sgnQ ω * sqrtG t (ω ^ 2 / n) : ℚ) : ℝ) - ω / Real.sqrt n| ≤ (1 / 2 : ℝ) ^ t ∧
      |((sgnQ ω * sqrtG t (ω ^ 2 / n) : ℚ) : ℝ)| ≤ |(ω : ℝ)| / Real.sqrt n := by
  have hq : (0 : ℚ) ≤ ω ^ 2 / n := by positivity
  obtain ⟨h1, h2, h3⟩ := sqrtG_spec t hq
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt (((ω ^ 2 / n : ℚ)) : ℝ) = |(ω : ℝ)| / Real.sqrt n := by
    push_cast
    rw [Real.sqrt_div' _ hnr.le, Real.sqrt_sq_eq_abs]
  rw [hsq] at h1 h2
  have hsg : |((sgnQ ω : ℚ) : ℝ)| = 1 := by unfold sgnQ; split_ifs <;> simp
  have hsgw : ((sgnQ ω : ℚ) : ℝ) * |(ω : ℝ)| = ω := by
    unfold sgnQ; split_ifs with h
    · have : (ω : ℝ) < 0 := by exact_mod_cast h
      rw [abs_of_neg this]; push_cast; ring
    · have : (0 : ℝ) ≤ ω := by exact_mod_cast not_lt.1 h
      rw [abs_of_nonneg this]; push_cast; ring
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnr
  push_cast
  constructor
  · have e : ((sgnQ ω : ℚ) : ℝ) * (sqrtG t (ω ^ 2 / n) : ℝ) - ω / Real.sqrt n =
        ((sgnQ ω : ℚ) : ℝ) * ((sqrtG t (ω ^ 2 / n) : ℝ) - |(ω : ℝ)| / Real.sqrt n) := by
      rw [mul_sub, ← mul_div_assoc, hsgw]
    rw [e, abs_mul, hsg, one_mul]
    exact h1
  · rw [abs_mul, hsg, one_mul, abs_of_nonneg h3]
    exact h2

/-- The exact unit phase of a pivot: `z/|z|`, and `1` at a zero pivot. -/
noncomputable def phaseOf (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem norm_phaseOf (z : ℂ) : ‖phaseOf z‖ = 1 := by
  unfold phaseOf; split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 h)]

theorem eq_norm_mul_phaseOf (z : ℂ) : z = (‖z‖ : ℂ) * phaseOf z := by
  unfold phaseOf; split_ifs with h
  · simp [h]
  · have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    field_simp

/-- **The pivot phase of Eq. (G.8)**: the computed phase is within `2u` of the
exact phase `z/|z|` (one at a zero pivot) and has modulus at most one. -/
theorem hhPhase_spec (t : ℕ) (z : QC) :
    ‖QC.toC (hhPhase t z) - phaseOf (QC.toC z)‖ ≤ 2 * (1 / 2 : ℝ) ^ t ∧
      ‖QC.toC (hhPhase t z)‖ ≤ 1 := by
  have hns : ((QC.normSq z : ℚ) : ℝ) = ‖QC.toC z‖ ^ 2 := QC.normSq_eq z
  by_cases h0 : QC.normSq z = 0
  · have hz : QC.toC z = 0 := by
      have : ‖QC.toC z‖ ^ 2 = 0 := by rw [← hns, h0]; simp
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have hph1 : hhPhase t z = 1 := by simp [hhPhase, h0]
    have hphi : phaseOf (QC.toC z) = 1 := by simp [phaseOf, hz]
    rw [hph1, hphi, QC.toC_one, sub_self, norm_zero, norm_one]
    exact ⟨by positivity, le_rfl⟩
  · have hnn : 0 ≤ QC.normSq z := by
      unfold QC.normSq; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have hpos : 0 < QC.normSq z := lt_of_le_of_ne hnn (Ne.symm h0)
    have hz : QC.toC z ≠ 0 := by
      intro h; apply h0
      have : ((QC.normSq z : ℚ) : ℝ) = 0 := by rw [hns, h]; simp
      exact_mod_cast this
    have hrho : Real.sqrt ((QC.normSq z : ℚ) : ℝ) = ‖QC.toC z‖ := by
      rw [hns, Real.sqrt_sq (norm_nonneg _)]
    obtain ⟨hre1, hre2⟩ := phase_comp_spec t z.re hpos
    obtain ⟨him1, him2⟩ := phase_comp_spec t z.im hpos
    rw [hrho] at hre1 hre2 him1 him2
    have hph : hhPhase t z = ⟨sgnQ z.re * sqrtG t (z.re ^ 2 / QC.normSq z),
        sgnQ z.im * sqrtG t (z.im ^ 2 / QC.normSq z)⟩ := by simp [hhPhase, h0]
    have hρ : 0 < ‖QC.toC z‖ := norm_pos_iff.2 hz
    have hφre : (phaseOf (QC.toC z)).re = (z.re : ℝ) / ‖QC.toC z‖ := by
      simp [phaseOf, hz, Complex.div_ofReal_re]
    have hφim : (phaseOf (QC.toC z)).im = (z.im : ℝ) / ‖QC.toC z‖ := by
      simp [phaseOf, hz, Complex.div_ofReal_im]
    rw [hph]
    constructor
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, QC.toC_re, QC.toC_im, hφre, hφim]
      linarith
    · have hn2 : ‖QC.toC z‖ ^ 2 = (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 := by
        rw [← hns]; simp [QC.normSq]; ring
      set p : ℝ := ((sgnQ z.re * sqrtG t (z.re ^ 2 / QC.normSq z) : ℚ) : ℝ)
      set q : ℝ := ((sgnQ z.im * sqrtG t (z.im ^ 2 / QC.normSq z) : ℚ) : ℝ)
      have hp2 : p ^ 2 ≤ ((z.re : ℝ) / ‖QC.toC z‖) ^ 2 := by
        rw [← sq_abs p, ← sq_abs ((z.re : ℝ) / ‖QC.toC z‖)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hre2.trans (le_of_eq (by
          rw [abs_div, abs_of_pos hρ]))) 2
      have hq2 : q ^ 2 ≤ ((z.im : ℝ) / ‖QC.toC z‖) ^ 2 := by
        rw [← sq_abs q, ← sq_abs ((z.im : ℝ) / ‖QC.toC z‖)]
        exact pow_le_pow_left₀ (abs_nonneg _) (him2.trans (le_of_eq (by
          rw [abs_div, abs_of_pos hρ]))) 2
      have hsum : ((z.re : ℝ) / ‖QC.toC z‖) ^ 2 + ((z.im : ℝ) / ‖QC.toC z‖) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, ← hn2, div_self (by positivity)]
      have hnorm : ‖QC.toC ⟨sgnQ z.re * sqrtG t (z.re ^ 2 / QC.normSq z),
          sgnQ z.im * sqrtG t (z.im ^ 2 / QC.normSq z)⟩‖ ^ 2 = p ^ 2 + q ^ 2 := by
        rw [← QC.normSq_eq]; simp [QC.normSq, p, q]; ring
      have : ‖QC.toC ⟨sgnQ z.re * sqrtG t (z.re ^ 2 / QC.normSq z),
          sgnQ z.im * sqrtG t (z.im ^ 2 / QC.normSq z)⟩‖ ^ 2 ≤ 1 ^ 2 := by
        rw [hnorm]; linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 this

end Householder

end LinearQuerySynthesis
