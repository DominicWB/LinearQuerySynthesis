import LinearQuerySynthesis.Consistency.MixingPublished
import LinearQuerySynthesis.RandomSubcubic.WalkParams

/-! # Theorem J.1: the published length sits under the package's walk length; the size condition -/

/-!
Proves `published_size` (the size implication of the paragraph following Eq. (J.22) in Appendix J.2) and `published_length_le` (bounding `publishedLength C a t (ξ/4)` for the historical Corollary 7 / Lemma 3 diagnostic derivation).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.Published
noncomputable section
open Matrix MeasureTheory Channels TwirlChannel TwirlTrace

theorem four_mul_le_two_pow (t : ℕ) : 4 * t ≤ 2 ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; ring
    have h3 : 2 ^ (t + 1 + 1) = 2 * 2 ^ (t + 1) := by rw [Nat.pow_succ]; ring
    omega

/-- `⌈log₂(4t)⌉ ≤ t + 1`. -/
theorem clog_four_mul_le (t : ℕ) : Nat.clog 2 (4 * t) ≤ t + 1 :=
  Nat.clog_le_of_le_pow (four_mul_le_two_pow t)

/-- `3.1 / ln 2 ≤ 5`. -/
theorem exponent_le_five : (3.1 : ℝ) / Real.log 2 ≤ 5 := by
  have h := Real.log_two_gt_d9
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- "⌈log(4t)⌉² t^{5+3.1/ln 2} ≤ (t+1)^{12}". -/
theorem moment_factor_le (t : ℕ) (ht : 1 ≤ t) :
    (Nat.clog 2 (4 * t) : ℝ) ^ 2 * (t : ℝ) ^ 5 * (t : ℝ) ^ ((3.1 : ℝ) / Real.log 2) ≤
      ((t : ℝ) + 1) ^ 12 := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hk : (Nat.clog 2 (4 * t) : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast clog_four_mul_le t
  have hk2 : (Nat.clog 2 (4 * t) : ℝ) ^ 2 ≤ ((t : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2
  have hr : (t : ℝ) ^ ((3.1 : ℝ) / Real.log 2) ≤ (t : ℝ) ^ 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le ht1 exponent_le_five
    rwa [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have h5 : (t : ℝ) ^ 5 ≤ ((t : ℝ) + 1) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
  have hr0 : (0 : ℝ) ≤ (t : ℝ) ^ ((3.1 : ℝ) / Real.log 2) := Real.rpow_nonneg (by linarith) _
  calc
    _ ≤ ((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 1) ^ 5 * ((t : ℝ) + 1) ^ 5 := by
      have h50 : (0 : ℝ) ≤ (t : ℝ) ^ 5 := by positivity
      exact mul_le_mul (mul_le_mul hk2 h5 h50 (by positivity)) (hr.trans h5) hr0 (by positivity)
    _ = _ := by ring

/-- "Since s ≤ q we have log(4/ξ) ≤ 2+(6+a)t", with the term `a t ln 2`. -/
theorem log_factor_le {a s : ℕ} (hs : 0 < s) (hsa : s ≤ 2 ^ a) (t : ℕ) :
    0 ≤ (a : ℝ) * t * Real.log 2 + Real.log (1 / (HaarCutoff.twirlTolerance s t / 4)) ∧
    (a : ℝ) * t * Real.log 2 + Real.log (1 / (HaarCutoff.twirlTolerance s t / 4)) ≤
      ((1 + a * t + WalkParams.precision a t : ℕ) : ℝ) := by
  have hl0 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hb : (1 : ℝ) ≤ ((64 : ℝ) * s) ^ t := one_le_pow₀ (by linarith)
  have he : 1 / (HaarCutoff.twirlTolerance s t / 4) = 4 * ((64 : ℝ) * s) ^ t := by
    unfold HaarCutoff.twirlTolerance
    field_simp
  have hfit : (4 : ℝ) * ((64 : ℝ) * s) ^ t ≤ (2 : ℝ) ^ (WalkParams.precision a t) := by
    exact_mod_cast WalkParams.precision_fits hsa t
  have hlog : Real.log (4 * ((64 : ℝ) * s) ^ t) ≤ (WalkParams.precision a t : ℝ) * Real.log 2 := by
    have h := Real.log_le_log (by linarith) hfit
    rwa [Real.log_pow] at h
  have hlog0 : 0 ≤ Real.log (4 * ((64 : ℝ) * s) ^ t) := Real.log_nonneg (by linarith)
  have hat : (0 : ℝ) ≤ (a : ℝ) * t := by positivity
  have hp : (0 : ℝ) ≤ (WalkParams.precision a t : ℝ) := Nat.cast_nonneg _
  rw [he]
  refine ⟨add_nonneg (mul_nonneg hat hl0.le) hlog0, ?_⟩
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hl1 hat, mul_le_mul_of_nonneg_left hl1 hp]

/-- **Historical conditional-route length inequality (`published_length_le`)**: for the [bhh]
Corollary 7 / Lemma 3 diagnostic route, bounds `⌈publishedLength C a t (ξ/4)⌉₊ ≤ WalkParams.steps C₀ a t`
(the live manuscript route in `MixingBridge/MixingClosure.lean` derives additive diamond error
directly from Hilbert–Schmidt contraction via `diamondNormLE_of_hsOpNorm`). -/
theorem published_length_le (C : ℝ) (hC : 0 < C) (C₀ a s : ℕ) (hC₀ : C ≤ C₀) (hs : 0 < s)
    (hsa : s ≤ 2 ^ a) :
    ⌈publishedLength C a (HaarCutoff.order s)
        (HaarCutoff.twirlTolerance s (HaarCutoff.order s) / 4)⌉₊ ≤
      WalkParams.steps C₀ a (HaarCutoff.order s) := by
  have ht : 1 ≤ HaarCutoff.order s := by
    have h := Nat.clog_pos (b := 2) (n := s + 1) (by decide) (by omega)
    unfold HaarCutoff.order
    omega
  generalize HaarCutoff.order s = t at ht ⊢
  obtain ⟨hB0, hB⟩ := log_factor_le hs hsa t
  have hM := moment_factor_le t ht
  have hM0 : (0 : ℝ) ≤ (Nat.clog 2 (4 * t) : ℝ) ^ 2 * (t : ℝ) ^ 5 *
      (t : ℝ) ^ ((3.1 : ℝ) / Real.log 2) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hCa : C * a ≤ (C₀ : ℝ) * ((a : ℝ) + 1) :=
    mul_le_mul hC₀ (by linarith) (Nat.cast_nonneg _) (hC.le.trans hC₀)
  have hCa0 : 0 ≤ C * a := mul_nonneg hC.le (Nat.cast_nonneg _)
  apply Nat.ceil_le.mpr
  have hsteps : ((WalkParams.steps C₀ a t : ℕ) : ℝ) =
      (C₀ : ℝ) * ((a : ℝ) + 1) * ((t : ℝ) + 1) ^ 12 *
        ((1 + a * t + WalkParams.precision a t : ℕ) : ℝ) := by
    unfold WalkParams.steps
    push_cast
    ring
  rw [hsteps]
  have hshape : publishedLength C a t (HaarCutoff.twirlTolerance s t / 4) =
      C * a * ((Nat.clog 2 (4 * t) : ℝ) ^ 2 * (t : ℝ) ^ 5 * (t : ℝ) ^ ((3.1 : ℝ) / Real.log 2)) *
        ((a : ℝ) * t * Real.log 2 + Real.log (1 / (HaarCutoff.twirlTolerance s t / 4))) := by
    unfold publishedLength
    ring
  rw [hshape]
  exact mul_le_mul (mul_le_mul hCa hM hM0 (hCa0.trans hCa)) hB hB0
    (mul_nonneg (hCa0.trans hCa) (by positivity))

/-- **Design size condition (`published_size`).** Appendix J.2, following Eq. (J.22): "When
$3\lceil\log(4t)\rceil\le n_q$ … The stated condition implies its Lemma~18 regime $n_q\ge\lceil2.5\log(4t)\rceil$"; proves
`⌈2.5 log₂(4t)⌉₊ ≤ a` from `3 ⌈log₂(4t)⌉ ≤ a` (for the scheduled choice `t = order s`, `s ≤ 2^a`,
`30 ≤ a`, see `WalkParams.design_size` in `RandomSubcubic/WalkParams.lean:40`). -/
theorem published_size (a t : ℕ) (ht : 1 ≤ t) (h : 3 * Nat.clog 2 (4 * t) ≤ a) :
    ⌈(2.5 : ℝ) * Real.logb 2 (4 * t)⌉₊ ≤ a := by
  apply Nat.ceil_le.mpr
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hpow : ((4 : ℝ) * t) ≤ (2 : ℝ) ^ (Nat.clog 2 (4 * t)) := by
    exact_mod_cast Nat.le_pow_clog (by decide) (4 * t)
  have hlog : Real.logb 2 (4 * t) ≤ (Nat.clog 2 (4 * t) : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  have hk : (0 : ℝ) ≤ (Nat.clog 2 (4 * t) : ℝ) := Nat.cast_nonneg _
  have ha : ((3 * Nat.clog 2 (4 * t) : ℕ) : ℝ) ≤ a := by exact_mod_cast h
  push_cast at ha
  linarith

end
end LinearQuerySynthesis.RandomSubcubic.Published
