/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Basic

/-!
# Appendix D.3: coherent preparation from integer intervals (arithmetic parts)

* `dyadic_interval_length`: for `a = (p + q i)/2^b`, the interval length `2^{2b}|a|² = p² + q²`
  is an integer and `√(d_x)/2^b = |a|` (Lemma D.1).
* `interval_amplitudes`: on an interval of `d` integers, `h = ⌈log₂ d⌉` Hadamards followed by the
  attenuation `√(2^h/(4d)) ≤ 1` select `|u_d⟩` with amplitude exactly `1/2`; `sin(π/6) = 1/2`, so
  one round of amplitude amplification (`oaa_exact_at` with `q = 1`) gives amplitude one.
* `rounding_l1`: rounding cumulative endpoints down on a grid of size `2^b` (last endpoint kept)
  changes the probabilities by at most `2D₀/2^b` in total, and keeps them nonnegative
  (`rounded_nonneg`) (Corollary D.2).
* `sqrt_sub_sq_le`: `(√x - √y)² ≤ |x - y|`; `amplitude_error_le`: the Euclidean amplitude error
  is at most `η/10` once `2^b ≥ 2D₀(10/η)²`, i.e. `b ≥ log₂(2D₀) + 2 log₂(10/η)`.
-/

namespace LinearQuerySynthesis

/-- Lemma D.1: for a complex dyadic `a = (p + qi)/2^b`, `2^{2b}|a|² = p² + q²` and
`√(2^{2b}|a|²)/2^b = |a|`. -/
theorem dyadic_interval_length (p q : ℤ) (b : ℕ) :
    let a : ℂ := ⟨p / 2 ^ b, q / 2 ^ b⟩
    (2 : ℝ) ^ (2 * b) * ‖a‖ ^ 2 = (p ^ 2 + q ^ 2 : ℤ) ∧
      Real.sqrt ((2 : ℝ) ^ (2 * b) * ‖a‖ ^ 2) / 2 ^ b = ‖a‖ := by
  intro a
  have h2b : (0 : ℝ) < 2 ^ b := by positivity
  have hsq : ‖a‖ ^ 2 = ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / (2 ^ b) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; field_simp
  have h2b2 : (2 : ℝ) ^ (2 * b) = (2 ^ b) ^ 2 := by rw [mul_comm, pow_mul]
  refine ⟨?_, ?_⟩
  · rw [hsq, h2b2]; push_cast; field_simp
  · rw [h2b2, Real.sqrt_mul (by positivity), Real.sqrt_sq h2b.le, Real.sqrt_sq (norm_nonneg _),
      mul_div_cancel_left₀ _ h2b.ne']

/-- The uniform interval preparation: with `h = ⌈log₂ d⌉`, `d ≤ 2^h`, the attenuation
`2^h/(4d)` is at most one, and the selected amplitude `√(d/2^h)·√(2^h/(4d))` equals `1/2`. -/
theorem interval_amplitudes {d : ℕ} (hd : 1 ≤ d) :
    d ≤ 2 ^ Nat.clog 2 d ∧ (2 : ℝ) ^ Nat.clog 2 d / (4 * d) ≤ 1 ∧
      Real.sqrt (d / 2 ^ Nat.clog 2 d) * Real.sqrt (2 ^ Nat.clog 2 d / (4 * d)) = 1 / 2 := by
  have hle : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by norm_num) d
  have hlt : 2 ^ Nat.clog 2 d < 2 * d := by
    rcases Nat.lt_or_ge 1 d with h1 | h1
    · have := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h1
      have hpos : 0 < Nat.clog 2 d := Nat.clog_pos (by norm_num) h1
      calc 2 ^ Nat.clog 2 d = 2 * 2 ^ (Nat.clog 2 d).pred := by
            rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
        _ < 2 * d := by omega
    · have : d = 1 := by omega
      subst this; simp
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpow : (0 : ℝ) < 2 ^ Nat.clog 2 d := by positivity
  refine ⟨hle, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    have : ((2 ^ Nat.clog 2 d : ℕ) : ℝ) < 2 * d := by exact_mod_cast hlt
    push_cast at this; linarith
  · rw [← Real.sqrt_mul (by positivity)]
    have : (d : ℝ) / 2 ^ Nat.clog 2 d * (2 ^ Nat.clog 2 d / (4 * d)) = (1 / 2) ^ 2 := by
      field_simp; ring
    rw [this, Real.sqrt_sq (by norm_num)]

/-- One round of amplitude amplification starts from `sin θ = 1/2`, i.e. `θ = π/(4·1+2)`. -/
theorem interval_one_round : Real.sin (Real.pi / (4 * 1 + 2)) = 1 / 2 := by
  rw [show (4 : ℝ) * 1 + 2 = 6 by norm_num, Real.sin_pi_div_six]

/-- Rounded cumulative endpoints: `ĉ_i = ⌊2^b c_i⌋/2^b`, with the last endpoint kept at `c_D`. -/
noncomputable def roundEnd (b D : ℕ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = D then c D else ⌊(2 : ℝ) ^ b * c i⌋ / 2 ^ b

theorem roundEnd_err (b D : ℕ) (c : ℕ → ℝ) (i : ℕ) : |roundEnd b D c i - c i| ≤ 1 / 2 ^ b := by
  unfold roundEnd
  split_ifs with h
  · subst h; simp
  · have h2 : (0 : ℝ) < 2 ^ b := by positivity
    have h1 := Int.floor_le ((2 : ℝ) ^ b * c i)
    have h3 := Int.lt_floor_add_one ((2 : ℝ) ^ b * c i)
    have heq : (⌊(2 : ℝ) ^ b * c i⌋ : ℝ) / 2 ^ b - c i =
        ((⌊(2 : ℝ) ^ b * c i⌋ : ℝ) - 2 ^ b * c i) / 2 ^ b := by
      field_simp
    rw [heq, abs_div, abs_of_pos h2, div_le_div_iff_of_pos_right h2, abs_le]
    constructor <;> linarith

/-- Corollary D.2: "The sum of absolute changes to the probabilities is at most `2D₀/2^b`". -/
theorem rounding_l1 (b D : ℕ) (c : ℕ → ℝ) :
    ∑ i ∈ Finset.range D, |(roundEnd b D c (i + 1) - roundEnd b D c i) - (c (i + 1) - c i)| ≤
      2 * D / 2 ^ b := by
  have hterm : ∀ i ∈ Finset.range D,
      |(roundEnd b D c (i + 1) - roundEnd b D c i) - (c (i + 1) - c i)| ≤ 2 / 2 ^ b := by
    intro i _
    have e1 := roundEnd_err b D c (i + 1)
    have e2 := roundEnd_err b D c i
    calc |(roundEnd b D c (i + 1) - roundEnd b D c i) - (c (i + 1) - c i)|
        = |(roundEnd b D c (i + 1) - c (i + 1)) - (roundEnd b D c i - c i)| := by ring_nf
      _ ≤ |roundEnd b D c (i + 1) - c (i + 1)| + |roundEnd b D c i - c i| := abs_sub _ _
      _ ≤ 1 / 2 ^ b + 1 / 2 ^ b := add_le_add e1 e2
      _ = 2 / 2 ^ b := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring_nf; rfl

/-- The rounded probabilities are nonnegative for nondecreasing endpoints. -/
theorem rounded_nonneg (b D : ℕ) (c : ℕ → ℝ) (hmono : Monotone c) {i : ℕ} (hi : i < D) :
    0 ≤ roundEnd b D c (i + 1) - roundEnd b D c i := by
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  unfold roundEnd
  rw [ite_eq_right (by omega : i ≠ D)]
  split_ifs with h
  · -- last interval: `c_D - ⌊2^b c_i⌋/2^b ≥ c_D - c_i ≥ 0`
    have h1 := Int.floor_le ((2 : ℝ) ^ b * c i)
    have hci : c i ≤ c D := hmono (by omega)
    rw [sub_nonneg, div_le_iff₀ h2]
    nlinarith
  · rw [sub_nonneg]
    apply div_le_div_of_nonneg_right _ h2.le
    exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_left (hmono (Nat.le_succ i)) h2.le)

/-- "Since `(√x - √y)² ≤ |x - y|`". -/
theorem sqrt_sub_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ |x - y| := by
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy
  have h0x := Real.sqrt_nonneg x
  have h0y := Real.sqrt_nonneg y
  have hfac : x - y = (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by
    nlinarith
  rw [hfac, abs_mul, sq, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt x + Real.sqrt y)]
  have habs : |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt x + Real.sqrt y := by
    rw [abs_le]; constructor <;> linarith
  calc (Real.sqrt x - Real.sqrt y) * (Real.sqrt x - Real.sqrt y)
      = |Real.sqrt x - Real.sqrt y| * |Real.sqrt x - Real.sqrt y| := by rw [abs_mul_abs_self]
    _ ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) :=
        mul_le_mul_of_nonneg_left habs (abs_nonneg _)

/-- "Taking `b ≥ log₂(2D₀) + 2log₂(10/η)` controls the Euclidean amplitude error": the squared
amplitude error is at most `(η/10)²`. -/
theorem amplitude_error_le (b D : ℕ) (p p' : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hl1 : ∑ i ∈ Finset.range D, |p' i - p i| ≤ 2 * D / 2 ^ b) {η : ℝ} (hη : 0 < η)
    (hb : 2 * D * (10 / η) ^ 2 ≤ 2 ^ b) :
    ∑ i ∈ Finset.range D, (Real.sqrt (p' i) - Real.sqrt (p i)) ^ 2 ≤ (η / 10) ^ 2 := by
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  calc ∑ i ∈ Finset.range D, (Real.sqrt (p' i) - Real.sqrt (p i)) ^ 2
      ≤ ∑ i ∈ Finset.range D, |p' i - p i| :=
        Finset.sum_le_sum fun i _ => sqrt_sub_sq_le (hp' i) (hp i)
    _ ≤ 2 * D / 2 ^ b := hl1
    _ ≤ (η / 10) ^ 2 := by
        rw [div_le_iff₀ h2]
        have : (η / 10) ^ 2 * (10 / η) ^ 2 = 1 := by field_simp
        nlinarith [sq_nonneg (η / 10)]

end LinearQuerySynthesis
