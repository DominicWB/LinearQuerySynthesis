/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Amplification
import LinearQuerySynthesis.IntervalPrep

/-!
# Lemma D.1 and Corollary D.2

* `uniform_interval_round`: if `Π A|0⟩ = |G⟩/2` for a unit good vector `|G⟩`, then
  `-A S₀ A† S_G A|0⟩ = |G⟩`, with `S₀ = I - 2|0⟩⟨0|` and `S_G = I - 2Π`. This is the query-free
  `U_d`.
* `normalise_error`: `‖y/‖y‖ - v‖ ≤ 2‖y - v‖` for a unit `v`.
* `empty_interval_of_zero`: a zero probability gives a zero length.
* `cor42_budget`: `2η/10 + η/10 + η/2 < η`.
* `row_state_budget`: with `t_* ≤ max(1, L)` and `Q ≥ 8 max(1, L)/δ²`,
  `√(2t_*/Q) ≤ δ/2`, so the row state has error at most `δ` after `δ/2` for its preparation.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

/-- The query-free uniform-interval preparation `U_d`, in the form of one round of
amplitude amplification: if the good part of `A|0⟩` is `|G⟩/2` with `|G⟩ = υ g` a unit vector,
then `-(A S₀ A†)(S_G)(A|0⟩) = |G⟩`. -/
theorem uniform_interval_round {X O : Type*} [Fintype X] [Fintype O] [DecidableEq X]
    [DecidableEq O] {A : Matrix X X ℂ} (hA : A ∈ unitaryGroup X ℂ) {e₀ : Matrix X Unit ℂ}
    (he₀ : e₀ᴴ * e₀ = 1) {υ : Matrix X O ℂ} (hυ : υᴴ * υ = 1) {g : Matrix O Unit ℂ}
    (hg : gᴴ * g = 1) (hgood : υᴴ * A * e₀ = (1 / 2 : ℂ) • g) :
    -(A * (1 - (2 : ℂ) • (e₀ * e₀ᴴ)) * Aᴴ * (1 - (2 : ℂ) • (υ * υᴴ)) * (A * e₀)) = υ * g := by
  have hblock : υᴴ * A * e₀ = (Real.sin (Real.pi / (4 * (1 : ℕ) + 2)) : ℂ) • g := by
    rw [hgood, show (4 * ((1 : ℕ) : ℝ) + 2) = 4 * 1 + 2 by norm_num, interval_one_round]
    push_cast; ring_nf
  have h := oaa_exact_at hA he₀ hυ hg le_rfl hblock
  rw [pow_one, groverIterate_eq hA] at h
  rw [h]; simp

/-- `‖y/‖y‖ - v‖ ≤ 2‖y - v‖` for a unit vector `v` and `y ≠ 0` (Corollary D.2). -/
theorem normalise_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v y : E}
    (hv : ‖v‖ = 1) (hy : y ≠ 0) : ‖‖y‖⁻¹ • y - v‖ ≤ 2 * ‖y - v‖ := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h1 : ‖‖y‖⁻¹ • y - y‖ = |1 - ‖y‖| := by
    have : ‖y‖⁻¹ • y - y = (‖y‖⁻¹ - 1) • y := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs]
    rw [show |‖y‖⁻¹ - 1| * ‖y‖ = |(‖y‖⁻¹ - 1) * ‖y‖| by rw [abs_mul, abs_of_pos hy0]]
    congr 1; field_simp
  have h2 : |1 - ‖y‖| ≤ ‖y - v‖ := by
    rw [← hv, abs_sub_comm]; exact abs_norm_sub_norm_le y v
  calc ‖‖y‖⁻¹ • y - v‖ = ‖(‖y‖⁻¹ • y - y) + (y - v)‖ := by congr 1; abel
    _ ≤ ‖‖y‖⁻¹ • y - y‖ + ‖y - v‖ := norm_add_le _ _
    _ ≤ 2 * ‖y - v‖ := by rw [h1]; linarith

/-- "If `y_x = 0` then `d_x = 0`": equal consecutive cumulative masses give an empty interval. -/
theorem empty_interval_of_zero {Q cx cx1 : ℝ} (h : cx1 = cx) : ⌊Q * cx1⌋ - ⌊Q * cx⌋ = 0 := by
  rw [h, sub_self]

/-- `2η/10 + η/10 + η/2 < η`. -/
theorem cor42_budget {η : ℝ} (hη : 0 < η) : 2 * η / 10 + η / 10 + η / 2 < η := by linarith

/-- `√(2t_*/Q) ≤ δ/2` when `t_* ≤ max(1, L)` and `Q ≥ 8 max(1, L)/δ²`. -/
theorem row_state_budget {t Q L δ : ℝ} (ht : 0 ≤ t) (htL : t ≤ max 1 L) (hδ : 0 < δ)
    (hQ : 8 * max 1 L / δ ^ 2 ≤ Q) : Real.sqrt (2 * t / Q) ≤ δ / 2 := by
  have _ := ht  -- not needed by this proof; kept in the statement
  have hm : (1 : ℝ) ≤ max 1 L := le_max_left _ _
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have h1 : 2 * t / Q ≤ (δ / 2) ^ 2 := by
    rw [div_le_iff₀ hQ0]
    rw [div_le_iff₀ (by positivity)] at hQ
    nlinarith
  calc Real.sqrt (2 * t / Q) ≤ Real.sqrt ((δ / 2) ^ 2) := Real.sqrt_le_sqrt h1
    _ = δ / 2 := Real.sqrt_sq (by positivity)

end LinearQuerySynthesis
