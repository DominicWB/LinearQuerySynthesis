import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Tactic.Linarith

/-! The double-net argument for the Haar tail. It needs only a bound on each
fixed matrix element; the tests need not be independent or measurable for the
outer-measure estimate. The net-size and single-element distribution inputs
are kept separate. -/
namespace LinearQuerySynthesis.RandomSubcubic.Nets

open scoped InnerProductSpace ENNReal
open MeasureTheory
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

structure QuarterNet (E : Type*) [NormedAddCommGroup E] (ι : Type*) where
  vec : ι → E
  unit : ∀ i, ‖vec i‖ = 1
  covers : ∀ x : E, ‖x‖ = 1 → ∃ i, ‖x - vec i‖ ≤ (1:ℝ)/4

theorem double_net {ι κ : Type*} (xs : QuarterNet E ι) (ys : QuarterNet F κ)
    (A : E →L[ℂ] F) {t : ℝ} (ht : 0 ≤ t)
    (samples : ∀ i j, ‖inner ℂ (A (xs.vec i)) (ys.vec j)‖ ≤ t) :
    ‖A‖ ≤ 2*t := by
  have M : 0 ≤ ‖A‖ := norm_nonneg _
  suffices h : ‖A‖ ≤ t + ‖A‖/2 by linarith
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  rw [← innerSL_apply_norm (𝕜 := ℂ)]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro y hy
  change ‖inner ℂ (A x) y‖ ≤ _
  obtain ⟨i,hi⟩ := xs.covers x hx
  obtain ⟨j,hj⟩ := ys.covers y hy
  have d1 : ‖inner ℂ (A (x - xs.vec i)) y‖ ≤ ‖A‖/4 := calc
    _ ≤ ‖A (x-xs.vec i)‖ * ‖y‖ := norm_inner_le_norm _ _
    _ = ‖A (x-xs.vec i)‖ := by rw [hy, mul_one]
    _ ≤ ‖A‖ * ‖x-xs.vec i‖ := A.le_opNorm _
    _ ≤ _ := by nlinarith [mul_nonneg M (sub_nonneg.mpr hi)]
  have d2 : ‖inner ℂ (A (xs.vec i)) (y-ys.vec j)‖ ≤ ‖A‖/4 := calc
    _ ≤ ‖A (xs.vec i)‖ * ‖y-ys.vec j‖ := norm_inner_le_norm _ _
    _ ≤ (‖A‖ * ‖xs.vec i‖) * ‖y-ys.vec j‖ :=
      mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
    _ ≤ _ := by rw [xs.unit, mul_one]; nlinarith [mul_nonneg M (sub_nonneg.mpr hj)]
  have eq : inner ℂ (A x) y =
      inner ℂ (A (x-xs.vec i)) y +
       (inner ℂ (A (xs.vec i)) (y-ys.vec j) + inner ℂ (A (xs.vec i)) (ys.vec j)) := by
    rw [map_sub, inner_sub_left, inner_sub_right]; abel
  rw [eq]
  exact (norm_add_le _ _).trans (by
    have hyp := norm_add_le (inner ℂ (A (xs.vec i)) (y - ys.vec j))
       (inner ℂ (A (xs.vec i)) (ys.vec j))
    linarith [samples i j])

/-- Finite union for any outer measure. In the appendix t=1/16, and each
single-element bound is exp(-(q-1)/256). -/
theorem tail {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    (xs : QuarterNet E ι) (ys : QuarterNet F κ) (A : Ω → E →L[ℂ] F)
    (μ : OuterMeasure Ω) {t : ℝ} (ht : 0 ≤ t) (b : ℝ≥0∞)
    (h : ∀ i j, μ {w | t < ‖inner ℂ (A w (xs.vec i)) (ys.vec j)‖} ≤ b) :
    μ {w | 2*t < ‖A w‖} ≤ (Fintype.card ι * Fintype.card κ : ℕ) * b := by
  classical
  let S (z : ι × κ) : Set Ω := {w | t < ‖inner ℂ (A w (xs.vec z.1)) (ys.vec z.2)‖}
  have sub : {w | 2*t < ‖A w‖} ⊆ ⋃ z, S z := by
    intro w hw
    by_contra hn
    apply (not_lt_of_ge (double_net xs ys (A w) ht (fun i j => ?_))) hw
    exact le_of_not_gt fun hp => hn (Set.mem_iUnion.mpr ⟨(i,j),hp⟩)
  calc
    _ ≤ μ (⋃ z, S z) := measure_mono sub
    _ ≤ ∑ z, μ (S z) := measure_iUnion_fintype_le μ S
    _ ≤ ∑ _ : ι × κ, b := Finset.sum_le_sum fun z _ => h z.1 z.2
    _ = _ := by simp [nsmul_eq_mul]

end LinearQuerySynthesis.RandomSubcubic.Nets
