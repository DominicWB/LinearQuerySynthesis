import LinearQuerySynthesis.Consistency.MixingPublished
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Star.Unitary

/-! # Theorem J.1: the Haar twirl absorbs unitary conjugations; the Haar measure exists -/

/-!
Proves `haar_absorbs` and `haar_exists` in this module (`oracle_synthesis_10-12-26.tex:2891`,
"every further step composes the channel difference with a mixture of unitary conjugations, which fixes the Haar twirl and cannot increase the diamond norm", together with existence of a
right-invariant Haar probability measure on `U(2^a)`).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.Published
noncomputable section
open Matrix MeasureTheory Channels TwirlChannel TwirlTrace

local instance (d : ℕ) : MeasurableSpace (HaarMatrix.GroupM d) := borel _
local instance (d : ℕ) : BorelSpace (HaarMatrix.GroupM d) := ⟨rfl⟩

/-- **Right-invariance absorption (`haar_absorbs`).** `oracle_synthesis_10-12-26.tex:2891`:
"every further step composes the channel difference with a mixture of unitary conjugations, which fixes
the Haar twirl and cannot increase the diamond norm": right invariance of `μ` gives `Δ_Haar ∘ ad_{V^{⊗t}} = Δ_Haar` for every unitary `V`. -/
theorem haar_absorbs (q t : ℕ) (μ : Measure (HaarMatrix.GroupM q)) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] (V : Matrix (Fin q) (Fin q) ℂ) (hV : V ∈ unitaryGroup (Fin q) ℂ) :
    haarTwirl q t μ ∘ₗ conjMap (tensor V t) = haarTwirl q t μ := by
  apply LinearMap.ext
  intro X
  change (∫ u : HaarMatrix.GroupM q, conjMap (tensor u.val t) (conjMap (tensor V t) X) ∂μ) =
    ∫ u : HaarMatrix.GroupM q, conjMap (tensor u.val t) X ∂μ
  have h := integral_mul_right_eq_self (μ := μ)
    (fun u : HaarMatrix.GroupM q => conjMap (tensor u.val t) X) (⟨V, hV⟩ : HaarMatrix.GroupM q)
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change tensor u.val t * (tensor V t * X * (tensor V t)ᴴ) * (tensor u.val t)ᴴ =
    tensor (u.val * V) t * X * (tensor (u.val * V) t)ᴴ
  rw [tensor_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The unitary group is compact: it is closed, and every entry of a unitary matrix has modulus at
most one. -/
theorem unitary_compact (q : ℕ) : CompactSpace (HaarMatrix.GroupM q) := by
  let S : Set (Matrix (Fin q) (Fin q) ℂ) :=
    Set.pi Set.univ fun _ : Fin q => Set.pi Set.univ fun _ : Fin q => Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact S :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hU : IsCompact (unitary (Matrix (Fin q) (Fin q) ℂ) : Set (Matrix (Fin q) (Fin q) ℂ)) := by
    refine hK.of_isClosed_subset (isClosed_unitary (R := Matrix (Fin q) (Fin q) ℂ)) ?_
    intro U hU i _ j _
    rw [mem_closedBall_zero_iff]
    exact entry_norm_bound_of_unitary hU i j
  exact isCompact_iff_compactSpace.mp hU

/-- **Existence of right-invariant Haar probability measure (`haar_exists`).** A right-invariant Borel
probability measure on the unitary group (Mathlib's Haar measure of the compact group, inverted). -/
theorem haar_exists (q : ℕ) : ∃ μ : Measure (HaarMatrix.GroupM q),
    IsProbabilityMeasure μ ∧ μ.IsMulRightInvariant := by
  have : CompactSpace (HaarMatrix.GroupM q) := unitary_compact q
  let K : TopologicalSpace.PositiveCompacts (HaarMatrix.GroupM q) := ⊤
  let ν : Measure (HaarMatrix.GroupM q) := Measure.haarMeasure K
  have hν : ν Set.univ = 1 := by
    have h := Measure.haarMeasure_self (K₀ := K)
    simpa [K] using h
  refine ⟨ν.inv, ⟨?_⟩, inferInstance⟩
  rw [Measure.inv_apply, Set.inv_univ]
  exact hν

end
end LinearQuerySynthesis.RandomSubcubic.Published
