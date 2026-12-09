import LinearQuerySynthesis.RandomSubcubic.RecursiveRoot

/-! Reading out a basis-encoded data register. A fresh data register starts in
a fixed basis state, a fixed target-independent permutation exchanges the valid
labels, and the old register is discarded. This is a trace-preserving readout
even on states outside the encoded subspace; no successful projection is assumed. -/
namespace LinearQuerySynthesis.RandomSubcubic.OutputReadout
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {X Z : Type} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
def extract (e : X ↪ Z) (a : X) (z : Z) : X × Z := decEquiv e (a,z)
omit [Fintype X] [Fintype Z] [DecidableEq X] in
private theorem inj (e : X ↪ Z) (a : X) : Function.Injective (extract e a) :=
  fun _ _ h => congrArg Prod.snd ((decEquiv e).injective h)
def read (e : X ↪ Z) (a : X) (M : Matrix Z Z ℂ) : Matrix (X × Z) X ℂ :=
  basisEmb (extract e a) * (M * basisEmb e)

/-- At the old register value e(a), the Kraus operator is exactly the
compressed matrix, not a postselected or renormalised matrix. -/
theorem distinguished (e : X ↪ Z) (a : X) (M : Matrix Z Z ℂ) :
    Channels.workspaceKraus (read e a M) (e a) = (basisEmb e)ᴴ * M * basisEmb e := by
  rw [basisEmb_compress]
  ext i j
  change (basisEmb (extract e a) * (M * basisEmb e)) (i,e a) j = M (e i) (e j)
  have h : extract e a (e i) = (i,e a) := decEquiv_code e a i
  rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
  · rw [mul_basisEmb_apply]
    simp [basisEmb,h]
  · intro z _ hz
    have he : (i,e a) ≠ extract e a z := fun eqv => hz ((inj e a) (eqv.symm.trans h.symm))
    simp [basisEmb,he]
  · simp

theorem discard (e : X ↪ Z) (a : X) (M : Matrix Z Z ℂ) (hM : M∈unitaryGroup _ ℂ)
    (U : unitaryGroup X ℂ) {α : ℝ} (he : ‖(basisEmb e)ᴴ * M * basisEmb e - U.val‖ ≤ α) :
    Channels.HasDiscardedWorkspaceError (read e a M) U.val (4*α) := by
  refine channel_error_le_four_mul _ ?_ (e a) U ?_
  · unfold read
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (basisEmb (extract e a))ᴴ,
      basisEmb_isometry (inj e a),Matrix.one_mul]
    exact isometry_mul_basisEmb hM e.injective
  · rw [distinguished]
    exact he
end
end LinearQuerySynthesis.RandomSubcubic.OutputReadout
