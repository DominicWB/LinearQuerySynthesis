/-
Copyright (c) 2026 The LinearQuerySynthesis authors (adapted from OracleSynthesis). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The LinearQuerySynthesis authors (adapted from OracleSynthesis)
-/
/- Finite-dimensional channel analysis. -/

import LinearQuerySynthesis.Channels.Spaces

/-! # Ports, selected blocks and clean implementations

A port is an isometric inclusion `ι : E → K`. Given two ports and an operator `B`, the selected block is `ȷ† B ι`. A clean implementation bounds `‖B ι - ȷ T‖` on the full output, including components outside the target port. -/

noncomputable section

open scoped Matrix InnerProductSpace

namespace LinearQuerySynthesis.Channels

section General

variable {E F K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (E K) in
/-- A port is a fixed isometric inclusion. -/
structure Port where
  /-- The inclusion map. -/
  toMap : E →L[ℂ] K
  /-- The inclusion is an isometry, `ι† ι = I`. -/
  isIsometry : IsIsometry toMap

/-- Compression of an operator between an input and an output port. -/
def compress (ι : Port E K) (j : Port F K) (B : K →L[ℂ] K) : E →L[ℂ] F :=
  ContinuousLinearMap.adjoint j.toMap ∘L B ∘L ι.toMap

/-- The selected block of a unitary between two ports. -/
def selectedBlock (ι : Port E K) (j : Port F K) (B : unitary (K →L[ℂ] K)) : E →L[ℂ] F :=
  compress ι j (B : K →L[ℂ] K)

/-- The clean implementation condition `‖B ι - ȷ T‖ ≤ η`; the target need not be an isometry. -/
def IsCleanImplementation (ι : Port E K) (j : Port F K) (B : unitary (K →L[ℂ] K))
    (T : E →L[ℂ] F) (η : ℝ) : Prop :=
  ‖(B : K →L[ℂ] K) ∘L ι.toMap - j.toMap ∘L T‖ ≤ η

/-- The selected-block condition `‖ȷ† B ι - T‖ ≤ η`. In contrast to a clean implementation, it only bounds the output after compression. -/
def HasSelectedBlockError (ι : Port E K) (j : Port F K) (B : unitary (K →L[ℂ] K))
    (T : E →L[ℂ] F) (η : ℝ) : Prop :=
  ‖selectedBlock ι j B - T‖ ≤ η

/-- The operator norm of a port is at most one. -/
theorem Port.norm_le_one (ι : Port E K) : ‖ι.toMap‖ ≤ 1 :=
  ι.isIsometry.norm_le_one

/-- The operator norm of the adjoint of a port is at most one. -/
theorem Port.norm_adjoint_le_one (ι : Port E K) : ‖ContinuousLinearMap.adjoint ι.toMap‖ ≤ 1 :=
  ι.isIsometry.norm_adjoint_le_one

end General

section Embeddings

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
  [DecidableEq X] [DecidableEq Y] [DecidableEq W]

/-- Matrix of an injection of basis labels: column `x` is the basis vector at `e x`. -/
def embeddingMatrix (e : X ↪ Y) : Matrix Y X ℂ :=
  Matrix.of fun y x => if y = e x then 1 else 0

omit [Fintype X] in
/-- The matrix of an injection of basis labels is an isometry. -/
theorem embeddingMatrix_conjTranspose_mul (e : X ↪ Y) :
    (embeddingMatrix e)ᴴ * embeddingMatrix e = 1 := by
  ext x x'
  simp only [embeddingMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  by_cases h : x = x'
  · subst h
    simp
  · have : e x ≠ e x' := fun h' => h (e.injective h')
    simp only [h, ite_false]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : y = e x
    · subst hy
      simp [this]
    · simp [hy]

/-- The port `|x⟩ ↦ |e x⟩` associated with an injection of basis labels. -/
def Port.ofEmbedding (e : X ↪ Y) : Port (H X) (H Y) where
  toMap := toOp (embeddingMatrix e)
  isIsometry := by
    unfold IsIsometry
    rw [← toOp_conjTranspose, ← toOp_mul, embeddingMatrix_conjTranspose_mul, toOp_one]

/-- The ancilla port `|x⟩ ↦ |x⟩ ⊗ |w₀⟩`. -/
def Port.ancilla (w₀ : W) : Port (H X) (H (X × W)) :=
  Port.ofEmbedding ⟨fun x => (x, w₀), fun _ _ h => (Prod.ext_iff.mp h).1⟩

/-- The ancilla port sends `u` to `u ⊗ |w₀⟩`. -/
theorem Port.ancilla_toMap_apply (w₀ : W) (u : H X) :
    (Port.ancilla w₀ : Port (H X) (H (X × W))).toMap u =
      tensorVec u (EuclideanSpace.single w₀ 1) := by
  ext ⟨x, w⟩
  by_cases hw : w = w₀
  · subst hw
    simp only [Port.ancilla, Port.ofEmbedding, toOp_apply, embeddingMatrix, Matrix.mulVec,
      dotProduct, tensorVec, Matrix.of_apply, ite_mul, one_mul, zero_mul, PiLp.ofLp_single,
      Pi.single_eq_same, mul_one]
    rw [Finset.sum_eq_single x]
    · exact ite_eq_left rfl
    · exact fun i _ hi => ite_eq_right fun h => hi (congrArg Prod.fst h).symm
    · simp
  · simp only [Port.ancilla, Port.ofEmbedding, toOp_apply, embeddingMatrix, Matrix.mulVec,
      dotProduct, tensorVec, Matrix.of_apply, ite_mul, one_mul, zero_mul, PiLp.ofLp_single,
      Pi.single_eq_of_ne hw, mul_zero]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hw (congrArg Prod.snd h)

end Embeddings

end LinearQuerySynthesis.Channels

end
