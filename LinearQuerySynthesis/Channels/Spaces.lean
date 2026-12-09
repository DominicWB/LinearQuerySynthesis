/-
Copyright (c) 2026 The LinearQuerySynthesis authors (adapted from OracleSynthesis). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The LinearQuerySynthesis authors (adapted from OracleSynthesis)
-/
/- Finite-dimensional channel analysis. -/

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Finite Hilbert spaces, matrices and operator norms

`H X` is the Euclidean space on the finite basis `X`. Matrices act by left multiplication, products compose from right to left and adjoints are conjugate transposes. The norm of a linear map is its Euclidean operator norm. Direct sums retain their labels, and tensor factors follow the order of the underlying product of basis labels. -/

section

open scoped Matrix Kronecker InnerProductSpace ComplexOrder

namespace LinearQuerySynthesis.Channels

/-- Euclidean space on the finite basis `X`. -/
abbrev H (X : Type*) := EuclideanSpace ℂ X

section Matrices

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]

/-- A matrix regarded as a continuous map between the corresponding Euclidean spaces. -/
noncomputable def toOp : Matrix Y X ℂ ≃ₗ[ℂ] (H X →L[ℂ] H Y) :=
  Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap

/-- The map associated with a matrix acts by matrix-vector multiplication. -/
theorem toOp_apply (A : Matrix Y X ℂ) (x : H X) :
    toOp A x = WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) :=
  rfl

/-- The map associated with a matrix product acts by composition, rightmost factor first. -/
theorem toOp_mul [DecidableEq Y] (A : Matrix Z Y ℂ) (B : Matrix Y X ℂ) :
    toOp (A * B) = (toOp A).comp (toOp B) := by
  ext x : 1
  simp [toOp_apply, Matrix.mulVec_mulVec]

/-- The identity matrix acts as the identity map. -/
theorem toOp_one : toOp (1 : Matrix X X ℂ) = ContinuousLinearMap.id ℂ (H X) := by
  ext x : 1
  simp [toOp_apply]

/-- Taking the conjugate transpose corresponds to taking the adjoint map. -/
theorem toOp_conjTranspose [DecidableEq Y] (A : Matrix Y X ℂ) :
    toOp Aᴴ = ContinuousLinearMap.adjoint (toOp A) := by
  change LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Aᴴ) = _
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]
  rfl

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean matrix operator norm agrees with the continuous linear map norm. -/
theorem norm_toOp (A : Matrix Y X ℂ) : ‖toOp A‖ = ‖A‖ :=
  rfl

/-- The unitary operator corresponding to a unitary matrix. -/
noncomputable def toOpUnitary (U : Matrix.unitaryGroup X ℂ) : unitary (H X →L[ℂ] H X) :=
  ⟨toOp (U : Matrix X X ℂ), by
    have h1 : (U : Matrix X X ℂ)ᴴ * U = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
    have h2 : (U : Matrix X X ℂ) * (U : Matrix X X ℂ)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact U.2.2
    refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
    · rw [ContinuousLinearMap.star_eq_adjoint, ← toOp_conjTranspose, ContinuousLinearMap.mul_def,
        ← toOp_mul, h1, toOp_one]
      rfl
    · rw [ContinuousLinearMap.star_eq_adjoint, ← toOp_conjTranspose, ContinuousLinearMap.mul_def,
        ← toOp_mul, h2, toOp_one]
      rfl⟩

/-- The underlying map of a unitary operator is the map of its matrix. -/
theorem coe_toOpUnitary (U : Matrix.unitaryGroup X ℂ) :
    (toOpUnitary U : H X →L[ℂ] H X) = toOp (U : Matrix X X ℂ) :=
  rfl

end Matrices

section Maps

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- An isometry satisfies `J† J = I`; the input and output spaces may differ. -/
def IsIsometry (J : E →L[ℂ] F) : Prop :=
  ContinuousLinearMap.adjoint J ∘L J = ContinuousLinearMap.id ℂ E

/-- A contraction has operator norm at most one. -/
def IsContraction (T : E →L[ℂ] F) : Prop :=
  ‖T‖ ≤ 1

/-- An isometry preserves vector norms. -/
theorem IsIsometry.norm_apply {J : E →L[ℂ] F} (hJ : IsIsometry J) (x : E) : ‖J x‖ = ‖x‖ := by
  have hiso : Isometry J :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self J).mpr hJ
  simpa using hiso.norm_map_of_map_zero (map_zero J) x

/-- An isometry has operator norm at most one. -/
theorem IsIsometry.norm_le_one {J : E →L[ℂ] F} (hJ : IsIsometry J) : ‖J‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [hJ.norm_apply x]

/-- An isometry is a contraction. -/
theorem IsIsometry.isContraction {J : E →L[ℂ] F} (hJ : IsIsometry J) : IsContraction J :=
  hJ.norm_le_one

/-- The adjoint of an isometry has operator norm at most one. -/
theorem IsIsometry.norm_adjoint_le_one {J : E →L[ℂ] F} (hJ : IsIsometry J) :
    ‖ContinuousLinearMap.adjoint J‖ ≤ 1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact hJ.norm_le_one

/-- A composition of isometries is an isometry. -/
theorem IsIsometry.comp {J : F →L[ℂ] G} {K : E →L[ℂ] F} (hJ : IsIsometry J)
    (hK : IsIsometry K) : IsIsometry (J ∘L K) := by
  unfold IsIsometry at hJ hK ⊢
  rw [ContinuousLinearMap.adjoint_comp]
  ext x
  have h1 := congrArg (fun T => T (K x)) hJ
  have h2 := congrArg (fun T => T x) hK
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2 ⊢
  rw [h1, h2]

/-- A positive operator is precisely a self-adjoint operator with nonnegative quadratic form. -/
theorem isPositive_iff_adjoint_eq_and_inner_nonneg (T : E →L[ℂ] E) :
    T.IsPositive ↔ ContinuousLinearMap.adjoint T = T ∧ ∀ x, 0 ≤ ⟪x, T x⟫_ℂ := by
  rw [ContinuousLinearMap.isPositive_iff', ContinuousLinearMap.isSelfAdjoint_iff']
  refine and_congr_right fun hT => forall_congr' fun x => ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, hT]

end Maps

section Sums

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
  {X Y : Λ → Type*} [∀ l, Fintype (X l)] [∀ l, Fintype (Y l)]
  [∀ l, DecidableEq (X l)] [∀ l, DecidableEq (Y l)]

/-- The block-diagonal sum of a labelled family, with the label retained in the input and output indices. -/
def labelledSum (B : ∀ l, Matrix (Y l) (X l) ℂ) : Matrix (Σ l, Y l) (Σ l, X l) ℂ :=
  Matrix.blockDiagonal' B

end Sums

section Tensors

variable {X Y X' Y' : Type*}

/-- The tensor product of vectors has coordinates `(u ⊗ v)(x, y) = u x · v y`, in that order. -/
def tensorVec (u : H X) (v : H Y) : H (X × Y) :=
  WithLp.toLp 2 fun p => WithLp.ofLp u p.1 * WithLp.ofLp v p.2

/-- Coordinates of a tensor product of vectors. -/
theorem tensorVec_apply (u : H X) (v : H Y) (p : X × Y) : tensorVec u v p = u p.1 * v p.2 :=
  rfl

variable [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [DecidableEq X] [DecidableEq Y]

/-- The Kronecker product of two matrices acts componentwise on a tensor product of vectors. -/
theorem toOp_kronecker_tensorVec (A : Matrix X' X ℂ) (B : Matrix Y' Y ℂ) (u : H X) (v : H Y) :
    toOp (A ⊗ₖ B) (tensorVec u v) = tensorVec (toOp A u) (toOp B v) := by
  ext p
  simp only [toOp_apply, tensorVec, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end Tensors

end LinearQuerySynthesis.Channels

end
