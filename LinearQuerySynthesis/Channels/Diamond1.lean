/-
Copyright (c) 2026 The LinearQuerySynthesis authors (adapted from OracleSynthesis). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The LinearQuerySynthesis authors (adapted from OracleSynthesis)
-/
/- Finite-dimensional channel analysis. -/

import LinearQuerySynthesis.Channels.Defs
import LinearQuerySynthesis.Channels.TraceNorm
import LinearQuerySynthesis.Channels.TraceDuality

/-! # Trace norm and the stacked Kraus operator

A balanced singular-value decomposition gives the trace-norm multiplication bound. Stacking the Kraus operators puts their label in a tensor factor that can be traced out. -/

noncomputable section

open scoped Matrix Kronecker

namespace LinearQuerySynthesis.Channels

variable {X Y Z A D W R : Type*}

/-! ### Trace-norm calculus

For a finite decomposition `M = ∑ₖ uₖ vₖ†`, the trace norm is at most `√(∑ₖ ‖uₖ‖²) √(∑ₖ ‖vₖ‖²)`. A balanced decomposition attains equality, with both squared sums equal to the trace norm. -/

private theorem re_star_dotProduct_self {m : Type*} [Fintype m] (u : m → ℂ) :
    (star u ⬝ᵥ u).re = ∑ i, ‖u i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem re_dotProduct_star_self {m : Type*} [Fintype m] (u : m → ℂ) :
    (u ⬝ᵥ star u).re = ∑ i, ‖u i‖ ^ 2 := by
  rw [dotProduct_comm, re_star_dotProduct_self]

private theorem re_form_sum_vecMulVec {ι p : Type*} [Fintype ι] [Fintype p] (w : ι → p → ℂ)
    (a : p → ℂ) :
    (star a ⬝ᵥ ((∑ k, Matrix.vecMulVec (w k) (star (w k))) *ᵥ a)).re =
      ∑ k, ‖star a ⬝ᵥ w k‖ ^ 2 := by
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
  have : star (w k) ⬝ᵥ a = star (star a ⬝ᵥ w k) := by
    simp [dotProduct, mul_comm]
  rw [this, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem re_trace_sum_vecMulVec {ι p : Type*} [Fintype ι] [Fintype p] (w : ι → p → ℂ) :
    (∑ k, Matrix.vecMulVec (w k) (star (w k))).trace.re = ∑ k, ∑ i, ‖w k i‖ ^ 2 := by
  simp only [Matrix.trace_sum, Matrix.trace_vecMulVec, Complex.re_sum, re_dotProduct_star_self]

open scoped ComplexOrder in
/-- The trace norm of `∑ₖ uₖ vₖ†` is at most `√(∑ₖ ‖uₖ‖²) √(∑ₖ ‖vₖ‖²)`. -/
private theorem traceNorm_le_of_eq_sum {m n ι : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype ι] {N : Matrix m n ℂ} (u : ι → m → ℂ) (v : ι → n → ℂ)
    (h : N = ∑ k, Matrix.vecMulVec (u k) (star (v k))) :
    traceNorm N ≤ √(∑ k, ∑ i, ‖u k i‖ ^ 2) * √(∑ k, ∑ j, ‖v k j‖ ^ 2) := by
  classical
  have hP : (∑ k, Matrix.vecMulVec (u k) (star (u k))).PosSemidef :=
    Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_vecMulVec_self_star _
  have hQ : (∑ k, Matrix.vecMulVec (v k) (star (v k))).PosSemidef :=
    Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_vecMulVec_self_star _
  unfold traceNorm
  rw [← re_trace_sum_vecMulVec u, ← re_trace_sum_vecMulVec v]
  refine MiscDefs.sum_sqrt_eigenvalues_le_of_forall N hP hQ fun a b => ?_
  rw [re_form_sum_vecMulVec u a, re_form_sum_vecMulVec v b]
  have hNab : star a ⬝ᵥ (N *ᵥ b) = ∑ k, (star a ⬝ᵥ u k) * (star (v k) ⬝ᵥ b) := by
    rw [h, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  have hsb : ∀ k, ‖star (v k) ⬝ᵥ b‖ = ‖star b ⬝ᵥ v k‖ := fun k => by
    rw [← norm_star]
    congr 1
    simp [dotProduct, mul_comm]
  rw [hNab]
  calc ‖∑ k, (star a ⬝ᵥ u k) * (star (v k) ⬝ᵥ b)‖
      ≤ ∑ k, ‖star a ⬝ᵥ u k‖ * ‖star b ⬝ᵥ v k‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, hsb]
    _ = ∑ k, √(‖star a ⬝ᵥ u k‖ ^ 2) * √(‖star b ⬝ᵥ v k‖ ^ 2) := by
        simp only [Real.sqrt_sq (norm_nonneg _)]
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _ (fun k => by positivity) (fun k => by positivity)

/-- The balanced singular value decomposition `M = ∑ₖ xₖ yₖ†` with
`∑ₖ ‖xₖ‖² = ∑ₖ ‖yₖ‖² = ‖M‖₁`. -/
private theorem exists_traceNorm_decomposition {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℂ) :
    ∃ (x : n → m → ℂ) (y : n → n → ℂ), M = ∑ k, Matrix.vecMulVec (x k) (star (y k)) ∧
      ∑ k, ∑ i, ‖x k i‖ ^ 2 = traceNorm M ∧ ∑ k, ∑ j, ‖y k j‖ ^ 2 = traceNorm M := by
  obtain ⟨x, y, h, hx, hy⟩ := MiscDefs.exists_balanced_decomposition M
  refine ⟨x, y, h, ?_, ?_⟩
  · rw [traceNorm, ← hx]
    simp only [re_star_dotProduct_self]
  · rw [traceNorm, ← hy]
    simp only [re_star_dotProduct_self]

/-- `∑ᵢ ‖(B x)ᵢ‖² ≤ ‖B‖² ∑ᵢ ‖xᵢ‖²`. -/
theorem sum_norm_sq_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) (x : n → ℂ) :
    ∑ i, ‖(B *ᵥ x) i‖ ^ 2 ≤ ‖toOp B‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have h1 := EuclideanSpace.norm_sq_eq (toOp B (WithLp.toLp 2 x))
  have h2 := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x : H n)
  simp only [toOp_apply, WithLp.ofLp_toLp] at h1 h2
  rw [← h1, ← h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((toOp B).le_opNorm _) 2

/-- `‖B†‖ = ‖B‖`. -/
theorem norm_toOp_conjTranspose_ci1 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (B : Matrix m n ℂ) : ‖toOp Bᴴ‖ = ‖toOp B‖ := by
  rw [toOp_conjTranspose, LinearIsometryEquiv.norm_map]

/-- Relabelling rows and columns does not increase the trace norm. -/
theorem traceNorm_submatrix_le {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] [DecidableEq n] [DecidableEq n'] (M : Matrix m n ℂ) (e : m' ≃ m) (f : n' ≃ n) :
    traceNorm (M.submatrix e f) ≤ traceNorm M := by
  obtain ⟨x, y, hM, hx, hy⟩ := exists_traceNorm_decomposition M
  have hdec : M.submatrix e f = ∑ k,
      Matrix.vecMulVec (fun i => x k (e i)) (star fun j => y k (f j)) := by
    rw [hM]
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.sum_apply]
  have ht := traceNorm_nonneg M
  calc traceNorm (M.submatrix e f) ≤ _ := traceNorm_le_of_eq_sum _ _ hdec
    _ = traceNorm M := by
        have h1 : ∀ k, ∑ i, ‖x k (e i)‖ ^ 2 = ∑ i, ‖x k i‖ ^ 2 := fun k =>
          Equiv.sum_comp e (fun i => ‖x k i‖ ^ 2)
        have h2 : ∀ k, ∑ j, ‖y k (f j)‖ ^ 2 = ∑ j, ‖y k j‖ ^ 2 := fun k =>
          Equiv.sum_comp f (fun j => ‖y k j‖ ^ 2)
        simp only [h1, h2]
        rw [hx, hy, Real.mul_self_sqrt ht]

/-- The triangle inequality for the trace norm. -/
theorem traceNorm_add_le_ci1 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M N : Matrix m n ℂ) : traceNorm (M + N) ≤ traceNorm M + traceNorm N := by
  obtain ⟨x, y, hM, hx, hy⟩ := exists_traceNorm_decomposition M
  obtain ⟨x', y', hN, hx', hy'⟩ := exists_traceNorm_decomposition N
  have hdec : M + N = ∑ k : n ⊕ n,
      Matrix.vecMulVec (Sum.elim x x' k) (star (Sum.elim y y' k)) := by
    rw [Fintype.sum_sum_type, hM, hN]
    simp
  have h1 := traceNorm_nonneg M
  have h2 := traceNorm_nonneg N
  calc traceNorm (M + N) ≤ _ := traceNorm_le_of_eq_sum _ _ hdec
    _ = traceNorm M + traceNorm N := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hx, hy, hx', hy', Real.mul_self_sqrt (add_nonneg h1 h2)]

/-- `((B ⊗ I) v)(y, r) = (B v(·, r))(y)`. -/
theorem kronecker_one_mulVec_apply {m n R' : Type*} [Fintype n] [Fintype R']
    [DecidableEq R'] (B : Matrix m n ℂ) (v : n × R' → ℂ) (y : m) (r : R') :
    ((B ⊗ₖ (1 : Matrix R' R' ℂ)) *ᵥ v) (y, r) = (B *ᵥ fun x => v (x, r)) y := by
  simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]

/-- `(B₁ - B₂) ⊗ I = B₁ ⊗ I - B₂ ⊗ I`. -/
theorem sub_kronecker_one {m n R' : Type*} [DecidableEq R'] (B₁ B₂ : Matrix m n ℂ) :
    (B₁ - B₂) ⊗ₖ (1 : Matrix R' R' ℂ) =
      B₁ ⊗ₖ (1 : Matrix R' R' ℂ) - B₂ ⊗ₖ (1 : Matrix R' R' ℂ) := by
  ext p q
  simp [Matrix.kroneckerMap_apply, sub_mul]

/-! ### The ampliation `Φ ⊗ I_R` -/

theorem ampliation_comp_ci1 {X₁ X₂ X₃ R' : Type*} [Fintype X₁] [Fintype X₂] [Fintype X₃]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq X₃] [Fintype R'] [DecidableEq R']
    (Φ : Matrix X₂ X₂ ℂ →ₗ[ℂ] Matrix X₃ X₃ ℂ) (Ψ : Matrix X₁ X₁ ℂ →ₗ[ℂ] Matrix X₂ X₂ ℂ)
    (M : Matrix (X₁ × R') (X₁ × R') ℂ) :
    ampliation (Φ ∘ₗ Ψ) R' M = ampliation Φ R' (ampliation Ψ R' M) :=
  rfl

private theorem ampliation_add {X₁ X₂ R' : Type*} [Fintype X₁] [Fintype X₂]
    [DecidableEq X₁] [DecidableEq X₂] [Fintype R'] [DecidableEq R']
    (Φ Ψ : Matrix X₁ X₁ ℂ →ₗ[ℂ] Matrix X₂ X₂ ℂ) (M : Matrix (X₁ × R') (X₁ × R') ℂ) :
    ampliation (Φ + Ψ) R' M = ampliation Φ R' M + ampliation Ψ R' M :=
  rfl

theorem ampliation_sub_ci1 {X₁ X₂ R' : Type*} [Fintype X₁] [Fintype X₂]
    [DecidableEq X₁] [DecidableEq X₂] [Fintype R'] [DecidableEq R']
    (Φ Ψ : Matrix X₁ X₁ ℂ →ₗ[ℂ] Matrix X₂ X₂ ℂ) (M : Matrix (X₁ × R') (X₁ × R') ℂ) :
    ampliation (Φ - Ψ) R' M = ampliation Φ R' M - ampliation Ψ R' M :=
  rfl

/-- `(B (·) B† ⊗ I_R)(M) = (B ⊗ I) M (B ⊗ I)†`. -/
theorem ampliation_conjMap_ci1 {X₁ X₂ R' : Type*} [Fintype X₁] [Fintype X₂]
    [DecidableEq X₁] [DecidableEq X₂] [Fintype R'] [DecidableEq R'] (B : Matrix X₂ X₁ ℂ)
    (M : Matrix (X₁ × R') (X₁ × R') ℂ) :
    ampliation (conjMap B) R' M =
      (B ⊗ₖ (1 : Matrix R' R' ℂ)) * M * (B ⊗ₖ (1 : Matrix R' R' ℂ))ᴴ := by
  ext ⟨y, r⟩ ⟨y', r'⟩
  simp [ampliation, conjMap, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply, apply_ite (starRingEnd ℂ), mul_ite]

/-- `(Tr_a ⊗ I_R)(N) = Tr_a(N)` after regrouping `(A × X) × R` as `A × (X × R)`. -/
theorem ampliation_partialTraceLeft {A' X₁ R' : Type*} [Fintype A'] [Fintype X₁]
    [DecidableEq A'] [DecidableEq X₁] [Fintype R'] [DecidableEq R']
    (N : Matrix ((A' × X₁) × R') ((A' × X₁) × R') ℂ) :
    ampliation (partialTraceLeft (A := A') (X := X₁)) R' N =
      partialTraceLeft (N.submatrix (Equiv.prodAssoc A' X₁ R').symm
        (Equiv.prodAssoc A' X₁ R').symm) :=
  rfl

/-- The regrouping `(X × R) × W ≃ (X × W) × R`. -/
def swapRefWorkspace (X₁ W' R' : Type*) : (X₁ × R') × W' ≃ (X₁ × W') × R' where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(Tr_W ⊗ I_R)(N) = Tr_W(N)` after regrouping `(X × W) × R` as `(X × R) × W`. -/
theorem ampliation_partialTraceRight {X₁ W' R' : Type*} [Fintype X₁] [Fintype W']
    [DecidableEq X₁] [DecidableEq W'] [Fintype R'] [DecidableEq R']
    (N : Matrix ((X₁ × W') × R') ((X₁ × W') × R') ℂ) :
    ampliation (partialTraceRight (X := X₁) (W := W')) R' N =
      partialTraceRight (N.submatrix (swapRefWorkspace X₁ W' R') (swapRefWorkspace X₁ W' R')) :=
  rfl

/-! ### Algebra of the bounds `DiamondNormLE` -/

theorem DiamondNormLE.mono {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂] [DecidableEq X₁]
    [DecidableEq X₂] {Φ : Matrix X₁ X₁ ℂ →ₗ[ℂ] Matrix X₂ X₂ ℂ} {c d : ℝ} (h : DiamondNormLE Φ c)
    (hcd : c ≤ d) : DiamondNormLE Φ d := fun R _ _ M =>
  (h R M).trans (mul_le_mul_of_nonneg_right hcd (traceNorm_nonneg M))

theorem DiamondNormLE.add {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂] [DecidableEq X₁]
    [DecidableEq X₂] {Φ Ψ : Matrix X₁ X₁ ℂ →ₗ[ℂ] Matrix X₂ X₂ ℂ} {c d : ℝ}
    (hΦ : DiamondNormLE Φ c) (hΨ : DiamondNormLE Ψ d) : DiamondNormLE (Φ + Ψ) (c + d) :=
  fun R _ _ M => by
    rw [ampliation_add, add_mul]
    exact (traceNorm_add_le_ci1 _ _).trans (add_le_add (hΦ R M) (hΨ R M))

theorem DiamondNormLE.comp {X₁ X₂ X₃ : Type*} [Fintype X₁] [Fintype X₂] [Fintype X₃]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq X₃]
    {Φ : Matrix X₂ X₂ ℂ →ₗ[ℂ] Matrix X₃ X₃ ℂ} {Ψ : Matrix X₁ X₁ ℂ →ₗ[ℂ] Matrix X₂ X₂ ℂ} {c d : ℝ}
    (hΦ : DiamondNormLE Φ c) (hc : 0 ≤ c) (hΨ : DiamondNormLE Ψ d) :
    DiamondNormLE (Φ ∘ₗ Ψ) (c * d) := fun R _ _ M => by
  rw [ampliation_comp_ci1, mul_assoc]
  exact (hΦ R _).trans (mul_le_mul_of_nonneg_left (hΨ R M) hc)

/-- `a b ≤ 1` for `0 ≤ b`, `a ≤ 1`, `b ≤ 1`. -/
theorem mul_le_one_of_le {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by rwa [one_mul])

/-- A matrix with `B† B = I` is an isometry. -/
theorem isIsometry_toOp_of_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {B : Matrix m n ℂ} (h : Bᴴ * B = 1) :
    IsIsometry (toOp B) := by
  unfold IsIsometry
  rw [← toOp_conjTranspose, ← toOp_mul, h, toOp_one]

/-- An isometry `V` satisfies `V† V = I` as a matrix. -/
theorem conjTranspose_mul_self_of_isIsometry {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {B : Matrix m n ℂ} (h : IsIsometry (toOp B)) :
    Bᴴ * B = 1 := by
  apply toOp.injective
  rw [toOp_mul, toOp_conjTranspose, toOp_one]
  exact h


/-! ### Stacked Kraus operators and their trace-norm estimates -/

/-- For the stacked Kraus operator, `K† K = ∑ₐ Kₐ† Kₐ`. -/
theorem stackedKraus_conjTranspose_mul' [Fintype Y] [Fintype A] (K : A → Matrix Y X ℂ) :
    (stackedKraus K)ᴴ * stackedKraus K = ∑ a, (K a)ᴴ * K a := by
  ext x x'
  simp [stackedKraus, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- Tracing out the label yields the Kraus map: `Ψ(M) = Tr_a (K M K†)`. -/
theorem krausMap_eq_partialTraceLeft_comp' [Fintype X] [Fintype A]
    (K : A → Matrix Y X ℂ) :
    krausMap K = partialTraceLeft (A := A) (X := Y) ∘ₗ conjMap (stackedKraus K) := by
  refine LinearMap.ext fun ρ => ?_
  ext y y'
  simp [krausMap, conjMap, partialTraceLeft, stackedKraus, Matrix.mul_apply, Matrix.sum_apply,
    LinearMap.sum_apply]

/-- Multiplication on each side bounds the trace norm: `‖A X B‖₁ ≤ ‖A‖ ‖X‖₁ ‖B‖`. -/
theorem traceNorm_mul_mul_le' [Fintype X] [Fintype Y] [Fintype Z] [Fintype R]
    [DecidableEq X] [DecidableEq Z] [DecidableEq R] (B₁ : Matrix Y X ℂ) (M : Matrix X Z ℂ)
    (B₂ : Matrix Z R ℂ) :
    traceNorm (B₁ * M * B₂) ≤ ‖toOp B₁‖ * traceNorm M * ‖toOp B₂‖ := by
  obtain ⟨x, y, hM, hx, hy⟩ := exists_traceNorm_decomposition M
  have hdec : B₁ * M * B₂ = ∑ k, Matrix.vecMulVec (B₁ *ᵥ x k) (star (B₂ᴴ *ᵥ y k)) := by
    rw [hM, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec,
      Matrix.conjTranspose_conjTranspose]
  have hu : ∑ k, ∑ i, ‖(B₁ *ᵥ x k) i‖ ^ 2 ≤ ‖toOp B₁‖ ^ 2 * traceNorm M := by
    rw [← hx, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => sum_norm_sq_mulVec_le B₁ (x k)
  have hv : ∑ k, ∑ i, ‖(B₂ᴴ *ᵥ y k) i‖ ^ 2 ≤ ‖toOp B₂‖ ^ 2 * traceNorm M := by
    rw [← hy, Finset.mul_sum, ← norm_toOp_conjTranspose_ci1 B₂]
    exact Finset.sum_le_sum fun k _ => sum_norm_sq_mulVec_le B₂ᴴ (y k)
  have ht := traceNorm_nonneg M
  calc traceNorm (B₁ * M * B₂)
      ≤ √(∑ k, ∑ i, ‖(B₁ *ᵥ x k) i‖ ^ 2) * √(∑ k, ∑ i, ‖(B₂ᴴ *ᵥ y k) i‖ ^ 2) :=
        traceNorm_le_of_eq_sum _ _ hdec
    _ ≤ √(‖toOp B₁‖ ^ 2 * traceNorm M) * √(‖toOp B₂‖ ^ 2 * traceNorm M) := by
        gcongr
    _ = ‖toOp B₁‖ * traceNorm M * ‖toOp B₂‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        have := Real.mul_self_sqrt ht
        linear_combination (‖toOp B₁‖ * ‖toOp B₂‖) * this

/-- The Hölder bound with given bounds on the outer factors. -/
theorem traceNorm_mul_mul_le_of_le {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [DecidableEq n] [DecidableEq p] [DecidableEq q] {B₁ : Matrix m n ℂ}
    (M : Matrix n p ℂ) {B₂ : Matrix p q ℂ} {a b : ℝ} (ha : ‖toOp B₁‖ ≤ a)
    (hb : ‖toOp B₂‖ ≤ b) : traceNorm (B₁ * M * B₂) ≤ a * traceNorm M * b :=
  (traceNorm_mul_mul_le' B₁ M B₂).trans (mul_le_mul (mul_le_mul_of_nonneg_right ha
    (traceNorm_nonneg M)) hb (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans ha)
      (traceNorm_nonneg M)))

/-! ### Duality between trace and operator norms -/

/-- The bound half of the duality, `|tr (B M)| ≤ ‖B‖ ‖M‖₁`: with the balanced decomposition
`M = ∑ₖ xₖ yₖ†`, `tr (B M) = ∑ₖ ⟨yₖ, B xₖ⟩`, then Cauchy-Schwarz and `‖B xₖ‖ ≤ ‖B‖ ‖xₖ‖`. -/
theorem norm_trace_mul_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (B : Matrix n m ℂ) (M : Matrix m n ℂ) :
    ‖(B * M).trace‖ ≤ ‖toOp B‖ * traceNorm M := by
  obtain ⟨x, y, hM, hx, hy⟩ := exists_traceNorm_decomposition M
  have htr : (B * M).trace = ∑ p : n × n, (B *ᵥ x p.1) p.2 * star (y p.1 p.2) := by
    rw [hM, Matrix.mul_sum, Matrix.trace_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
    rfl
  have hu : ∑ p : n × n, ‖(B *ᵥ x p.1) p.2‖ ^ 2 ≤ ‖toOp B‖ ^ 2 * traceNorm M := by
    rw [Fintype.sum_prod_type, ← hx, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => sum_norm_sq_mulVec_le B (x k)
  have hv : ∑ p : n × n, ‖y p.1 p.2‖ ^ 2 = traceNorm M := by
    rw [Fintype.sum_prod_type, hy]
  have ht := traceNorm_nonneg M
  rw [htr]
  calc ‖∑ p : n × n, (B *ᵥ x p.1) p.2 * star (y p.1 p.2)‖
      ≤ ∑ p : n × n, √(‖(B *ᵥ x p.1) p.2‖ ^ 2) * √(‖y p.1 p.2‖ ^ 2) := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [norm_mul, norm_star, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ ≤ √(∑ p : n × n, ‖(B *ᵥ x p.1) p.2‖ ^ 2) * √(∑ p : n × n, ‖y p.1 p.2‖ ^ 2) :=
        Real.sum_sqrt_mul_sqrt_le _ (fun p => by positivity) (fun p => by positivity)
    _ ≤ √(‖toOp B‖ ^ 2 * traceNorm M) * √(traceNorm M) := by
        rw [hv]
        gcongr
    _ = ‖toOp B‖ * traceNorm M := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), mul_assoc,
          Real.mul_self_sqrt ht]

end LinearQuerySynthesis.Channels

end
