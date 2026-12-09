/-
Copyright (c) 2026 The LinearQuerySynthesis authors (adapted from OracleSynthesis). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The LinearQuerySynthesis authors (adapted from OracleSynthesis)
-/
/- Finite-dimensional channel analysis. -/

import LinearQuerySynthesis.Channels.Defs
import LinearQuerySynthesis.Channels.TraceNorm
import LinearQuerySynthesis.Channels.TraceDuality
import LinearQuerySynthesis.Channels.Diamond1

/-! # Partial trace, Kraus-map estimates and the compressed block

Trace/operator-norm duality proves contractivity of either partial trace. Applied to a stacked Kraus representation, this gives a diamond-norm bound for the channel and its individual branches. -/

noncomputable section

open scoped Matrix Kronecker

namespace LinearQuerySynthesis.Channels

variable {X Y Z A D W R : Type*}

/-- The attainment half of the duality: `‖N‖₁ ≤ c` as soon as `|tr (B N)| ≤ c` for every `B` with
`‖B‖ ≤ 1`, since `‖N‖₁ = tr (B N)` at the polar partial isometry `B` of `N`. -/
private theorem traceNorm_le_of_forall_norm_trace_mul_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (N : Matrix m n ℂ) (c : ℝ)
    (h : ∀ B : Matrix n m ℂ, ‖toOp B‖ ≤ 1 → ‖(B * N).trace‖ ≤ c) : traceNorm N ≤ c := by
  obtain ⟨B, hB, htr⟩ := ChannelsIsometriesClaims1.exists_norm_le_one_trace_mul_eq N
  have h1 := h B hB
  have h2 : (B * N).trace = (traceNorm N : ℂ) := htr
  rwa [h2, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg N)] at h1

/-- `((I ⊗ B) v)(r, y) = (B v(r, ·))(y)`. -/
private theorem one_kronecker_mulVec_apply {m n R' : Type*} [Fintype n] [Fintype R']
    [DecidableEq R'] (B : Matrix m n ℂ) (v : R' × n → ℂ) (r : R') (y : m) :
    (((1 : Matrix R' R' ℂ) ⊗ₖ B) *ᵥ v) (r, y) = (B *ᵥ fun x => v (r, x)) y := by
  simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]

/-- The adjoint of the first-factor partial trace is operator-norm contractive: `‖I_a ⊗ B‖ ≤ ‖B‖`. -/
private theorem norm_toOp_one_kronecker_le {m n R' : Type*} [Fintype m] [Fintype n] [Fintype R']
    [DecidableEq n] [DecidableEq R'] (B : Matrix m n ℂ) :
    ‖toOp ((1 : Matrix R' R' ℂ) ⊗ₖ B)‖ ≤ ‖toOp B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, toOp_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  simp only [one_kronecker_mulVec_apply]
  exact sum_norm_sq_mulVec_le B (fun x => (WithLp.ofLp v) (r, x))

/-- The trace adjoint of the first-factor partial trace tensors the test operator by the identity on the left. -/
private theorem trace_mul_partialTraceLeft {X₁ A' : Type*} [Fintype X₁] [Fintype A']
    [DecidableEq A'] (B : Matrix X₁ X₁ ℂ) (M : Matrix (A' × X₁) (A' × X₁) ℂ) :
    (B * partialTraceLeft M).trace = (((1 : Matrix A' A' ℂ) ⊗ₖ B) * M).trace := by
  simp [Matrix.trace, Matrix.mul_apply, partialTraceLeft, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- The trace adjoint of the second-factor partial trace tensors the test operator by the identity on the right. -/
private theorem trace_mul_partialTraceRight {X₁ W' : Type*} [Fintype X₁] [Fintype W']
    [DecidableEq W'] (B : Matrix X₁ X₁ ℂ) (M : Matrix (X₁ × W') (X₁ × W') ℂ) :
    (B * partialTraceRight M).trace = ((B ⊗ₖ (1 : Matrix W' W' ℂ)) * M).trace := by
  simp [Matrix.trace, Matrix.mul_apply, partialTraceRight, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- The first-factor partial trace is trace-norm contractive by trace/operator-norm duality. -/
private theorem traceNorm_partialTraceLeft_le' [Fintype X] [Fintype A] [DecidableEq X]
    [DecidableEq A] (M : Matrix (A × X) (A × X) ℂ) :
    traceNorm (partialTraceLeft M) ≤ traceNorm M := by
  refine traceNorm_le_of_forall_norm_trace_mul_le _ _ fun B hB => ?_
  rw [trace_mul_partialTraceLeft]
  calc _ ≤ ‖toOp ((1 : Matrix A A ℂ) ⊗ₖ B)‖ * traceNorm M := norm_trace_mul_le _ _
    _ ≤ 1 * traceNorm M :=
        mul_le_mul_of_nonneg_right ((norm_toOp_one_kronecker_le B).trans hB) (traceNorm_nonneg M)
    _ = traceNorm M := one_mul _

/-- Tensoring with an identity is operator-norm contractive: `‖K ⊗ I_R‖ ≤ ‖K‖`. -/
private theorem norm_toOp_kronecker_one_le' [Fintype X] [Fintype Y] [Fintype R] [DecidableEq X]
    [DecidableEq R] (B : Matrix Y X ℂ) :
    ‖toOp (B ⊗ₖ (1 : Matrix R R ℂ))‖ ≤ ‖toOp B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, toOp_apply]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  simp only [kronecker_one_mulVec_apply]
  exact sum_norm_sq_mulVec_le B (fun x => (WithLp.ofLp v) (x, r))

/-- The ampliation of `M ↦ B M B†` has trace-norm bound `‖B‖²`. -/
private theorem diamondNormLE_conjMap {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂] [DecidableEq X₁]
    [DecidableEq X₂] (B : Matrix X₂ X₁ ℂ) : DiamondNormLE (conjMap B) (‖toOp B‖ ^ 2) :=
  fun R _ _ M => by
    rw [ampliation_conjMap_ci1]
    have h1 := norm_toOp_kronecker_one_le' (R := R) B
    have h2 : ‖toOp (B ⊗ₖ (1 : Matrix R R ℂ))ᴴ‖ ≤ ‖toOp B‖ := by
      rw [norm_toOp_conjTranspose_ci1]
      exact h1
    calc _ ≤ ‖toOp B‖ * traceNorm M * ‖toOp B‖ := traceNorm_mul_mul_le_of_le M h1 h2
      _ = _ := by ring

/-- The ampliation of the Kraus map has trace-norm bound `‖K‖²` for the stacked Kraus operator `K`. -/
private theorem diamondNormLE_krausMap_stackedKraus' [Fintype X] [Fintype Y] [Fintype A]
    [DecidableEq X] [DecidableEq Y] (K : A → Matrix Y X ℂ) :
    DiamondNormLE (krausMap K) (‖toOp (stackedKraus K)‖ ^ 2) := by
  classical
  intro R _ _ M
  rw [krausMap_eq_partialTraceLeft_comp', ampliation_comp_ci1, ampliation_partialTraceLeft]
  calc _ ≤ traceNorm ((ampliation (conjMap (stackedKraus K)) R M).submatrix
          (Equiv.prodAssoc A Y R).symm (Equiv.prodAssoc A Y R).symm) :=
        traceNorm_partialTraceLeft_le' _
    _ ≤ traceNorm (ampliation (conjMap (stackedKraus K)) R M) := traceNorm_submatrix_le _ _ _
    _ ≤ _ := diamondNormLE_conjMap _ R M

/-- The squared norm of the stacked operator equals the norm of the sum of its Kraus Gram operators. -/
private theorem diamondNormLE_krausMap' [Fintype X] [Fintype Y] [Fintype A] [DecidableEq X]
    [DecidableEq Y] (K : A → Matrix Y X ℂ) :
    DiamondNormLE (krausMap K) ‖toOp (∑ a, (K a)ᴴ * K a)‖ := by
  classical
  have h := diamondNormLE_krausMap_stackedKraus' K
  have hn : ‖toOp (stackedKraus K)‖ ^ 2 = ‖toOp (∑ a, (K a)ᴴ * K a)‖ := by
    rw [← stackedKraus_conjTranspose_mul', toOp_mul, toOp_conjTranspose,
      ContinuousLinearMap.norm_adjoint_comp_self, sq]
  rwa [hn] at h

/-! ### Diamond-norm bound for a Kraus map -/

/-- For a finite Kraus family, the full diamond norm of `M ↦ ∑ₐ Kₐ M Kₐ†` is at most `‖∑ₐ Kₐ† Kₐ‖`. -/
theorem diamondNormLE_krausMap [Fintype X] [Fintype Y] [Fintype A] [DecidableEq X]
    [DecidableEq Y] (K : A → Matrix Y X ℂ) :
    DiamondNormLE (krausMap K) ‖toOp (∑ a, (K a)ᴴ * K a)‖ := by
  -- Combine the Gram identity for the stacked operator, the bound by
  -- `‖K‖²` uniformly in the reference system (`diamondNormLE_krausMap_stackedKraus`), and the
  -- C*-identity `‖K‖² = ‖K† K‖`.
  exact diamondNormLE_krausMap' K

/-- The Gram operator of the stacked Kraus operator is the sum of the individual Gram operators. -/
theorem stackedKraus_conjTranspose_mul [Fintype Y] [Fintype A] (K : A → Matrix Y X ℂ) :
    (stackedKraus K)ᴴ * stackedKraus K = ∑ a, (K a)ᴴ * K a := by
  exact stackedKraus_conjTranspose_mul' K

/-- The Kraus map is the first-factor partial trace of the stacked-operator conjugation. -/
theorem krausMap_eq_partialTraceLeft_comp [Fintype X] [Fintype A] (K : A → Matrix Y X ℂ) :
    krausMap K = partialTraceLeft (A := A) (X := Y) ∘ₗ conjMap (stackedKraus K) := by
  exact krausMap_eq_partialTraceLeft_comp' K

/-- The inequality `‖A M B‖₁ ≤ ‖A‖ ‖M‖₁ ‖B‖` for rectangular matrices. -/
theorem traceNorm_mul_mul_le [Fintype X] [Fintype Y] [Fintype Z] [Fintype R]
    [DecidableEq X] [DecidableEq Z] [DecidableEq R] (B₁ : Matrix Y X ℂ) (M : Matrix X Z ℂ)
    (B₂ : Matrix Z R ℂ) :
    traceNorm (B₁ * M * B₂) ≤ ‖toOp B₁‖ * traceNorm M * ‖toOp B₂‖ := by
  exact traceNorm_mul_mul_le' B₁ M B₂

/-- The first-factor partial trace is trace-norm contractive, including on non-Hermitian matrices. -/
theorem traceNorm_partialTraceLeft_le [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]
    (M : Matrix (A × X) (A × X) ℂ) :
    traceNorm (partialTraceLeft M) ≤ traceNorm M := by
  exact traceNorm_partialTraceLeft_le' M

/-- The second-factor partial trace is trace-norm contractive, including on non-Hermitian matrices. -/
theorem traceNorm_partialTraceRight_le [Fintype X] [Fintype W] [DecidableEq X] [DecidableEq W]
    (M : Matrix (X × W) (X × W) ℂ) :
    traceNorm (partialTraceRight M) ≤ traceNorm M := by
  -- For every operator-norm contraction `B`, move it through the partial trace by duality,
  -- and the trace norm of `Tr_W M` is attained at such a `B`.
  refine traceNorm_le_of_forall_norm_trace_mul_le _ _ fun B hB => ?_
  rw [trace_mul_partialTraceRight]
  calc _ ≤ ‖toOp (B ⊗ₖ (1 : Matrix W W ℂ))‖ * traceNorm M := norm_trace_mul_le _ _
    _ ≤ 1 * traceNorm M :=
        mul_le_mul_of_nonneg_right ((norm_toOp_kronecker_one_le' B).trans hB) (traceNorm_nonneg M)
    _ = traceNorm M := one_mul _

/-- Tensoring with a reference identity does not increase the operator norm. -/
theorem norm_toOp_kronecker_one_le [Fintype X] [Fintype Y] [Fintype R] [DecidableEq X]
    [DecidableEq R] (B : Matrix Y X ℂ) :
    ‖toOp (B ⊗ₖ (1 : Matrix R R ℂ))‖ ≤ ‖toOp B‖ := by
  exact norm_toOp_kronecker_one_le' B

/-- The squared norm of the stacked Kraus operator bounds the ampliated Kraus map uniformly over finite references. -/
theorem diamondNormLE_krausMap_stackedKraus [Fintype X] [Fintype Y] [Fintype A] [DecidableEq X]
    [DecidableEq Y] (K : A → Matrix Y X ℂ) :
    DiamondNormLE (krausMap K) (‖toOp (stackedKraus K)‖ ^ 2) := by
  exact diamondNormLE_krausMap_stackedKraus' K

/-! ### Channel error from a distinguished workspace branch -/

/-- The Kraus operator for workspace outcome `w` is `(I ⊗ ⟨w|) V`. -/
def workspaceKraus (V : Matrix (D × W) X ℂ) (w : W) : Matrix D X ℂ :=
  Matrix.of fun d x => V (d, w) x

/-- The workspace Kraus operator is the inclusion of the fixed workspace state, adjointed and composed with `V`. -/
theorem toOp_workspaceKraus [Fintype X] [Fintype D] [Fintype W] [DecidableEq X] [DecidableEq D]
    [DecidableEq W] (V : Matrix (D × W) X ℂ) (w : W) :
    toOp (workspaceKraus V w) =
      ContinuousLinearMap.adjoint (Port.ancilla (X := D) w).toMap ∘L toOp V := by
  have h : workspaceKraus V w = (embeddingMatrix (⟨fun d => (d, w),
      fun _ _ h => (Prod.ext_iff.mp h).1⟩ : D ↪ D × W))ᴴ * V := by
    ext d x
    simp [workspaceKraus, embeddingMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rfl
  rw [h, toOp_mul, toOp_conjTranspose]
  rfl

/-- Discarding the workspace gives the Kraus map of the operators indexed by its basis states. -/
theorem discardChannel_eq_krausMap [Fintype X] [Fintype W] (V : Matrix (D × W) X ℂ) :
    discardChannel V = krausMap (workspaceKraus V) := by
  refine LinearMap.ext fun ρ => ?_
  ext d d'
  simp [discardChannel, krausMap, conjMap, partialTraceRight, workspaceKraus, Matrix.mul_apply,
    Matrix.sum_apply, LinearMap.sum_apply]

/-- The isometry identity gives `∑_{w ≠ w₀} K_w† K_w = I - K_{w₀}† K_{w₀}`. -/
theorem sum_workspaceKraus_erase_eq [Fintype X] [Fintype D] [Fintype W] [DecidableEq X]
    [DecidableEq W] (V : Matrix (D × W) X ℂ) (hV : IsIsometry (toOp V))
    (w₀ : W) :
    ∑ w ∈ Finset.univ.erase w₀, (workspaceKraus V w)ᴴ * workspaceKraus V w =
      1 - (workspaceKraus V w₀)ᴴ * workspaceKraus V w₀ := by
  classical
  have hVV := conjTranspose_mul_self_of_isIsometry hV
  have hsum : ∑ w, (workspaceKraus V w)ᴴ * workspaceKraus V w = Vᴴ * V := by
    ext x x'
    simp only [workspaceKraus, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hVV, ← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)] at hsum
  exact eq_sub_of_add_eq' hsum

/-- Difference of conjugations: `A M A† - U M U† = (A - U) M A† + U M (A† - U†)`. -/
theorem conj_sub_conj_eq [Fintype X] (B₁ B₂ : Matrix Y X ℂ) (M : Matrix X X ℂ) :
    B₁ * M * B₁ᴴ - B₂ * M * B₂ᴴ = (B₁ - B₂) * M * B₁ᴴ + B₂ * M * (B₁ᴴ - B₂ᴴ) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- The difference of the conjugation maps for two contractions within `α` has ampliated trace-norm bound `2α`. -/
theorem diamondNormLE_conjMap_sub_conjMap_of_le {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    [DecidableEq X₁] [DecidableEq X₂] (B₁ B₂ : Matrix X₂ X₁ ℂ) (h₁ : ‖toOp B₁‖ ≤ 1)
    (h₂ : ‖toOp B₂‖ ≤ 1) {α : ℝ} (hα : ‖toOp (B₁ - B₂)‖ ≤ α) :
    DiamondNormLE (conjMap B₁ - conjMap B₂) (2 * α) := fun R _ _ M => by
  rw [ampliation_sub_ci1, ampliation_conjMap_ci1, ampliation_conjMap_ci1, conj_sub_conj_eq,
    ← Matrix.conjTranspose_sub, ← sub_kronecker_one]
  have hE : ‖toOp ((B₁ - B₂) ⊗ₖ (1 : Matrix R R ℂ))‖ ≤ α :=
    (norm_toOp_kronecker_one_le _).trans hα
  have hEH : ‖toOp ((B₁ - B₂) ⊗ₖ (1 : Matrix R R ℂ))ᴴ‖ ≤ α := by
    rw [norm_toOp_conjTranspose_ci1]
    exact hE
  have hA : ‖toOp (B₁ ⊗ₖ (1 : Matrix R R ℂ))ᴴ‖ ≤ 1 := by
    rw [norm_toOp_conjTranspose_ci1]
    exact (norm_toOp_kronecker_one_le _).trans h₁
  have hU : ‖toOp (B₂ ⊗ₖ (1 : Matrix R R ℂ))‖ ≤ 1 := (norm_toOp_kronecker_one_le _).trans h₂
  calc _ ≤ _ := traceNorm_add_le_ci1 _ _
    _ ≤ α * traceNorm M * 1 + 1 * traceNorm M * α :=
        add_le_add (traceNorm_mul_mul_le_of_le M hE hA) (traceNorm_mul_mul_le_of_le M hU hEH)
    _ = 2 * α * traceNorm M := by ring

/-- A contraction within `α` of a unitary gives a good-branch contribution at most `2α`, uniformly over reference systems. -/
theorem diamondNormLE_conjMap_sub_conjMap [Fintype X] [DecidableEq X] (Ablk : Matrix X X ℂ)
    (hA : ‖toOp Ablk‖ ≤ 1)
    (U : Matrix.unitaryGroup X ℂ) {α : ℝ} (hα : ‖toOp Ablk - toOp (U : Matrix X X ℂ)‖ ≤ α) :
    DiamondNormLE (conjMap Ablk - conjMap (U : Matrix X X ℂ)) (2 * α) := by
  have hU : (U : Matrix X X ℂ)ᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact U.2.1
  refine diamondNormLE_conjMap_sub_conjMap_of_le Ablk U hA
    (isIsometry_toOp_of_conjTranspose_mul_self hU).norm_le_one ?_
  rwa [map_sub]

/-- For a contraction within `α` of an isometry, `‖I - A† A‖ ≤ 2α`. -/
private theorem norm_toOp_one_sub_conjTranspose_mul_self_le {X₁ : Type*} [Fintype X₁]
    [DecidableEq X₁] (A' U' : Matrix X₁ X₁ ℂ) (hU : U'ᴴ * U' = 1) (hA : ‖toOp A'‖ ≤ 1) {α : ℝ}
    (hα : ‖toOp A' - toOp U'‖ ≤ α) : ‖toOp (1 - A'ᴴ * A')‖ ≤ 2 * α := by
  have hUn : ‖toOp U'‖ ≤ 1 := (isIsometry_toOp_of_conjTranspose_mul_self hU).norm_le_one
  have hsplit : (1 : Matrix X₁ X₁ ℂ) - A'ᴴ * A' = U'ᴴ * (U' - A') + (U' - A')ᴴ * A' := by
    rw [← hU, Matrix.mul_sub, Matrix.conjTranspose_sub, Matrix.sub_mul]
    abel
  have hUA : ‖toOp (U' - A')‖ ≤ α := by
    rw [map_sub, norm_sub_rev]
    exact hα
  have hα0 : 0 ≤ α := (norm_nonneg _).trans hUA
  rw [hsplit, map_add, toOp_mul, toOp_mul]
  have e1 := mul_le_mul hUn hUA (norm_nonneg _) zero_le_one
  have e2 := mul_le_mul hUA hA (norm_nonneg _) hα0
  calc _ ≤ ‖toOp U'ᴴ‖ * ‖toOp (U' - A')‖ + ‖toOp (U' - A')ᴴ‖ * ‖toOp A'‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ = ‖toOp U'‖ * ‖toOp (U' - A')‖ + ‖toOp (U' - A')‖ * ‖toOp A'‖ := by
        rw [norm_toOp_conjTranspose_ci1, norm_toOp_conjTranspose_ci1]
    _ ≤ 2 * α := by linarith

/-- Combine the good-branch bound with the residual Gram estimate for the other Kraus operators. -/
theorem diamondNormLE_krausMap_sub_conjMap_of_erase {X₁ A' : Type*} [Fintype X₁]
    [DecidableEq X₁] [Fintype A'] [DecidableEq A'] (K : A' → Matrix X₁ X₁ ℂ) (a₀ : A')
    (U : Matrix.unitaryGroup X₁ ℂ) {α : ℝ}
    (hrest : ∑ a ∈ Finset.univ.erase a₀, (K a)ᴴ * K a = 1 - (K a₀)ᴴ * K a₀)
    (hA : ‖toOp (K a₀)‖ ≤ 1) (hα : ‖toOp (K a₀) - toOp (U : Matrix X₁ X₁ ℂ)‖ ≤ α) :
    DiamondNormLE (krausMap K - conjMap (U : Matrix X₁ X₁ ℂ)) (4 * α) := by
  have hU : (U : Matrix X₁ X₁ ℂ)ᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact U.2.1
  have hsplit : krausMap K - conjMap (U : Matrix X₁ X₁ ℂ) =
      (conjMap (K a₀) - conjMap (U : Matrix X₁ X₁ ℂ)) +
        krausMap (fun a : (Finset.univ.erase a₀ : Finset A') => K a) := by
    unfold krausMap
    rw [Finset.sum_coe_sort (Finset.univ.erase a₀) (fun a => conjMap (K a)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    abel
  have hfail : DiamondNormLE (krausMap (fun a : (Finset.univ.erase a₀ : Finset A') => K a))
      (2 * α) := by
    refine (diamondNormLE_krausMap _).mono ?_
    rw [Finset.sum_coe_sort (Finset.univ.erase a₀) (fun a => (K a)ᴴ * K a), hrest]
    exact norm_toOp_one_sub_conjTranspose_mul_self_le _ _ hU hA hα
  rw [hsplit]
  exact ((diamondNormLE_conjMap_sub_conjMap _ hA U hα).add hfail).mono (le_of_eq (by ring))

end LinearQuerySynthesis.Channels

end
