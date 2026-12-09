import LinearQuerySynthesis.Channels.Diamond1
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Elementary Hilbert-Schmidt `2 → 2` to diamond-norm bound

This module proves that for any linear map `Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ`
on a finite-dimensional matrix algebra with Hilbert-Schmidt operator norm at
most `g ≥ 0`, its full diamond norm is at most `|X| * g`.

The proof is completely elementary and self-contained:
1. Polar factorization of any rectangular matrix `A : Matrix R X ℂ` into a
   contraction `V : Matrix R X ℂ` (`‖toOp V‖ ≤ 1`) and a square matrix
   `P : Matrix X X ℂ` with the same Frobenius norm.
2. Stability of the Hilbert-Schmidt `2 → 2` norm under ampliation by `X`.
3. Reduction of any rank-1 ampliation `(Φ ⊗ id_R)(u v†)` to `(Φ ⊗ id_X)(u' v'†)`
   via `1 ⊗ₖ V_A` and `(1 ⊗ₖ V_B)ᴴ`, followed by `‖N‖_1 ≤ |X| ‖N‖_HS`.
4. Summation over the balanced singular value decomposition of an arbitrary
   input `M : Matrix (X × R) (X × R) ℂ` via Cauchy-Schwarz.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Kronecker

noncomputable section
namespace LinearQuerySynthesis.RandomSubcubic.Published
open Matrix Channels

/-- Frobenius squared norm equals `(Mᴴ * M).trace.re`. -/
theorem re_trace_conjTranspose_mul_self {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) :
    (Mᴴ * M).trace.re = ∑ p : α × β, ‖M p.1 p.2‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- A matrix whose Frobenius squared norm vanishes is zero. -/
private theorem eq_zero_of_hs_sq_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix α β ℂ} (hM : ∑ p : α × β, ‖M p.1 p.2‖ ^ 2 = 0) : M = 0 := by
  ext r c
  have hle : ‖M r c‖ ^ 2 ≤ ∑ p : α × β, ‖M p.1 p.2‖ ^ 2 :=
    Finset.single_le_sum (f := fun p : α × β => ‖M p.1 p.2‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (r, c))
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (M r c)])

/-- Polar factorization of a rectangular matrix `A : Matrix R X ℂ` into a contraction
`V : Matrix R X ℂ` (`‖toOp V‖ ≤ 1`) and a square matrix `P : Matrix X X ℂ` with the same
Frobenius norm. -/
theorem exists_polar_factor {R X : Type*} [Fintype R] [Fintype X] [DecidableEq R] [DecidableEq X]
    (A : Matrix R X ℂ) :
    ∃ (V : Matrix R X ℂ) (P : Matrix X X ℂ),
      V * P = A ∧ ‖toOp V‖ ≤ 1 ∧
      ∑ p : X × X, ‖P p.1 p.2‖ ^ 2 = ∑ p : R × X, ‖A p.1 p.2‖ ^ 2 := by
  let H : Matrix X X ℂ := Aᴴ * A
  have hHh : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hHpsd : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let U : Matrix.unitaryGroup X ℂ := hHh.eigenvectorUnitary
  let lam : X → ℝ := hHh.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hHpsd.eigenvalues_nonneg
  have hspec : H = U.1 * Matrix.diagonal (fun i => (lam i : ℂ)) * U.1ᴴ := by
    have hs := hHh.spectral_theorem
    dsimp only [U, lam]
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal] using hs
  have hUU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.2
  have hUU' : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem U.2
  let Dsq : Matrix X X ℂ := Matrix.diagonal (fun i => (Real.sqrt (lam i) : ℂ))
  let Dinv : Matrix X X ℂ := Matrix.diagonal fun i =>
    if lam i = 0 then (0 : ℂ) else ((Real.sqrt (lam i))⁻¹ : ℂ)
  let Dker : Matrix X X ℂ := Matrix.diagonal fun i => if lam i = 0 then (1 : ℂ) else 0
  let Dsupp : Matrix X X ℂ := Matrix.diagonal fun i => if lam i = 0 then (0 : ℂ) else 1
  let P : Matrix X X ℂ := U.1 * Dsq * U.1ᴴ
  let V : Matrix R X ℂ := A * (U.1 * Dinv * U.1ᴴ)
  have hDsq_mul : Dsq * Dsq = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    dsimp only [Dsq]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam i)]
  have hDinv_Dsq : Dinv * Dsq + Dker = 1 := by
    dsimp only [Dinv, Dsq, Dker]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij hi
    · simp
    · have hsq : (Real.sqrt (lam i) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hlam i) (Ne.symm hi)))
      simp [inv_mul_cancel₀ hsq]
    · simp
  have hPH : Pᴴ * P = H := by
    have hDsq_h : Dsqᴴ = Dsq := by
      dsimp only [Dsq]
      rw [Matrix.diagonal_conjTranspose]
      congr 1; funext i; simp
    have hPherm : Pᴴ = P := by
      dsimp only [P]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hDsq_h, Matrix.mul_assoc]
    rw [hPherm, hspec]
    dsimp only [P]
    calc U.1 * Dsq * U.1ᴴ * (U.1 * Dsq * U.1ᴴ)
        = U.1 * Dsq * (U.1ᴴ * U.1) * Dsq * U.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = U.1 * (Dsq * Dsq) * U.1ᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U.1 * Matrix.diagonal (fun i => (lam i : ℂ)) * U.1ᴴ := by rw [hDsq_mul]
  have hVP : V * P = A := by
    let E : Matrix X X ℂ := U.1 * Dker * U.1ᴴ
    have hVPE : V * P + A * E = A := by
      dsimp only [V, P, E]
      calc A * (U.1 * Dinv * U.1ᴴ) * (U.1 * Dsq * U.1ᴴ) + A * (U.1 * Dker * U.1ᴴ)
          = A * (U.1 * (Dinv * Dsq) * U.1ᴴ) + A * (U.1 * Dker * U.1ᴴ) := by
            congr 1
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U.1ᴴ U.1, hUU, Matrix.one_mul]
        _ = A * (U.1 * (Dinv * Dsq + Dker) * U.1ᴴ) := by
            rw [← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add]
        _ = A := by rw [hDinv_Dsq, Matrix.mul_one, hUU', Matrix.mul_one]
    have hAE : A * E = 0 := by
      have hDker_h : Dkerᴴ = Dker := by
        dsimp only [Dker]
        rw [Matrix.diagonal_conjTranspose]
        congr 1; funext i; by_cases hi : lam i = 0 <;> simp [hi]
      have hEherm : Eᴴ = E := by
        dsimp only [E]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hDker_h, Matrix.mul_assoc]
      have hDker_zero : Dker * Matrix.diagonal (fun i => (lam i : ℂ)) * Dker = 0 := by
        dsimp only [Dker]
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
        congr 1; funext i; by_cases hi : lam i = 0 <;> simp [hi]
      have hgram : (A * E)ᴴ * (A * E) = 0 := by
        rw [Matrix.conjTranspose_mul, hEherm, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ,
          show Aᴴ * A = H from rfl, hspec]
        dsimp only [E]
        calc U.1 * Dker * U.1ᴴ * (U.1 * Matrix.diagonal (fun i => (lam i : ℂ)) * U.1ᴴ *
              (U.1 * Dker * U.1ᴴ))
            = U.1 * (Dker * Matrix.diagonal (fun i => (lam i : ℂ)) * Dker) * U.1ᴴ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc U.1ᴴ U.1, hUU, Matrix.one_mul,
                ← Matrix.mul_assoc U.1ᴴ U.1, hUU, Matrix.one_mul]
          _ = 0 := by rw [hDker_zero, Matrix.mul_zero, Matrix.zero_mul]
      have hf0 : ∑ p : R × X, ‖(A * E) p.1 p.2‖ ^ 2 = 0 := by
        rw [← re_trace_conjTranspose_mul_self, hgram]; simp
      exact eq_zero_of_hs_sq_eq_zero hf0
    rw [hAE, add_zero] at hVPE
    exact hVPE
  have hVn : ‖toOp V‖ ≤ 1 := by
    have hDinv_h : Dinvᴴ = Dinv := by
      dsimp only [Dinv]
      rw [Matrix.diagonal_conjTranspose]
      congr 1; funext i; by_cases hi : lam i = 0 <;> simp [hi]
    have hDinv_lam : Dinv * Matrix.diagonal (fun i => (lam i : ℂ)) * Dinv = Dsupp := by
      dsimp only [Dinv, Dsupp]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      by_cases hi : lam i = 0
      · simp [hi]
      · have hsq : (Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam i) : ℂ) = (lam i : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam i)]
        have hne : (Real.sqrt (lam i) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
            (lt_of_le_of_ne (hlam i) (Ne.symm hi)))
        simp only [ite_eq_right hi]
        rw [← hsq]; field_simp [hne]
    have hVgram : Vᴴ * V = U.1 * Dsupp * U.1ᴴ := by
      have hVh : Vᴴ = U.1 * Dinv * U.1ᴴ * Aᴴ := by
        simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDinv_h,
          Matrix.mul_assoc]
      rw [hVh]
      dsimp only [V]
      calc U.1 * Dinv * U.1ᴴ * Aᴴ * (A * (U.1 * Dinv * U.1ᴴ))
          = U.1 * Dinv * U.1ᴴ * (Aᴴ * A) * U.1 * Dinv * U.1ᴴ := by simp only [Matrix.mul_assoc]
        _ = U.1 * (Dinv * Matrix.diagonal (fun i => (lam i : ℂ)) * Dinv) * U.1ᴴ := by
            rw [show Aᴴ * A = H from rfl, hspec]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U.1ᴴ U.1, hUU, Matrix.one_mul,
              ← Matrix.mul_assoc U.1ᴴ U.1, hUU, Matrix.one_mul]
        _ = U.1 * Dsupp * U.1ᴴ := by rw [hDinv_lam]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    rw [one_mul]
    have hsq : ‖toOp V w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      -- Work directly with star y ⬝ᵥ Dsupp *ᵥ y where y = Uᴴ *ᵥ w
      let y : X → ℂ := U.1ᴴ *ᵥ w.ofLp
      have hVw : ‖toOp V w‖ ^ 2 = (star w.ofLp ⬝ᵥ ((Vᴴ * V) *ᵥ w.ofLp)).re := by
        rw [EuclideanSpace.norm_sq_eq]
        have hdot : star w.ofLp ⬝ᵥ ((Vᴴ * V) *ᵥ w.ofLp) =
            star (V *ᵥ w.ofLp) ⬝ᵥ (V *ᵥ w.ofLp) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
        rw [hdot, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [toOp_apply, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hy_eq : star w.ofLp ⬝ᵥ ((U.1 * Dsupp * U.1ᴴ) *ᵥ w.ofLp) =
          star y ⬝ᵥ (Dsupp *ᵥ y) := by
        dsimp only [y]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      have hy_norm : ∑ i : X, ‖y i‖ ^ 2 = ‖w‖ ^ 2 := by
        have h1 : star y ⬝ᵥ y = star w.ofLp ⬝ᵥ w.ofLp := by
          dsimp only [y]
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
        have hre := congrArg Complex.re h1
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hre
        convert hre using 1 <;>
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
      rw [hVw, hVgram, hy_eq, ← hy_norm]
      simp only [dotProduct, Pi.star_apply, Dsupp, Matrix.mulVec_diagonal, Complex.re_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : lam i = 0
      · simp [hi]
      · simp only [hi, ite_false, one_mul, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq, le_refl]
    nlinarith [norm_nonneg (toOp V w), norm_nonneg w]
  have hfrob : ∑ p : X × X, ‖P p.1 p.2‖ ^ 2 = ∑ p : R × X, ‖A p.1 p.2‖ ^ 2 := by
    rw [← re_trace_conjTranspose_mul_self P, ← re_trace_conjTranspose_mul_self A, hPH]
  exact ⟨V, P, hVP, hVn, hfrob⟩

/-- Operator norm of `1 ⊗ₖ V` is at most `‖toOp V‖`. -/
theorem norm_toOp_one_kronecker {X R₁ R₂ : Type*} [Fintype X] [Fintype R₁] [Fintype R₂]
    [DecidableEq X] [DecidableEq R₁] [DecidableEq R₂] (V : Matrix R₁ R₂ ℂ) :
    ‖toOp ((1 : Matrix X X ℂ) ⊗ₖ V)‖ ≤ ‖toOp V‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hsq : ‖toOp ((1 : Matrix X X ℂ) ⊗ₖ V) v‖ ^ 2 ≤ (‖toOp V‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hrow (r₁ : R₁) :
        (toOp ((1 : Matrix X X ℂ) ⊗ₖ V) v) (x, r₁) = (V *ᵥ fun r₂ => v (x, r₂)) r₁ := by
      simp only [toOp_apply, Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun r₂ _ => ?_
        simp [Matrix.kroneckerMap_apply]
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun r₂ _ => ?_
        simp [Matrix.kroneckerMap_apply, Ne.symm hx']
      · intro h; exact absurd (Finset.mem_univ x) h
    simp only [hrow]
    exact sum_norm_sq_mulVec_le V (fun r₂ => v (x, r₂))
  nlinarith [norm_nonneg (toOp ((1 : Matrix X X ℂ) ⊗ₖ V) v),
    mul_nonneg (norm_nonneg (toOp V)) (norm_nonneg v)]

/-- Trace norm is bounded by `√(card Y) * ‖N‖_HS`. -/
theorem traceNorm_le_sqrt_card_mul_hs {Y : Type*} [Fintype Y] [DecidableEq Y]
    (N : Matrix Y Y ℂ) :
    traceNorm N ≤ Real.sqrt (Fintype.card Y : ℝ) *
      Real.sqrt (∑ p : Y × Y, ‖N p.1 p.2‖ ^ 2) := by
  have hH := Matrix.isHermitian_conjTranspose_mul_self N
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self N
  have htr : ∑ i : Y, hH.eigenvalues i = ∑ p : Y × Y, ‖N p.1 p.2‖ ^ 2 := by
    have ht1 : (Nᴴ * N).trace = ∑ i : Y, (hH.eigenvalues i : ℂ) := hH.trace_eq_sum_eigenvalues
    have ht2 : (Nᴴ * N).trace.re = ∑ i : Y, hH.eigenvalues i := by
      rw [ht1, Complex.re_sum]; simp
    rw [← ht2, re_trace_conjTranspose_mul_self]
  unfold traceNorm
  have hcs := Real.sum_sqrt_mul_sqrt_le (s := Finset.univ)
    (f := fun _ : Y => (1 : ℝ)) (g := fun i : Y => hH.eigenvalues i)
    (fun _ => zero_le_one) (fun i => hpsd.eigenvalues_nonneg i)
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, htr] at hcs
  exact hcs

/-- Stability of the Hilbert-Schmidt `2 → 2` norm under ampliation by a finite reference space. -/
theorem ampliation_hs_le {X R : Type*} [Fintype X] [Fintype R] [DecidableEq X] [DecidableEq R]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) {g : ℝ}
    (hΦ : ∀ A : Matrix X X ℂ,
      ∑ p : X × X, ‖Φ A p.1 p.2‖ ^ 2 ≤ g ^ 2 * ∑ p : X × X, ‖A p.1 p.2‖ ^ 2)
    (K : Matrix (X × R) (X × R) ℂ) :
    ∑ p : (X × R) × (X × R), ‖ampliation Φ R K p.1 p.2‖ ^ 2 ≤
      g ^ 2 * ∑ p : (X × R) × (X × R), ‖K p.1 p.2‖ ^ 2 := by
  have hreidx (N : Matrix (X × R) (X × R) ℂ) :
      ∑ p : (X × R) × (X × R), ‖N p.1 p.2‖ ^ 2 =
        ∑ r₁ : R, ∑ r₂ : R, ∑ q : X × X, ‖N (q.1, r₁) (q.2, r₂)‖ ^ 2 := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    trans (∑ x₁ : X, ∑ r₂ : R, ∑ x₂ : X, ‖N (x₁, r₁) (x₂, r₂)‖ ^ 2)
    · refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hreidx, hreidx, Finset.mul_sum]
  refine Finset.sum_le_sum fun r₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r₂ _ => ?_
  let Kr : Matrix X X ℂ := K.submatrix (fun x => (x, r₁)) (fun x => (x, r₂))
  simpa only [ampliation, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Kr,
    Matrix.submatrix_apply] using hΦ Kr

/-- Factoring the ampliation on a rank-one matrix through `1 ⊗ₖ VA` and `(1 ⊗ₖ VB)ᴴ`. -/
theorem ampliation_vecMulVec_factor {X R : Type*} [Fintype X] [Fintype R]
    [DecidableEq X] [DecidableEq R]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)
    (u v : X × R → ℂ) (VA VB : Matrix R X ℂ) (PA PB : Matrix X X ℂ)
    (hVPA : VA * PA = fun r x => u (x, r))
    (hVPB : VB * PB = fun r x => v (x, r)) :
    ampliation Φ R (Matrix.vecMulVec u (star v)) =
      ((1 : Matrix X X ℂ) ⊗ₖ VA) *
        ampliation Φ X (Matrix.vecMulVec (fun p : X × X => PA p.2 p.1)
          (star fun p : X × X => PB p.2 p.1)) *
        ((1 : Matrix X X ℂ) ⊗ₖ VB)ᴴ := by
  let u' : X × X → ℂ := fun p => PA p.2 p.1
  let v' : X × X → ℂ := fun p => PB p.2 p.1
  let K : Matrix (X × X) (X × X) ℂ := ampliation Φ X (Matrix.vecMulVec u' (star v'))
  ext ⟨y₁, r₁⟩ ⟨y₂, r₂⟩
  have hRHS : (((1 : Matrix X X ℂ) ⊗ₖ VA) * K * ((1 : Matrix X X ℂ) ⊗ₖ VB)ᴴ) (y₁, r₁) (y₂, r₂) =
      ∑ k₁ : X, ∑ k₂ : X, (VA r₁ k₂ * star (VB r₂ k₁)) * K (y₁, k₂) (y₂, k₁) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y₂]
    · refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y₁]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          one_mul]
        ring
      · intro x₂ _ hx₂
        refine Finset.sum_eq_zero fun k₂ _ => ?_
        simp [Matrix.kroneckerMap_apply, Ne.symm hx₂]
      · intro h; exact absurd (Finset.mem_univ y₁) h
    · intro x₁ _ hx₁
      refine Finset.sum_eq_zero fun k₁ _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Ne.symm hx₁]
    · intro h; exact absurd (Finset.mem_univ y₂) h
  rw [hRHS]
  have hmat : (Matrix.vecMulVec u (star v)).submatrix (fun x => (x, r₁)) (fun x => (x, r₂)) =
      ∑ k₁ : X, ∑ k₂ : X, (VA r₁ k₂ * star (VB r₂ k₁)) •
        (Matrix.vecMulVec u' (star v')).submatrix (fun x => (x, k₂)) (fun x => (x, k₁)) := by
    ext x₁ x₂
    simp only [Matrix.submatrix_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, u', v']
    have hu1 : u (x₁, r₁) = ∑ k₂ : X, VA r₁ k₂ * PA k₂ x₁ := by
      have := congrFun (congrFun hVPA r₁) x₁
      simpa [Matrix.mul_apply] using this.symm
    have hv1 : star (v (x₂, r₂)) = ∑ k₁ : X, star (VB r₂ k₁) * star (PB k₁ x₂) := by
      have := congrArg star (congrFun (congrFun hVPB r₂) x₂)
      simpa [Matrix.mul_apply, star_sum, star_mul', mul_comm] using this.symm
    rw [hu1, hv1, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  change Φ ((Matrix.vecMulVec u (star v)).submatrix (fun x => (x, r₁)) (fun x => (x, r₂))) y₁ y₂ = _
  rw [hmat, map_sum]
  simp only [Matrix.sum_apply, map_sum, map_smul, Matrix.smul_apply, smul_eq_mul, K, ampliation,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]

/-- Finite triangle inequality for `traceNorm`. -/
private theorem traceNorm_sum_le {ι α : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (s : Finset ι) (f : ι → Matrix α α ℂ) :
    traceNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, traceNorm (f k) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using traceNorm_le_sqrt_card_mul_hs (0 : Matrix α α ℂ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le_ci1 (f a) (∑ k ∈ s, f k)).trans (add_le_add le_rfl ih)

/-- **Elementary Hilbert-Schmidt `2 → 2` to diamond-norm bound (proved directly in Lean):**
For any linear map `Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ` with Hilbert-Schmidt operator norm
at most `g ≥ 0`, its full diamond norm is at most `|X| * g`. -/
theorem diamondNormLE_of_hsOpNorm {X : Type} [Fintype X] [DecidableEq X]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) {g : ℝ} (hg : 0 ≤ g)
    (hΦ : ∀ A : Matrix X X ℂ,
      ∑ p : X × X, ‖Φ A p.1 p.2‖ ^ 2 ≤ g ^ 2 * ∑ p : X × X, ‖A p.1 p.2‖ ^ 2) :
    DiamondNormLE Φ ((Fintype.card X : ℝ) * g) := by
  intro R _ _ M
  have hrank1 (u v : X × R → ℂ) :
      traceNorm (ampliation Φ R (Matrix.vecMulVec u (star v))) ≤
        (Fintype.card X : ℝ) * g *
          Real.sqrt (∑ p : X × R, ‖u p‖ ^ 2) * Real.sqrt (∑ p : X × R, ‖v p‖ ^ 2) := by
    let A : Matrix R X ℂ := fun r x => u (x, r)
    let B : Matrix R X ℂ := fun r x => v (x, r)
    obtain ⟨VA, PA, hVPA, hVAn, hPAf⟩ := exists_polar_factor A
    obtain ⟨VB, PB, hVPB, hVBn, hPBf⟩ := exists_polar_factor B
    let u' : X × X → ℂ := fun p => PA p.2 p.1
    let v' : X × X → ℂ := fun p => PB p.2 p.1
    have hfactor := ampliation_vecMulVec_factor Φ u v VA VB PA PB hVPA hVPB
    have hLA : ‖toOp ((1 : Matrix X X ℂ) ⊗ₖ VA)‖ ≤ 1 :=
      (norm_toOp_one_kronecker VA).trans hVAn
    have hRB : ‖toOp (((1 : Matrix X X ℂ) ⊗ₖ VB)ᴴ)‖ ≤ 1 := by
      rw [norm_toOp_conjTranspose_ci1]
      exact (norm_toOp_one_kronecker VB).trans hVBn
    have hcard : Real.sqrt (Fintype.card (X × X) : ℝ) = (Fintype.card X : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _)]
    have hK_hs : ∑ p : (X × X) × (X × X), ‖Matrix.vecMulVec u' (star v') p.1 p.2‖ ^ 2 =
        (∑ p : X × R, ‖u p‖ ^ 2) * (∑ p : X × R, ‖v p‖ ^ 2) := by
      have hu' : ∑ p : X × X, ‖u' p‖ ^ 2 = ∑ p : X × R, ‖u p‖ ^ 2 := by
        calc ∑ p : X × X, ‖u' p‖ ^ 2
            = ∑ p : X × X, ‖PA p.1 p.2‖ ^ 2 := by
                simp only [Fintype.sum_prod_type, u']; exact Finset.sum_comm
          _ = ∑ p : R × X, ‖A p.1 p.2‖ ^ 2 := hPAf
          _ = ∑ p : X × R, ‖u p‖ ^ 2 := by
                simp only [Fintype.sum_prod_type, A]; exact Finset.sum_comm
      have hv' : ∑ p : X × X, ‖v' p‖ ^ 2 = ∑ p : X × R, ‖v p‖ ^ 2 := by
        calc ∑ p : X × X, ‖v' p‖ ^ 2
            = ∑ p : X × X, ‖PB p.1 p.2‖ ^ 2 := by
                simp only [Fintype.sum_prod_type, v']; exact Finset.sum_comm
          _ = ∑ p : R × X, ‖B p.1 p.2‖ ^ 2 := hPBf
          _ = ∑ p : X × R, ‖v p‖ ^ 2 := by
                simp only [Fintype.sum_prod_type, B]; exact Finset.sum_comm
      rw [← hu', ← hv', Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [Matrix.vecMulVec_apply, mul_pow]
    rw [hfactor]
    calc traceNorm (((1 : Matrix X X ℂ) ⊗ₖ VA) *
            ampliation Φ X (Matrix.vecMulVec u' (star v')) *
            ((1 : Matrix X X ℂ) ⊗ₖ VB)ᴴ)
        ≤ 1 * traceNorm (ampliation Φ X (Matrix.vecMulVec u' (star v'))) * 1 :=
          traceNorm_mul_mul_le_of_le _ hLA hRB
      _ = traceNorm (ampliation Φ X (Matrix.vecMulVec u' (star v'))) := by ring
      _ ≤ (Fintype.card X : ℝ) *
            Real.sqrt (∑ p : (X × X) × (X × X),
              ‖ampliation Φ X (Matrix.vecMulVec u' (star v')) p.1 p.2‖ ^ 2) := by
          simpa only [hcard] using
            traceNorm_le_sqrt_card_mul_hs (ampliation Φ X (Matrix.vecMulVec u' (star v')))
      _ ≤ (Fintype.card X : ℝ) *
            Real.sqrt (g ^ 2 * ((∑ p : X × R, ‖u p‖ ^ 2) * (∑ p : X × R, ‖v p‖ ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Nat.cast_nonneg _)
          rw [← hK_hs]
          exact ampliation_hs_le Φ hΦ _
      _ = (Fintype.card X : ℝ) * g *
            Real.sqrt (∑ p : X × R, ‖u p‖ ^ 2) * Real.sqrt (∑ p : X × R, ‖v p‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg,
            Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          ring
  obtain ⟨x, y, hM, hx, hy⟩ := MiscDefs.exists_balanced_decomposition M
  have hx' : ∑ k : X × R, ∑ p : X × R, ‖x k p‖ ^ 2 = traceNorm M := by
    rw [traceNorm, ← hx]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hy' : ∑ k : X × R, ∑ p : X × R, ‖y k p‖ ^ 2 = traceNorm M := by
    rw [traceNorm, ← hy]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hM_amp : ampliation Φ R M =
      ∑ k : X × R, ampliation Φ R (Matrix.vecMulVec (x k) (star (y k))) := by
    rw [hM, map_sum]
  rw [hM_amp]
  calc traceNorm (∑ k : X × R, ampliation Φ R (Matrix.vecMulVec (x k) (star (y k))))
      ≤ ∑ k : X × R, traceNorm (ampliation Φ R (Matrix.vecMulVec (x k) (star (y k)))) :=
        traceNorm_sum_le Finset.univ _
    _ ≤ ∑ k : X × R, ((Fintype.card X : ℝ) * g) *
          (Real.sqrt (∑ p : X × R, ‖x k p‖ ^ 2) * Real.sqrt (∑ p : X × R, ‖y k p‖ ^ 2)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        simpa only [mul_assoc] using hrank1 (x k) (y k)
    _ = ((Fintype.card X : ℝ) * g) *
          ∑ k : X × R, Real.sqrt (∑ p : X × R, ‖x k p‖ ^ 2) *
            Real.sqrt (∑ p : X × R, ‖y k p‖ ^ 2) := (Finset.mul_sum ..).symm
    _ ≤ ((Fintype.card X : ℝ) * g) *
          (Real.sqrt (∑ k : X × R, ∑ p : X × R, ‖x k p‖ ^ 2) *
           Real.sqrt (∑ k : X × R, ∑ p : X × R, ‖y k p‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left
          (Real.sum_sqrt_mul_sqrt_le (s := Finset.univ)
            (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) hg)
    _ = ((Fintype.card X : ℝ) * g) * traceNorm M := by
        rw [hx', hy', Real.mul_self_sqrt (traceNorm_nonneg M)]

end LinearQuerySynthesis.RandomSubcubic.Published
end
