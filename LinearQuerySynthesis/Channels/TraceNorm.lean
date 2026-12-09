/-
Copyright (c) 2026 The LinearQuerySynthesis authors (adapted from OracleSynthesis). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The LinearQuerySynthesis authors (adapted from OracleSynthesis)
-/
/- Finite-dimensional channel analysis. -/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Trace-norm estimates for the CP-order lemma

The trace norm of `M` is written out as `∑ i, √(λ_i(M† M))`, the expression that
`LinearQuerySynthesis.Channels.traceNorm` unfolds to; this module imports only Mathlib.

* `eigenvectorBasis_dotProduct`, `sum_vecMulVec_eigenvectorBasis`: orthonormality and completeness
  of the eigenvector basis of a Hermitian matrix, as functions.
* `dotProduct_mulVec_eq_sum`: the spectral form `⟨a, A b⟩ = ∑ⱼ μⱼ ⟨eⱼ, a⟩‾ ⟨eⱼ, b⟩`.
* `PosSemidef.norm_dotProduct_mulVec_le`: Cauchy-Schwarz for a positive semidefinite form.
* `PosSemidef.sum_re_le_trace`: `∑ᵢ ⟨uᵢ, A uᵢ⟩ ≤ tr A` for an orthonormal family `u`.
* `sum_sqrt_eigenvalues_le_of_forall`: if `|⟨a, M b⟩| ≤ √⟨a, P a⟩ √⟨b, Q b⟩` for all `a, b`, with
  `P, Q ⪰ 0`, then `‖M‖₁ ≤ √(tr P) √(tr Q)`.
* `exists_balanced_decomposition`: `M = ∑ₖ xₖ yₖ†` with `∑ₖ ‖xₖ‖² = ∑ₖ ‖yₖ‖² = ‖M‖₁`.
-/

section

open scoped Matrix ComplexOrder

namespace LinearQuerySynthesis.Channels.MiscDefs

open Matrix

/-! ### Bessel's inequality -/

/-- Bessel's inequality for a finite orthonormal family of vectors, in dot-product form. -/
theorem sum_norm_dotProduct_sq_le {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    {u : ι → m → ℂ} (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0) (x : m → ℂ) :
    ∑ i, ‖star (u i) ⬝ᵥ x‖ ^ 2 ≤ (star x ⬝ᵥ x).re := by
  have hon : Orthonormal ℂ (fun i => WithLp.toLp 2 (u i) : ι → EuclideanSpace ℂ m) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    exact hu i j
  have h := hon.sum_inner_products_le (s := Finset.univ) (x := WithLp.toLp 2 x)
  simp only [EuclideanSpace.inner_toLp_toLp] at h
  have hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ m)‖ ^ 2 = (star x ⬝ᵥ x).re := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rfl
  rw [← hx]
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm]

/-! ### The eigenvector basis of a Hermitian matrix -/

section Basis

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- The eigenvectors of a Hermitian matrix are orthonormal. -/
theorem eigenvectorBasis_dotProduct (hA : A.IsHermitian) (i j : n) :
    star ⇑(hA.eigenvectorBasis i) ⬝ᵥ ⇑(hA.eigenvectorBasis j) = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Unitary.coe_star_mul_self hA.eigenvectorUnitary) i) j
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, dotProduct] using h

/-- The eigenvectors of a Hermitian matrix are complete: `∑ⱼ eⱼ eⱼ† = I`. -/
theorem sum_vecMulVec_eigenvectorBasis (hA : A.IsHermitian) :
    ∑ j, vecMulVec ⇑(hA.eigenvectorBasis j) (star ⇑(hA.eigenvectorBasis j)) = 1 := by
  have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  ext a b
  have := congrFun (congrFun h a) b
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.sum_apply, vecMulVec_apply] using this

/-- Expansion of a vector in the eigenvector basis. -/
theorem eq_sum_smul_eigenvectorBasis (hA : A.IsHermitian) (b : n → ℂ) :
    b = ∑ j, (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ b) • ⇑(hA.eigenvectorBasis j) := by
  conv_lhs => rw [← one_mulVec b, ← sum_vecMulVec_eigenvectorBasis hA]
  rw [sum_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vecMulVec_mulVec, op_smul_eq_smul]

/-- The spectral form of a Hermitian sesquilinear form: `⟨a, A b⟩ = ∑ⱼ μⱼ ⟨eⱼ, a⟩‾ ⟨eⱼ, b⟩`. -/
theorem dotProduct_mulVec_eq_sum (hA : A.IsHermitian) (a b : n → ℂ) :
    star a ⬝ᵥ (A *ᵥ b) = ∑ j, (hA.eigenvalues j : ℂ) *
      (star (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ a) * (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ b)) := by
  conv_lhs => rw [eq_sum_smul_eigenvectorBasis hA b]
  rw [mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : star a ⬝ᵥ ⇑(hA.eigenvectorBasis j) = star (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ a) := by
    simp [dotProduct, mul_comm]
  rw [mulVec_smul, hA.mulVec_eigenvectorBasis, ← Complex.coe_smul, dotProduct_smul,
    dotProduct_smul, hs, smul_eq_mul, smul_eq_mul]
  ring

/-- The real part of `⟨a, A a⟩` in the eigenvector basis. -/
theorem re_dotProduct_mulVec_self_eq (hA : A.IsHermitian) (a : n → ℂ) :
    (star a ⬝ᵥ (A *ᵥ a)).re =
      ∑ j, hA.eigenvalues j * ‖star ⇑(hA.eigenvectorBasis j) ⬝ᵥ a‖ ^ 2 := by
  rw [dotProduct_mulVec_eq_sum hA, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

omit [DecidableEq n] in
/-- Cauchy-Schwarz for a positive semidefinite form: `|⟨a, A b⟩| ≤ √⟨a, A a⟩ √⟨b, A b⟩`. -/
theorem PosSemidef.norm_dotProduct_mulVec_le (hA : A.PosSemidef) (a b : n → ℂ) :
    ‖star a ⬝ᵥ (A *ᵥ b)‖ ≤
      √((star a ⬝ᵥ (A *ᵥ a)).re) * √((star b ⬝ᵥ (A *ᵥ b)).re) := by
  classical
  set μ := hA.isHermitian.eigenvalues
  set e := hA.isHermitian.eigenvectorBasis
  have hμ : ∀ j, 0 ≤ μ j := hA.eigenvalues_nonneg
  rw [re_dotProduct_mulVec_self_eq hA.isHermitian, re_dotProduct_mulVec_self_eq hA.isHermitian,
    dotProduct_mulVec_eq_sum hA.isHermitian]
  calc ‖∑ j, (μ j : ℂ) * (star (star ⇑(e j) ⬝ᵥ a) * (star ⇑(e j) ⬝ᵥ b))‖
      ≤ ∑ j, ‖(μ j : ℂ) * (star (star ⇑(e j) ⬝ᵥ a) * (star ⇑(e j) ⬝ᵥ b))‖ := norm_sum_le _ _
    _ = ∑ j, √(μ j * ‖star ⇑(e j) ⬝ᵥ a‖ ^ 2) * √(μ j * ‖star ⇑(e j) ⬝ᵥ b‖ ^ 2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hμ j),
        Real.sqrt_mul (hμ j), Real.sqrt_mul (hμ j), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (norm_nonneg _)]
      have := Real.mul_self_sqrt (hμ j)
      linear_combination (-(‖star ⇑(e j) ⬝ᵥ a‖ * ‖star ⇑(e j) ⬝ᵥ b‖)) * this
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _ (fun j => by have := hμ j; positivity)
        (fun j => by have := hμ j; positivity)

omit [DecidableEq n] in
/-- For a positive semidefinite `A` and an orthonormal family `u`, `∑ᵢ ⟨uᵢ, A uᵢ⟩ ≤ tr A`. -/
theorem PosSemidef.sum_re_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (hA : A.PosSemidef)
    {u : ι → n → ℂ} (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0) :
    ∑ i, (star (u i) ⬝ᵥ (A *ᵥ u i)).re ≤ A.trace.re := by
  classical
  set μ := hA.isHermitian.eigenvalues
  set e := hA.isHermitian.eigenvectorBasis
  have hμ : ∀ j, 0 ≤ μ j := hA.eigenvalues_nonneg
  simp only [re_dotProduct_mulVec_self_eq hA.isHermitian]
  rw [Finset.sum_comm, hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  erw [Complex.ofReal_re]
  refine mul_le_of_le_one_right (hμ j) ?_
  have hb := sum_norm_dotProduct_sq_le hu ⇑(e j)
  have h1 : star ⇑(e j) ⬝ᵥ ⇑(e j) = 1 := by
    have := eigenvectorBasis_dotProduct hA.isHermitian j j
    simpa using this
  rw [h1, Complex.one_re] at hb
  refine le_trans (le_of_eq ?_) hb
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_dotProduct, norm_star]

end Basis

/-! ### Singular-value data of a rectangular matrix -/

section Singular

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℂ)

/-- The images `M eₖ` of the eigenvectors of `M† M` are orthogonal, `⟨M eᵢ, M eⱼ⟩ = λⱼ δᵢⱼ`. -/
theorem dotProduct_mulVec_eigenvectorBasis :
    ∀ i j, star (M *ᵥ ⇑((isHermitian_conjTranspose_mul_self M).eigenvectorBasis i)) ⬝ᵥ
        (M *ᵥ ⇑((isHermitian_conjTranspose_mul_self M).eigenvectorBasis j)) =
      ((isHermitian_conjTranspose_mul_self M).eigenvalues j : ℂ) * if i = j then 1 else 0 := by
  intro i j
  set hH := isHermitian_conjTranspose_mul_self M
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hH.mulVec_eigenvectorBasis,
    RCLike.real_smul_eq_coe_smul (K := ℂ), dotProduct_smul, eigenvectorBasis_dotProduct,
    smul_eq_mul]
  rfl

/-- `M eₖ = 0` when the eigenvalue `λₖ` of `M† M` vanishes. -/
theorem mulVec_eigenvectorBasis_eq_zero {k : n}
    (hk : (isHermitian_conjTranspose_mul_self M).eigenvalues k = 0) :
    M *ᵥ ⇑((isHermitian_conjTranspose_mul_self M).eigenvectorBasis k) = 0 := by
  have h := dotProduct_mulVec_eigenvectorBasis M k k
  simp only [hk, ↓reduceIte, Complex.ofReal_zero, mul_one] at h
  exact dotProduct_star_self_eq_zero.mp h

/-- The singular-value decomposition `M = ∑ₖ (M eₖ) eₖ†`. -/
theorem eq_sum_vecMulVec_mulVec_eigenvectorBasis :
    M = ∑ k, vecMulVec (M *ᵥ ⇑((isHermitian_conjTranspose_mul_self M).eigenvectorBasis k))
      (star ⇑((isHermitian_conjTranspose_mul_self M).eigenvectorBasis k)) := by
  conv_lhs => rw [← Matrix.mul_one M,
    ← sum_vecMulVec_eigenvectorBasis (isHermitian_conjTranspose_mul_self M)]
  rw [Matrix.mul_sum]
  simp only [mul_vecMulVec]

/-- The trace-norm bound: if `|⟨a, M b⟩| ≤ √⟨a, P a⟩ √⟨b, Q b⟩` for all `a, b`, with `P, Q ⪰ 0`,
then `‖M‖₁ = ∑ₖ √λₖ(M† M) ≤ √(tr P) √(tr Q)`. The trace norm is attained on the singular vectors:
`‖M‖₁ = ∑ₖ ⟨uₖ, M eₖ⟩` with `uₖ = M eₖ / √λₖ` over the nonzero `λₖ`, and the two orthonormal
families `u` and `e` are summed against `P` and `Q`. -/
theorem sum_sqrt_eigenvalues_le_of_forall {P : Matrix m m ℂ}
    {Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : ∀ a b, ‖star a ⬝ᵥ (M *ᵥ b)‖ ≤
      √((star a ⬝ᵥ (P *ᵥ a)).re) * √((star b ⬝ᵥ (Q *ᵥ b)).re)) :
    ∑ k, √((isHermitian_conjTranspose_mul_self M).eigenvalues k) ≤
      √(P.trace.re) * √(Q.trace.re) := by
  classical
  set hH := isHermitian_conjTranspose_mul_self M
  set lam := hH.eigenvalues
  set e := hH.eigenvectorBasis
  have hlam : ∀ k, 0 ≤ lam k := eigenvalues_conjTranspose_mul_self_nonneg M
  have he : ∀ i j, star ⇑(e i) ⬝ᵥ ⇑(e j) = if i = j then 1 else 0 :=
    eigenvectorBasis_dotProduct hH
  have hMe : ∀ i j, star (M *ᵥ ⇑(e i)) ⬝ᵥ (M *ᵥ ⇑(e j)) = (lam j : ℂ) * if i = j then 1 else 0 :=
    dotProduct_mulVec_eigenvectorBasis M
  -- Restrict to the support `S` of the eigenvalues.
  let S := {k // lam k ≠ 0}
  have hsplit : ∑ k, √(lam k) = ∑ k : S, √(lam k) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k => lam k ≠ 0)]
    have : ∑ k : {k // ¬ lam k ≠ 0}, √(lam k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [not_not.mp k.2, Real.sqrt_zero]
    rw [this, add_zero]
  let u : S → m → ℂ := fun k => ((√(lam k) : ℝ) : ℂ)⁻¹ • (M *ᵥ ⇑(e k))
  let v : S → n → ℂ := fun k => ⇑(e k)
  have hσ : ∀ k : S, (√(lam k) : ℝ) ≠ 0 := fun k =>
    (Real.sqrt_ne_zero (hlam k)).mpr k.2
  have hσsq : ∀ k : S, ((√(lam k) : ℝ) : ℂ) * ((√(lam k) : ℝ) : ℂ) = (lam k : ℂ) := fun k => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam k)]
  have hu : ∀ i j : S, star (u i) ⬝ᵥ u j = if i = j then 1 else 0 := by
    intro i j
    simp only [u, star_smul, dotProduct_smul, smul_dotProduct, hMe,
      smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      rw [← hσsq i]
      have := Complex.ofReal_ne_zero.mpr (hσ i)
      field_simp
    · have hij' : (i : n) ≠ j := fun h => hij (Subtype.ext h)
      simp only [hij, hij', ↓reduceIte, mul_zero]
  have hv : ∀ i j : S, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i j
    simp only [v, he]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : (i : n) ≠ j := fun h => hij (Subtype.ext h)
      simp only [hij, hij', ↓reduceIte]
  have hattain : ∀ k : S, √(lam k) ≤ ‖star (u k) ⬝ᵥ (M *ᵥ v k)‖ := by
    intro k
    have : star (u k) ⬝ᵥ (M *ᵥ v k) = ((√(lam k) : ℝ) : ℂ) := by
      simp only [u, v, star_smul, smul_dotProduct, hMe, ↓reduceIte,
        mul_one, smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← hσsq k]
      have := Complex.ofReal_ne_zero.mpr (hσ k)
      field_simp
    rw [this, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hPu : ∀ k : S, 0 ≤ (star (u k) ⬝ᵥ (P *ᵥ u k)).re := fun k => hP.re_dotProduct_nonneg _
  have hQv : ∀ k : S, 0 ≤ (star (v k) ⬝ᵥ (Q *ᵥ v k)).re := fun k => hQ.re_dotProduct_nonneg _
  rw [hsplit]
  calc ∑ k : S, √(lam k) ≤ ∑ k : S, ‖star (u k) ⬝ᵥ (M *ᵥ v k)‖ :=
        Finset.sum_le_sum fun k _ => hattain k
    _ ≤ ∑ k : S, √((star (u k) ⬝ᵥ (P *ᵥ u k)).re) * √((star (v k) ⬝ᵥ (Q *ᵥ v k)).re) :=
        Finset.sum_le_sum fun k _ => h _ _
    _ ≤ √(∑ k : S, (star (u k) ⬝ᵥ (P *ᵥ u k)).re) * √(∑ k : S, (star (v k) ⬝ᵥ (Q *ᵥ v k)).re) :=
        Real.sum_sqrt_mul_sqrt_le _ hPu hQv
    _ ≤ √(P.trace.re) * √(Q.trace.re) :=
        mul_le_mul (Real.sqrt_le_sqrt (PosSemidef.sum_re_le_trace hP hu))
          (Real.sqrt_le_sqrt (PosSemidef.sum_re_le_trace hQ hv)) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)

/-- The balanced decomposition `M = ∑ₖ xₖ yₖ†` with `xₖ = λₖ^{-1/4} M eₖ` and `yₖ = λₖ^{1/4} eₖ`,
so that `∑ₖ ‖xₖ‖² = ∑ₖ ‖yₖ‖² = ∑ₖ √λₖ = ‖M‖₁`. -/
theorem exists_balanced_decomposition :
    ∃ (x : n → m → ℂ) (y : n → n → ℂ), M = ∑ k, vecMulVec (x k) (star (y k)) ∧
      ∑ k, (star (x k) ⬝ᵥ x k).re =
        ∑ k, √((isHermitian_conjTranspose_mul_self M).eigenvalues k) ∧
      ∑ k, (star (y k) ⬝ᵥ y k).re =
        ∑ k, √((isHermitian_conjTranspose_mul_self M).eigenvalues k) := by
  set hH := isHermitian_conjTranspose_mul_self M
  set lam := hH.eigenvalues
  set e := hH.eigenvectorBasis
  have hlam : ∀ k, 0 ≤ lam k := eigenvalues_conjTranspose_mul_self_nonneg M
  have he : ∀ i j, star ⇑(e i) ⬝ᵥ ⇑(e j) = if i = j then 1 else 0 :=
    eigenvectorBasis_dotProduct hH
  have hMe : ∀ i j, star (M *ᵥ ⇑(e i)) ⬝ᵥ (M *ᵥ ⇑(e j)) = (lam j : ℂ) * if i = j then 1 else 0 :=
    dotProduct_mulVec_eigenvectorBasis M
  let τ : n → ℝ := fun k => √(√(lam k))
  have hτsq : ∀ k, τ k * τ k = √(lam k) := fun k => Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hσsq : ∀ k, √(lam k) * √(lam k) = lam k := fun k => Real.mul_self_sqrt (hlam k)
  have hτ0 : ∀ k, τ k = 0 → lam k = 0 := fun k h => by
    rw [← hσsq k, ← hτsq k, h]; ring
  refine ⟨fun k => ((τ k : ℝ) : ℂ)⁻¹ • (M *ᵥ ⇑(e k)), fun k => ((τ k : ℝ) : ℂ) • ⇑(e k), ?_, ?_, ?_⟩
  · have hdec : M = ∑ k, vecMulVec (M *ᵥ ⇑(e k)) (star ⇑(e k)) :=
      eq_sum_vecMulVec_mulVec_eigenvectorBasis M
    have hz : ∀ k, lam k = 0 → M *ᵥ ⇑(e k) = 0 := fun k hk => mulVec_eigenvectorBasis_eq_zero M hk
    conv_lhs => rw [hdec]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : τ k = 0
    · rw [hz k (hτ0 k hk)]
      simp [hk]
    · rw [star_smul, Complex.star_def, Complex.conj_ofReal, vecMulVec_smul, smul_vecMulVec,
        smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hk), one_smul]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [star_smul, smul_dotProduct, dotProduct_smul, hMe,
      ↓reduceIte, mul_one, smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    by_cases hk : τ k = 0
    · rw [hk, Real.sqrt_eq_zero'.mpr (le_of_eq (hτ0 k hk)), hτ0 k hk]
      simp
    · have h1 : ((τ k : ℝ) : ℂ)⁻¹ * (((τ k : ℝ) : ℂ)⁻¹ * (lam k : ℂ)) = ((√(lam k) : ℝ) : ℂ) := by
        have hc := Complex.ofReal_ne_zero.mpr hk
        have hl : ((lam k : ℝ) : ℂ) = ((τ k : ℝ) : ℂ) ^ 4 := by
          rw [← hσsq k, ← hτsq k]; push_cast; ring
        have hs : ((√(lam k) : ℝ) : ℂ) = ((τ k : ℝ) : ℂ) ^ 2 := by
          rw [← hτsq k]; push_cast; ring
        rw [hl, hs]
        field_simp
      rw [h1, Complex.ofReal_re]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [star_smul, smul_dotProduct, dotProduct_smul, he, ↓reduceIte,
      smul_eq_mul, mul_one, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, hτsq, Complex.ofReal_re]

end Singular

end LinearQuerySynthesis.Channels.MiscDefs

end
