import LinearQuerySynthesis.Consistency.MixingBridge.CliffordT2Q
import LinearQuerySynthesis.Consistency.MixingBridge.HaarSU
import LinearQuerySynthesis.Consistency.MixingU2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Topological density to Zariski density and Bourgain-Gamburd Theorem 1

This module proves:
1. If a subset `Γ ⊆ SU(ι)` is topologically dense in `SU(ι)` (in the operator
   norm), then `Γ` is complex Zariski dense in `SL(ι, ℂ)`: every multivariate
   polynomial `P ∈ ℂ[X_{r,c}]` vanishing on `Γ` vanishes on every matrix of
   determinant `1`. The proof uses the Hermitian spectral decomposition of
   `Aᴴ A`, the one-parameter analytic curve `z ↦ A H(-1) H(z)` taking values
   in `SU(ι)` on the imaginary axis `i ℝ`, and the identity theorem for entire
   functions.
2. Verbatim statement of Bourgain-Gamburd (2012), Theorem 1 (J. Eur. Math. Soc.
   14(5), pp. 1455-1456; arXiv:1108.6264, Section 0).
3. Instantiation of Bourgain-Gamburd Theorem 1 for the eleven determinant-one
   physical slots `liftSlot : Fin 11 → LocalSU` from `Cited.Boykin_Sec3`,
   yielding the exact scalar Hecke eigenvalue bound `L < 22` consumed by
   `g11_local_eigenvalue`.
-/

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

noncomputable section
namespace LinearQuerySynthesis.RandomSubcubic.Published

/-! ### Polynomial evaluation continuity and analyticity -/

theorem continuous_mvPolynomial_eval_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial (ι × ι) ℂ) :
    Continuous (fun A : Matrix ι ι ℂ => MvPolynomial.eval (fun p : ι × ι => A p.1 p.2) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have h : (fun A : Matrix ι ι ℂ => MvPolynomial.eval (fun r : ι × ι => A r.1 r.2) (p + q)) =
        fun A => MvPolynomial.eval (fun r : ι × ι => A r.1 r.2) p +
          MvPolynomial.eval (fun r : ι × ι => A r.1 r.2) q :=
      funext fun A => MvPolynomial.eval_add
    rw [h]
    exact hp.add hq
  | mul_X p x hp =>
    have hx : Continuous (fun A : Matrix ι ι ℂ => A x.1 x.2) :=
      (continuous_apply x.2).comp (continuous_apply x.1)
    have h : (fun A : Matrix ι ι ℂ => MvPolynomial.eval (fun r : ι × ι => A r.1 r.2) (p * MvPolynomial.X x)) =
        fun A => MvPolynomial.eval (fun r : ι × ι => A r.1 r.2) p * A x.1 x.2 :=
      funext fun A => by rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rw [h]
    exact hp.mul hx

theorem analyticOnNhd_mvPolynomial_eval {α : Type*} (P : MvPolynomial α ℂ)
    (F : α → ℂ → ℂ) (hF : ∀ a, AnalyticOnNhd ℂ (F a) Set.univ) :
    AnalyticOnNhd ℂ (fun z : ℂ => MvPolynomial.eval (fun a => F a z) P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C] using analyticOnNhd_const
  | add p q hp hq =>
    have h : (fun z : ℂ => MvPolynomial.eval (fun a => F a z) (p + q)) =
        fun z => MvPolynomial.eval (fun a => F a z) p + MvPolynomial.eval (fun a => F a z) q :=
      funext fun z => MvPolynomial.eval_add
    rw [h]
    exact hp.add hq
  | mul_X p a hp =>
    have h : (fun z : ℂ => MvPolynomial.eval (fun b => F b z) (p * MvPolynomial.X a)) =
        fun z => MvPolynomial.eval (fun b => F b z) p * F a z :=
      funext fun z => by rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rw [h]
    exact hp.mul (hF a)

/-! ### Topological density in `SU(ι)` implies complex Zariski density in `SL(ι, ℂ)` -/

theorem zariskiDense_of_dense_su {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Set (Matrix.specialUnitaryGroup ι ℂ))
    (hdense : ∀ V : Matrix.specialUnitaryGroup ι ℂ, ∀ ε : ℝ, 0 < ε →
      ∃ g ∈ Γ, ‖V.1 - g.1‖ ≤ ε)
    (P : MvPolynomial (ι × ι) ℂ)
    (hP : ∀ g ∈ Γ, MvPolynomial.eval (fun p : ι × ι => g.1 p.1 p.2) P = 0)
    (A : Matrix ι ι ℂ) (hA : A.det = 1) :
    MvPolynomial.eval (fun p : ι × ι => A p.1 p.2) P = 0 := by
  -- Step 1: by continuity, P vanishes on all of SU(ι)
  have hSU : ∀ V : Matrix.specialUnitaryGroup ι ℂ,
      MvPolynomial.eval (fun p : ι × ι => V.1 p.1 p.2) P = 0 := by
    intro V
    have hcont := continuous_mvPolynomial_eval_matrix P
    by_contra hne
    have hpos : 0 < ‖MvPolynomial.eval (fun p : ι × ι => V.1 p.1 p.2) P‖ :=
      norm_pos_iff.mpr hne
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuous_iff.1 hcont V.1 _ hpos
    obtain ⟨g, hg, hVg⟩ := hdense V (δ / 2) (by positivity)
    have hd : dist g.1 V.1 < δ := by
      rw [dist_eq_norm, norm_sub_rev]
      linarith
    have hlt := hclose g.1 hd
    rw [hP g hg, dist_zero_left] at hlt
    exact lt_irrefl _ hlt
  -- Step 2: Hermitian spectral decomposition of B = Aᴴ * A
  let B : Matrix ι ι ℂ := Aᴴ * A
  have hBh : B.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hBpsd : B.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hBdet : B.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, hA, star_one, mul_one]
  let U : Matrix.unitaryGroup ι ℂ := hBh.eigenvectorUnitary
  let lam : ι → ℝ := hBh.eigenvalues
  have hspec : B = U.1 * Matrix.diagonal (fun i => (lam i : ℂ)) * U.1ᴴ := by
    have hs := hBh.spectral_theorem
    dsimp only [U, lam]
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal] using hs
  have hUU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.2
  have hUU' : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem U.2
  have hUdet : U.1.det * U.1ᴴ.det = 1 := by
    rw [← Matrix.det_mul, hUU', Matrix.det_one]
  have hprodC : (∏ i : ι, (lam i : ℂ)) = 1 := by
    have hd : B.det = (U.1.det * U.1ᴴ.det) * (Matrix.diagonal (fun i => (lam i : ℂ))).det := by
      rw [hspec, Matrix.det_mul, Matrix.det_mul]; ring
    rw [hBdet, hUdet, one_mul, Matrix.det_diagonal] at hd
    exact hd.symm
  have hprod : (∏ i : ι, lam i) = 1 := by
    have hcast : ((∏ i : ι, lam i : ℝ) : ℂ) = 1 := by simpa [Complex.ofReal_prod] using hprodC
    exact_mod_cast hcast
  have hlam_nonneg : ∀ i : ι, 0 ≤ lam i := hBpsd.eigenvalues_nonneg
  have hlam_pos : ∀ i : ι, 0 < lam i := by
    intro i
    refine lt_of_le_of_ne (hlam_nonneg i) ?_
    intro h0
    have hp0 : (∏ j : ι, lam j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
    rw [hprod] at hp0
    norm_num at hp0
  let t : ι → ℝ := fun i => (1 / 2 : ℝ) * Real.log (lam i)
  have hsum_t : (∑ i : ι, t i) = 0 := by
    dsimp only [t]
    rw [← Finset.mul_sum, ← Real.log_prod (fun i _ => (hlam_pos i).ne'), hprod, Real.log_one,
      mul_zero]
  -- Define the entire matrix curve H(z) = U * diag(exp(z * t_i)) * Uᴴ
  let D : ℂ → Matrix ι ι ℂ := fun z => Matrix.diagonal (fun i => Complex.exp (z * (t i : ℂ)))
  let H : ℂ → Matrix ι ι ℂ := fun z => U.1 * D z * U.1ᴴ
  have hH_mul (z₁ z₂ : ℂ) : H z₁ * H z₂ = H (z₁ + z₂) := by
    dsimp only [H, D]
    have hD : Matrix.diagonal (fun i => Complex.exp (z₁ * (t i : ℂ))) *
        Matrix.diagonal (fun i => Complex.exp (z₂ * (t i : ℂ))) =
        Matrix.diagonal (fun i => Complex.exp ((z₁ + z₂) * (t i : ℂ))) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      rw [← Complex.exp_add, add_mul]
    calc U.1 * Matrix.diagonal (fun i => Complex.exp (z₁ * (t i : ℂ))) * U.1ᴴ *
          (U.1 * Matrix.diagonal (fun i => Complex.exp (z₂ * (t i : ℂ))) * U.1ᴴ)
        = U.1 * Matrix.diagonal (fun i => Complex.exp (z₁ * (t i : ℂ))) * (U.1ᴴ * U.1) *
          Matrix.diagonal (fun i => Complex.exp (z₂ * (t i : ℂ))) * U.1ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U.1 * (Matrix.diagonal (fun i => Complex.exp (z₁ * (t i : ℂ))) *
          Matrix.diagonal (fun i => Complex.exp (z₂ * (t i : ℂ)))) * U.1ᴴ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hD]
  have hH_zero : H 0 = 1 := by
    dsimp only [H, D]
    simp [Matrix.diagonal_one, hUU']
  have hH_det (z : ℂ) : (H z).det = 1 := by
    dsimp only [H, D]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have h1 : (∏ i : ι, Complex.exp (z * (t i : ℂ))) = 1 := by
      rw [← Complex.exp_sum, ← Finset.mul_sum]
      have hsumC : (∑ i : ι, (t i : ℂ)) = 0 := by exact_mod_cast hsum_t
      rw [hsumC, mul_zero, Complex.exp_zero]
    rw [h1, mul_one, hUdet]
  have hH_two : H 2 = B := by
    rw [hspec]
    dsimp only [H, D]
    congr 3; funext i
    have h2t : (2 : ℂ) * (t i : ℂ) = ((Real.log (lam i) : ℝ) : ℂ) := by
      dsimp only [t]; push_cast; ring
    rw [h2t, ← Complex.ofReal_exp, Real.exp_log (hlam_pos i)]
  have hH_neg1_herm : (H (-1))ᴴ = H (-1) := by
    have hD : (D (-1))ᴴ = D (-1) := by
      dsimp only [D]
      rw [Matrix.diagonal_conjTranspose]
      congr 1; funext i
      rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, map_neg, map_one, Complex.conj_ofReal]
    dsimp only [H]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD, Matrix.mul_assoc]
  -- Q = A * H(-1) lies in SU(ι)
  let Q : Matrix ι ι ℂ := A * H (-1)
  have hQ_su : Q ∈ Matrix.specialUnitaryGroup ι ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      dsimp only [Q]
      calc (A * H (-1))ᴴ * (A * H (-1))
          = (H (-1))ᴴ * (Aᴴ * A) * H (-1) := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = H (-1) * H 2 * H (-1) := by rw [hH_neg1_herm, show Aᴴ * A = B from rfl, ← hH_two]
        _ = H 0 := by rw [hH_mul, hH_mul]; congr 1; norm_num
        _ = 1 := hH_zero
    · dsimp only [Q]
      rw [Matrix.det_mul, hA, hH_det, mul_one]
  -- For every real s, H(s * I) ∈ SU(ι)
  have hH_imag_su (s : ℝ) : H ((s : ℂ) * Complex.I) ∈ Matrix.specialUnitaryGroup ι ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, hH_det _⟩
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hD_u : D ((s : ℂ) * Complex.I) * (D ((s : ℂ) * Complex.I))ᴴ = 1 := by
      dsimp only [D]
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1; funext i
      rw [Pi.star_apply, Complex.star_def,
        show (s : ℂ) * Complex.I * (t i : ℂ) = ((s * t i : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      norm_num
    have hHh : (H ((s : ℂ) * Complex.I))ᴴ = U.1 * (D ((s : ℂ) * Complex.I))ᴴ * U.1ᴴ := by
      dsimp only [H]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [hHh]
    dsimp only [H]
    calc U.1 * D ((s : ℂ) * Complex.I) * U.1ᴴ * (U.1 * (D ((s : ℂ) * Complex.I))ᴴ * U.1ᴴ)
        = U.1 * D ((s : ℂ) * Complex.I) * (U.1ᴴ * U.1) * (D ((s : ℂ) * Complex.I))ᴴ * U.1ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U.1 * (D ((s : ℂ) * Complex.I) * (D ((s : ℂ) * Complex.I))ᴴ) * U.1ᴴ := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_u, Matrix.mul_one, hUU']
  -- Define entire function h(z) = P(Q * H(z))
  let h : ℂ → ℂ := fun z => MvPolynomial.eval (fun p : ι × ι => (Q * H z) p.1 p.2) P
  have h_entry_analytic (p : ι × ι) : AnalyticOnNhd ℂ (fun z => (Q * H z) p.1 p.2) Set.univ := by
    have hform : (fun z => (Q * H z) p.1 p.2) =
        fun z => ∑ k : ι, ((Q * U.1) p.1 k * U.1ᴴ k p.2) * Complex.exp (z * (t k : ℂ)) := by
      funext z
      have hmul : Q * H z = (Q * U.1) * (D z * U.1ᴴ) := by
        dsimp only [H]; simp only [Matrix.mul_assoc]
      rw [hmul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [D]
      rw [Matrix.diagonal_mul]
      ring
    rw [hform]
    have hsum_an : ∀ s : Finset ι, AnalyticOnNhd ℂ
        (fun z => ∑ k ∈ s, ((Q * U.1) p.1 k * U.1ᴴ k p.2) * Complex.exp (z * (t k : ℂ)))
        Set.univ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using analyticOnNhd_const
      | insert a s ha ih =>
        have heq : (fun z => ∑ k ∈ insert a s, ((Q * U.1) p.1 k * U.1ᴴ k p.2) *
              Complex.exp (z * (t k : ℂ))) =
            fun z => ((Q * U.1) p.1 a * U.1ᴴ a p.2) * Complex.exp (z * (t a : ℂ)) +
              ∑ k ∈ s, ((Q * U.1) p.1 k * U.1ᴴ k p.2) * Complex.exp (z * (t k : ℂ)) :=
          funext fun z => Finset.sum_insert ha
        rw [heq]
        exact (analyticOnNhd_const.mul (analyticOnNhd_id.mul analyticOnNhd_const).cexp).add ih
    exact hsum_an Finset.univ
  have h_analytic : AnalyticOnNhd ℂ h Set.univ :=
    analyticOnNhd_mvPolynomial_eval P (fun p z => (Q * H z) p.1 p.2) h_entry_analytic
  have h_imag_zero (s : ℝ) : h ((s : ℂ) * Complex.I) = 0 := by
    have hmem : Q * H ((s : ℂ) * Complex.I) ∈ Matrix.specialUnitaryGroup ι ℂ :=
      (Matrix.specialUnitaryGroup ι ℂ).mul_mem hQ_su (hH_imag_su s)
    exact hSU ⟨Q * H ((s : ℂ) * Complex.I), hmem⟩
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, h z = 0 := by
    rw [Filter.frequently_iff]
    intro U' hU'
    rw [Metric.mem_nhdsWithin_iff] at hU'
    obtain ⟨r, hr, hsub⟩ := hU'
    refine ⟨((r / 2 : ℝ) : ℂ) * Complex.I, hsub ⟨?_, ?_⟩, h_imag_zero (r / 2)⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, mul_eq_zero, Complex.ofReal_eq_zero,
        Complex.I_ne_zero, or_false]
      linarith
  have heq0 : Set.EqOn h 0 Set.univ :=
    h_analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0)
      hfreq
  have h1 : h 1 = 0 := heq0 (Set.mem_univ 1)
  have hQA : Q * H 1 = A := by
    dsimp only [Q]
    rw [Matrix.mul_assoc, hH_mul, neg_add_cancel, hH_zero, Matrix.mul_one]
  simpa only [h, hQA] using h1

/-! ### Bourgain-Gamburd (2012), Theorem 1 — verbatim statement -/

/-- **Bourgain and Gamburd, Theorem 1** (J. Eur. Math. Soc. 14(5), 2012, pp. 1455-1456;
arXiv:1108.6264, Theorem 1, Section 0), stated verbatim:

For `d ≥ 2` and `k ≥ 2`, assume `{g_1, ..., g_k} ⊂ SU(d) ∩ Mat_{d×d}(ℚ̄)` is a finite set of `k`
elements whose generated subgroup is Zariski dense in `SL_d(ℂ)`. Then the unnormalized
left-translation Hecke operator
`(z_{g_1,...,g_k} f)(x) = ∑_{j=1}^k (f(g_j x) + f(g_j⁻¹ x))`
on `L²(SU(d))` has a spectral gap: the supremum `λ_1(z)` of its eigenvalues on the orthogonal
complement of the constant functions in `L²(SU(d))` satisfies `λ_1(z) < 2k`. -/
def BourgainGamburd_Theorem1 : Prop :=
  ∀ (d k : ℕ), 2 ≤ d → 2 ≤ k →
    letI : MeasurableSpace (Matrix.specialUnitaryGroup (Fin d) ℂ) := borel _
    ∀ (g : Fin k → Matrix.specialUnitaryGroup (Fin d) ℂ),
      Function.Injective g →
      (∀ j r c, IsAlgebraic ℚ ((g j).1 r c)) →
      (∀ P : MvPolynomial (Fin d × Fin d) ℂ,
        (∀ M ∈ Subgroup.closure (Set.range g), MvPolynomial.eval (fun p => M.1 p.1 p.2) P = 0) →
        ∀ A : Matrix (Fin d) (Fin d) ℂ, A.det = 1 →
          MvPolynomial.eval (fun p => A p.1 p.2) P = 0) →
      ∃ L : ℝ, L < 2 * (k : ℝ) ∧
        ∀ (μ : Measure (Matrix.specialUnitaryGroup (Fin d) ℂ))
          [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant],
        ∀ (f : Matrix.specialUnitaryGroup (Fin d) ℂ → ℂ),
          MemLp f 2 μ → ¬(f =ᵐ[μ] 0) → (∫ x, f x ∂μ) = 0 →
          ∀ b : ℝ,
            (∀ᵐ x ∂μ, (∑ j, (f (g j * x) + f ((g j)⁻¹ * x))) = (b : ℂ) * f x) →
            b ≤ L

/-! ### Instantiation on the eleven determinant-one physical slots -/

/-- Basis reindexing `Two ≃ Fin 4`. -/
def twoEquivFin4 : Two ≃ Fin 4 := wordEquiv 2

/-- Reindexing isomorphism `SU(Two) ≃* SU(Fin 4)`. -/
def suTwoEquivFin4 : LocalSU ≃* Matrix.specialUnitaryGroup (Fin 4) ℂ where
  toFun A :=
    ⟨A.1.submatrix twoEquivFin4.symm twoEquivFin4.symm, by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨WCirc.submatrix_equiv_mem_unitaryGroup A.2.1 _, ?_⟩
      rw [Matrix.det_submatrix_equiv_self]
      exact A.2.2⟩
  invFun B :=
    ⟨B.1.submatrix twoEquivFin4 twoEquivFin4, by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨WCirc.submatrix_equiv_mem_unitaryGroup B.2.1 _, ?_⟩
      rw [Matrix.det_submatrix_equiv_self]
      exact B.2.2⟩
  left_inv A := by
    apply Subtype.ext; ext x y
    simp [Matrix.submatrix_apply]
  right_inv B := by
    apply Subtype.ext; ext x y
    simp [Matrix.submatrix_apply]
  map_mul' A B := by
    apply Subtype.ext
    exact (Matrix.submatrix_mul_equiv A.1 B.1 _ _ _).symm

theorem continuous_suTwoEquivFin4 : Continuous suTwoEquivFin4 := by
  apply continuous_induced_rng.mpr
  apply continuous_pi; intro r; apply continuous_pi; intro c
  exact (continuous_apply (twoEquivFin4.symm c)).comp
    ((continuous_apply (twoEquivFin4.symm r)).comp continuous_subtype_val)

theorem continuous_suTwoEquivFin4_symm : Continuous suTwoEquivFin4.symm := by
  apply continuous_induced_rng.mpr
  apply continuous_pi; intro r; apply continuous_pi; intro c
  exact (continuous_apply (twoEquivFin4 c)).comp
    ((continuous_apply (twoEquivFin4 r)).comp continuous_subtype_val)

theorem norm_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) : ‖M.submatrix e e‖ ≤ ‖M‖ := by
  rw [← Channels.norm_toOp, ← Channels.norm_toOp]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hsq : ‖Channels.toOp (M.submatrix e e) v‖ ^ 2 ≤ (‖Channels.toOp M‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hL : ∑ a : α, ‖(Channels.toOp (M.submatrix e e) v) a‖ ^ 2 =
        ∑ b : β, ‖(M *ᵥ fun c => v (e.symm c)) b‖ ^ 2 := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 2
      simp only [Channels.toOp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun a' _ => by simp
    have hR : ∑ a : α, ‖v a‖ ^ 2 = ∑ b : β, ‖v (e.symm b)‖ ^ 2 :=
      (Equiv.sum_comp e.symm (fun a => ‖v a‖ ^ 2)).symm
    rw [hL, hR]
    exact Channels.sum_norm_sq_mulVec_le M (fun c => v (e.symm c))
  nlinarith [norm_nonneg (Channels.toOp (M.submatrix e e) v),
    mul_nonneg (norm_nonneg (Channels.toOp M)) (norm_nonneg v)]

/-- **Instantiation of Bourgain-Gamburd Theorem 1 for the eleven physical lifts `liftSlot`.**
From `Cited.Boykin_Sec3` and `BourgainGamburd_Theorem1`, there exists `L < 22` upper-bounding
every real eigenvalue of the unnormalized left-translation Hecke operator for `liftSlot` on
continuous mean-zero `L²` functions on `LocalSU`. -/
theorem g11_bg_gap (hB : Cited.Boykin_Sec3) (hBG : BourgainGamburd_Theorem1) :
    letI : MeasurableSpace LocalSU := borel _
    ∃ L : ℝ, L < 22 ∧
      ∀ (μ : Measure LocalSU) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant],
      ∀ (f : LocalSU → ℂ), Continuous f → MemLp f 2 μ → ¬(f =ᵐ[μ] 0) →
        (∫ g, f g ∂μ) = 0 → ∀ b : ℝ,
        (∀ g, (∑ j, (f (liftSlot j * g) + f ((liftSlot j)⁻¹ * g))) = (b : ℂ) * f g) →
        b ≤ L := by
  let : MeasurableSpace LocalSU := borel _
  have : BorelSpace LocalSU := ⟨rfl⟩
  let : MeasurableSpace (Matrix.specialUnitaryGroup (Fin 4) ℂ) := borel _
  have : BorelSpace (Matrix.specialUnitaryGroup (Fin 4) ℂ) := ⟨rfl⟩
  let g4 : Fin 11 → Matrix.specialUnitaryGroup (Fin 4) ℂ := fun j => suTwoEquivFin4 (liftSlot j)
  have hinj : Function.Injective g4 := by
    intro i j hij
    have h1 : liftSlot i = liftSlot j := suTwoEquivFin4.injective hij
    exact g11_injective (congrArg Subtype.val h1)
  have halg : ∀ j r c, IsAlgebraic ℚ ((g4 j).1 r c) := fun j r c =>
    g11_algebraic j (twoEquivFin4.symm r) (twoEquivFin4.symm c)
  have hU2Q : CliffordTUniversal := cliffordTUniversal_of_boykin hB
  have hdense : ∀ V : Matrix.specialUnitaryGroup (Fin 4) ℂ, ∀ ε : ℝ, 0 < ε →
      ∃ M ∈ Subgroup.closure (Set.range g4), ‖V.1 - M.1‖ ≤ ε := by
    intro V ε hε
    let V2 : LocalSU := suTwoEquivFin4.symm V
    obtain ⟨w, hw⟩ := g11_universalSU hU2Q V2.1 V2.2 ε hε
    let M2 : LocalSU := (w.map liftSlot).prod
    have hprod_val : ∀ ws : List (Fin 11), ((ws.map liftSlot).prod).1 = (ws.map G11).prod := by
      intro ws
      induction ws with
      | nil => rfl
      | cons j ws ih =>
        change G11 j * (ws.map liftSlot).prod.1 = G11 j * (ws.map G11).prod
        rw [ih]
    have hM2_val : M2.1 = (w.map G11).prod := hprod_val w
    have hM4_mem : suTwoEquivFin4 M2 ∈ Subgroup.closure (Set.range g4) := by
      have h1 : suTwoEquivFin4 M2 = (w.map g4).prod := by
        dsimp only [M2, g4]
        rw [map_list_prod, List.map_map]
        rfl
      rw [h1]
      exact Subgroup.list_prod_mem _ fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        exact Subgroup.subset_closure ⟨j, rfl⟩
    refine ⟨suTwoEquivFin4 M2, hM4_mem, ?_⟩
    have hsub : V.1 - (suTwoEquivFin4 M2).1 =
        (V2.1 - M2.1).submatrix twoEquivFin4.symm twoEquivFin4.symm := by
      ext r c
      simp [V2, suTwoEquivFin4, Matrix.submatrix_apply]
    rw [hsub]
    calc ‖(V2.1 - M2.1).submatrix twoEquivFin4.symm twoEquivFin4.symm‖
        ≤ ‖V2.1 - M2.1‖ := norm_submatrix_equiv twoEquivFin4.symm _
      _ = ‖V2.1 - (w.map G11).prod‖ := by rw [hM2_val]
      _ ≤ ε := hw
  have hzar : ∀ P : MvPolynomial (Fin 4 × Fin 4) ℂ,
      (∀ M ∈ Subgroup.closure (Set.range g4), MvPolynomial.eval (fun p => M.1 p.1 p.2) P = 0) →
      ∀ A : Matrix (Fin 4) (Fin 4) ℂ, A.det = 1 →
        MvPolynomial.eval (fun p => A p.1 p.2) P = 0 :=
    fun P hP A hA => zariskiDense_of_dense_su (Subgroup.closure (Set.range g4)) hdense P hP A hA
  obtain ⟨L, hL, hbound⟩ := hBG 4 11 (by decide) (by decide) g4 hinj halg hzar
  refine ⟨L, by norm_num at hL ⊢; linarith, ?_⟩
  intro μ hprob hleft f hfc hlp hnz hmean b heig
  have hm : Measurable suTwoEquivFin4 := continuous_suTwoEquivFin4.measurable
  have hms : Measurable suTwoEquivFin4.symm := continuous_suTwoEquivFin4_symm.measurable
  let μ4 : Measure (Matrix.specialUnitaryGroup (Fin 4) ℂ) := μ.map suTwoEquivFin4
  have hprob4 : IsProbabilityMeasure μ4 :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hprob
  have hleft4 : μ4.IsMulLeftInvariant := by
    constructor
    intro a
    have ha : Measurable (fun x : Matrix.specialUnitaryGroup (Fin 4) ℂ => a * x) :=
      (continuous_const.mul continuous_id).measurable
    have hb : Measurable (fun x : LocalSU => suTwoEquivFin4.symm a * x) :=
      (continuous_const.mul continuous_id).measurable
    rw [Measure.map_map ha hm]
    have hcomm : (fun x => a * x) ∘ suTwoEquivFin4 =
        suTwoEquivFin4 ∘ (fun x => suTwoEquivFin4.symm a * x) := by
      funext x; simp [map_mul]
    rw [hcomm, ← Measure.map_map hm hb, map_mul_left_eq_self]
  let f4 : Matrix.specialUnitaryGroup (Fin 4) ℂ → ℂ := fun y => f (suTwoEquivFin4.symm y)
  have hf4c : Continuous f4 := hfc.comp continuous_suTwoEquivFin4_symm
  have hf4lp : MemLp f4 2 μ4 :=
    hf4c.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf4nz : ¬(f4 =ᵐ[μ4] 0) := by
    intro hz
    have hz' : ∀ᵐ x ∂μ, f4 (suTwoEquivFin4 x) = 0 :=
      ae_of_ae_map hm.aemeasurable hz
    apply hnz
    filter_upwards [hz'] with x hx
    simpa [f4] using hx
  have hf4mean : (∫ y, f4 y ∂μ4) = 0 := by
    rw [integral_map hm.aemeasurable hf4c.aestronglyMeasurable]
    simpa [f4] using hmean
  have hf4eig : ∀ᵐ y ∂μ4, (∑ j, (f4 (g4 j * y) + f4 ((g4 j)⁻¹ * y))) = (b : ℂ) * f4 y := by
    refine Filter.Eventually.of_forall fun y => ?_
    have h := heig (suTwoEquivFin4.symm y)
    simpa only [f4, g4, map_mul, map_inv, MulEquiv.symm_apply_apply] using h
  exact hbound μ4 f4 hf4lp hf4nz hf4mean b hf4eig

end LinearQuerySynthesis.RandomSubcubic.Published
end
