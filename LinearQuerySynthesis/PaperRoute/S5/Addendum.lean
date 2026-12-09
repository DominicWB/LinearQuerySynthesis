/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Assembly
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_B_scan
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_B_phase
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_B_rec
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_B_exact
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_WF

/-!
# Appendix F: three short claims on balanced factors, uncomputation and rank

* (a) `exists_balanced_factors`: a matrix `D` of rank at most `h` with `‖D‖ ≤ r` is
  `X Yᴴ` with `s × h` factors of norm at most `√r` (each singular value split equally, from the
  spectral theorem for `Dᴴ D`); `exists_balanced_factors_blkD` is the same at `blkD V`.
* (b) last sentence, `w_erased_exactly`: on the clean inputs of the finite template
  `tmplT`, the classical stage writes `w` as a function of `(λ, j)`, and at the output `w` and
  every other register the classical stage writes are exactly zero on every basis state in the
  support, with `λ, j` preserved. The amplitude stage keeps these wires on clean columns
  (`ck_amp`); the classical stage acts on them only (`gateIn_load`), so it commutes with any XOR
  pattern on the other wires, and its adjoint undoes it exactly.
* (c) `scaled_unitary_full_numerical_rank` (`D = r V₀`), `swap_example`
  (`D = 0`, `F(Z) = I_{k-s} ⊕ Z`) and `eliminated_unit_eigenvalues` (`e - k` eigenvalues one).

The lemmas `Spec_B_scan_holds`, `Spec_B_phase_holds`, `Spec_B_rec_holds`,
`Spec_WF_holds` and the classical lemmas of `P_Spec_B_exact` are used by (b) only.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace LinearQuerySynthesis

namespace Sec6

open Matrix

namespace Addendum

section Balanced

variable {s h : ℕ}

/-- **"A singular-value decomposition gives such factors by splitting each singular
value equally between the two matrices."** If `D` has rank at most `h` and `‖D‖ ≤ r`, then
`D = X Yᴴ` with `s × h` factors `‖X‖, ‖Y‖ ≤ √r`. With `Dᴴ D = U diag(σ²) Uᴴ` and `W = D U`, the
factors are `X = W diag(σ^{-1/2}) E` and `Y = U diag(σ^{1/2}) E`, where `E` places the at most `h`
nonzero singular values into `h` columns: each factor carries `√σᵢ ≤ √r`. -/
theorem exists_balanced_factors {r : ℝ} (D : Matrix (Fin s) (Fin s) ℂ) (hrank : D.rank ≤ h)
    (hD : ‖D‖ ≤ r) :
    ∃ X Y : Matrix (Fin s) (Fin h) ℂ, D = X * Yᴴ ∧ ‖X‖ ≤ Real.sqrt r ∧ ‖Y‖ ≤ Real.sqrt r := by
  classical
  have hr0 : 0 ≤ r := (norm_nonneg D).trans hD
  set hA := isHermitian_conjTranspose_mul_self D with hAdef
  set U : Matrix (Fin s) (Fin s) ℂ := (hA.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℂ)
    with hUdef
  set lam : Fin s → ℝ := hA.eigenvalues with hlam
  have hU : U ∈ unitaryGroup (Fin s) ℂ := hA.eigenvectorUnitary.2
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  have hUU' : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using hU.2
  have hdiag : Uᴴ * (Dᴴ * D) * U = diagonal (fun i => (lam i : ℂ)) := by
    have := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    simp only [star_eq_conjTranspose] at this
    exact this
  set W := D * U with hWdef
  have hWW : Wᴴ * W = diagonal (fun i => (lam i : ℂ)) := by
    rw [hWdef, conjTranspose_mul, ← hdiag]; simp only [Matrix.mul_assoc]
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => eigenvalues_conjTranspose_mul_self_nonneg D i
  have hlamr : ∀ i, lam i ≤ r ^ 2 := by
    intro i
    have h1 : ‖(diagonal (fun i => (lam i : ℂ)))‖ = ‖D‖ ^ 2 := by
      rw [← hWW, norm_conjTranspose_mul_self', hWdef, norm_mul_unitary hU]
    have h2 : ‖((lam i : ℂ))‖ ≤ ‖(diagonal (fun i => (lam i : ℂ)))‖ := by
      rw [l2_opNorm_diagonal]; exact norm_le_pi_norm (fun i => (lam i : ℂ)) i
    have h3 : ‖((lam i : ℂ))‖ = lam i := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam0 i)]
    have h4 : ‖D‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg D) hD 2
    linarith
  -- the nonzero eigenvalues number `rank D ≤ h`: an embedding of their indices into `Fin h`
  have hcard : Fintype.card {i // lam i ≠ 0} ≤ Fintype.card (Fin h) := by
    rw [Fintype.card_fin, ← hA.rank_eq_card_non_zero_eigs, rank_conjTranspose_mul_self]
    exact hrank
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  set ev : Fin s → ℂ := fun i => if lam i = 0 then 0 else 1 with hev
  set E : Matrix (Fin s) (Fin h) ℂ :=
    Matrix.of fun i c => if hi : lam i = 0 then 0 else if e ⟨i, hi⟩ = c then 1 else 0 with hEdef
  have hEE : E * Eᴴ = diagonal ev := by
    ext i j
    simp only [hEdef, hev, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, diagonal_apply]
    by_cases hi : lam i = 0
    · simp [hi]
    · by_cases hj : lam j = 0
      · simp only [hj, dite_true, star_zero, mul_zero, Finset.sum_const_zero]
        split_ifs with hij
        · subst hij; exact absurd hj hi
        · rfl
      · simp only [hi, hj, dite_false, ite_false]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : e ⟨i, hi⟩ ≠ e ⟨j, hj⟩ := fun h' => hij (congrArg Subtype.val (e.injective h'))
          simp only [hij, ite_false]
          refine Finset.sum_eq_zero fun c _ => ?_
          by_cases hc : e ⟨i, hi⟩ = c
          · subst hc; simp [hne.symm]
          · simp [hc]
  have hE1 : ‖E‖ ≤ 1 := by
    have h1 : ‖E * Eᴴ‖ = ‖E‖ ^ 2 := by
      have := norm_conjTranspose_mul_self' Eᴴ
      rwa [conjTranspose_conjTranspose, norm_conjTranspose'] at this
    have h2 : ‖E * Eᴴ‖ ≤ 1 := by
      rw [hEE, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      simp only [hev]; split_ifs <;> simp
    rw [h1] at h2
    exact (pow_le_one_iff_of_nonneg (norm_nonneg E) two_ne_zero).1 h2
  -- the columns of `W = D U` with `λ_i = 0` vanish
  have hWe : W * diagonal ev = W := by
    have hz : W * diagonal (fun i => 1 - ev i) = 0 := by
      rw [← conjTranspose_mul_self_eq_zero, conjTranspose_mul, diagonal_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hWW, diagonal_mul_diagonal,
        diagonal_mul_diagonal]
      convert diagonal_zero (n := Fin s) (α := ℂ) using 2
      funext i
      simp only [hev, Pi.star_apply]
      by_cases hi : lam i = 0 <;> simp [hi]
    have hsum : W * diagonal ev + W * diagonal (fun i => 1 - ev i) = W := by
      rw [← Matrix.mul_add, diagonal_add]
      simp
    rw [hz, add_zero] at hsum
    exact hsum
  -- the quarter powers `λ_i^{1/4}`
  set q : Fin s → ℝ := fun i => Real.sqrt (Real.sqrt (lam i)) with hqdef
  have hq0 : ∀ i, q i = 0 ↔ lam i = 0 := fun i => by
    simp only [hqdef, Real.sqrt_eq_zero (Real.sqrt_nonneg _), Real.sqrt_eq_zero (hlam0 i)]
  have hqq : ∀ i, q i * q i = Real.sqrt (lam i) := fun i =>
    Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hqr : ∀ i, q i ≤ Real.sqrt r := fun i => by
    refine Real.sqrt_le_sqrt ?_
    calc Real.sqrt (lam i) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt (hlamr i)
      _ = r := Real.sqrt_sq hr0
  -- the balanced factors
  refine ⟨W * diagonal (fun i => ((q i : ℂ))⁻¹) * E, U * diagonal (fun i => (q i : ℂ)) * E,
    ?_, ?_, ?_⟩
  · have hdq : (diagonal (fun i => (q i : ℂ)))ᴴ = diagonal (fun i => (q i : ℂ)) := by
      rw [diagonal_conjTranspose]
      congr 1; funext i; simp
    have hpt : (fun i => ((q i : ℂ))⁻¹ * ev i * (q i : ℂ)) = ev := by
      funext i
      by_cases hi : lam i = 0
      · simp [hev, hi]
      · have hqi : (q i : ℂ) ≠ 0 := by exact_mod_cast fun h => hi ((hq0 i).1 h)
        simp only [hev, hi, ite_false, mul_one]
        exact inv_mul_cancel₀ hqi
    calc D = D * U * Uᴴ := by rw [Matrix.mul_assoc, hUU', Matrix.mul_one]
      _ = W * diagonal ev * Uᴴ := by rw [hWe]
      _ = W * diagonal (fun i => ((q i : ℂ))⁻¹ * ev i * (q i : ℂ)) * Uᴴ := by rw [hpt]
      _ = W * diagonal (fun i => ((q i : ℂ))⁻¹) * E *
            (U * diagonal (fun i => (q i : ℂ)) * E)ᴴ := by
          rw [conjTranspose_mul, conjTranspose_mul, hdq, ← diagonal_mul_diagonal,
            ← diagonal_mul_diagonal, ← hEE]
          simp only [Matrix.mul_assoc]
  · have hWg : ‖W * diagonal (fun i => ((q i : ℂ))⁻¹)‖ ≤ Real.sqrt r := by
      have h1 : ‖W * diagonal (fun i => ((q i : ℂ))⁻¹)‖ ^ 2 =
          ‖diagonal (fun i => (((q i)⁻¹ * lam i * (q i)⁻¹ : ℝ) : ℂ))‖ := by
        rw [← norm_conjTranspose_mul_self', conjTranspose_mul, diagonal_conjTranspose,
          Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hWW, diagonal_mul_diagonal,
          diagonal_mul_diagonal]
        congr 2; funext i; push_cast
        simp only [Pi.star_apply, RCLike.star_def, map_inv₀, Complex.conj_ofReal]; ring
      have h2 : ‖diagonal (fun i => (((q i)⁻¹ * lam i * (q i)⁻¹ : ℝ) : ℂ))‖ ≤ r := by
        rw [l2_opNorm_diagonal]
        refine (pi_norm_le_iff_of_nonneg hr0).2 fun i => ?_
        have hnn : 0 ≤ (q i)⁻¹ * lam i * (q i)⁻¹ :=
          mul_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hlam0 i))
            (inv_nonneg.2 (Real.sqrt_nonneg _))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        by_cases hi : lam i = 0
        · simp [hi, hr0]
        · have hqi : q i ≠ 0 := fun h => hi ((hq0 i).1 h)
          have e1 : (q i)⁻¹ * lam i * (q i)⁻¹ = Real.sqrt (lam i) := by
            rw [mul_comm, ← mul_assoc, ← mul_inv, hqq, ← div_eq_inv_mul,
              Real.div_sqrt]
          rw [e1]
          calc Real.sqrt (lam i) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt (hlamr i)
            _ = r := Real.sqrt_sq hr0
      rw [← Real.sqrt_sq (norm_nonneg (W * diagonal (fun i => ((q i : ℂ))⁻¹)))]
      exact Real.sqrt_le_sqrt (h1 ▸ h2)
    calc _ ≤ ‖W * diagonal (fun i => ((q i : ℂ))⁻¹)‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ Real.sqrt r * 1 :=
          mul_le_mul hWg hE1 (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt r := mul_one _
  · have hUq : ‖U * diagonal (fun i => (q i : ℂ))‖ ≤ Real.sqrt r := by
      rw [norm_unitary_mul hU, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg r)).2 fun i => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hqr i
    calc _ ≤ ‖U * diagonal (fun i => (q i : ℂ))‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ Real.sqrt r * 1 :=
          mul_le_mul hUq hE1 (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt r := mul_one _

/-- (a) at the eliminated block of Appendix F: the factors consumed by `labelled_columns`. -/
theorem exists_balanced_factors_blkD {k : ℕ} {r : ℝ}
    (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (hrank : (blkD V).rank ≤ h)
    (hD : ‖blkD V‖ ≤ r) :
    ∃ X Y : Matrix (Fin s) (Fin h) ℂ,
      blkD V = X * Yᴴ ∧ ‖X‖ ≤ Real.sqrt r ∧ ‖Y‖ ≤ Real.sqrt r :=
  exists_balanced_factors (blkD V) hrank hD

end Balanced

/-! ### (c) the two examples and the eigenvalue-one bound -/

section Examples

variable {s : ℕ}

/-- The singular values of `D`: the square roots of the eigenvalues of `Dᴴ D`, the notion
used in (a). -/
noncomputable def singVals (D : Matrix (Fin s) (Fin s) ℂ) : Fin s → ℝ :=
  fun i => Real.sqrt ((isHermitian_conjTranspose_mul_self D).eigenvalues i)

/-- The number of singular values of `D` above the tolerance `τ`. -/
noncomputable def numRank (D : Matrix (Fin s) (Fin s) ℂ) (τ : ℝ) : ℕ :=
  Fintype.card {i // τ < singVals D i}

theorem scaled_unitary_singVals {r : ℝ} (hr : 0 ≤ r) {V₀ : Matrix (Fin s) (Fin s) ℂ}
    (hV₀ : V₀ ∈ unitaryGroup (Fin s) ℂ) (i : Fin s) :
    singVals ((r : ℂ) • V₀) i = r := by
  classical
  set hA := isHermitian_conjTranspose_mul_self ((r : ℂ) • V₀) with hAdef
  set U : Matrix (Fin s) (Fin s) ℂ := (hA.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℂ)
    with hUdef
  have hU : U ∈ unitaryGroup (Fin s) ℂ := hA.eigenvectorUnitary.2
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  have hVV : V₀ᴴ * V₀ = 1 := by simpa [star_eq_conjTranspose] using hV₀.1
  have hdiag : Uᴴ * (((r : ℂ) • V₀)ᴴ * ((r : ℂ) • V₀)) * U =
      diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    have := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    simp only [star_eq_conjTranspose] at this
    exact this
  have hsq : ((r : ℂ) • V₀)ᴴ * ((r : ℂ) • V₀) = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hVV, smul_smul]
    congr 1
    simp [pow_two]
  have key : Uᴴ * (((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ)) * U =
      diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    rw [← hsq]; exact hdiag
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU] at key
  have hi := congrFun (congrFun key i) i
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, diagonal_apply_eq]
    at hi
  have hev : hA.eigenvalues i = r ^ 2 := by exact_mod_cast hi.symm
  change Real.sqrt (hA.eigenvalues i) = r
  rw [hev, Real.sqrt_sq hr]

/-- **First example.** `D = r V₀` with `V₀` unitary: every singular value equals
`r`, so at every tolerance `τ < r` all `s` singular values exceed `τ`, and no matrix of rank
below `s` lies within `τ` of `D` in operator norm. -/
theorem scaled_unitary_full_numerical_rank {r : ℝ} (hr : 0 ≤ r)
    {V₀ : Matrix (Fin s) (Fin s) ℂ} (hV₀ : V₀ ∈ unitaryGroup (Fin s) ℂ) :
    (∀ i, singVals ((r : ℂ) • V₀) i = r) ∧
    ∀ τ : ℝ, τ < r →
      numRank ((r : ℂ) • V₀) τ = s ∧
      ∀ E : Matrix (Fin s) (Fin s) ℂ, ‖(r : ℂ) • V₀ - E‖ ≤ τ → E.rank = s := by
  classical
  refine ⟨scaled_unitary_singVals hr hV₀, fun τ hτ => ⟨?_, fun E hE => ?_⟩⟩
  · rw [numRank, Fintype.card_subtype]
    rw [Finset.filter_true_of_mem fun i _ => (scaled_unitary_singVals hr hV₀ i).symm ▸ hτ]
    simp
  · by_contra hne
    have hlt : E.rank < s := lt_of_le_of_ne (by simpa using E.rank_le_card_width) hne
    -- `E` is singular: a nonzero kernel vector `v`
    have hdet : E.det = 0 := by
      by_contra hd
      have hu : IsUnit E := (isUnit_iff_isUnit_det E).2 (Ne.isUnit hd)
      have := E.rank_of_isUnit hu
      simp at this
      omega
    obtain ⟨v, hv0, hEv⟩ := (exists_mulVec_eq_zero_iff (M := E)).2 hdet
    set Pv : Matrix (Fin s) Unit ℂ := Matrix.of fun i _ => v i with hPv
    have hEP : E * Pv = 0 := by
      ext i u
      have := congrFun hEv i
      simpa [hPv, Matrix.mul_apply, mulVec, dotProduct] using this
    have hP0 : 0 < ‖Pv‖ := by
      refine norm_pos_iff.2 fun h0 => hv0 ?_
      funext i
      have := congrFun (congrFun h0 i) ()
      simpa [hPv] using this
    have hkey : ‖((r : ℂ) • V₀ - E) * Pv‖ = r * ‖Pv‖ := by
      rw [Matrix.sub_mul, hEP, sub_zero, Matrix.smul_mul, norm_smul, norm_unitary_mul hV₀,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    have hle : r * ‖Pv‖ ≤ τ * ‖Pv‖ := by
      rw [← hkey]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
    have := le_of_mul_le_mul_right hle hP0
    linarith

section Swap

variable {k : ℕ}

/-- The retained coordinates split as `Fin k ≃ Fin (k - s) ⊕ Fin s` (for `s ≤ k`): the last `s`
retained coordinates `k - s + b` are the ones swapped. -/
def splitRet (hsk : s ≤ k) : Fin k ≃ Fin (k - s) ⊕ Fin s :=
  (finCongr (Nat.sub_add_cancel hsk).symm).trans finSumFinEquiv.symm

/-- **The swap of the construction**: the eliminated coordinate `b` and the retained coordinate
`k - s + b` are exchanged, `b < s`; every other retained coordinate is fixed. -/
def swapPerm (hsk : s ≤ k) : Equiv.Perm (Fin k ⊕ Fin s) :=
  ((Equiv.sumCongr (splitRet hsk) (Equiv.refl (Fin s))).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      (Equiv.sumAssoc _ _ _).symm))).trans
    (Equiv.sumCongr (splitRet hsk) (Equiv.refl (Fin s))).symm

theorem swapPerm_inl_inl (hsk : s ≤ k) (a : Fin (k - s)) :
    swapPerm hsk (Sum.inl ((splitRet hsk).symm (Sum.inl a))) =
      Sum.inl ((splitRet hsk).symm (Sum.inl a)) := by
  simp [swapPerm]

theorem swapPerm_inl_inr (hsk : s ≤ k) (b : Fin s) :
    swapPerm hsk (Sum.inl ((splitRet hsk).symm (Sum.inr b))) = Sum.inr b := by
  simp [swapPerm]

theorem swapPerm_inr (hsk : s ≤ k) (b : Fin s) :
    swapPerm hsk (Sum.inr b) = Sum.inl ((splitRet hsk).symm (Sum.inr b)) := by
  simp [swapPerm]

/-- **Second example.** For `s ≤ k` (the text swaps the `s` eliminated coordinates
with equally many retained ones), the permutation unitary of `swapPerm` has `D = 0`, and its
feedback is `F(Z) = I_{k-s} ⊕ Z` for every `Z`, in the coordinates `splitRet` of the retained
space (the swapped retained coordinates last). -/
theorem swap_example (hsk : s ≤ k) :
    permMat (swapPerm hsk) ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ ∧
    blkD (permMat (swapPerm hsk)) = 0 ∧
    ∀ Z : Matrix (Fin s) (Fin s) ℂ,
      feedback (permMat (swapPerm hsk)) Z =
        (fromBlocks (1 : Matrix (Fin (k - s)) (Fin (k - s)) ℂ) 0 0 Z).submatrix
          (splitRet hsk) (splitRet hsk) := by
  have hD : blkD (permMat (swapPerm hsk)) = 0 := by
    ext b b'
    simp [blkD, toBlocks₂₂, permMat, swapPerm_inr]
  refine ⟨permMat_mem_unitaryGroup _, hD, fun Z => ?_⟩
  ext i j
  obtain ⟨x, rfl⟩ := (splitRet hsk).symm.surjective i
  obtain ⟨y, rfl⟩ := (splitRet hsk).symm.surjective j
  rw [feedback, hD, zero_mul, sub_zero, inv_one, Matrix.mul_one]
  rcases x with a | b <;> rcases y with a' | b' <;>
    simp [Matrix.mul_apply, blkA, blkB, blkC, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, permMat,
      swapPerm_inl_inl, swapPerm_inl_inr, swapPerm_inr, fromBlocks, Matrix.one_apply]

end Swap

/-- **Last sentence of "If its eliminated dimension $e$ exceeds its retained dimension
$k$, then $D^\dagger D=I_e-B^\dagger B$ has at least $e-k$ eigenvalues equal to one."** For a
unitary colligation `V` on `k` retained and `e` eliminated coordinates (`Feedback.lean`:
`blkB V : Matrix (Fin k) (Fin e) ℂ`, retained rows and eliminated columns, and
`blkD V : Matrix (Fin e) (Fin e) ℂ`):
* `Dᴴ D = 1 - Bᴴ B`, the `(2,2)` block of `Vᴴ V = 1`;
* `e - k` is at most the dimension of the kernel of `1 - Dᴴ D`, that is, of the eigenspace
  `{x | Dᴴ D x = x}` of `Dᴴ D` for the eigenvalue one, because `1 - Dᴴ D = Bᴴ B` has rank at most
  `k`.

Formulation chosen: the eigenvalue-one eigenspace as the kernel of `(1 - Dᴴ D).mulVecLin`
(geometric multiplicity), so that rank-nullity applies with `Matrix.rank` as defined in Mathlib.
That this dimension is also the number of eigenvalues equal to one counted with multiplicity
holds because `Dᴴ D` is Hermitian (spectral theorem); that step is not proved here. `e - k` is
truncated subtraction in `ℕ`: no hypothesis `k < e` is needed, and for `e ≤ k` the bound is
trivial. -/
theorem eliminated_unit_eigenvalues {k e : ℕ} {V : Matrix (Fin k ⊕ Fin e) (Fin k ⊕ Fin e) ℂ}
    (hV : V ∈ unitaryGroup (Fin k ⊕ Fin e) ℂ) :
    (blkD V)ᴴ * blkD V = 1 - (blkB V)ᴴ * blkB V ∧
    e - k ≤ Module.finrank ℂ (LinearMap.ker (1 - (blkD V)ᴴ * blkD V).mulVecLin) := by
  have hsum := (conjTranspose_mul_self_blocks hV).2.2.2
  have hDD : (blkD V)ᴴ * blkD V = 1 - (blkB V)ᴴ * blkB V := eq_sub_of_add_eq' hsum
  refine ⟨hDD, ?_⟩
  rw [hDD, sub_sub_cancel]
  have hrk : ((blkB V)ᴴ * blkB V).rank ≤ k :=
    (rank_mul_le_right _ _).trans (rank_le_height _)
  have hrn := LinearMap.finrank_range_add_finrank_ker ((blkB V)ᴴ * blkB V).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  change ((blkB V)ᴴ * blkB V).rank + _ = e at hrn
  omega

end Examples

/-! ### (b) Generic facts on basis-state supports -/

section Support

open Gates

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **A unitary that keeps a set of basis states keeps it under its adjoint** (norm counting:
the rows and the columns of a unitary are unit vectors). -/
theorem keeps_set_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (T : ι → Prop) (h : ∀ x y, U x y ≠ 0 → T y → T x) :
    ∀ x y, Uᴴ x y ≠ 0 → T y → T x := by
  classical
  intro x y hxy hy
  by_contra hx
  have hyx : U y x ≠ 0 := by
    intro h0; apply hxy; rw [conjTranspose_apply, h0, star_zero]
  have hsq : ∀ a b, (‖U a b‖ ^ 2 : ℝ) = (U a b * star (U a b)).re := by
    intro a b
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsq' : ∀ a b, (‖U a b‖ ^ 2 : ℝ) = (star (U a b) * U a b).re := by
    intro a b; rw [mul_comm]; exact hsq a b
  have hrow : ∀ a, ∑ b, ‖U a b‖ ^ 2 = 1 := by
    intro a
    have e := congrFun (congrFun hU.2 a) a
    rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply_eq] at e
    simp_rw [hsq]
    rw [← Complex.re_sum]
    simp only [conjTranspose_apply] at e
    rw [e, Complex.one_re]
  have hcol : ∀ b, ∑ a, ‖U a b‖ ^ 2 = 1 := by
    intro b
    have e := congrFun (congrFun hU.1 b) b
    rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply_eq] at e
    simp_rw [hsq']
    rw [← Complex.re_sum]
    simp only [conjTranspose_apply] at e
    rw [e, Complex.one_re]
  set F := Finset.univ.filter T with hF
  have e1 : ∑ a ∈ F, ∑ b, ‖U a b‖ ^ 2 = ∑ b ∈ F, ∑ a, ‖U a b‖ ^ 2 := by
    simp only [hrow, hcol]
  have e2 : ∑ b ∈ F, ∑ a, ‖U a b‖ ^ 2 = ∑ b ∈ F, ∑ a ∈ F, ‖U a b‖ ^ 2 := by
    refine Finset.sum_congr rfl fun b hb => ?_
    refine (Finset.sum_subset (Finset.subset_univ F) fun a _ ha => ?_).symm
    have hb' : T b := (Finset.mem_filter.1 hb).2
    have ha' : ¬ T a := fun h' => ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    have h0 : U a b = 0 := by
      by_contra hne; exact ha' (h a b hne hb')
    simp [h0]
  have e3 : ∑ a ∈ F, ∑ b, ‖U a b‖ ^ 2 =
      ∑ a ∈ F, ∑ b ∈ F, ‖U a b‖ ^ 2 + ∑ a ∈ F, ∑ b ∈ Fᶜ, ‖U a b‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (Finset.sum_add_sum_compl F _).symm
  have e4 : ∑ b ∈ F, ∑ a ∈ F, ‖U a b‖ ^ 2 = ∑ a ∈ F, ∑ b ∈ F, ‖U a b‖ ^ 2 :=
    Finset.sum_comm
  have hzero : ∑ a ∈ F, ∑ b ∈ Fᶜ, ‖U a b‖ ^ 2 = 0 := by linarith
  have hyF : y ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
  have hxF : x ∈ Fᶜ := by simp [hF, hx]
  have hnn : ∀ a ∈ F, 0 ≤ ∑ b ∈ Fᶜ, ‖U a b‖ ^ 2 := fun a _ =>
    Finset.sum_nonneg fun b _ => sq_nonneg _
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero y hyF
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg ‖U y b‖)).1 h1 x hxF
  exact hyx (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

/-- Every nonzero entry of `M` joins basis states that agree on the wires in `S`. -/
def Keeps (S : W → Prop) (M : Matrix (W → Bool) (W → Bool) ℂ) : Prop :=
  ∀ x y, M x y ≠ 0 → ∀ w, S w → x w = y w

/-- Every nonzero entry of `M` at a column `y` with `C y` joins `y` to a basis state agreeing
with `y` on the wires in `S`. -/
def KeepsOn (C : (W → Bool) → Prop) (S : W → Prop) (M : Matrix (W → Bool) (W → Bool) ℂ) :
    Prop :=
  ∀ x y, M x y ≠ 0 → C y → ∀ w, S w → x w = y w

variable {S : W → Prop} {C : (W → Bool) → Prop}

omit [Fintype W] [DecidableEq W] in
theorem exists_of_mul_ne_zero {ι κ μ : Type*} [Fintype κ] {M : Matrix ι κ ℂ} {N : Matrix κ μ ℂ}
    {x : ι} {y : μ} (h : (M * N) x y ≠ 0) : ∃ z, M x z ≠ 0 ∧ N z y ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨z, left_ne_zero_of_mul hz, right_ne_zero_of_mul hz⟩

omit [Fintype W] [DecidableEq W] in
theorem keepsOn_of_keeps {M : Matrix (W → Bool) (W → Bool) ℂ} (h : Keeps S M) :
    KeepsOn C S M := fun x y hxy _ => h x y hxy

omit [Fintype W] [DecidableEq W] in
theorem keeps_mono {S' : W → Prop} (hS : ∀ w, S' w → S w) {M : Matrix (W → Bool) (W → Bool) ℂ}
    (h : Keeps S M) : Keeps S' M := fun x y hxy w hw => h x y hxy w (hS w hw)

omit [DecidableEq W] in
theorem keepsOn_one : KeepsOn C S (1 : Matrix (W → Bool) (W → Bool) ℂ) := by
  intro x y hxy _ w _
  by_contra hne
  apply hxy
  rw [Matrix.one_apply_ne]
  intro e; exact hne (congrFun e w)

theorem keepsOn_mul (hC : ∀ x y, (∀ w, S w → x w = y w) → C y → C x)
    {M N : Matrix (W → Bool) (W → Bool) ℂ} (hM : KeepsOn C S M) (hN : KeepsOn C S N) :
    KeepsOn C S (M * N) := by
  intro x y hxy hy w hw
  obtain ⟨z, h1, h2⟩ := exists_of_mul_ne_zero hxy
  have hzy := hN z y h2 hy
  exact (hM x z h1 (hC z y hzy hy) w hw).trans (hzy w hw)

theorem keepsOn_pow (hC : ∀ x y, (∀ w, S w → x w = y w) → C y → C x)
    {M : Matrix (W → Bool) (W → Bool) ℂ} (hM : KeepsOn C S M) :
    ∀ q : ℕ, KeepsOn C S (M ^ q)
  | 0 => by rw [pow_zero]; exact keepsOn_one
  | q + 1 => by rw [pow_succ]; exact keepsOn_mul hC (keepsOn_pow hC hM q) hM

theorem keepsOn_conjTranspose (hC : ∀ x y, (∀ w, S w → x w = y w) → C y → C x)
    {U : Matrix (W → Bool) (W → Bool) ℂ} (hU : U ∈ unitaryGroup (W → Bool) ℂ)
    (h : KeepsOn C S U) : KeepsOn C S Uᴴ := by
  intro x y hxy hy
  have key := keeps_set_conjTranspose hU (fun z => ∀ w, S w → z w = y w)
    (fun a b hab hb w hw => (h a b hab (hC b y hb hy) w hw).trans (hb w hw))
  exact key x y hxy fun _ _ => rfl

/-! #### Gates that keep or avoid a set of wires -/

/-- The gate changes no wire in `S` (its target is outside `S`, or it is diagonal). -/
def GateOK (S : W → Prop) : Gate W → Prop
  | .H i => ¬ S i
  | .X i => ¬ S i
  | .S _ => True
  | .T _ => True
  | .Tdg _ => True
  | .CNOT _ t => ¬ S t
  | .CCX _ _ t => ¬ S t

/-- Every wire of the gate is in `S`. -/
def GateIn (S : W → Prop) : Gate W → Prop
  | .H i => S i
  | .X i => S i
  | .S i => S i
  | .T i => S i
  | .Tdg i => S i
  | .CNOT c t => S c ∧ S t
  | .CCX c₁ c₂ t => S c₁ ∧ S c₂ ∧ S t

theorem keeps_onWire {i : W} {g : Matrix Bool Bool ℂ} (hi : ¬ S i) :
    Keeps S (Gate.onWire i g) := by
  intro x y hxy w hw
  simp only [Gate.onWire, Matrix.of_apply] at hxy
  by_cases hc : ∀ w, w ≠ i → x w = y w
  · exact hc w fun e => hi (e ▸ hw)
  · exact absurd (ite_eq_right hc) hxy

theorem keeps_onWire_diag {i : W} {g : Matrix Bool Bool ℂ} (hg : ∀ a b, a ≠ b → g a b = 0) :
    Keeps S (Gate.onWire i g) := by
  intro x y hxy w _
  simp only [Gate.onWire, Matrix.of_apply] at hxy
  by_cases hc : ∀ w, w ≠ i → x w = y w
  · rw [ite_eq_left hc] at hxy
    by_cases hw : w = i
    · subst hw; by_contra hne; exact hxy (hg _ _ hne)
    · exact hc w hw
  · exact absurd (ite_eq_right hc) hxy

omit [DecidableEq W] in
theorem keeps_basisMap {f : (W → Bool) → W → Bool} (hf : ∀ y w, S w → f y w = y w) :
    Keeps S (Gate.basisMap f) := by
  intro x y hxy w hw
  simp only [Gate.basisMap, Matrix.of_apply] at hxy
  by_cases e : x = f y
  · rw [e]; exact hf y w hw
  · exact absurd (ite_eq_right e) hxy

theorem keeps_gate {g : Gate W} (hg : GateOK S g) : Keeps S g.mat := by
  cases g with
  | H i => exact keeps_onWire hg
  | X i => exact keeps_onWire hg
  | S i => exact keeps_onWire_diag fun a b hab => diagonal_apply_ne _ hab
  | T i => exact keeps_onWire_diag fun a b hab => diagonal_apply_ne _ hab
  | Tdg i => exact keeps_onWire_diag fun a b hab => diagonal_apply_ne _ hab
  | CNOT c t =>
    refine keeps_basisMap fun y w hw => ?_
    simp only [Gate.cnotFun]
    exact Function.update_of_ne (fun (e : w = t) => hg (e ▸ hw)) _ _
  | CCX c₁ c₂ t =>
    refine keeps_basisMap fun y w hw => ?_
    simp only [Gate.ccxFun]
    exact Function.update_of_ne (fun (e : w = t) => hg (e ▸ hw)) _ _

theorem keeps_eval {c : Circ W} (hc : ∀ g ∈ c, GateOK S g) : Keeps S c.eval := by
  induction c with
  | nil =>
    intro x y hxy w _
    by_contra hne; apply hxy
    change (1 : Matrix (W → Bool) (W → Bool) ℂ) x y = 0
    rw [Matrix.one_apply_ne]; intro e; exact hne (congrFun e w)
  | cons g c ih =>
    intro x y hxy w hw
    change (Circ.eval c * g.mat) x y ≠ 0 at hxy
    obtain ⟨z, h1, h2⟩ := exists_of_mul_ne_zero hxy
    exact (ih (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg')) x z h1 w hw).trans
      (keeps_gate (hc g List.mem_cons_self) z y h2 w hw)

/-! #### Invariance under a XOR pattern on untouched wires -/

/-- The basis state `x` with the pattern `φ` XORed in. -/
def xr (φ x : W → Bool) : W → Bool := fun w => xor (x w) (φ w)

omit [Fintype W] [DecidableEq W] in
theorem xr_xr (φ x : W → Bool) : xr φ (xr φ x) = x := by
  funext w; simp [xr]

/-- `M` commutes with XORing the pattern `φ` into every basis state. -/
def ShiftInv (φ : W → Bool) (M : Matrix (W → Bool) (W → Bool) ℂ) : Prop :=
  ∀ x y, M (xr φ x) (xr φ y) = M x y

omit [DecidableEq W] in
theorem shiftInv_one (φ : W → Bool) : ShiftInv φ (1 : Matrix (W → Bool) (W → Bool) ℂ) := by
  intro x y
  by_cases e : x = y
  · subst e; simp
  · have e' : xr φ x ≠ xr φ y := fun h => e (by rw [← xr_xr φ x, h, xr_xr])
    rw [Matrix.one_apply_ne e, Matrix.one_apply_ne e']

theorem shiftInv_mul {φ : W → Bool} {M N : Matrix (W → Bool) (W → Bool) ℂ}
    (hM : ShiftInv φ M) (hN : ShiftInv φ N) : ShiftInv φ (M * N) := by
  intro x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let τ : Equiv.Perm (W → Bool) := Function.Involutive.toPerm (xr φ) (xr_xr φ)
  rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun z _ => ?_
  change M (xr φ x) (xr φ z) * N (xr φ z) (xr φ y) = M x z * N z y
  rw [hM, hN]

theorem shiftInv_gate {φ : W → Bool} {g : Gate W} (hg : GateIn S g)
    (hφ : ∀ w, S w → φ w = false) : ShiftInv φ g.mat := by
  have hxr : ∀ a b : W → Bool, xr φ a = xr φ b ↔ a = b := fun a b =>
    ⟨fun h => by rw [← xr_xr φ a, h, xr_xr], fun h => h ▸ rfl⟩
  have hon : ∀ (i : W) (G : Matrix Bool Bool ℂ), S i → ShiftInv φ (Gate.onWire i G) := by
    intro i G hi x y
    simp only [Gate.onWire, Matrix.of_apply, xr, hφ i hi, Bool.xor_false, Bool.xor_left_inj]
  cases g with
  | H i => exact hon i _ hg
  | X i => exact hon i _ hg
  | S i => exact hon i _ hg
  | T i => exact hon i _ hg
  | Tdg i => exact hon i _ hg
  | CNOT c t =>
    have hf : ∀ y, Gate.cnotFun c t (xr φ y) = xr φ (Gate.cnotFun c t y) := by
      intro y; funext w
      by_cases hw : w = t
      · subst hw; simp [Gate.cnotFun, xr, hφ _ hg.1, hφ _ hg.2]
      · simp [Gate.cnotFun, xr, Function.update_of_ne hw]
    intro x y
    simp only [Gate.mat, Gate.basisMap, Matrix.of_apply, hf, hxr]
  | CCX c₁ c₂ t =>
    have hf : ∀ y, Gate.ccxFun c₁ c₂ t (xr φ y) = xr φ (Gate.ccxFun c₁ c₂ t y) := by
      intro y; funext w
      by_cases hw : w = t
      · subst hw; simp [Gate.ccxFun, xr, hφ _ hg.1, hφ _ hg.2.1, hφ _ hg.2.2]
      · simp [Gate.ccxFun, xr, Function.update_of_ne hw]
    intro x y
    simp only [Gate.mat, Gate.basisMap, Matrix.of_apply, hf, hxr]

theorem shiftInv_eval {φ : W → Bool} {c : Circ W} (hc : ∀ g ∈ c, GateIn S g)
    (hφ : ∀ w, S w → φ w = false) : ShiftInv φ c.eval := by
  induction c with
  | nil => exact shiftInv_one φ
  | cons g c ih =>
    exact shiftInv_mul (ih fun g' hg' => hc g' (List.mem_cons_of_mem _ hg'))
      (shiftInv_gate (hc g List.mem_cons_self) hφ)

omit [Fintype W] [DecidableEq W] in
theorem gateOK_map {W₀ : Type*} {f : W₀ → W} (hf : ∀ v, ¬ S (f v)) (g : Gate W₀) :
    GateOK S (Gate.map f g) := by
  cases g <;> first | exact hf _ | trivial

omit [Fintype W] [DecidableEq W] in
theorem gateIn_map {W₀ : Type*} {f : W₀ → W} (hf : ∀ v, S (f v)) (g : Gate W₀) :
    GateIn S (Gate.map f g) := by
  cases g with
  | CNOT c t => exact ⟨hf c, hf t⟩
  | CCX c₁ c₂ t => exact ⟨hf c₁, hf c₂, hf t⟩
  | H i => exact hf i
  | X i => exact hf i
  | S i => exact hf i
  | T i => exact hf i
  | Tdg i => exact hf i

omit [Fintype W] [DecidableEq W] in
theorem forall_flatMap {α β : Type*} {p : β → Prop} (L : List α) (F : α → List β)
    (h : ∀ a ∈ L, ∀ x ∈ F a, p x) : ∀ x ∈ L.flatMap F, p x := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
  exact h a ha x hx

/-- The gate of a template gate (memory-controlled or not). -/
def baseG {M : Type*} : MGate W M → Gate W
  | .gate g => g
  | .ctl _ g => g

omit [Fintype W] [DecidableEq W] in
theorem mem_inst_base {M : Type*} {T : MCirc W M} {mem : M → Bool} {g : Gate W}
    (hg : g ∈ T.inst mem) : ∃ mg ∈ T, baseG mg = g := by
  obtain ⟨mg, hmg, hg'⟩ := List.mem_flatMap.1 hg
  refine ⟨mg, hmg, ?_⟩
  cases mg with
  | gate g₀ => simp only [MGate.inst, List.mem_singleton] at hg'; exact hg'.symm
  | ctl a g₀ =>
    simp only [MGate.inst] at hg'
    split_ifs at hg' with h
    · rw [List.mem_singleton] at hg'; exact hg'.symm
    · simp at hg'

/-- Every template gate lies in the wires `S`. -/
def AllIn {M : Type*} (S : W → Prop) (T : MCirc W M) : Prop := ∀ mg ∈ T, GateIn S (baseG mg)

omit [Fintype W] [DecidableEq W] in
theorem allIn_append {M : Type*} {T₁ T₂ : MCirc W M} (h₁ : AllIn S T₁) (h₂ : AllIn S T₂) :
    AllIn S (T₁ ++ T₂) := fun mg hmg => (List.mem_append.1 hmg).elim (h₁ mg) (h₂ mg)

omit [Fintype W] [DecidableEq W] in
theorem allIn_flatMap {M α : Type*} (L : List α) (F : α → MCirc W M)
    (h : ∀ a ∈ L, AllIn S (F a)) : AllIn S (L.flatMap F) :=
  forall_flatMap L F h

omit [Fintype W] [DecidableEq W] in
theorem allIn_lift {M : Type*} {c : Circ W} (hc : ∀ g ∈ c, GateIn S g) :
    AllIn S (Col.lift c : MCirc W M) := by
  intro mg hmg
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hmg
  exact hc g hg

omit [Fintype W] [DecidableEq W] in
theorem in_inst {M : Type*} {T : MCirc W M} (h : AllIn S T) (mem : M → Bool) :
    ∀ g ∈ T.inst mem, GateIn S g := by
  intro g hg
  obtain ⟨mg, hmg, rfl⟩ := mem_inst_base hg
  exact h mg hmg

omit [Fintype W] [DecidableEq W] in
theorem minst_flatMap {M α : Type*} (L : List α) (F : α → MCirc W M) (mem : M → Bool) :
    MCirc.inst (L.flatMap F) mem = L.flatMap fun x => (F x).inst mem := by
  simp [MCirc.inst, List.flatMap_assoc]

/-- A classical circuit has one nonzero entry per column, at its classical image. -/
theorem cl_entry {c : Circ W} (hc : ∀ g ∈ c, Col.IsCl g) {x y : W → Bool} (h : c.eval x y ≠ 0) :
    x = Col.clRun c y := by
  have e := congrFun (congrFun (Col.eval_mul_basisCols hc (fun _ : Unit => y)) x) ()
  simp only [Col.basisCols, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  by_contra hne
  exact h (by rw [e, ite_eq_right hne])

end Support

/-! ### (b) the computed `w` is erased exactly -/

section Erase

open Col Gates

variable {b k s h m P t wM wR wP : ℕ}

/-- The word registers written by the classical stage `loadT`: `C_j`, `Ā_{:,j}`, the phase words
`ẑ`, the iterates `Z v⁽τ⁾` (with `w = Z v⁽ᵗ⁾`), `Yᴴ Z v⁽τ⁾`, `v⁽τ⁾`, and the coefficient word. -/
def LoadReg : WordReg s h m t → Prop :=
  Sum.elim (fun _ => True) <| Sum.elim (fun _ => True) <| Sum.elim (fun _ => True) <|
    Sum.elim (fun _ => True) <| Sum.elim (fun _ => True) <| Sum.elim (fun _ => True) <|
    Sum.elim (fun _ => False) fun u => u = 0

/-- The wires the classical stage acts on: the label `λ`, the column index `j`, the ancillas, the
words of `LoadReg`, the phase words, the phase scratch and the multiply scratch. -/
def Fx : Wire b s h m P t wM wR wP → Prop :=
  Sum.elim (fun _ => True) <| Sum.elim (fun _ => True) <| Sum.elim (fun _ => False) <|
    Sum.elim (fun _ => False) <| Sum.elim (fun _ => True) <| Sum.elim (fun p => LoadReg p.1) <|
    Sum.elim (fun _ => True) <| Sum.elim (fun _ => True) <| Sum.elim (fun _ => True) fun _ => False

/-- The wires `Fx` and the output index `a`. -/
def FxA (w : Wire b s h m P t wM wR wP) : Prop := Fx w ∨ ∃ i, w = wA i

/-- A clean basis column: ladder ancillas and multiply scratch zero. -/
def Cln (y : Wire b s h m P t wM wR wP → Bool) : Prop :=
  (∀ a ∈ (ancs : List (Wire b s h m P t wM wR wP)), y a = false) ∧ ∀ i, y (wMulS i) = false

/-- The circuit keeps every wire of `Fx` on every clean basis column. -/
def CK (c : Circ (Wire b s h m P t wM wR wP)) : Prop := KeepsOn Cln Fx c.eval

theorem fx_wAnc (i : Fin (m + 1)) : Fx (wAnc i : Wire b s h m P t wM wR wP) := by
  simp [Fx, wAnc, wk]

theorem fx_ancs {a : Wire b s h m P t wM wR wP} (ha : a ∈ (ancs : List (Wire b s h m P t wM wR wP))) :
    Fx a := by
  obtain ⟨j, rfl⟩ := (SpecBExact.mem_ancs a).1 ha
  exact fx_wAnc _

theorem cln_of_agree (x y : Wire b s h m P t wM wR wP → Bool) (hxy : ∀ w, Fx w → x w = y w)
    (hy : Cln y) : Cln x :=
  ⟨fun a ha => by rw [hxy a (fx_ancs ha)]; exact hy.1 a ha,
    fun i => by rw [hxy _ (by simp [Fx, wMulS, wk])]; exact hy.2 i⟩

theorem ck_nil : CK ([] : Circ (Wire b s h m P t wM wR wP)) := keepsOn_one

theorem ck_append {c₁ c₂ : Circ (Wire b s h m P t wM wR wP)} (h₁ : CK c₁) (h₂ : CK c₂) :
    CK (c₁ ++ c₂) := by
  unfold CK; rw [Circ.eval_append]; exact keepsOn_mul cln_of_agree h₂ h₁

theorem ck_flatMap {α : Type*} (L : List α) (F : α → Circ (Wire b s h m P t wM wR wP))
    (h : ∀ a ∈ L, CK (F a)) : CK (L.flatMap F) := by
  induction L with
  | nil => exact ck_nil
  | cons a L ih =>
    rw [List.flatMap_cons]
    exact ck_append (h a List.mem_cons_self) (ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem ck_replicate (q : ℕ) {c : Circ (Wire b s h m P t wM wR wP)} (h : CK c) :
    CK (List.replicate q c).flatten := by
  induction q with
  | zero => exact ck_nil
  | succ q ih => rw [List.replicate_succ, List.flatten_cons]; exact ck_append h ih

theorem ck_of_gateOK {c : Circ (Wire b s h m P t wM wR wP)} (hc : ∀ g ∈ c, GateOK Fx g) :
    CK c := keepsOn_of_keeps (keeps_eval hc)

theorem ck_inst_adjoint {T : TM b k s h m P t wM wR wP} (hT : T.WF)
    (mem : ColMem k s h m P → Bool) (h : CK (T.inst mem)) : CK (T.adjoint.inst mem) := by
  unfold CK
  rw [MCirc.eval_inst_adjoint hT]
  exact keepsOn_conjTranspose cln_of_agree (Circ.eval_mem_unitaryGroup (MCirc.WF_inst hT mem)) h

/-- **An equality-flag sandwich** `eqF ++ M ++ eqF` whose middle changes no wire of `Fx` and not
the output index keeps `Fx`: the flag is computed into `anc 0` and uncomputed exactly. -/
theorem ck_sandwich (a₀ : Fin m → Bool) {M : Circ (Wire b s h m P t wM wR wP)}
    (hM : ∀ g ∈ M, GateOK FxA g) : CK (eqF wA a₀ ++ M ++ eqF wA a₀) := by
  have hE : ∀ g ∈ (eqF wA a₀ : Circ (Wire b s h m P t wM wR wP)), IsCl g :=
    SpecBExact.isCl_eqFlag _ _ _ _
  intro x y hxy hy w hw
  rw [Circ.eval_append, Circ.eval_append] at hxy
  obtain ⟨z, h1, h2⟩ := exists_of_mul_ne_zero hxy
  obtain ⟨z', h3, h4⟩ := exists_of_mul_ne_zero h2
  have ex := cl_entry hE h1
  have ez' := cl_entry hE h4
  have hzz := keeps_eval hM z z' h3
  rw [SpecBExact.clRun_eqF a₀ y hy.1] at ez'
  have hz_anc : ∀ a ∈ (ancs : List (Wire b s h m P t wM wR wP)), z a = false := by
    intro a ha
    obtain ⟨j, rfl⟩ := (SpecBExact.mem_ancs a).1 ha
    rw [hzz _ (Or.inl (fx_wAnc _)), ez', Function.update_of_ne]
    · exact hy.1 _ ha
    · intro e; exact Fin.succ_ne_zero j (SpecBExact.wAnc_injective e)
  rw [SpecBExact.clRun_eqF a₀ z hz_anc] at ex
  have hA : ∀ i, z (wA i) = y (wA i) := fun i => by
    rw [hzz _ (Or.inr ⟨i, rfl⟩), ez', Function.update_of_ne (SpecBExact.wA_ne_wAnc i 0)]
  subst ex
  by_cases hw0 : w = wAnc 0
  · subst hw0
    rw [Function.update_self, hzz _ (Or.inl hw), ez', Function.update_self]
    simp only [hA]
    cases y (wAnc 0) <;> cases decide (∀ i, y (wA i) = a₀ i) <;> rfl
  · rw [Function.update_of_ne hw0, hzz _ (Or.inl hw), ez', Function.update_of_ne hw0]

/-- **A multiply–accumulate** whose accumulator is outside `LoadReg` keeps `Fx` on clean columns
(`MulSem`: on clean scratch the operands and the scratch come back unchanged). -/
theorem ck_mulT {mul : Circ (MW P wM)}
    {g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ} (hmul : MulSem mul g)
    {rx ry ra : WordReg s h m t} (hxy : rx ≠ ry) (hxa : rx ≠ ra) (hya : ry ≠ ra)
    (hra : ¬ LoadReg ra) : CK (mulT mul rx ry ra : Circ (Wire b s h m P t wM wR wP)) := by
  have hinj : Function.Injective (mulEmb rx ry ra : MW P wM → Wire b s h m P t wM wR wP) := by
    intro x y e
    rcases x with x | x | x | x <;> rcases y with y | y | y | y <;>
      simp_all [mulEmb, wWd, wMulS, wk]
  intro x y hxy' hy w hw
  rw [mulT, Circ.eval_relabel hinj] at hxy'
  simp only [liftMat, Matrix.of_apply] at hxy'
  by_cases hoff : ∀ w', (∀ v, (mulEmb rx ry ra : MW P wM → Wire b s h m P t wM wR wP) v ≠ w') →
      x w' = y w'
  · rw [ite_eq_left hoff] at hxy'
    have e0 : y ∘ (mulEmb rx ry ra : MW P wM → Wire b s h m P t wM wR wP) =
        Sum.elim (fun c => y (wWd rx c)) (Sum.elim (fun c => y (wWd ry c))
          (Sum.elim (fun c => y (wWd ra c)) (zeros (Fin wM)))) := by
      funext v
      rcases v with v | v | v | v <;> simp [mulEmb, zeros, hy.2]
    have key := congrFun (congrFun (hmul (fun c => y (wWd rx c)) (fun c => y (wWd ry c))
      (fun c => y (wWd ra c))) (x ∘ (mulEmb rx ry ra : MW P wM → Wire b s h m P t wM wR wP))) ()
    rw [← e0] at key
    simp only [Matrix.mul_apply, ket, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
    rw [key] at hxy'
    have hx := (not_imp_comm.1 (fun h => ite_eq_right h)) hxy'
    by_cases hr : ∃ v, (mulEmb rx ry ra : MW P wM → Wire b s h m P t wM wR wP) v = w
    · obtain ⟨v, rfl⟩ := hr
      have hv := congrFun hx v
      rcases v with v | v | v | v
      · simpa [mulEmb] using hv
      · simpa [mulEmb] using hv
      · exact absurd (by simpa [mulEmb, Fx, wWd, wk] using hw) hra
      · simp only [Function.comp_apply, Sum.elim_inr, zeros] at hv
        simp only [mulEmb, Sum.elim_inr] at hv ⊢
        rw [hv, hy.2]
    · push Not at hr
      exact hoff w hr
  · exact absurd (ite_eq_right hoff) hxy'

/-! #### The amplitude stage keeps `Fx` -/

section Amp

variable {mul : Circ (MW P wM)} {g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ}
  (rot : Circ (RW P wR)) (cst : CWord (wl P) → Bool)

theorem ck_had : CK (hadT : Circ (Wire b s h m P t wM wR wP)) :=
  ck_of_gateOK fun g hg => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
    simp [GateOK, Fx, wA]

theorem ck_sel : CK (selT : Circ (Wire b s h m P t wM wR wP)) := by
  unfold selT
  refine ck_flatMap _ _ fun a₀ _ => ck_sandwich a₀ fun g hg => ?_
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hg
  simp [GateOK, FxA, Fx, LoadReg, wWd, wk, rY, rMisc, wA]

theorem ck_row (mem : ColMem k s h m P → Bool) :
    CK ((rowT : TM b k s h m P t wM wR wP).inst mem) := by
  unfold rowT
  rw [minst_flatMap]
  refine ck_flatMap _ _ fun a₀ _ => ?_
  rw [inst_append', inst_append', inst_lift]
  refine ck_sandwich a₀ fun g hg => ?_
  obtain ⟨mg, hmg, rfl⟩ := mem_inst_base hg
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hmg
  obtain ⟨i, c, -, rfl⟩ := hmg
  simp [baseG, GateOK, FxA, Fx, LoadReg, wWd, wk, rBr, wA]

theorem ck_dot (hmul : MulSem mul g) : CK (dotT mul : Circ (Wire b s h m P t wM wR wP)) := by
  unfold dotT
  exact ck_flatMap _ _ fun i _ => ck_mulT hmul (by simp [rBr, rZv]) (by simp [rBr, rY, rMisc])
    (by simp [rZv, rY, rMisc]) (by simp [LoadReg, rY, rMisc])

theorem ck_scale (hmul : MulSem mul g) :
    CK (scaleT mul cst : Circ (Wire b s h m P t wM wR wP)) := by
  have hc : CK (cstT cst : Circ (Wire b s h m P t wM wR wP)) := ck_of_gateOK fun g hg => by
    obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 hg
    split_ifs at hc
    · cases hc
      simp [GateOK, Fx, LoadReg, wWd, wk, rCst, rMisc]
  unfold scaleT
  exact ck_append (ck_append hc (ck_mulT hmul (by simp [rCst, rY, rMisc])
    (by simp [rCst, rYs, rMisc]) (by simp [rY, rYs, rMisc]) (by simp [LoadReg, rYs, rMisc]))) hc

theorem ck_entry (hmul : MulSem mul g) (mem : ColMem k s h m P → Bool) :
    CK ((entryT mul cst : TM b k s h m P t wM wR wP).inst mem) := by
  simp only [entryT, inst_append', inst_lift]
  exact ck_append (ck_append (ck_append (ck_append ck_sel (ck_row mem)) (ck_dot hmul))
    (ck_row mem)) (ck_scale cst hmul)

theorem ck_rot : CK (rotT rot : Circ (Wire b s h m P t wM wR wP)) := by
  refine ck_of_gateOK fun g hg => ?_
  rw [rotT, Circ.relabel, List.mem_map] at hg
  obtain ⟨g₀, -, rfl⟩ := hg
  refine gateOK_map (fun v => ?_) g₀
  rcases v with c | u | i <;> simp [rotEmb, Fx, LoadReg, wWd, wk, rYs, rMisc, wFlag, wRotS]

theorem ck_prep (hmul : MulSem mul g) (wEntry : (entryT mul cst : TM b k s h m P t wM wR wP).WF)
    (mem : ColMem k s h m P → Bool) :
    CK ((prepT mul rot cst : TM b k s h m P t wM wR wP).inst mem) := by
  simp only [prepT, inst_append', inst_lift]
  exact ck_append (ck_append (ck_append ck_had (ck_entry cst hmul mem)) (ck_rot rot))
    (ck_inst_adjoint wEntry mem (ck_entry cst hmul mem))

theorem ck_mcx : CK (mcx (List.ofFn wA) wFlag ancs : Circ (Wire b s h m P t wM wR wP)) := by
  intro x y hxy hy w hw
  have e := cl_entry (SpecBExact.isCl_mcx _ _ _) hxy
  rw [SpecBExact.clRun_mcx (List.ofFn wA) wFlag ancs (by simp [SpecBExact.length_ancs])
      (by simp only [List.mem_ofFn, not_exists]; exact SpecBExact.wA_ne_wFlag)
      (fun h => by
        obtain ⟨j, hj⟩ := (SpecBExact.mem_ancs _).1 h
        exact SpecBExact.wFlag_ne_wAnc _ hj.symm)
      SpecBExact.ancs_nodup
      (fun a ha h => by
        obtain ⟨j, rfl⟩ := (SpecBExact.mem_ancs a).1 ha
        obtain ⟨i, hi⟩ := List.mem_ofFn.1 h
        exact SpecBExact.wA_ne_wAnc _ _ hi)
      y hy.1] at e
  rw [e, Function.update_of_ne]
  rintro rfl
  simp [Fx, wFlag, wk] at hw

theorem ck_refl0 : CK (refl0T : Circ (Wire b s h m P t wM wR wP)) := by
  have hx : CK (xAll : Circ (Wire b s h m P t wM wR wP)) := ck_of_gateOK fun g hg => by
    rcases List.mem_cons.1 hg with rfl | hg
    · simp [GateOK, Fx, wFlag, wk]
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
      simp [GateOK, Fx, wA]
  have hH : CK ([Gate.H wFlag] : Circ (Wire b s h m P t wM wR wP)) := ck_of_gateOK fun g hg => by
    rw [List.mem_singleton] at hg
    subst hg
    simp [GateOK, Fx, wFlag, wk]
  unfold refl0T
  exact ck_append (ck_append (ck_append (ck_append hx hH) ck_mcx) hH) hx

theorem ck_pi : CK (piT : Circ (Wire b s h m P t wM wR wP)) :=
  ck_of_gateOK (by simp [piT, GateOK])

theorem ck_neg : CK (negT : Circ (Wire b s h m P t wM wR wP)) :=
  ck_of_gateOK (by simp [negT, GateOK, Fx, wFlag, wk])

theorem ck_flip : CK (flipT : Circ (Wire b s h m P t wM wR wP)) :=
  ck_of_gateOK (by simp [flipT, GateOK, Fx, wFlag, wk])

theorem ck_round (hmul : MulSem mul g) (wEntry : (entryT mul cst : TM b k s h m P t wM wR wP).WF)
    (wPrep : (prepT mul rot cst : TM b k s h m P t wM wR wP).WF) (mem : ColMem k s h m P → Bool) :
    CK ((roundT mul rot cst : TM b k s h m P t wM wR wP).inst mem) := by
  simp only [roundT, inst_append', inst_lift]
  exact ck_append (ck_append (ck_append (ck_append ck_pi
    (ck_inst_adjoint wPrep mem (ck_prep rot cst hmul wEntry mem))) ck_refl0)
    (ck_prep rot cst hmul wEntry mem)) ck_neg

theorem ck_sign (mem : ColMem k s h m P → Bool) :
    CK ((signT : TM b k s h m P t wM wR wP).inst mem) := by
  unfold signT
  rw [minst_flatMap]
  refine ck_flatMap _ _ fun a₀ _ => ?_
  rw [inst_append', inst_append', inst_lift]
  refine ck_sandwich a₀ fun g hg => ?_
  obtain ⟨mg, hmg, rfl⟩ := mem_inst_base hg
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmg
  rcases hmg with rfl | rfl <;> trivial

/-- **The amplitude stage keeps `Fx`** on clean columns: every block either acts off `Fx`
(Hadamards, flag gates, the rotation on the low bits of the scaled entry, the flag and its
scratch), computes and uncomputes an equality flag exactly, or is a multiply–accumulate into a
register outside `LoadReg`; the adjoint blocks follow by unitarity. -/
theorem ck_amp (hmul : MulSem mul g) (wEntry : (entryT mul cst : TM b k s h m P t wM wR wP).WF)
    (wPrep : (prepT mul rot cst : TM b k s h m P t wM wR wP).WF) (q : ℕ)
    (mem : ColMem k s h m P → Bool) :
    CK ((ampT q mul rot cst : TM b k s h m P t wM wR wP).inst mem) := by
  simp only [ampT, inst_append', inst_lift, inst_flatten_replicate]
  exact ck_append (ck_append (ck_append (ck_append (ck_prep rot cst hmul wEntry mem)
    (ck_replicate q (ck_round rot cst hmul wEntry wPrep mem))) ck_flip) ck_had) (ck_sign mem)

end Amp

/-! #### The classical stage acts only on `Fx` -/

section Load

theorem gateIn_mcx {W : Type*} {S : W → Prop} :
    ∀ (cs : List W) (t : W) (as : List W), (∀ c ∈ cs, S c) → S t → (∀ a ∈ as, S a) →
      ∀ g ∈ mcx cs t as, GateIn S g
  | [], t, _, _, ht, _ => by simpa [mcx, GateIn] using ht
  | [c], t, _, hc, ht, _ => by simpa [mcx, GateIn] using ⟨hc c List.mem_cons_self, ht⟩
  | c₁ :: c₂ :: cs, t, a :: as, hc, ht, ha => by
    intro g hg
    rw [mcx] at hg
    have h1 := hc c₁ List.mem_cons_self
    have h2 := hc c₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 := ha a List.mem_cons_self
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨h1, h2, h3⟩
    rcases List.mem_append.1 hg with hg | hg
    · refine gateIn_mcx (a :: cs) t as (fun c hc' => ?_) ht
        (fun a' ha' => ha a' (List.mem_cons_of_mem _ ha')) g hg
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact h3
      · exact hc c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc'))
    · rw [List.mem_singleton] at hg; subst hg; exact ⟨h1, h2, h3⟩
  | _ :: _ :: _, _, [], _, _, _ => by simp [mcx]

theorem gateIn_eqFlag {W : Type*} {S : W → Prop} {n : ℕ} (reg : Fin n → W) (c : Fin n → Bool)
    (e : W) (anc : List W) (hr : ∀ i, S (reg i)) (he : S e) (ha : ∀ a ∈ anc, S a) :
    ∀ g ∈ eqFlag reg c e anc, GateIn S g := by
  have hx : ∀ g ∈ xIfZero reg c, GateIn S g := by
    intro g hg
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hg
    by_cases hci : c i
    · simp [hci] at hi
    · simp only [hci, Bool.false_eq_true, ite_false, Option.some.injEq] at hi
      subst hi
      exact hr i
  intro g hg
  rw [eqFlag, List.mem_append, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact hx g hg
  · refine gateIn_mcx _ _ _ (fun w hw => ?_) he ha g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
    exact hr i
  · exact hx g hg

theorem gateIn_eqF (reg : Fin m → Wire b s h m P t wM wR wP) (hr : ∀ i, Fx (reg i))
    (c : Fin m → Bool) : ∀ g ∈ (eqF reg c : Circ (Wire b s h m P t wM wR wP)), GateIn Fx g :=
  gateIn_eqFlag _ _ _ _ hr (fx_wAnc 0) fun _ ha => fx_ancs ha

theorem allIn_scan : AllIn Fx (scanCol : TM b k s h m P t wM wR wP) := by
  unfold scanCol
  refine allIn_flatMap _ _ fun j₀ _ => ?_
  have hE : AllIn Fx (lift (eqF wJ (binCode m j₀)) : TM b k s h m P t wM wR wP) :=
    allIn_lift (gateIn_eqF _ (fun i => by simp [Fx, wJ]) _)
  refine allIn_append (allIn_append (allIn_append hE ?_) ?_) hE
  · refine allIn_flatMap _ _ fun i _ => fun mg hmg => ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hmg
    simp [baseG, GateIn, Fx, wAnc, wWd, wk, rCj, LoadReg]
  · refine allIn_flatMap _ _ fun a₀ _ => fun mg hmg => ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hmg
    simp [baseG, GateIn, Fx, wAnc, wWd, wk, rAj, LoadReg]

theorem allIn_phase (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i))) :
    AllIn Fx (phaseT phW phLe phC : TM b k s h m P t wM wR wP) := by
  unfold phaseT
  refine allIn_lift (forall_flatMap _ _ fun i _ => fun g hg => ?_)
  rcases List.mem_append.1 hg with hg | hg
  · rw [Circ.relabel, List.mem_map] at hg
    obtain ⟨g₀, -, rfl⟩ := hg
    refine gateIn_map (fun v => ?_) g₀
    rcases v with (v | v) | v <;> simp [phEmb, Fx, wLam, wPh, wPhS, wk]
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hg
    simp [GateIn, Fx, wPh, wWd, wk, rZx, LoadReg]

theorem gateIn_mulT (mul : Circ (MW P wM)) {rx ry ra : WordReg s h m t} (hx : LoadReg rx)
    (hy : LoadReg ry) (ha : LoadReg ra) :
    ∀ g ∈ (mulT mul rx ry ra : Circ (Wire b s h m P t wM wR wP)), GateIn Fx g := by
  intro g hg
  rw [mulT, Circ.relabel, List.mem_map] at hg
  obtain ⟨g₀, -, rfl⟩ := hg
  refine gateIn_map (fun v => ?_) g₀
  rcases v with c | c | c | i <;> simp [mulEmb, Fx, wWd, wMulS, wk, hx, hy, ha]

theorem allIn_loadM (e : ColEntry k s h m) {r : WordReg s h m t} (hr : LoadReg r) :
    AllIn Fx (loadM e r : TM b k s h m P t wM wR wP) := by
  intro mg hmg
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hmg
  simp [baseG, GateIn, Fx, wWd, wk, hr]

theorem allIn_rec (mul : Circ (MW P wM)) : AllIn Fx (recT mul : TM b k s h m P t wM wR wP) := by
  have hZx : ∀ i, LoadReg (rZx i : WordReg s h m t) := fun i => by simp [LoadReg, rZx]
  have hZv : ∀ τ i, LoadReg (rZv τ i : WordReg s h m t) := fun τ i => by simp [LoadReg, rZv]
  have hU : ∀ τ l, LoadReg (rU τ l : WordReg s h m t) := fun τ l => by simp [LoadReg, rU]
  have hV : ∀ τ i, LoadReg (rV τ i : WordReg s h m t) := fun τ i => by simp [LoadReg, rV]
  have hCj : ∀ i, LoadReg (rCj i : WordReg s h m t) := fun i => by simp [LoadReg, rCj]
  have hCoef : LoadReg (rCoef : WordReg s h m t) := by simp [LoadReg, rCoef, rMisc]
  unfold recT stepT
  refine allIn_append (allIn_flatMap _ _ fun τ _ => ?_)
    (allIn_lift (forall_flatMap _ _ fun i _ => gateIn_mulT mul (hZx i) (hV _ i) (hZv _ i)))
  refine allIn_append (allIn_append
    (allIn_lift (forall_flatMap _ _ fun i _ => gateIn_mulT mul (hZx i) (hV _ i) (hZv _ i)))
    (allIn_flatMap _ _ fun l _ => allIn_flatMap _ _ fun i _ =>
      allIn_append (allIn_append (allIn_loadM _ hCoef)
        (allIn_lift (gateIn_mulT mul hCoef (hZv _ i) (hU τ l)))) (allIn_loadM _ hCoef)))
    (allIn_flatMap _ _ fun i _ => allIn_append (allIn_lift fun g hg => ?_)
      (allIn_flatMap _ _ fun l _ => allIn_append (allIn_append (allIn_loadM _ hCoef)
        (allIn_lift (gateIn_mulT mul hCoef (hU τ l) (hV _ i)))) (allIn_loadM _ hCoef)))
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hg
  exact ⟨by simpa [Fx, wWd, wk] using hCj i, by simpa [Fx, wWd, wk] using hV τ.succ i⟩

/-- **Every gate of the classical stage acts on `Fx` only.** -/
theorem gateIn_load (mul : Circ (MW P wM)) (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i)))
    (mem : ColMem k s h m P → Bool) :
    ∀ g ∈ (loadT mul phW phLe phC : TM b k s h m P t wM wR wP).inst mem, GateIn Fx g :=
  in_inst (allIn_append (allIn_append allIn_scan (allIn_phase phW phLe phC)) (allIn_rec mul)) mem

end Load

/-! #### The statement -/

theorem JW_mul_iota0_apply (wd : Sm b k m → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Sm b k m → Fin s → CWord (P + 2) → Bool) (x : Wire b s h m P t wM wR wP → Bool)
    (l : Lab b k) :
    (JW wd pw * iota0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Lab b k) ℂ) x l = if x = mkState l.1 (binCode m l.2) (zeros (Fin m)) false
      (wd (l, (zeros (Fin m), false))) (pw (l, (zeros (Fin m), false))) then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (l, (zeros (Fin m), false))]
  · simp [JW, iota0]
  · rintro p - hp
    have : (iota0 : Matrix (Sm b k m) (Lab b k) ℂ) p l = 0 := by
      simp only [iota0, Matrix.of_apply]
      refine ite_eq_right ?_
      rintro ⟨h1, h2, h3⟩
      exact hp (Prod.ext h1 (Prod.ext h2 h3))
    rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **last sentence: "The computed `w` is a deterministic function of the preserved
labels and is erased exactly as a bit string."** On the clean inputs `J0 ι` of the finite template
`tmplT = loadT ++ ampT ++ loadT†`, for every memory, rotation circuit, number of
rounds `q` and constant word:
1. after the classical stage `loadT`, every basis state in column `(λ, j)` carries `λ` and `j`
   and holds in the `w` register (`rZv t`) the word `wHat … λ j`, a function of `λ` and `j` (for
   the fixed memory, products and phase words);
2. at the output of the whole template, every basis state with nonzero amplitude carries the
   input `λ` and `j`, and has the `w` register, every other register written by the classical
   stage (`C_j`, `Ā_{:,j}`, `ẑ`, every iterate `Z v⁽τ⁾`, `Yᴴ Z v⁽τ⁾`, `v⁽τ⁾`, the coefficient word,
   the phase words), every ancilla, the phase scratch and the multiply scratch exactly zero.
No accuracy hypothesis on the rotation circuit is used: the statement is exact. -/
theorem w_erased_exactly (hk : k ≤ 2 ^ m) (q : ℕ) (mul : Circ (MW P wM)) (rot : Circ (RW P wR))
    (cst : CWord (wl P) → Bool) (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i)))
    (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)
    (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (mem : ColMem k s h m P → Bool)
    (hmulWF : mul.WF) (hrotWF : rot.WF) (hphWF : ∀ i, (phC i).WF)
    (hmul : MulSem mul g) (hph : PhSem phC yph) :
    (∀ (x : Wire b s h m P t wM wR wP → Bool) (l : Lab b k),
      (((loadT mul phW phLe phC : TM b k s h m P t wM wR wP).inst mem).eval *
        ((J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) * iota0) :
          Matrix (Wire b s h m P t wM wR wP → Bool) (Lab b k) ℂ) x l ≠ 0 →
      (∀ i, x (wLam i) = l.1 i) ∧ (∀ i, x (wJ i) = binCode m l.2 i) ∧
      ∀ i c, x (wWd (rZv (Fin.last t) i) c) = wHat g mem yph t l.1 l.2 i c) ∧
    ∀ (x : Wire b s h m P t wM wR wP → Bool) (l : Lab b k),
      (((tmplT q mul rot cst phW phLe phC : TM b k s h m P t wM wR wP).inst mem).eval *
        ((J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) * iota0) :
          Matrix (Wire b s h m P t wM wR wP → Bool) (Lab b k) ℂ) x l ≠ 0 →
      (∀ i, x (wLam i) = l.1 i) ∧ (∀ i, x (wJ i) = binCode m l.2 i) ∧
      (∀ i c, x (wWd (rZv (Fin.last t) i) c) = false) ∧
      (∀ i c, x (wWd (rCj i) c) = false) ∧ (∀ a c, x (wWd (rAj a) c) = false) ∧
      (∀ i c, x (wWd (rZx i) c) = false) ∧ (∀ τ i c, x (wWd (rZv τ i) c) = false) ∧
      (∀ τ lh c, x (wWd (rU τ lh) c) = false) ∧ (∀ τ i c, x (wWd (rV τ i) c) = false) ∧
      (∀ c, x (wWd rCoef c) = false) ∧ (∀ i c, x (wPh i c) = false) ∧
      (∀ i, x (wAnc i) = false) ∧ (∀ i, x (wPhS i) = false) ∧ ∀ i, x (wMulS i) = false := by
  obtain ⟨wLoad, wEntry, wPrep, -, -, -⟩ :=
    WF_stages (b := b) (k := k) (s := s) (h := h) (m := m) (t := t) Spec_WF_holds q mul rot cst
      phW phLe phC hmulWF hrotWF hphWF
  have hBl := B_load_of_parts Spec_B_scan_holds Spec_B_phase_holds Spec_B_rec_holds b k s h m P t
    wM wR wP mul phW phLe phC g yph mem hk hmul hph
  set L := ((loadT mul phW phLe phC : TM b k s h m P t wM wR wP).inst mem).eval with hL
  set ref : Lab b k → Wire b s h m P t wM wR wP → Bool := fun l =>
    mkState l.1 (binCode m l.2) (zeros (Fin m)) false (ldWords g mem yph t l.1 l.2) (yph l.1)
    with href
  set inp : Lab b k → Wire b s h m P t wM wR wP → Bool := fun l =>
    mkState l.1 (binCode m l.2) (zeros (Fin m)) false (fun _ => zw _) (fun _ => zeros _)
    with hinp
  have hJ0 : ∀ x l, ((J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) * iota0 :
      Matrix (Wire b s h m P t wM wR wP → Bool) (Lab b k) ℂ) x l =
      if x = inp l then 1 else 0 := fun x l => JW_mul_iota0_apply _ _ x l
  have hJd : ∀ x l, ((Jd g mem yph : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) *
      iota0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Lab b k) ℂ) x l = if x = ref l then 1 else 0 := fun x l => JW_mul_iota0_apply _ _ x l
  have hLJ : L * ((J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) * iota0 :
      Matrix (Wire b s h m P t wM wR wP → Bool) (Lab b k) ℂ) = ((Jd g mem yph : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) *
      iota0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Lab b k) ℂ) := by
    rw [← Matrix.mul_assoc, hL, hBl]
  have hcol : ∀ u l, L u (inp l) = if u = ref l then 1 else 0 := by
    intro u l
    have e := congrFun (congrFun hLJ u) l
    rw [Matrix.mul_apply, hJd] at e
    simpa only [hJ0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] using e
  have hLU : L ∈ unitaryGroup _ ℂ := Circ.eval_mem_unitaryGroup (MCirc.WF_inst wLoad mem)
  have hrow : ∀ l z, L (ref l) z ≠ 0 → z = inp l := by
    intro l z hz
    by_contra hne
    have e := congrFun (congrFun (unitary_conjTranspose_mul_self hLU) z) (inp l)
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at e
    simp only [conjTranspose_apply, hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at e
    exact hz (star_eq_zero.1 e)
  refine ⟨fun x l hx => ?_, fun x l hx => ?_⟩
  · rw [hLJ, hJd] at hx
    have hxr : x = ref l := by
      by_contra hne
      exact hx (ite_eq_right hne)
    subst hxr
    refine ⟨fun i => ?_, fun i => ?_, fun i c => ?_⟩
    · simp [href, mkState, wLam]
    · simp [href, mkState, wJ]
    · simp [href, mkState, wWd, wk, rZv, ldWords, wHat]
  · have hT : ((tmplT q mul rot cst phW phLe phC : TM b k s h m P t wM wR wP).inst mem).eval =
        Lᴴ * (((ampT q mul rot cst : TM b k s h m P t wM wR wP).inst mem).eval * L) := by
      rw [hL, ← MCirc.eval_inst_adjoint wLoad]
      simp only [tmplT, inst_append', Circ.eval_append]
    rw [hT, Matrix.mul_assoc, Matrix.mul_assoc, hLJ] at hx
    obtain ⟨y, h1, h2⟩ := exists_of_mul_ne_zero hx
    obtain ⟨z, h3, h4⟩ := exists_of_mul_ne_zero h2
    rw [hJd] at h4
    have hz : z = ref l := by
      by_contra hne
      exact h4 (ite_eq_right hne)
    subst hz
    have hCln : Cln (ref l) :=
      ⟨fun a ha => by
        obtain ⟨j, rfl⟩ := (SpecBExact.mem_ancs a).1 ha
        simp [href, mkState, wAnc, wk],
       fun i => by simp [href, mkState, wMulS, wk]⟩
    have hag := ck_amp rot cst hmul wEntry wPrep q mem y (ref l) h3 hCln
    have hLyx : L y x ≠ 0 := fun h0 => h1 (by rw [conjTranspose_apply, h0, star_zero])
    set φ : Wire b s h m P t wM wR wP → Bool := fun w => xor (y w) (ref l w) with hφdef
    have hφ : ∀ w, Fx w → φ w = false := fun w hw => by simp [hφdef, hag w hw]
    have hSI : ShiftInv φ L := shiftInv_eval (gateIn_load mul phW phLe phC mem) hφ
    have hy : y = xr φ (ref l) := by
      funext w
      simp only [xr, hφdef]
      generalize y w = p
      generalize ref l w = rr
      cases p <;> cases rr <;> rfl
    have hL' : L (ref l) (xr φ x) ≠ 0 := by
      have e := hSI (ref l) (xr φ x)
      rw [xr_xr, ← hy] at e
      rw [← e]
      exact hLyx
    have hx' := hrow l _ hL'
    have hfx : ∀ w, Fx w → x w = inp l w := by
      intro w hw
      have e := congrFun hx' w
      simpa only [xr, hφ w hw, Bool.xor_false] using e
    refine ⟨fun i => ?_, fun i => ?_, fun i c => ?_, fun i c => ?_, fun a c => ?_, fun i c => ?_,
      fun τ i c => ?_, fun τ lh c => ?_, fun τ i c => ?_, fun c => ?_, fun i c => ?_, fun i => ?_,
      fun i => ?_, fun i => ?_⟩
    all_goals
      rw [hfx _ (by simp [Fx, LoadReg, wLam, wJ, wWd, wk, rZv, rCj, rAj, rZx, rU, rV, rCoef,
        rMisc, wPh, wAnc, wPhS, wMulS])]
      simp [hinp, mkState, wLam, wJ, wWd, wk, wPh, wAnc, wPhS, wMulS, zeros]

end Erase

end Addendum

end Sec6

end LinearQuerySynthesis
