/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.QC

/-!
# Spectral bounds for the barrier matrices

The evaluator approximates the inverses of the barrier matrices `Q = uI - T` and
`Q = (u + Δ)I - T` by Neumann sums. This needs `(4/d) I ⪯ Q ⪯ I` and the lower bound
`b ≥ 4/d` on the barrier drop.

* `norm_le_rtr_of_nonneg`: a positive semidefinite matrix has norm at most its trace (from the
  spectral theorem and the Frobenius norm).
* `smul_one_le_of_norm_inv_le`, `inv_le_smul_one_of_smul_one_le`: `‖A⁻¹‖ ≤ c ⟹ c⁻¹ I ⪯ A` and
  `cI ⪯ Q ⟹ Q⁻¹ ⪯ c⁻¹ I`, by the antitonicity of the inverse on strictly positive elements.
* `barrier_bounds`: for the barrier invariant (`uI - T ≻ 0`, `Tr (uI - T)⁻¹ ≤ d/4`) with `T ⪰ 0`
  and `u + Δ ≤ 1`, both matrices satisfy `(4/d) I ⪯ Q ⪯ I`, their inverses have norm at most
  `d/4`, and `‖((u+Δ)I - T)⁻¹‖ ≥ 1`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

open Matrix

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A positive semidefinite matrix has norm at most its trace. -/
theorem norm_le_rtr_of_nonneg {X : Matrix σ σ ℂ} (hX : 0 ≤ X) : ‖X‖ ≤ rtr X := by
  have hP : X.PosSemidef := (Matrix.nonneg_iff_posSemidef).1 hX
  set U := hP.1.eigenvectorUnitary
  set D : Matrix σ σ ℂ := diagonal (RCLike.ofReal ∘ hP.1.eigenvalues)
  have hX' : X = (U : Matrix σ σ ℂ) * D * star (U : Matrix σ σ ℂ) := by
    conv_lhs => rw [hP.1.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
  have hlam : ∀ i, 0 ≤ hP.1.eigenvalues i := hP.eigenvalues_nonneg
  have hnD : ‖X‖ ≤ ‖D‖ := by
    rw [hX']
    have hU : (U : Matrix σ σ ℂ) ∈ unitaryGroup σ ℂ := U.2
    have hU' : star (U : Matrix σ σ ℂ) ∈ unitaryGroup σ ℂ := Unitary.star_mem hU
    rw [norm_mul_unitary hU', norm_unitary_mul hU]
  have hD : ‖D‖ ≤ ∑ i, hP.1.eigenvalues i := by
    refine (norm_le_frobenius D).trans ?_
    have hs : ∑ i, ∑ j, ‖D i j‖ ^ 2 = ∑ i, hP.1.eigenvalues i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [D, diagonal_apply_ne _ (Ne.symm hj)])
        (by simp)]
      simp only [D, diagonal_apply_eq, Function.comp_apply, RCLike.norm_ofReal]
      rw [sq_abs]
    rw [hs]
    calc Real.sqrt (∑ i, hP.1.eigenvalues i ^ 2)
        ≤ Real.sqrt ((∑ i, hP.1.eigenvalues i) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hlam i)
      _ = ∑ i, hP.1.eigenvalues i := Real.sqrt_sq (Finset.sum_nonneg fun i _ => hlam i)
  have htr : rtr X = ∑ i, hP.1.eigenvalues i := by
    rw [rtr, hP.1.trace_eq_sum_eigenvalues]
    simp
  rw [htr]
  exact hnD.trans hD

theorem posDef_smul_one {c : ℝ} (hc : 0 < c) : (c • (1 : Matrix σ σ ℂ)).PosDef := by
  rw [← Complex.coe_smul]
  exact Matrix.PosDef.one.smul (by exact_mod_cast hc)

theorem inv_smul_one {c : ℝ} (hc : c ≠ 0) : (c • (1 : Matrix σ σ ℂ))⁻¹ = c⁻¹ • 1 := by
  apply inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]

/-- `‖A⁻¹‖ ≤ c ⟹ c⁻¹ I ⪯ A` for a positive definite `A`. -/
theorem smul_one_le_of_norm_inv_le {A : Matrix σ σ ℂ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c)
    (h : ‖A⁻¹‖ ≤ c) : c⁻¹ • (1 : Matrix σ σ ℂ) ≤ A := by
  have hAi : A⁻¹.PosDef := hA.inv
  have h0 : 0 ≤ A⁻¹ := (Matrix.nonneg_iff_posSemidef).2 hAi.posSemidef
  have hle : A⁻¹ ≤ c • (1 : Matrix σ σ ℂ) := (norm_le_iff_le_smul_one h0 hc.le).1 h
  have hsp : IsStrictlyPositive A⁻¹ := (Matrix.isStrictlyPositive_iff_posDef).2 hAi
  have h2 := CStarAlgebra.ringInverse_le_ringInverse hle hsp
  rw [← Matrix.nonsing_inv_eq_ringInverse, ← Matrix.nonsing_inv_eq_ringInverse, inv_smul_one hc.ne',
    Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hA.isUnit)] at h2
  exact h2

/-- `cI ⪯ Q ⟹ Q⁻¹ ⪯ c⁻¹ I` for `c > 0`. -/
theorem inv_le_smul_one_of_smul_one_le {Q : Matrix σ σ ℂ} {c : ℝ} (hc : 0 < c)
    (h : c • (1 : Matrix σ σ ℂ) ≤ Q) : Q⁻¹ ≤ c⁻¹ • (1 : Matrix σ σ ℂ) := by
  have hsp : IsStrictlyPositive (c • (1 : Matrix σ σ ℂ)) :=
    (Matrix.isStrictlyPositive_iff_posDef).2 (posDef_smul_one hc)
  have h2 := CStarAlgebra.ringInverse_le_ringInverse h hsp
  rw [← Matrix.nonsing_inv_eq_ringInverse, ← Matrix.nonsing_inv_eq_ringInverse,
    inv_smul_one hc.ne'] at h2
  exact h2

theorem posDef_of_smul_one_le {Q : Matrix σ σ ℂ} {c : ℝ} (hc : 0 < c)
    (h : c • (1 : Matrix σ σ ℂ) ≤ Q) : Q.PosDef := by
  have hsp : IsStrictlyPositive (c • (1 : Matrix σ σ ℂ)) :=
    (Matrix.isStrictlyPositive_iff_posDef).2 (posDef_smul_one hc)
  exact (Matrix.isStrictlyPositive_iff_posDef).1 (IsStrictlyPositive.of_le hsp h)

theorem norm_inv_le_of_smul_one_le {Q : Matrix σ σ ℂ} {c : ℝ} (hc : 0 < c)
    (h : c • (1 : Matrix σ σ ℂ) ≤ Q) : ‖Q⁻¹‖ ≤ c⁻¹ := by
  have hQ := posDef_of_smul_one_le hc h
  have h0 : 0 ≤ Q⁻¹ := (Matrix.nonneg_iff_posSemidef).2 hQ.inv.posSemidef
  exact (norm_le_iff_le_smul_one h0 (inv_pos.2 hc).le).2 (inv_le_smul_one_of_smul_one_le hc h)

/-- The barrier matrices satisfy the spectral bounds for the barrier matrices. -/
theorem barrier_bounds [Nonempty σ] {T : Matrix σ σ ℂ} (hT : 0 ≤ T) {u Δ d : ℝ} (hd : 0 < d)
    (hΔ : 0 ≤ Δ) (huΔ : u + Δ ≤ 1)
    (hA : (u • (1 : Matrix σ σ ℂ) - T).PosDef) (hΦ : rtr (u • (1 : Matrix σ σ ℂ) - T)⁻¹ ≤ d / 4) :
    ((4 / d) • (1 : Matrix σ σ ℂ) ≤ u • 1 - T ∧ u • (1 : Matrix σ σ ℂ) - T ≤ 1) ∧
    ((4 / d) • (1 : Matrix σ σ ℂ) ≤ (u + Δ) • 1 - T ∧ (u + Δ) • (1 : Matrix σ σ ℂ) - T ≤ 1) ∧
    ‖(u • (1 : Matrix σ σ ℂ) - T)⁻¹‖ ≤ d / 4 ∧ ‖((u + Δ) • (1 : Matrix σ σ ℂ) - T)⁻¹‖ ≤ d / 4 ∧
    1 ≤ ‖((u + Δ) • (1 : Matrix σ σ ℂ) - T)⁻¹‖ := by
  have h0 : 0 ≤ (u • (1 : Matrix σ σ ℂ) - T)⁻¹ :=
    (Matrix.nonneg_iff_posSemidef).2 hA.inv.posSemidef
  have hn : ‖(u • (1 : Matrix σ σ ℂ) - T)⁻¹‖ ≤ d / 4 := (norm_le_rtr_of_nonneg h0).trans hΦ
  have hlo : (4 / d) • (1 : Matrix σ σ ℂ) ≤ u • 1 - T := by
    have := smul_one_le_of_norm_inv_le hA (by positivity) hn
    rwa [inv_div] at this
  have hsplit : (u + Δ) • (1 : Matrix σ σ ℂ) - T = (u • 1 - T) + Δ • 1 := by
    rw [add_smul]; abel
  have hΔ1 : 0 ≤ Δ • (1 : Matrix σ σ ℂ) := by
    rw [← Complex.coe_smul]
    exact (Matrix.nonneg_iff_posSemidef).2 (Matrix.PosSemidef.one.smul (by exact_mod_cast hΔ))
  have hlo' : (4 / d) • (1 : Matrix σ σ ℂ) ≤ (u + Δ) • 1 - T := by
    rw [hsplit]; exact le_add_of_le_of_nonneg hlo hΔ1
  have hup : u • (1 : Matrix σ σ ℂ) - T ≤ 1 := by
    have h1 : u • (1 : Matrix σ σ ℂ) - T ≤ u • 1 := sub_le_self _ hT
    have h2 : u • (1 : Matrix σ σ ℂ) ≤ 1 := by
      have : (1 : Matrix σ σ ℂ) - u • 1 = (1 - u) • 1 := by rw [sub_smul, one_smul]
      rw [← sub_nonneg, this, ← Complex.coe_smul]
      exact (Matrix.nonneg_iff_posSemidef).2 (Matrix.PosSemidef.one.smul
        (by exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 - u)))
    exact h1.trans h2
  have hup' : (u + Δ) • (1 : Matrix σ σ ℂ) - T ≤ 1 := by
    have h1 : (u + Δ) • (1 : Matrix σ σ ℂ) - T ≤ (u + Δ) • 1 := sub_le_self _ hT
    have h2 : (u + Δ) • (1 : Matrix σ σ ℂ) ≤ 1 := by
      have : (1 : Matrix σ σ ℂ) - (u + Δ) • 1 = (1 - (u + Δ)) • 1 := by rw [sub_smul, one_smul]
      rw [← sub_nonneg, this, ← Complex.coe_smul]
      exact (Matrix.nonneg_iff_posSemidef).2 (Matrix.PosSemidef.one.smul
        (by exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 - (u + Δ))))
    exact h1.trans h2
  have hn' : ‖((u + Δ) • (1 : Matrix σ σ ℂ) - T)⁻¹‖ ≤ d / 4 := by
    have := norm_inv_le_of_smul_one_le (by positivity) hlo'
    rwa [inv_div] at this
  -- `‖Q⁻¹‖ ≥ 1` from `Q Q⁻¹ = 1` and `‖Q‖ ≤ 1`
  have hQpd : ((u + Δ) • (1 : Matrix σ σ ℂ) - T).PosDef := posDef_of_smul_one_le (by positivity) hlo'
  have hQ0 : 0 ≤ (u + Δ) • (1 : Matrix σ σ ℂ) - T :=
    (Matrix.nonneg_iff_posSemidef).2 hQpd.posSemidef
  have hQn : ‖(u + Δ) • (1 : Matrix σ σ ℂ) - T‖ ≤ 1 := norm_le_of_nonneg_of_le hQ0 zero_le_one
    (by simpa using hup')
  have hone : ‖(1 : Matrix σ σ ℂ)‖ = 1 := by
    have h := norm_conjTranspose_mul_self' (1 : Matrix σ σ ℂ)
    rw [conjTranspose_one, one_mul] at h
    have hne : (1 : Matrix σ σ ℂ) ≠ 0 := one_ne_zero
    have hpos : 0 < ‖(1 : Matrix σ σ ℂ)‖ := norm_pos_iff.2 hne
    nlinarith
  have hmul : ((u + Δ) • (1 : Matrix σ σ ℂ) - T) * ((u + Δ) • (1 : Matrix σ σ ℂ) - T)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hQpd.isUnit)
  have h1 : (1 : ℝ) ≤ ‖((u + Δ) • (1 : Matrix σ σ ℂ) - T)⁻¹‖ := by
    have := norm_mul_le' ((u + Δ) • (1 : Matrix σ σ ℂ) - T) ((u + Δ) • (1 : Matrix σ σ ℂ) - T)⁻¹
    rw [hmul, hone] at this
    nlinarith [norm_nonneg ((u + Δ) • (1 : Matrix σ σ ℂ) - T)⁻¹]
  exact ⟨⟨hlo, hup⟩, ⟨hlo', hup'⟩, hn, hn', h1⟩

end Exec

end LinearQuerySynthesis
