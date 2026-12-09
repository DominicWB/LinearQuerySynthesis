/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.HouseHH2b` (`activeCol`, `inv_norm_of_near_unitary`, `active_col_lower`, `col_normSq_le`, `active_col_upper`, `norm_le_of_near_unitary`). -/
import LinearQuerySynthesis.Consistency.HouseQRDefs
import LinearQuerySynthesis.Feedback
import LinearQuerySynthesis.EncoderNorms
import LinearQuerySynthesis.ScalarReduction

/-! ## Proposition G.1: one QR step, part b (near-unitary columns) -/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace LinearQuerySynthesis

namespace Householder

open Matrix

variable {N : ℕ}

/-- The active part of column `j`: its entries in rows `i ≥ j`, zero above. -/
def activeCol (A : Matrix (Fin N) (Fin N) ℂ) (j : Fin N) : Fin N → ℂ :=
  fun i => if j ≤ i then A i j else 0

/-- A matrix within `η < 1` of a unitary is invertible, with `‖A⁻¹‖ ≤ 1/(1-η)`. -/
theorem inv_norm_of_near_unitary {A W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ unitaryGroup (Fin N) ℂ) {η : ℝ} (hη : ‖A - W‖ ≤ η) (hη1 : η < 1) :
    IsUnit A.det ∧ ‖A⁻¹‖ ≤ (1 - η)⁻¹ := by
  have hWW : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using hW.1
  have hWW' : W * Wᴴ = 1 := by simpa [star_eq_conjTranspose] using hW.2
  set F : Matrix (Fin N) (Fin N) ℂ := -(Wᴴ * (A - W)) with hF
  have hWh1 : ‖Wᴴ‖ ≤ 1 := by rw [norm_conjTranspose']; exact norm_le_one_of_mem_unitaryGroup hW
  have hFn : ‖F‖ ≤ η := by
    rw [hF, norm_neg]
    exact (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg (A - W), norm_nonneg Wᴴ])
  have hF1 : ‖F‖ < 1 := lt_of_le_of_lt hFn hη1
  have hA : A = W * (1 - F) := by
    rw [hF, sub_neg_eq_add, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hWW', Matrix.one_mul]
    abel
  set B : Matrix (Fin N) (Fin N) ℂ := (1 - F)⁻¹ * Wᴴ with hB
  have hBA : B * A = 1 := by
    rw [hB, hA, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hWW, Matrix.one_mul, inv_mul_one_sub hF1]
  have hinv : A⁻¹ = B := Matrix.inv_eq_left_inv hBA
  have hdet : IsUnit A.det := by
    have := congrArg Matrix.det hBA
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.2 ⟨B.det, by rw [mul_comm]; exact this⟩
  refine ⟨hdet, ?_⟩
  rw [hinv, hB]
  have h1 := norm_inv_one_sub_le hF1
  have hpos : 0 < 1 - ‖F‖ := by linarith
  calc ‖(1 - F)⁻¹ * Wᴴ‖ ≤ ‖(1 - F)⁻¹‖ * ‖Wᴴ‖ := norm_mul_le' _ _
    _ ≤ (1 - ‖F‖)⁻¹ * 1 := mul_le_mul h1 hWh1 (norm_nonneg _) (by positivity)
    _ ≤ (1 - η)⁻¹ := by
        rw [mul_one]
        exact inv_anti₀ (by linarith) (by linarith)

/-- **Eq. (G.9), lower bound** (ms l.2281-2287): if `A` is within `η < 1` of a unitary and its
columns `b < j` vanish below the diagonal block (rows `i ≥ j`), then the active part of column `j`
has squared norm at least `(1 - η)²`.  (The trailing block `D'` of `A` has `‖D'^{-1}‖ ≤ 1/(1-η)`.) -/
theorem active_col_lower {A W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ unitaryGroup (Fin N) ℂ)
    {η : ℝ} (hη : ‖A - W‖ ≤ η) (hη1 : η < 1) (j : Fin N)
    (hblk : ∀ i b : Fin N, b < j → j ≤ i → A i b = 0) :
    (1 - η) ^ 2 ≤ ∑ i, ‖activeCol A j i‖ ^ 2 := by
  obtain ⟨hdet, hinvn⟩ := inv_norm_of_near_unitary hW hη hη1
  have hη0 : 0 < 1 - η := by linarith
  let bj : Fin N → ℕ := fun i => if i < j then 0 else 1
  have hbt : A.BlockTriangular bj := by
    intro i k hk
    simp only [bj] at hk
    split_ifs at hk with h1 h2 <;> first | omega | exact hblk i k h1 (not_lt.1 h2)
  have := A.invertibleOfIsUnitDet hdet
  have hbti : (A⁻¹).BlockTriangular bj := blockTriangular_inv_of_blockTriangular hbt
  have hrow : ∀ k, A⁻¹ j k * A k j = A⁻¹ j k * activeCol A j k := by
    intro k
    by_cases hk : j ≤ k
    · simp [activeCol, hk]
    · have hz : A⁻¹ j k = 0 := hbti (by simp [bj, not_le.1 hk])
      rw [hz, zero_mul, zero_mul]
  have h1 : (1 : ℂ) = ∑ k, A⁻¹ j k * activeCol A j k := by
    have := congrArg (fun M => M j j) (Matrix.nonsing_inv_mul A hdet)
    simp only [Matrix.one_apply_eq, Matrix.mul_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => hrow k
  have h2 : (1 : ℝ) ≤ ∑ k, ‖A⁻¹ j k‖ * ‖activeCol A j k‖ := by
    have := norm_sum_le Finset.univ fun k => A⁻¹ j k * activeCol A j k
    rw [← h1, norm_one] at this
    simpa [norm_mul] using this
  have h3 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => ‖A⁻¹ j k‖)
    (fun k => ‖activeCol A j k‖)
  have hrow2 : Real.sqrt (∑ k, ‖A⁻¹ j k‖ ^ 2) ≤ (1 - η)⁻¹ := by
    have := sum_row_normSq_le (A⁻¹) j
    calc Real.sqrt (∑ k, ‖A⁻¹ j k‖ ^ 2) ≤ Real.sqrt (‖A⁻¹‖ ^ 2) := Real.sqrt_le_sqrt this
      _ = ‖A⁻¹‖ := Real.sqrt_sq (norm_nonneg _)
      _ ≤ _ := hinvn
  set r := Real.sqrt (∑ k, ‖activeCol A j k‖ ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have h4 : 1 ≤ (1 - η)⁻¹ * r := by
    have := h2.trans h3
    exact this.trans (mul_le_mul_of_nonneg_right hrow2 hr0)
  have h5 : 1 - η ≤ r := by
    rw [← div_eq_inv_mul, le_div_iff₀ hη0] at h4
    linarith
  calc (1 - η) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hη0.le h5 2
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A column of a matrix has squared norm at most `‖A‖²`. -/
theorem col_normSq_le (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N) :
    ∑ i, ‖A i b‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have := sum_row_normSq_le Aᴴ b
  simpa only [conjTranspose_apply, norm_star, norm_conjTranspose'] using this

/-- **Eq. (G.9), upper bound**: the active column has squared norm at most `‖A‖²`. -/
theorem active_col_upper (A : Matrix (Fin N) (Fin N) ℂ) (j : Fin N) :
    ∑ i, ‖activeCol A j i‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (col_normSq_le A j)
  unfold activeCol; split_ifs <;> simp

/-- A matrix within `η` of a unitary has norm at most `1 + η`. -/
theorem norm_le_of_near_unitary {A W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ unitaryGroup (Fin N) ℂ)
    {η : ℝ} (hη : ‖A - W‖ ≤ η) : ‖A‖ ≤ 1 + η := by
  have := norm_le_one_of_mem_unitaryGroup hW
  calc ‖A‖ = ‖W + (A - W)‖ := by rw [add_sub_cancel]
    _ ≤ ‖W‖ + ‖A - W‖ := norm_add_le _ _
    _ ≤ 1 + η := add_le_add this hη

end Householder

end LinearQuerySynthesis
