import LinearQuerySynthesis.Consistency.LargeFractionRows

/-! # Appendix H.2: the larger-fraction row choice for every `s` -/

/-! ## Section definitions (`lfRows_spec_strong`, `lfRows_spec_of_strong`, `lfPerm_spec_strong`, `lfPerm_spec_128_strong`, `lfPerm_spec_of_strong`, ...) -/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

open LargeFraction OnePass

section Selector

variable {k s : ℕ}

/-- **Appendix H.2, executable form, for every `s`** (`lfRows_spec` without `1 ≤ s`). -/
theorem lfRows_spec_strong (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (h16 : 16 * s ≤ k + s) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 1024) :
    (lfRows V').Nodup ∧ (lfRows V').length = s ∧
      ‖restrictRows (U.submatrix id Sum.inr) (lfRows V').toFinset‖ < 497 / 1000 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hnil : lfRows V' = [] := by simp [lfRows]
    have h0 : restrictRows (U.submatrix id Sum.inr) (lfRows V').toFinset = 0 :=
      Matrix.ext fun _ j => j.elim0
    refine ⟨by simp [hnil], by simp [hnil], ?_⟩
    rw [h0, norm_zero]
    norm_num
  · exact lfRows_spec V' hs h16 hU hUe he1

theorem lfRows_spec_of_strong (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (_hs1 : 1 ≤ s)
    (h16 : 16 * s ≤ k + s) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 1024) :
    (lfRows V').Nodup ∧ (lfRows V').length = s ∧
      ‖restrictRows (U.submatrix id Sum.inr) (lfRows V').toFinset‖ < 497 / 1000 :=
  lfRows_spec_strong V' h16 hU hUe he1

example : @lfRows_spec_of_strong = @lfRows_spec := rfl

/-- **The larger-fraction permutation with `s = ⌊d/16⌋`, for every `d`** (`lfPerm_spec` without
`256 ≤ k + s`, which its proof used only for `1 ≤ s`). -/
theorem lfPerm_spec_strong (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (hs : s = (k + s) / 16) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 1024) :
    ‖blkD (permMat (lfPerm V')⁻¹ * U)‖ < 497 / 1000 := by
  obtain ⟨hnd, hlen, hnorm⟩ := lfRows_spec_strong V' (by omega) hU hUe he1
  exact (blkD_permOfList_le U hnd hlen).trans_lt hnorm

/-- **Appendix H.2, final paragraph, with `s = ⌊d/128⌋`, for every `d`** (`lfPerm_spec_128` without `256 ≤ k + s`). -/
theorem lfPerm_spec_128_strong (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (hs : s = (k + s) / 128) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 1024) :
    ‖blkD (permMat (lfPerm V')⁻¹ * U)‖ < 497 / 1000 := by
  obtain ⟨hnd, hlen, hnorm⟩ := lfRows_spec_strong V' (by omega) hU hUe he1
  exact (blkD_permOfList_le U hnd hlen).trans_lt hnorm

theorem lfPerm_spec_of_strong (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (_hd : 256 ≤ k + s)
    (hs : s = (k + s) / 16) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 1024) :
    ‖blkD (permMat (lfPerm V')⁻¹ * U)‖ < 497 / 1000 :=
  lfPerm_spec_strong V' hs hU hUe he1

theorem lfPerm_spec_128_of_strong (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (_hd : 256 ≤ k + s)
    (hs : s = (k + s) / 128) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 1024) :
    ‖blkD (permMat (lfPerm V')⁻¹ * U)‖ < 497 / 1000 :=
  lfPerm_spec_128_strong V' hs hU hUe he1

example : @lfPerm_spec_of_strong = @lfPerm_spec := rfl
example : @lfPerm_spec_128_of_strong = @lfPerm_spec_128 := rfl

end Selector

end Exec

end LinearQuerySynthesis
