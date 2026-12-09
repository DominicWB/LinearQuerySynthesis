/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinEncoderNorms
import LinearQuerySynthesis.Synthesis
import LinearQuerySynthesis.Budget

/-!
# One reduction on the binary grid (Appendix E)

The ports of `LinearQuerySynthesis.stage_bound` (`Synthesis.lean`),
`LinearQuerySynthesis.stage_bound_coherent` (`Budget.lean`), and
`LinearQuerySynthesis.exact_encoder_blocks` (`Synthesis.lean`) to the binary grid of Appendix H.3. Lemma C.1 enters through
`lemma_3_1_binary`; the condition `2L < M` of the prime grid holds automatically
(`2L < 2^{e_*}`).

* `binInFieldMap_eq`, `binOutFieldMap_eq`, `binCtrlFeedback_eq`: the field maps of the binary grid
  are the abstract field maps of `FieldMaps` for the phase family of `binPhase`.
* **`stage_bound`**: one reduction with explicit constants, `α' + 16(4^{-L} + η)`.
* `stage_bound_coherent`: the same with the child hypothesis stated at each phase point.
* `exact_encoder_blocks`: `η = 0` for the exact encoder blocks.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

open Matrix

variable {L nR s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {F : Type*} [Field F]

omit [Fintype κ] in
theorem binInFieldMap_eq (coord : F →+ (Fin nR → ZMod 2)) (α : Fin s → F)
    (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (t : ℕ) :
    binInFieldMap (L := L) coord α V t = inFieldMap (2 ^ estar L) V (binRest coord α) t := by
  simp only [binInFieldMap, inFieldMap, binPhase_eq_phaseFamily]

omit [Fintype κ] in
theorem binOutFieldMap_eq (coord : F →+ (Fin nR → ZMod 2)) (α : Fin s → F)
    (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (t : ℕ) :
    binOutFieldMap (L := L) coord α V t = outFieldMap (2 ^ estar L) V (binRest coord α) t := by
  simp only [binOutFieldMap, outFieldMap, binPhase_eq_phaseFamily]

omit [Fintype κ] [DecidableEq κ] in
theorem binCtrlFeedback_eq (coord : F →+ (Fin nR → ZMod 2)) (α : Fin s → F)
    (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) :
    binCtrlFeedback (L := L) coord α V = ctrlFeedback (2 ^ estar L) V (binRest coord α) := by
  simp only [binCtrlFeedback, ctrlFeedback, binPhase_eq_phaseFamily]

namespace Bin

/-- **One reduction with explicit constants on the binary grid** (Appendices C–E, Appendix H.3). -/
theorem stage_bound (coord : F →+ (Fin nR → ZMod 2)) (α : Fin s → F)
    {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) (hL1 : 1 ≤ L)
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    {ιD : Matrix Y (κ ⊕ Fin s) ℂ} (hιD : ιDᴴ * ιD = 1) {ιG : Matrix Y (BGrid L nR × κ) ℂ}
    (hιG : ιGᴴ * ιG = 1) {Uin Uout C : Matrix Y Y ℂ} (hUin : Uin ∈ unitaryGroup Y ℂ)
    (hUout : Uout ∈ unitaryGroup Y ℂ) (hC : ‖C‖ ≤ 1) {η α' : ℝ}
    (hin : ‖(2 : ℂ) • (ιGᴴ * Uin * ιD) - binInFieldMap coord α V L‖ ≤ η)
    (hout : ‖(2 : ℂ) • (ιGᴴ * Uout * ιD) - binOutFieldMap coord α V L‖ ≤ η)
    (hsmall : ‖ιGᴴ * C * ιG - binCtrlFeedback coord α V‖ ≤ α') :
    ‖ιDᴴ * ((oaaRound Uout ιD ιG)ᴴ * C * oaaRound Uin ιD ιG) * ιD - V‖ ≤
      α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η) := by
  obtain ⟨hgram, hsand⟩ := lemma_3_1_binary (L := L) coord α hV hD (by norm_num)
  have hLmem : L ∈ ({L, 2 * L} : Finset ℕ) := by simp
  obtain ⟨⟨hE0, hE⟩, ⟨hR0, hR⟩⟩ := hgram L hLmem
  have hLM' : L < 2 ^ estar L := by have := two_mul_lt_pow_estar L; omega
  have hEn : ‖binInFieldMap (L := L) coord α V L‖ ≤ 1 := by
    rw [binInFieldMap_eq]
    exact norm_inFieldMap_le hV (binRest_mem_unitaryGroup coord α) hD hLM'
  have hRn : ‖binOutFieldMap (L := L) coord α V L‖ ≤ 1 := by
    rw [binOutFieldMap_eq]
    exact norm_outFieldMap_le hV (binRest_mem_unitaryGroup coord α) hD hLM'
  set ε := (1 / 2 : ℝ) ^ (2 * L)
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hin
  have hWin := encoder_clean_error hUin hιD hιG hEn hE hin
  have hWout := encoder_clean_error hUout hιD hιG hRn hR hout
  have hst := stage_error (V := V) hEn hRn hιD hιG (oaaRound_mem_unitaryGroup hUin hιD hιG) hC
    hWin hWout hsmall
  have hsw : ‖(binOutFieldMap (L := L) coord α V L)ᴴ * binCtrlFeedback coord α V *
      binInFieldMap coord α V L - V‖ ≤ 9 * ε := by
    refine hsand.trans ?_
    exact mul_le_mul_of_nonneg_right (sandwich_const_le hL1) (by positivity)
  calc ‖ιDᴴ * ((oaaRound Uout ιD ιG)ᴴ * C * oaaRound Uin ιD ιG) * ιD - V‖
      ≤ 2 * (ε + 4 * η) + 2 * (ε + 4 * η) + α' + 9 * ε := by linarith
    _ ≤ α' + 16 * (ε + η) := by nlinarith [show (0 : ℝ) ≤ ε by positivity]

/-- `stage_bound` with the child hypothesis stated at each phase point of the binary grid. -/
theorem stage_bound_coherent (coord : F →+ (Fin nR → ZMod 2)) (α : Fin s → F)
    {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) (hL1 : 1 ≤ L) {Y : Type*} [Fintype Y]
    [DecidableEq Y] {ιD : Matrix Y (κ ⊕ Fin s) ℂ} (hιD : ιDᴴ * ιD = 1)
    {ιG : Matrix Y (BGrid L nR × κ) ℂ} (hιG : ιGᴴ * ιG = 1) {Uin Uout C : Matrix Y Y ℂ}
    (hUin : Uin ∈ unitaryGroup Y ℂ) (hUout : Uout ∈ unitaryGroup Y ℂ) (hC : ‖C‖ ≤ 1)
    {η α' : ℝ} (hα' : 0 ≤ α')
    (hin : ‖(2 : ℂ) • (ιGᴴ * Uin * ιD) - binInFieldMap coord α V L‖ ≤ η)
    (hout : ‖(2 : ℂ) • (ιGᴴ * Uout * ιD) - binOutFieldMap coord α V L‖ ≤ η)
    {Achild : BGrid L nR → Matrix κ κ ℂ} (hchild : ιGᴴ * C * ιG = ctrl Achild)
    (hz : ∀ z, ‖Achild z - feedback V (binPhase coord α z)‖ ≤ α') :
    ‖ιDᴴ * ((oaaRound Uout ιD ιG)ᴴ * C * oaaRound Uin ιD ιG) * ιD - V‖ ≤
      α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η) := by
  have hsmall : ‖ιGᴴ * C * ιG - binCtrlFeedback coord α V‖ ≤ α' := by
    rw [hchild, binCtrlFeedback]; exact child_block_error hα' hz
  exact stage_bound coord α hV hD hL1 hιD hιG hUin hUout hC hin hout hsmall

/-- **Exact encoder blocks on the binary grid**: `η = 0` for the selected blocks. -/
theorem exact_encoder_blocks [DecidableEq F] [CharP F 2] (K : Code F s nR) (hK : K.Valid)
    (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) :
    (2 : ℂ) • inEncoderBlock (L := L) K V = binInFieldMap K.coord K.α V L ∧
    (2 : ℂ) • outEncoderBlock (L := L) K V = binOutFieldMap K.coord K.α V L := by
  rw [inEncoderBlock_eq K V hK, outEncoderBlock_eq K hK V, smul_smul, smul_smul]
  norm_num

end Bin

end Refined

end LinearQuerySynthesis
