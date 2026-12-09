/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Assembly
import LinearQuerySynthesis.EncoderNorms

/-!
# The analytic synthesis theorem (Appendices C–E)

This file combines Lemma C.1, the encoders of Appendix D and the composition of Appendix E.

* `stage_bound`: **one reduction with explicit constants.** For a stage `V` with `‖D‖ ≤ 1/2`
  on the grid of eq. (C.24)–(C.25) with `2L < M`, encoders whose blocks before amplification are within
  `η` of `T/2` (in the form `‖2K₀ - T‖ ≤ η`), and a smaller circuit whose compressed block is
  within `α'` of `F̃`, the compressed block of the reduction is within
  `α' + 16 (4^{-L} + η)` of `V` (eq. (E.20) with `C = 16`).
* `exact_encoder_blocks`: in exact arithmetic the encoder blocks are exactly `𝓔_L/2` and
  `𝓡_L/2`, i.e. `η = 0` for the selected blocks (Appendix D.1).
* `final_accuracy`: with `η = ε/(128(J+1))` and `L = max(1, ⌈log₂(128(J+1)/ε)/2⌉)`, the recursion
  over `J` reductions and a terminal error at most `16η` give `α₀ ≤ ε/4`; hence full diamond-norm
  error at most `ε` (`channel_error_le_four_mul`) and clean isometry error at most
  `2√2 ε/4 < ε` (`clean_isometry_error`).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

open Matrix

variable {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The sandwich constant at `r = 1/2` and `L ≥ 1`: `3 + 2(1 + 2^{-L})/(1/2) ≤ 9`. -/
theorem sandwich_const_le {L : ℕ} (hL : 1 ≤ L) :
    (3 + 2 * (1 + (1 / 2 : ℝ) ^ L) / (1 - 1 / 2)) ≤ 9 := by
  have : (1 / 2 : ℝ) ^ L ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ L ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
      _ = 1 / 2 := by norm_num
  have h : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h]
  have : 2 * (1 + (1 / 2 : ℝ) ^ L) / (1 / 2) = 4 * (1 + (1 / 2) ^ L) := by field_simp; ring
  rw [this]; linarith

/-- **One reduction with explicit constants** (Appendices C–E). -/
theorem stage_bound {P : ℕ} {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) (hL1 : 1 ≤ L)
    (hLM : 2 * L < M) {Y : Type*} [Fintype Y] [DecidableEq Y]
    {ιD : Matrix Y (κ ⊕ Fin s) ℂ} (hιD : ιDᴴ * ιD = 1) {ιG : Matrix Y (Grid M L × κ) ℂ}
    (hιG : ιGᴴ * ιG = 1) {Uin Uout C : Matrix Y Y ℂ} (hUin : Uin ∈ unitaryGroup Y ℂ)
    (hUout : Uout ∈ unitaryGroup Y ℂ) (hC : ‖C‖ ≤ 1) {η α' : ℝ}
    (hin : ‖(2 : ℂ) • (ιGᴴ * Uin * ιD) - gridInFieldMap P V L‖ ≤ η)
    (hout : ‖(2 : ℂ) • (ιGᴴ * Uout * ιD) - gridOutFieldMap P V L‖ ≤ η)
    (hsmall : ‖ιGᴴ * C * ιG - gridCtrlFeedback P V‖ ≤ α') :
    ‖ιDᴴ * ((oaaRound Uout ιD ιG)ᴴ * C * oaaRound Uin ιD ιG) * ιD - V‖ ≤
      α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η) := by
  obtain ⟨hgram, hsand⟩ := lemma_3_1 (M := M) (L := L) P hV hD (by norm_num) hLM
  have hLmem : L ∈ ({L, 2 * L} : Finset ℕ) := by simp
  obtain ⟨⟨hE0, hE⟩, ⟨hR0, hR⟩⟩ := hgram L hLmem
  have hLM' : L < M := by omega
  have hEn : ‖gridInFieldMap (M := M) (L := L) P V L‖ ≤ 1 := by
    rw [gridInFieldMap_eq]
    exact norm_inFieldMap_le hV (restPhase_mem_unitaryGroup P) hD hLM'
  have hRn : ‖gridOutFieldMap (M := M) (L := L) P V L‖ ≤ 1 := by
    rw [gridOutFieldMap_eq]
    exact norm_outFieldMap_le hV (restPhase_mem_unitaryGroup P) hD hLM'
  set ε := (1 / 2 : ℝ) ^ (2 * L)
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hin
  have hWin := encoder_clean_error hUin hιD hιG hEn hE hin
  have hWout := encoder_clean_error hUout hιD hιG hRn hR hout
  have hst := stage_error (V := V) hEn hRn hιD hιG (oaaRound_mem_unitaryGroup hUin hιD hιG) hC
    hWin hWout hsmall
  have hsw : ‖(gridOutFieldMap (M := M) (L := L) P V L)ᴴ * gridCtrlFeedback P V *
      gridInFieldMap P V L - V‖ ≤ 9 * ε := by
    refine hsand.trans ?_
    exact mul_le_mul_of_nonneg_right (sandwich_const_le hL1) (by positivity)
  calc ‖ιDᴴ * ((oaaRound Uout ιD ιG)ᴴ * C * oaaRound Uin ιD ιG) * ιD - V‖
      ≤ 2 * (ε + 4 * η) + 2 * (ε + 4 * η) + α' + 9 * ε := by linarith
    _ ≤ α' + 16 * (ε + η) := by nlinarith [show (0 : ℝ) ≤ ε by positivity]

/-- **Exact encoder blocks** (Appendix D.1): the selected blocks of the two encoders are exactly
`𝓔_L/2` and `𝓡_L/2`, so the hypotheses of `stage_bound` hold with `η = 0` in exact
arithmetic. -/
theorem exact_encoder_blocks {P : ℕ} (hP : P.Prime) (hs : s < P) (hLP : L < P)
    (hM : L * (P - 1) < M) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) :
    (2 : ℂ) • inEncoderBlock (M := M) (L := L) P V = gridInFieldMap P V L ∧
    (2 : ℂ) • outEncoderBlock (M := M) (L := L) P V = gridOutFieldMap P V L := by
  rw [inEncoderBlock_eq (hP := hP) (hs := hs) (hLP := hLP) (hM := hM),
    outEncoderBlock_eq (hP := hP) (hs := hs) (hLP := hLP) (hM := hM), smul_smul, smul_smul]
  norm_num

/-- **Final accuracy** (Appendix E, "Choose `η = ε/[C₁(J+1)]` and
`L = max{1, ⌈log₂(C₁(J+1)/ε)/2⌉}`"), with `C₁ = 128`. If the compressed-block errors satisfy
`α_j ≤ α_{j+1} + 16(4^{-L} + η)` for the `J` reductions and the terminal error is at most `16η`,
then `α₀ ≤ ε/4`. -/
theorem final_accuracy (J : ℕ) (α : ℕ → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hstage : ∀ j < J, α j ≤ α (j + 1) + 16 * ((1 / 2 : ℝ) ^
      (2 * max 1 ⌈Real.logb 2 (128 * (J + 1) / ε) / 2⌉₊) + ε / (128 * (J + 1))))
    (hterm : α J ≤ 16 * (ε / (128 * (J + 1)))) :
    α 0 ≤ ε / 4 := by
  set L := max 1 ⌈Real.logb 2 (128 * (J + 1) / ε) / 2⌉₊
  set η := ε / (128 * (J + 1))
  have hJ : (0 : ℝ) < J + 1 := by positivity
  have hx : (1 : ℝ) ≤ 128 * (J + 1) / ε := by
    rw [le_div_iff₀ hε0]; nlinarith [J.cast_nonneg (α := ℝ)]
  have htr : (1 / 2 : ℝ) ^ (2 * L) ≤ η := by
    have := truncation_choice _ hx
    rwa [one_div_div] at this
  have hrec := recursion_bound α _ J hstage
  have hstep : ((1 / 2 : ℝ) ^ (2 * L) + η) ≤ 2 * η := by linarith
  have hJc : (J : ℝ) * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)) ≤ J * (32 * η) := by
    apply mul_le_mul_of_nonneg_left _ (J.cast_nonneg); linarith
  have hη : (J + 1 : ℝ) * η = ε / 128 := by
    simp only [η]; field_simp
  calc α 0 ≤ α J + J * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)) := hrec
    _ ≤ 16 * η + J * (32 * η) := by linarith
    _ ≤ 32 * ((J + 1) * η) := by
        have : (0 : ℝ) ≤ η := by positivity
        nlinarith
    _ = ε / 4 := by rw [hη]; ring

end LinearQuerySynthesis
