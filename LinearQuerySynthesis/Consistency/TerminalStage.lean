import LinearQuerySynthesis.TerminalRobust
import LinearQuerySynthesis.Synthesis

/-!
# Lemma E.1 and the stage recurrence with the constants of Eq. (E.19)

* `block_after_rounds_isometry`: Eq. (E.7) of Lemma E.1 for arbitrary isometries `Ψ`, `Υ`.
* `stage_bound_sharp`: the stage recurrence with the constants `13 r^{2L} + 16 η` of Eq. (E.19);
  `stage_bound_of_sharp` recovers the relaxed form of Eq. (E.20) (`stage_bound`).
-/

/-! Fixes for (Lemma E.1, Eq. (terminalmatrixpoly), for arbitrary isometries `Ψ`, `Υ`) and (the stage recurrence with the constants of Eq. (stageerrorcontributions)). -/

open scoped Matrix Matrix.Norms.L2Operator
open Polynomial

namespace LinearQuerySynthesis

open Matrix

section K127

variable {X A O : Type*} [Fintype X] [Fintype A] [Fintype O] [DecidableEq X] [DecidableEq A]
  [DecidableEq O]

/-- **Lemma E.1, Eq. (terminalmatrixpoly), for arbitrary isometries** `Ψ = K`, `Υ = υ`:
`Υ†[-(I - 2ΨΨ†)(I - 2ΥΥ†)]^q Ψ = K_term c_q(K_term† K_term)`, `K_term = Υ†Ψ`. -/
theorem block_after_rounds_isometry {K : Matrix X A ℂ} {υ : Matrix X O ℂ} (hK : Kᴴ * K = 1)
    (hυ : υᴴ * υ = 1) (q : ℕ) :
    υᴴ * ((-((1 - (2 : ℂ) • (K * Kᴴ)) * (1 - (2 : ℂ) • (υ * υᴴ)))) ^ q * K) =
      (υᴴ * K) * aeval ((υᴴ * K)ᴴ * (υᴴ * K)) (ampPoly q) := by
  rw [negRefl_pow_mul hK hυ q, Matrix.mul_add, ← Matrix.mul_assoc υᴴ υ, hυ, Matrix.one_mul,
    ampPoly, map_add, Matrix.mul_add]
  simp only [Matrix.mul_assoc]

end K127

section K128

variable {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **One reduction with the constants of Eq. (stageerrorcontributions)**:
`α_j ≤ α_{j+1} + 13 r^{2L} + 16 η` at `r = 1/2`. -/
theorem stage_bound_sharp {P : ℕ} {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) (hL1 : 1 ≤ L)
    (hLM : 2 * L < M) {Y : Type*} [Fintype Y] [DecidableEq Y]
    {ιD : Matrix Y (κ ⊕ Fin s) ℂ} (hιD : ιDᴴ * ιD = 1) {ιG : Matrix Y (Grid M L × κ) ℂ}
    (hιG : ιGᴴ * ιG = 1) {Uin Uout C : Matrix Y Y ℂ} (hUin : Uin ∈ unitaryGroup Y ℂ)
    (hUout : Uout ∈ unitaryGroup Y ℂ) (hC : ‖C‖ ≤ 1) {η α' : ℝ}
    (hin : ‖(2 : ℂ) • (ιGᴴ * Uin * ιD) - gridInFieldMap P V L‖ ≤ η)
    (hout : ‖(2 : ℂ) • (ιGᴴ * Uout * ιD) - gridOutFieldMap P V L‖ ≤ η)
    (hsmall : ‖ιGᴴ * C * ιG - gridCtrlFeedback P V‖ ≤ α') :
    ‖ιDᴴ * ((oaaRound Uout ιD ιG)ᴴ * C * oaaRound Uin ιD ιG) * ιD - V‖ ≤
      α' + 13 * (1 / 2 : ℝ) ^ (2 * L) + 16 * η := by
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
    _ = α' + 13 * ε + 16 * η := by ring

/-- The relaxed form of Eq. (recerror) (the existing `stage_bound`) as a corollary. -/
theorem stage_bound_of_sharp {P : ℕ} {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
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
  have h := stage_bound_sharp hV hD hL1 hLM hιD hιG hUin hUout hC hin hout hsmall
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * L) := by positivity
  linarith

end K128

end LinearQuerySynthesis
