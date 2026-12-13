/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.OnePass
import LinearQuerySynthesis.Exec.FeedbackStep

/-!
# The row-selector interface

The executable reduction step and the evaluator use the row choice only through the block bound
`‖D(P_π⁻¹ U)‖ ≤ 1/2`. A `RowSelector` packages a computable row permutation of a supplied
rational matrix with that guarantee, proved once for each selector.

* `RowSelector.greedy`: the greedy selector `execPerm` of the verified equal-register
  construction with equal-length registers.
* `RowSelector.onePass`: the one-pass selector `onePassPerm` of Lemma B.1.
* `reduceStep_of_blkD`: the executable reduction step for any row permutation whose exact block
  contracts. **`reduceStep_spec_sel`**: the reduction step for any selector. The greedy statement
  `reduceStep_spec` (Exec/FeedbackStep.lean) is unchanged.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

open Matrix

/-- **The selector interface** of the feedback step: a computable row permutation of a supplied
rational matrix (with a fallback row), with the block bound `‖D(P_π⁻¹ U)‖ ≤ 1/2` for every
contraction `U` within `1/16` of the supplied matrix, whenever `d = k + s ≥ 256` and
`s = ⌊d/128⌋`. -/
structure RowSelector where
  perm : ∀ {k s : ℕ}, Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC → Fin k ⊕ Fin s →
    Equiv.Perm (Fin k ⊕ Fin s)
  spec : ∀ {k s : ℕ} (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (dflt : Fin k ⊕ Fin s),
    256 ≤ k + s → s = (k + s) / 128 → ∀ {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ},
    ‖U‖ ≤ 1 → ∀ {e : ℝ}, ‖cm V' - U‖ ≤ e → e ≤ 1 / 16 →
    ‖blkD (permMat (perm V' dflt)⁻¹ * U)‖ ≤ 1 / 2

/-- The greedy selector of the verified equal-register construction (`execPerm`). -/
def RowSelector.greedy : RowSelector where
  perm V' dflt := execPerm V' dflt
  spec V' dflt hd hs _ hU _ hUe he1 := execPerm_spec V' dflt hd hs hU hUe he1

/-- The one-pass selector of Lemma B.1 (`onePassPerm`). -/
def RowSelector.onePass : RowSelector where
  perm V' _ := onePassPerm V'
  spec V' _ hd hs _ hU _ hUe he1 := (onePassPerm_spec V' hd hs hU hUe he1).le


section Generic

variable {k s L : ℕ}

/-- **The executable reduction step for any row permutation with a contracting block.** The proof
of `reduceStep_spec` uses the permutation only through `‖D(P_π⁻¹ U)‖ ≤ 1/2`. -/
theorem reduceStep_of_blkD (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s)) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    (hU : U ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 16)
    (hD : ‖blkD (permMat π⁻¹ * U)‖ ≤ 1 / 2) (K P t : ℕ) (z : Grid (2 ^ K) L) :
    ‖cm (childQ V' π K P t z).get - feedback (permMat π⁻¹ * U) (gridPhase P z)‖ ≤
      16 * e + (1 / 2) ^ t := by
  set W := permMat π⁻¹ * U
  have hW : W ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ :=
    Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hU
  have hWe : ‖cm (permRowsQ π V') - W‖ ≤ e := by
    rw [cm_permRowsQ, ← Matrix.mul_sub]
    exact norm_mul_le_of_norm_le_one
      (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)) hUe
  have hZ : gridPhase P z ∈ unitaryGroup (Fin s) ℂ := gridPhase_mem_unitaryGroup P z
  have hZ1 : ‖gridPhase (s := s) P z‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hZ
  -- the blocks of the computed matrix
  have hWn : ‖cm (permRowsQ π V')‖ ≤ 17 / 16 := by
    have hW1 : ‖W‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hW
    have := norm_sub_norm_le (cm (permRowsQ π V')) W; linarith
  have hB : ‖blkB (cm (permRowsQ π V'))‖ ≤ 17 / 16 := (norm_toBlocks₁₂_le _).trans hWn
  have hC : ‖blkC (cm (permRowsQ π V'))‖ ≤ 17 / 16 := (norm_toBlocks₂₁_le _).trans hWn
  have hDn : ‖blkD (cm (permRowsQ π V'))‖ ≤ 9 / 16 := by
    have h1 : ‖blkD (cm (permRowsQ π V')) - blkD W‖ ≤ e := by
      have : blkD (cm (permRowsQ π V')) - blkD W = (cm (permRowsQ π V') - W).toBlocks₂₂ := by
        ext i j; rfl
      rw [this]; exact (norm_toBlocks₂₂_le _).trans hWe
    have := norm_sub_norm_le (blkD (cm (permRowsQ π V'))) (blkD W)
    linarith
  obtain ⟨hpb, hph1, htot, hph16⟩ := step_params k s K t
  have hZt := phaseQ_err (s := s) hpb hph1 P z
  have hcomp := feedbackQ_err (W := permRowsQ π V') hZ1 hB hC hDn (hZt.trans hph16)
    (stepBits k s t) (stepIters t)
  have hpert := feedback_perturbation hW hD hZ hWe he1
  have hchild : childQ V' π K P t z = feedbackQ (stepBits k s t) (stepIters t) (permRowsQ π V')
      (phaseQ (phaseBits s K t) K P z) := by
    simp only [childQ, sumView_sumArr]
  have hcomp' : ‖cm (childQ V' π K P t z).get - feedback (cm (permRowsQ π V')) (gridPhase P z)‖ ≤
      (1 / 2) ^ t := by
    rw [hchild]
    refine hcomp.trans (le_trans ?_ htot)
    have := mul_le_mul_of_nonneg_left hZt (by norm_num : (0 : ℝ) ≤ 20)
    linarith
  calc ‖cm (childQ V' π K P t z).get - feedback W (gridPhase P z)‖
      ≤ ‖cm (childQ V' π K P t z).get - feedback (cm (permRowsQ π V')) (gridPhase P z)‖ +
          ‖feedback (cm (permRowsQ π V')) (gridPhase P z) - feedback W (gridPhase P z)‖ := by
        have := norm_add_le (cm (childQ V' π K P t z).get -
          feedback (cm (permRowsQ π V')) (gridPhase P z))
          (feedback (cm (permRowsQ π V')) (gridPhase P z) - feedback W (gridPhase P z))
        rwa [sub_add_sub_cancel] at this
    _ ≤ (1 / 2) ^ t + 16 * e := add_le_add hcomp' hpert
    _ = 16 * e + (1 / 2) ^ t := by ring

/-- **One executable reduction step for any selector**: `reduceStep_spec` with the row
permutation supplied by `sel`. -/
theorem reduceStep_spec_sel (sel : RowSelector) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (dflt : Fin k ⊕ Fin s) (hd : 256 ≤ k + s) (hs : s = (k + s) / 128)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : U ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 16) (K P t : ℕ) (z : Grid (2 ^ K) L) :
    ‖blkD (permMat (sel.perm V' dflt)⁻¹ * U)‖ ≤ 1 / 2 ∧
      ‖cm (childQ V' (sel.perm V' dflt) K P t z).get -
          feedback (permMat (sel.perm V' dflt)⁻¹ * U) (gridPhase P z)‖ ≤ 16 * e + (1 / 2) ^ t := by
  have hD := sel.spec V' dflt hd hs (norm_le_one_of_mem_unitaryGroup hU) hUe he1
  exact ⟨hD, reduceStep_of_blkD V' _ hU hUe he1 hD K P t z⟩

end Generic

end Exec

end LinearQuerySynthesis
