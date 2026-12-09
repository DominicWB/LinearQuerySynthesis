/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.GenA2ExCntS` (`length_rOutX_le`, `length_rInX_le`, `gates_ampOpsX_le`, `gates_stOpsG_le`, `gates_stOpsX_le`, `gates_stOpsXO_le`). -/
import LinearQuerySynthesis.Consistency.GenA2ExDefs

/-! ## Theorem A.2, explicit chain: explicit-definition gate-count lemmas corresponding to `Refined.CntS` -/

/-!
Re-proves `gates_ampOpsX_le`, `gates_stOpsG_le`, `gates_stOpsXO_le`, `gates_stOpsX_le`, `length_rInX_le`, and `length_rOutX_le` under the explicit definitions of `Ex.Defs`.
-/

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace Explicit

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin

section Prep

variable {K₁ q Kh r β : ℕ} {WT : Type*} [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
  [DecidableEq P]

end Prep

section Stage

variable (K₁ q Kh r β L nR mb s : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP) {T : Type*}

theorem length_rOutX_le :
    (rOutX K₁ q Kh r β L nR mb Wch WP ιS).length ≤
      LX.lportB (nOutX K₁ q Kh r β L nR mb) 0 := by
  unfold rOutX rOutCX
  rw [ECirc.length_map]
  exact LX.length_lportC_le _ _ _ _ _ _

theorem length_rInX_le :
    (rInX K₁ q Kh r β L nR mb s κ Wch WP ιS).length ≤
      LX.lportB (nInX K₁ q Kh r β L nR mb) K₁ := by
  unfold rInX rInCX
  rw [ECirc.length_map]
  exact LX.length_lportC_le _ _ _ _ _ _

theorem gates_ampOpsX_le
    (u : List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP))) :
    EOps.gates (ampOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS u) ≤ 3 * EOps.gates u +
      portsBX K₁ q Kh r β L nR mb := by
  unfold ampOpsX
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates_adj, EOps.gates_map]
  have h1 := length_rOutX_le K₁ q Kh r β L nR mb Wch WP ιS
  have h2 := length_rInX_le K₁ q Kh r β L nR mb s κ Wch WP ιS
  unfold portsBX
  omega

variable {CW : Type*} [Fintype CW] [DecidableEq CW] {Ech : Enc CW Wch} {CWr : Type*}
  {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

theorem gates_stOpsG_le {c₅ c₂ c₆ : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP)} {qq : ℕ}
    (h5 : c₅.length ≤ qq) (h2 : c₂.length ≤ qq) (h6 : c₆.length ≤ 2 * qq) (tg : Fin 8 → T)
    (ci : ChildIdxE Ech idxEq K₁)
    (eCh : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    EOps.gates (stOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ c₆ tg ci eCh) ≤
      stGq K₁ q Kh r β L nR mb qq + EOps.gates eCh := by
  unfold stOpsG
  simp only [EOps.gates_append, EOps.gates_adj, EOps.gates_map]
  have h1 := gates_ampOpsX_le K₁ q Kh r β L nR mb s κ Wch WP ιS
    (unInOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ (tg 0) (tg 1) (tg 2) (tg 3))
  have h2' := gates_unInOpsG_le K₁ q Kh r β L nR mb s κ Wch WP ιS h5 h2 (tg 0) (tg 1) (tg 2)
    (tg 3)
  have h3 := gates_chOpsX_le K₁ q Kh r β L nR mb κ Wch WP ιS ci eCh
  have h4 := gates_ampOpsX_le K₁ q Kh r β L nR mb s κ Wch WP ιS
    (unOutOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ c₆ (tg 4) (tg 5) (tg 2) (tg 3))
  have h5' := gates_unOutOpsG_le K₁ q Kh r β L nR mb s κ Wch WP ιS h5 h2 h6 (tg 4) (tg 5)
    (tg 2) (tg 3)
  have h6' := gates_permX_le K₁ q Kh r β L nR mb s κ Wch WP ιS (tg 6) (tg 7)
  unfold stGq
  nlinarith

/-- **The gate count of a stage in elementary gates**: at most `stGX` beyond the child's. -/
theorem gates_stOpsX_le (hL : 1 ≤ L) (ab : Fin (estar L) → ℤ × ℤ) (tg : Fin 8 → T)
    (ci : ChildIdxE Ech idxEq K₁)
    (eCh : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    EOps.gates (stOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS ab tg ci eCh) ≤
      stGX K₁ q Kh r β L nR mb + EOps.gates eCh :=
  gates_stOpsG_le K₁ q Kh r β L nR mb s κ Wch WP ιS (length_g5X_le K₁ q Kh r β L nR mb Wch WP hL ab)
    (length_g2X_le K₁ q Kh r β L nR mb Wch WP hL ab)
    (length_g6X_le K₁ q Kh r β L nR mb Wch WP hL ab) tg ci eCh

/-- **The gate count of a stage with the cores of its transforms**: at most `stGOX` beyond the
child's. -/
theorem gates_stOpsXO_le (hL : 1 ≤ L) (tg : Fin 8 → T) (ci : ChildIdxE Ech idxEq K₁)
    (eo : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    EOps.gates (stOpsXO K₁ q Kh r β L nR mb s κ Wch WP ιS tg ci eo) ≤
      stGOX K₁ q Kh r β L nR mb + EOps.gates eo :=
  gates_stOpsG_le K₁ q Kh r β L nR mb s κ Wch WP ιS (length_c5X_le K₁ q Kh r β L nR mb Wch WP hL)
    (length_c2X_le K₁ q Kh r β L nR mb Wch WP hL)
    (length_c6X_le K₁ q Kh r β L nR mb Wch WP hL) tg ci eo

end Stage

end Explicit

end RS

end Refined

end LinearQuerySynthesis
