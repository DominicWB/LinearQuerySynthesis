import LinearQuerySynthesis.Consistency.Generation.Camp.W12h.C2Parts
import LinearQuerySynthesis.Consistency.Generation.Camp.W12h.UC3
import LinearQuerySynthesis.Consistency.Generation.CampW9a.ColSize

set_option autoImplicit false

/-!
`GenOfV`'s width side condition `hw` quantifies over every `n` (also `n = 0`); `C2.lean`'s `hlen` and
`oracleCircB_table` only give `n ≥ 1`. Here the gate count of the generic circuit is bounded for EVERY `n` and
every input, stage by stage (`oracleCircB_length_le` pattern, on `GwG` directly, so
`oracleCircB_length` interface is not needed) (see `gwG_length`, `gates1_table_all`, `circQ_table_all`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12h

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k

/-- **The gate count of the generic circuit**, stage by stage. -/
theorem gwG_length (S₁ S₂ S₃ S₄ : TStage) (n p : ℕ) (Uin : UM n p) :
    (GwG S₁ S₂ S₃ S₄ n p Uin).length = (WireM.gates1 n p (RS.rCh n p) Uin).length +
      (S₁.circ n p Uin).length + (S₂.circ n p Uin).length + (S₃.circ n p Uin).length +
      (S₄.circ n p Uin).length + 3 := by
  simp only [GwG, TStage.gS, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

/--  The first stage for every input and every `n` (port of `WireM.gates1_table_any`). -/
theorem gates1_table_all (n p : ℕ) (Uin : UM n p) :
    (WireM.gates1 n p (RS.rCh n p) Uin).length ≤ (32 * 11182 ^ 2 * 1800000 + 2) * SA2 n p := by
  have hW : 1 ≤ PrmB.Wh n p := by have := AddrP.Wh_ge n p; omega
  have hG : (WireM.gates1 n p (RS.rCh n p) Uin).length ≤
      2 + 32 * PrmB.Wh n p ^ 2 * xletsSize (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) := by
    simp only [WireM.gates1, WireM.wordCirc, List.length_map]
    exact XC.xwcirc_length_le_size' _ _ _ hW
  exact UC3W12h.table_of (PrmB.Wh_le n p) hG
    (UC3W12h.prog_size_table n p (RS.rCh n p) (AddrP.Mtop n p Uin))

/--  The permutation stage for every `n` (port of `WireQ.circQ_table_K`). -/
theorem circQ_table_all (n p : ℕ) :
    (WireQ.circQ n p).length ≤ (32 * 11182 ^ 2 * 1800000 + 2) * SA2 n p := by
  have hW : 1 ≤ WireQ.Wq n p := by show 1 ≤ PrmB.Wh n p; have := AddrP.Wh_ge n p; omega
  exact UC3W12h.table_of (PrmB.Wh_le n p) (XC.xwcirc_length_le_size' _ _ _ hW)
    (UC3W12h.progQ_size_table n p)





end W12h

end IBC

end LinearQuerySynthesis

