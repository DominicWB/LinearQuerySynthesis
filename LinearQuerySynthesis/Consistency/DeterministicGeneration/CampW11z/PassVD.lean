import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.StageYW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.PassV
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.BlocksV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Blocks
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Pass

set_option autoImplicit false

/-!
# One pass of the composition with a Boolean-block third stage

* the pass data on `(SS, Y)`: `SS j` is the word stage at position `j` (the third a shadow, `ShadowY.lean`, for the
 persistent state and the table), `Y` the third stage itself: `circD`, `outD` (the circuit and output word, `Y`'s
 at `j = 2`), `bseD`, `tapeJD`, `oJD`, `NszD` (`bse`, `tapeJ`, `oJ`, `Nsz` on them; `NszD` also counts the
 shadow's size, which the table block's hypothesis reads); `krJ`, `tabJ`, `tEnd` match the base definitions;
* stage `2` runs `Y`'s block (via `stage_coreVS2H` / `stageVYH_holds`) (template bound `ycm.LtY` at `(Z, Zb)`, cost `yCostV`); its output
 wire's bound is passed on (last conjunct);
* stage `3` starts from `Y`'s final `t` (`n_in + |prog|` of `Y`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11z

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 D11G W12l

/-! ### The data of a pass with a Boolean-block third stage -/

/-- The circuit of later stage `j` (`Y`'s at `j = 2`). -/
noncomputable def circD (SS : ℕ → TStage) (Y : TStageY) (n p : ℕ) (Uin : UM n p) (j : ℕ) : List Gt :=
  if j = 2 then Y.circ n p Uin else (SS j).circ n p Uin

/-- The output word of later stage `j` (`Y`'s at `j = 2`). -/
noncomputable def outD (SS : ℕ → TStage) (Y : TStageY) (n p : ℕ) (Uin : UM n p) (j : ℕ) : List ℕ :=
  if j = 2 then Y.outW n p Uin else (SS j).outW n p Uin

/-- The wire base of later stage `j`. -/
noncomputable def bseD (SS : ℕ → TStage) (Y : TStageY) (n p : ℕ) (Uin : UM n p) : ℕ → ℕ
  | 0 => WireM.base2 n p (RS.rCh n p) Uin
  | j + 1 => bseD SS Y n p Uin j + (circD SS Y n p Uin j).length

/-- The tape of later stage `j`. -/
noncomputable def tapeJD (SS : ℕ → TStage) (Y : TStageY) (e : Bool) (v n p : ℕ) (Uin : UM n p) (j : ℕ) :
    List Bool :=
  tapeOf e v (krJ SS n p Uin j) (bseD SS Y n p Uin j) (tabJ SS n p Uin j) (circD SS Y n p Uin j)

/-- The output wire of later stage `j`. -/
noncomputable def oJD (SS : ℕ → TStage) (Y : TStageY) (n p : ℕ) (Uin : UM n p) (j : ℕ) : ℕ :=
  relocS (tabJ SS n p Uin j) (krJ SS n p Uin j) (bseD SS Y n p Uin j) ((outD SS Y n p Uin j).headD 0)

/--  **The size of a pass** (`Nsz`, the third stage `Y`'s, plus the shadow's size). -/
noncomputable def NszD (SS : ℕ → TStage) (Y : TStageY) (n p : ℕ) (Uin : UM n p) : ℕ :=
  WireM.base2 n p (RS.rCh n p) Uin + stH₁ n p Uin + szJ SS n p Uin 0 + szJ SS n p Uin 1 +
    ((Y.circ n p Uin).length + Y.sz n p Uin + (SS 2).sz n p Uin) + szJ SS n p Uin 3


theorem base2_le_bseD (SS : ℕ → TStage) (Y : TStageY) (n p : ℕ) (Uin : UM n p) :
    ∀ j, WireM.base2 n p (RS.rCh n p) Uin ≤ bseD SS Y n p Uin j
  | 0 => le_rfl
  | j + 1 => le_trans (base2_le_bseD SS Y n p Uin j) (Nat.le_add_right _ _)

/--  **The output wire of a later word stage is below the next base** (`oJ_ltV` on `bseD`). -/
theorem oJD_lt {Bd : ℕ → ℕ → ℕ} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {Y : TStageY} {j n p : ℕ}
    {Uin : UM n p} (hS : SOKV Bd (SS j) T (Ds j)) (hA : AddrP.AdmW n p Uin) (hj : j ≠ 2) :
    oJD SS Y n p Uin j < bseD SS Y n p Uin (j + 1) := by
  have hW := hS.W n p Uin hA
  have hy := _root_.LinearQuerySynthesis.IBC.W1k.outW_head_lt hW (hS.ok n p Uin hA) (hS.uoLt n p Uin hA)
  have hb := base2_le_bseD SS Y n p Uin j
  have hc : circD SS Y n p Uin j = (SS j).circ n p Uin := by unfold circD; simp [hj]
  have ho : outD SS Y n p Uin j = (SS j).outW n p Uin := by unfold outD; simp [hj]
  unfold oJD relocS
  rw [ho]
  show _ < bseD SS Y n p Uin j + (circD SS Y n p Uin j).length
  rw [hc]
  split_ifs with h
  · have := tabJ_ltV hS hA h; omega
  · unfold krJ at h ⊢; omega

/-- **The output wire of the Boolean-block stage is below the next base**, from its bound. -/
theorem oJD_lt_two {Bd : ℕ → ℕ → ℕ} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {Y : TStageY} {n p : ℕ}
    {Uin : UM n p} (hS : SOKV Bd (SS 2) T (Ds 2)) (hA : AddrP.AdmW n p Uin)
    (hy : (Y.outW n p Uin).headD 0 < krJ SS n p Uin 2 + (Y.circ n p Uin).length) :
    oJD SS Y n p Uin 2 < bseD SS Y n p Uin 3 := by
  have hb := base2_le_bseD SS Y n p Uin 2
  show relocS (tabJ SS n p Uin 2) (krJ SS n p Uin 2) (bseD SS Y n p Uin 2) ((Y.outW n p Uin).headD 0) <
    bseD SS Y n p Uin 2 + (Y.circ n p Uin).length
  unfold relocS
  split_ifs with h
  · have := tabJ_ltV hS hA h; omega
  · omega


end W11z

end IBC

end LinearQuerySynthesis
