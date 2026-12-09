import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bq.PayMain
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.PPure
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.PatchL
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Main
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Reg
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Out

set_option autoImplicit false

/-! # B3P: unconditional proved interface statements -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5bq

open IBC IBC.LP SLC TwinRC

/--  **B3P: `payCode_twin`**. -/
theorem payCode_twin : ∃ (T : LProg) (c : ℕ), ∀ (a Q B : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(a : ℤ), (Q : ℤ), (B : ℤ)])
      (fun _ _ => encGtL (RecordTerminalPayload.code a Q B))
      (fun _ => c * (a + 1) ^ 2) (fun _ => (Q + B + a + 2).size + c) :=
  payCode_twin_of FrontTwin.wcirc_patch_pf GateTwin.wcircLets_twin FrontTwin.patchL_twin_pf

/--  **B3P: `payOut_twin`**. -/
theorem payOut_twin : ∃ (T : LProg) (c : ℕ), ∀ (a Q B : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(a : ℤ), (Q : ℤ), (B : ℤ)])
      (fun _ _ => encL (RecordTerminalPayload.out a Q B))
      (fun _ => c * (a + 1) ^ 3) (fun _ => (Q + B + a + 2).size + c) :=
  payOut_twin_of FrontTwin.wout_zeroCst_pf
    (TwinLX.TW9.lprogOut_twin_of TwinLX.TW19.lletsProg_twin TwinLX.TW19.lletsReg_twin)
    GateTwin.lletsProg_map_e GateTwin.lletsReg_map_e GateTwin.lletsOK_map_e GateTwin.lwout_map_w

end W5bq

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

