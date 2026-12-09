import LinearQuerySynthesis.Consistency.SubcubicWriter.W5br.IdxMain
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Main
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Reg
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Out

set_option autoImplicit false

/-!
# B3I: unconditional proved interface statements

Instantiates `idxGates_twin_of` and `idxRegs_twin_of` with the proved theorems from
`G0` and `TwinLX.{P_TW19Main,P_TW19Reg,P_TW9Out}`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5br

open IBC IBC.LP SLC TwinRC

/--  **B3I: `idxGates_twin`**. -/
theorem idxGates_twin : ∃ (T : LProg) (c : ℕ), ∀ (d a Q : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(d : ℤ), (a : ℤ), (Q : ℤ)])
      (fun _ _ => encGtL (RecordTerminalIndex.gates d a Q))
      (fun _ => c * (d + 1) * (a + 1) ^ 2) (fun _ => (Q + d + a + 2).size + c) :=
  idxGates_twin_of GateTwin.wcircLets_twin

/--  **B3I: `idxRegs_twin`**. -/
theorem idxRegs_twin : ∃ (T : LProg) (c : ℕ), ∀ (d a Q i : ℕ), i < 3 →
    IsTwin T 4 (fun xs _ => xs = [(d : ℤ), (a : ℤ), (Q : ℤ), (i : ℤ)])
      (fun _ _ => encL (RecordTerminalIndex.regs d a Q i))
      (fun _ => c * (d + a + 1) * (a + 1) ^ 2) (fun _ => (Q + d + a + 2).size + c) :=
  idxRegs_twin_of
    (TwinLX.TW9.lprogOut_twin_of TwinLX.TW19.lletsProg_twin TwinLX.TW19.lletsReg_twin)
    GateTwin.lletsProg_map_e GateTwin.lletsReg_map_e GateTwin.lletsOK_map_e GateTwin.lwout_map_w

end W5br

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

