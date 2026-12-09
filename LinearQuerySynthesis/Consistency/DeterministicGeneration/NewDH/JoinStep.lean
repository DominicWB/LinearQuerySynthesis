import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ah.StmtYwH
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsFinal
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.JoinNewDH_InputsGateI11
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.Statements

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G

theorem genA2_time_oracleCircD_of_step (h : F1bVYwH) : GenTimeA2W (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireD.oracleCircD n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) := by
  obtain ⟨K, hk⟩ := row_gate_budget
  exact genA2_time_oracleCircD_of_step_gate h hk

end LinearQuerySynthesis.IBC.D11G
