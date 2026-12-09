import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Public
import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Pre
import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.PreEq
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowTwin.RowNumbers
open IBC IBC.LP IBC.LP.W5bc OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin
attribute [-instance] Refined.instEnumPiFin
noncomputable section

theorem rowPre_twinJ : RowTwin.rowPre_twinJ_statement := by
  refine ⟨preP.call 12 27 takeArgs,2048,3,?_⟩
  intro C₀ n p i b hi
  obtain ⟨ho,hB,hw⟩ := publicBounds C₀ n p i hi
  rw [←pre_eq]
  exact lifted preP C₀ n p i b _ _ (ho.der_twin hB (ho.preT_twin hB)) (by
    omega)

end
end LinearQuerySynthesis.RandomSubcubic.RowTwin.RowNumbers
