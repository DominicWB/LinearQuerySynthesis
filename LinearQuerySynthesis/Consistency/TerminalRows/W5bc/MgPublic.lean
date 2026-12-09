import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Public
import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Mg
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowTwin.RowNumbers
open IBC IBC.LP IBC.LP.W5bc OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin
attribute [-instance] Refined.instEnumPiFin
noncomputable section

theorem rowMg_twinJ : RowTwin.rowMg_twinJ_statement := by
  refine ⟨mgP.call 12 27 takeArgs,2048,3,?_⟩
  intro C₀ n p i b hi
  obtain ⟨ho,hB,hw⟩ := publicBounds C₀ n p i hi
  rw [←mg_eq]
  exact lifted mgP C₀ n p i b _ _ (ho.der_twin hB (ho.mgT_twin hB)) (by
    omega)

end
end LinearQuerySynthesis.RandomSubcubic.RowTwin.RowNumbers
