import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Public
import LinearQuerySynthesis.Consistency.TerminalRows.W5bd.SubR
import LinearQuerySynthesis.Consistency.TerminalRows.W5be.RowJoin
namespace LinearQuerySynthesis.RandomSubcubic.RowTwin

theorem row_reads_and_input_pins : (reads_twinJ_statement) ∧ (inPins_twinJ_statement) :=
  ReadsR.rows_join_of RowNumbers.rowNums_twinJ GateTwin.affine_twin SubR.fieldGatesR_twin SubR.fieldPinsR_twin SubR.regPins_eq

end LinearQuerySynthesis.RandomSubcubic.RowTwin
