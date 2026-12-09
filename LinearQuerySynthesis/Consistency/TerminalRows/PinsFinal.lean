import LinearQuerySynthesis.Consistency.TerminalRows.Pins
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Out
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Main
namespace LinearQuerySynthesis.RandomSubcubic.RowTwin

theorem layPins_checked : layPins_twin_statement :=
  W5bm.layPins_twin_of
    (TwinLX.TW9.lprogOut_twin_of TwinLX.TW19.lletsProg_twin TwinLX.TW19.lletsReg_twin)

end LinearQuerySynthesis.RandomSubcubic.RowTwin
