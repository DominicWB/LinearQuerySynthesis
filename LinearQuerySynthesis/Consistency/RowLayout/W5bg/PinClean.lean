import LinearQuerySynthesis.Consistency.RowLayout.W5bg.PinPublic
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Out
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Main
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
theorem prefixPins_checked : RowTwin.prefixPins_twinJ_statement := by
  obtain ⟨TW,CW,hW⟩ := GateTwin.wcircLets_twin
  obtain ⟨TL,CL,hL⟩ := TwinLX.TW9.lprogOut_twin_of TwinLX.TW19.lletsProg_twin TwinLX.TW19.lletsReg_twin
  exact prefixPins_components hW hL
end LinearQuerySynthesis.RandomSubcubic.W5bgF
