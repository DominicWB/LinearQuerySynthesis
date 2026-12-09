import LinearQuerySynthesis.Consistency.RowLayout.W5bg.NumsCore
import LinearQuerySynthesis.Consistency.TerminalRows.PinsFinal
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
theorem layNums_checked : RowTwin.layNums_twinJ_statement := by
  obtain ⟨TA,cA,hA⟩ := W5bf.decLets_twin
  obtain ⟨TC,cC,hC⟩ := RowTwin.layPins_checked
  obtain ⟨TW,CW,hW⟩ := GateTwin.wcircLets_twin
  obtain ⟨TL,CL,hL⟩ := GateTwin.link_twin
  obtain ⟨T,g,hh⟩ := coreFamily hA hC hW hL
  exact layNums_of hW hh
end LinearQuerySynthesis.RandomSubcubic.W5bgF
