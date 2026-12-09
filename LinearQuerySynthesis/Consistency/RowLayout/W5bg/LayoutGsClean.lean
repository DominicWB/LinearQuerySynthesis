import LinearQuerySynthesis.Consistency.RowLayout.W5bg.CoreFamily
import LinearQuerySynthesis.Consistency.TerminalRows.PinsFinal
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
theorem layGs_checked : RowTwin.layGs_twinJ_statement := by
  obtain ⟨TA,cA,hA⟩ := W5bf.decLets_twin
  obtain ⟨TC,cC,hC⟩ := RowTwin.layPins_checked
  obtain ⟨TW,CW,hW⟩ := GateTwin.wcircLets_twin
  obtain ⟨TL,CL,hL⟩ := GateTwin.link_twin
  obtain ⟨T,g,hh⟩ := coreFamily hA hC hW hL
  exact layGs_of hh
end LinearQuerySynthesis.RandomSubcubic.W5bgF
