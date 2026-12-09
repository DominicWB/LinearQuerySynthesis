import LinearQuerySynthesis.Consistency.TerminalRows.W5ar.E3
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Top12
import LinearQuerySynthesis.Consistency.TerminalRows.W5r.FrontG2
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.TermTwin

theorem connector_fit_for_stack : ∃ T C, E3.ConnSpec E3.connSizeW T C :=
  ConnTwin.connector_twinW'
theorem stack_twin_joined : stack_twin_statement :=
  E3.stack_twin_of FrontW5r.front_twin' FrontW5r.frontF_twin' FrontW5r.frontA_twin' connector_fit_for_stack

end LinearQuerySynthesis.RandomSubcubic.TermTwin
