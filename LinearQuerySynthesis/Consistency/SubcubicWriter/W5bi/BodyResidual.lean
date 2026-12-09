import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bi.G2Body
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PortResidual

namespace LinearQuerySynthesis.RandomSubcubic.BodyTwin

theorem body_from_components
    (hFront : FrontTwin.front_twin_stmt)
    (hPhase : FrontTwin.phaseGates_twin_stmt)
    (hCirc : FrontTwin.circ_twin_stmt)
    (hColumnGates : colGates_twin_lt_stmt)
    (hColumnPins : colPins_twin_lt_stmt) : body_twin_stmt :=
  body_twin_of_parts hFront (FrontTwin.PortW.ports_from_phase_and_circuit hPhase hCirc)
    (FrontTwin.PortW.chosen_from_phase hPhase) (pay_twin_lt_of_columns hColumnGates hColumnPins)

end LinearQuerySynthesis.RandomSubcubic.BodyTwin
