import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bi.BodyResidual
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PhasePorts

namespace LinearQuerySynthesis.RandomSubcubic
theorem BodyTwin.body_from_front_phases_columns (hFront : FrontTwin.front_twin_stmt)
    (hPhase : FrontTwin.phaseGates_twin_stmt) (hRefs : FrontTwin.phaseRefs_twin_stmt)
    (hColumnGates : BodyTwin.colGates_twin_lt_stmt) (hColumnPins : BodyTwin.colPins_twin_lt_stmt) :
    BodyTwin.body_twin_stmt :=
  BodyTwin.body_from_components hFront hPhase (FrontTwin.HorG.circ_from_phases hPhase hRefs) hColumnGates hColumnPins

end LinearQuerySynthesis.RandomSubcubic
