import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseRefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseGates
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PortResidual
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aw.HTop

namespace LinearQuerySynthesis.RandomSubcubic
theorem FrontTwin.PortW.ports_from_phases (hPhase : FrontTwin.phaseGates_twin_stmt)
    (hRefs : FrontTwin.phaseRefs_twin_stmt) : FrontTwin.ports_twin_stmt :=
  FrontTwin.PortW.ports_from_phase_and_circuit hPhase (FrontTwin.HorG.circ_from_phases hPhase hRefs)


theorem FrontTwin.PortW.ports_checked : FrontTwin.ports_twin_stmt :=
  FrontTwin.PortW.ports_from_phases FrontTwin.PhT.phase_gates_checked FrontTwin.PhT.phase_refs_checked
end LinearQuerySynthesis.RandomSubcubic
