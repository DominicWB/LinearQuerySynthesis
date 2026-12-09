import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bi.BodyPhases
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bi.BodyResidual
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.ReadPhase
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bi.CleanBranches
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bi.G2Body

namespace LinearQuerySynthesis.RandomSubcubic
open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload FrontTwin BodyTwin
end LinearQuerySynthesis.RandomSubcubic



namespace LinearQuerySynthesis.RandomSubcubic
example : type_of% @ColTwin.reads_twin := ColTwin.A2Public.reads_checked
example : FrontTwin.ports_twin_stmt := FrontTwin.PortW.ports_checked
end LinearQuerySynthesis.RandomSubcubic



namespace LinearQuerySynthesis.RandomSubcubic
theorem BodyTwin.body_from_phases_columns (hPhase : FrontTwin.phaseGates_twin_stmt)
    (hRefs : FrontTwin.phaseRefs_twin_stmt)
    (hColumnGates : BodyTwin.colGates_twin_lt_stmt)
    (hColumnPins : BodyTwin.colPins_twin_lt_stmt) : BodyTwin.body_twin_stmt :=
  BodyTwin.body_from_front_phases_columns (FrontTwin.FrW.front_from_phases hPhase hRefs)
    hPhase hRefs hColumnGates hColumnPins
example : FrontTwin.front_twin_stmt := FrontTwin.FrW.front_checked
end LinearQuerySynthesis.RandomSubcubic

namespace LinearQuerySynthesis.RandomSubcubic
theorem BodyTwin.body_from_refs_columns (hRefs : FrontTwin.phaseRefs_twin_stmt)
    (hG : BodyTwin.colGates_twin_lt_stmt) (hP : BodyTwin.colPins_twin_lt_stmt) : BodyTwin.body_twin_stmt :=
  BodyTwin.body_from_phases_columns FrontTwin.PhT.phase_gates_checked hRefs hG hP
end LinearQuerySynthesis.RandomSubcubic

namespace LinearQuerySynthesis.RandomSubcubic
theorem BodyTwin.body_from_columns (hG : BodyTwin.colGates_twin_lt_stmt) (hP : BodyTwin.colPins_twin_lt_stmt) : BodyTwin.body_twin_stmt :=
  BodyTwin.body_from_refs_columns FrontTwin.PhT.phase_refs_checked hG hP
end LinearQuerySynthesis.RandomSubcubic
