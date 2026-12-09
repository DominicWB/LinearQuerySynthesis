import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColSubJS

set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.ColTwin.A2Public
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ak SLC TwinRC GateTwin ColumnKinds W5akF W5akR W5akC W5akP W5akA W5akM
open OracleRecords RecursiveSchedule BodyTwin RecordRoot
attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ
noncomputable section


theorem reads_from_phase (hPhase : FrontTwin.phaseGates_twin_stmt) : type_of% @ColTwin.reads_twin := by
  obtain ⟨_,_,_,a⟩ := A1.phase_twin_of FrontTwin.quot_twin_pf FrontTwin.quotRefs_twin_pf hPhase
  obtain ⟨_,_,f⟩ := afT_ex
  obtain ⟨_,_,q⟩ := quotT_ex
  obtain ⟨_,_,r⟩ := refsT_ex
  obtain ⟨_,_,m⟩ := remT_ex
  obtain ⟨_,_,p⟩ := remPT_ex
  obtain ⟨_,_,w⟩ := W5akC.wcT_ex
  obtain ⟨_,_,l⟩ := lkT_ex
  exact reads_components a f q r m p w l


end
end LinearQuerySynthesis.RandomSubcubic.ColTwin.A2Public
