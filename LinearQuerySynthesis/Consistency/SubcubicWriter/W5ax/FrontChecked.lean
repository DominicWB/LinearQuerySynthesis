import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseRefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseGates
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.ASegJoined
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.GuardNS
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.AfterExact
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aw.HTop
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PortResidual

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.FrW
open IBC IBC.LP IBC.LP.FrE SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

theorem front_from_subs (K : Subs) : FrontTwin.front_twin_stmt := by
  refine ⟨frontP K, K.Cfin, fun C₀ n p i H aK aU hOK => ?_⟩
  have h := segA_twin K H aK aU (fun aR aQ aG aP aMx aS =>
    segB_twin K H aK aU aR aQ aG aP aMx aS hOK (fun aC aMu aA aF =>
      segC_twin K H aK aU aR aQ aG aP aMx aS aC aMu aA aF hOK (fun aT aCap aCB =>
        segD_twin K H aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB hOK)))
  apply wmono h _ le_rfl
  unfold WA WB WC WD
  have := cfinF K H
  omega

theorem front_from_phases (hPhase : phaseGates_twin_stmt) (hRefs : phaseRefs_twin_stmt) :
    FrontTwin.front_twin_stmt := by
  have hPhaseCopy := hPhase
  obtain ⟨Ta, Ca, ha⟩ := GateTwin.affine_twin
  obtain ⟨Tq, Cq, hq⟩ := quot_twin_pf
  obtain ⟨Tr, Cr, hr⟩ := quotRefs_twin_pf
  obtain ⟨Tp, Cp, hp⟩ := hPhaseCopy
  obtain ⟨Ti, Ci, hi⟩ := RowsTwin.inputPins_twin_concrete
  obtain ⟨Tc, Cc, hc⟩ := HorG.circ_from_phases hPhase hRefs
  obtain ⟨Tm, Cm, hm⟩ := HorW.muxPins_twin'
  obtain ⟨Tf, Cf, hf⟩ := HorW.afterPins_from_phase hPhase
  obtain ⟨Tg, Cg, hg⟩ := guard_twin_ns
  obtain ⟨Tt, Ct, ht⟩ := rem_twin_pf
  obtain ⟨Tk, Ck, hk⟩ := cap_twin_pf_concrete
  obtain ⟨Tb, Cb, hb⟩ := capFlag_twin_pf_concrete
  exact front_from_subs ⟨Ta, Ca, ha, Tq, Cq, hq, Tr, Cr, hr, Tp, Cp, hp, Ti, Ci, hi,
    Tc, Cc, hc, Tm, Cm, hm, Tf, Cf, hf, Tg, Cg, hg, Tt, Ct, ht, Tk, Ck, hk, Tb, Cb, hb⟩

theorem front_checked : FrontTwin.front_twin_stmt := front_from_phases FrontTwin.PhT.phase_gates_checked FrontTwin.PhT.phase_refs_checked

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.FrW
