import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseRefCosts
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseRefSetup

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.FrE IBC.LP.TW5 SLC TwinRC Refined Refined.PhaseC Refined.XC WiredPhase HornerTwin
theorem phase_refs_checked : FrontTwin.phaseRefs_twin_stmt := by
  obtain ⟨Tc,Cc,hc⟩ := primitive_stage
  obtain ⟨Ts,Cr,Ca,hs⟩ := finish_ref_stage
  let C := gateC Cc Cr Ca 0
  refine ⟨widthsP (primitiveP Tc Ts),C,fun A ws aW => ?_⟩
  let B := fullWidth A C
  obtain ⟨fg,fr,hn,hw⟩ := ref_fits A Cc Cr Ca
  apply wmono (hB:=le_rfl)
  apply width_stage A ws aW B fg.pre fg.vals
  intro aX
  apply hc A ws aW aX B fg.circ fg.enc fg.prim
  intro aE aG
  exact hs A ws aW aX aE aG B fr hn hw fg.two
  exact ref_time A Cc Cr Ca
end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
