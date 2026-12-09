import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseAllowance

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.FrE IBC.LP.TW5 SLC TwinRC Refined Refined.PhaseC Refined.XC
open WiredPhase

theorem phase_gates_checked : FrontTwin.phaseGates_twin_stmt := by
  obtain ⟨Tc,Cc,hc⟩ := primitive_stage
  obtain ⟨Tr,Cr,hr⟩ := bits_stage
  obtain ⟨Tp,Tl,Cp,Cl,hf⟩ := finish_twin
  let C := gateC Cc Cr Cp Cl
  refine ⟨gatesProgram Tc Tr Tp Tl,C,fun A ws aW => ?_⟩
  let B := fullWidth A C
  have fit : GateFits A Cc Cr Cp Cl B := fits_frozen A Cc Cr Cp Cl
  unfold gatesProgram
  apply wmono (hB := le_rfl)
  apply width_stage A ws aW B fit.pre fit.vals
  intro aX
  apply hc A ws aW aX B fit.circ fit.enc fit.prim
  intro aE aG
  apply hr A ws aW aX aE aG B fit.tab fit.root fit.two fit.bits
  intro aT aR aD aB
  exact callW (args := [.var 0,.var 1,.var 5,.var 16,.var 6,.var 7,.var 8,.var 23,.var 24,.var 36,.var 34])
    (hf A ws aW aG aB B fit.patch fit.pins fit.link) rfl (by simp [Atom.WS]) (by simp [Atom.lmax])
    le_rfl (by simp [argVals,Atom.ev,patchArgs,primitiveArgs,wideArgs,phArgs,finishArgs,encL,bitsFor])
    (fun _ h => ⟨h.1.1.1.1.1.1.1,h.1.1.1.1.2,h.2⟩) le_rfl
  exact total_time A ws Cc Cr Cp Cl

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT