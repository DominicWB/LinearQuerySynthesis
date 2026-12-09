import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PortLive
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PortPublic

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PortW
open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain IBC.LP.HorE Exec Gen
theorem chosen_of_parts (p0 : type_of% GateTwin.affine_twin) (p1 : type_of% quot_twin_pf) (p2 : type_of% quotRefs_twin_pf) (p3 : RowsTwin.inputPins_twin_stmt) (p4 : phaseGates_twin_stmt) (p5 : type_of% HorW.muxPins_twin') : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU : ℕ), FrontOK H →
    IsTwin T 38 (fun xs mm => xs = frontArgs H aK aU ∧ FrontHeap H aK aU mm)
      (fun _ _ => encAP H.chosen)
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + C * frontWork H).size + frontLit H + C) := by
  obtain ⟨TA, Ca, hA⟩ := p0
  obtain ⟨TQ, Cq, hQ⟩ := p1
  obtain ⟨TR, Cr, hR⟩ := p2
  obtain ⟨TI, Ci, hI⟩ := p3
  obtain ⟨TG, Cg, hG⟩ := p4
  obtain ⟨TM, Cm, hM⟩ := p5
  refine ⟨preP TA TQ TR TI TG TM chBody, 1024 * (Ca + Cq + Cr + Ci + Cg + Cm + 1), fun C₀ n p i H aK aU hOK => ?_⟩
  have hC : cPre Ca Cq Cr Ci Cg Cm ≤ 1024 * (Ca + Cq + Cr + Ci + Cg + Cm + 1) := by unfold cPre; omega
  have key := pre_twin H aK aU hOK hA hQ hR hI hG hM _ hC (fun aR aG aX aS aM =>
    ch_twin H aK aU _ (by omega) aR aG aX aS aM)
  refine wmono key ?_ le_rfl
  have e : (wPre Ca Cq Cr Ci Cg Cm + 64) * frontWork H ≤ 1024 * (Ca + Cq + Cr + Ci + Cg + Cm + 1) * frontWork H :=
    Nat.mul_le_mul_right _ (by unfold wPre; omega)
  rw [Nat.add_mul] at e
  exact e


theorem chosen_from_phase (hPhase : phaseGates_twin_stmt) : chosen_twin_stmt :=
  chosen_of_parts GateTwin.affine_twin quot_twin_pf quotRefs_twin_pf RowsTwin.inputPins_twin_concrete hPhase HorW.muxPins_twin'

theorem ports_from_phase_and_circuit (hPhase : phaseGates_twin_stmt) (hCirc : circ_twin_stmt) : ports_twin_stmt := by
  obtain ⟨TA, Ca, hA⟩ := GateTwin.affine_twin
  obtain ⟨TQ, Cq, hQ⟩ := quot_twin_pf
  obtain ⟨TR, Cr, hR⟩ := quotRefs_twin_pf
  obtain ⟨TI, Ci, hI⟩ := RowsTwin.inputPins_twin_concrete
  obtain ⟨TG, Cg, hG⟩ := hPhase
  obtain ⟨TM, Cm, hM⟩ := HorW.muxPins_twin'
  obtain ⟨TC, Cc, hCc⟩ := hCirc
  obtain ⟨TL, Cl, hL1⟩ := guardLive_twin_pf
  obtain ⟨TRm, Crm, hRm⟩ := rem_twin_pf
  obtain ⟨TRp, Crp, hRp⟩ := remPins_twin_pf
  obtain ⟨cl, hl⟩ := live_le_concrete
  exact ports_of_parts hA hQ hR hI hG hM hCc hL1 hRm hRp hl

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PortW
