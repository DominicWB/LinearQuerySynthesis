import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseRefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.RoutesPublic
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aPort
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bk.PParts

set_option autoImplicit false

/-! Supporting definitions and lemmas (`portsE_from_refs`, `portsE_twin'`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorG

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull HorW

/-- **P3 (`portsE_from_refs`)**: conditional proof of `HorG.portsE_twin_stmt` for the five feedback-plan
ports `portsEnc` (instantiated unconditionally below as `portsE_twin'`). -/
theorem portsE_from_refs (hRefs : FrontTwin.phaseRefs_twin_stmt) : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aK aP aG : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 30 (fun xs mm => xs = hgArgs H b aK aP aG grid ∧ HgHeap H b aK aP aG grid mm)
      (fun _ _ => portsEnc H b grid)
      (fun _ => C * frontWork H) (fun _ => hgB H b grid C) := by
  obtain ⟨TA, Ca, hA⟩ := HornerTwin.aligned_twin_concrete
  obtain ⟨TG, Cg, hG⟩ := RowsTwin.gport_twin_concrete
  obtain ⟨TR, Cr, hR⟩ := hRefs
  obtain ⟨TQ, Cq, hQ⟩ := HornerTwin.gather_twin_concrete
  refine ⟨portsP TA TR TQ TG, 4 * Cq + 2 * Cg + 2 * Ca + Cr + 200,
    fun C₀ n p i H b aK aP aG grid hOK => ?_⟩
  refine wmono (partTop H b aK aP aG grid hOK hA hR hQ hG _ (by omega)) ?_ le_rfl
  have := one_le_work H
  have e : (4 * Cq + 2 * Cg + 2 * Ca + Cr + 200) * frontWork H =
      (4 * Cq + 2 * Cg + 2 * Ca + Cr + 160) * frontWork H + 40 * frontWork H := by ring
  omega

/--  The interface statement, checked. -/
theorem portsE_twin' : portsE_twin_stmt := portsE_from_refs FrontTwin.PhT.phase_refs_checked

example : portsE_twin_stmt := portsE_twin'

end HorG

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
