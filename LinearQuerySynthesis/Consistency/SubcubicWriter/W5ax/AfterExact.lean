import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ad.HAfter
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ac.BuildIntegrated
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.ChildPublic

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorW

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull

theorem afterPins_from_phase (hPhase : FrontTwin.phaseGates_twin_stmt) : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS b aG : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 42 (fun xs mm => xs = horArgs H aK aU aS b aG grid ∧ HorHeap H aK aU aS aG grid mm)
      (fun _ _ => encAP ((H.F.stage.hor b grid).afterPins
        (WiredScreenNumber.Stage.next H.F.layout b grid) H.ds H.V))
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + b + C * frontWork H).size + frontLit H + C) := by
  obtain ⟨TG, Cg, hg⟩ := hPhase
  obtain ⟨Tm, Cm, hm⟩ := BuildB.make_from_components
  obtain ⟨TK, Cc, hk⟩ := HornerTwin.childPins_twin_concrete
  exact ⟨afterP TG Tm TK, Cg + Cm + 2 * Cc + 400, fun C₀ n p i H aK aU aS b aG grid hOK =>
    after_core H aK aU aS b aG grid hg (hm C₀ n p i H aK aU aS hOK) hk _ le_rfl⟩


end HorW
end FrontTwin
end RandomSubcubic
end LinearQuerySynthesis
