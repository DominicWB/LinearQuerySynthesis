import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bj.HP12
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bk.PPorts
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bl.HTailB

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorG

noncomputable section

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull HorW

theorem hg_from_refs (hRefs : FrontTwin.phaseRefs_twin_stmt) : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aK aP aG : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 30 (fun xs mm => xs = hgArgs H b aK aP aG grid ∧ HgHeap H b aK aP aG grid mm)
      (fun _ _ => encGtL ((hlay H b grid).gates (H.F.stage.hor b grid).padded))
      (fun _ => C * frontWork H) (fun _ => hgB H b grid C) := by
  obtain ⟨T1, C1, h1⟩ := aGs_twin'
  obtain ⟨T2, C2, h2⟩ := zGs_from_refs hRefs
  obtain ⟨T3, C3, h3⟩ := portsE_from_refs hRefs
  obtain ⟨T4, C4, h4⟩ := Tail.tail_twin'
  refine ⟨hgP T1 T2 T3 T4, C1 + C2 + C3 + C4 + 150, fun C₀ n p i H b aK aP aG grid hOK => ?_⟩
  set C := C1 + C2 + C3 + C4 + 150 with hC
  have hP := hp_hgHeap H b aK aP aG grid
  have hfw := one_le_work H
  have g1 := wmono (h1 C₀ n p i H b aK aP aG grid hOK) le_rfl (hgB_mono H b grid (by omega : C1 ≤ C))
  have g2 := wmono (h2 C₀ n p i H b aK aP aG grid hOK) le_rfl (hgB_mono H b grid (by omega : C2 ≤ C))
  have g3 := wmono (h3 C₀ n p i H b aK aP aG grid hOK) le_rfl (hgB_mono H b grid (by omega : C3 ≤ C))
  have g4 : ∀ aR : ℕ, IsTwin (T4.call 31 33 (idArgs 30 ++ [.var 32])) 33
      (fun ys m => ys = hgArgs H b aK aP aG grid ++ [((portsEnc H b grid).length : ℤ),
          ((aR + (portsEnc H b grid).length : ℕ) : ℤ), (aR : ℤ)] ∧
        (HgHeap H b aK aP aG grid m ∧ HeapAt m aR (portsEnc H b grid)))
      (fun _ _ => encGtL ((hlay H b grid).tail (H.F.stage.hor b grid).padded).gs)
      (fun _ => C4 * frontWork H) (fun _ => hgB H b grid C) := fun aR =>
    callE (h4 C₀ n p i H b aK aP aG aR grid hOK) (by simp [idArgs_length])
      (fun a ha => by
        rcases List.mem_append.1 ha with h | h
        · have := idArgs_ws (k := 30) (e := 3) a h; simpa using this
        · simp at h; subst h; simp [Atom.WS])
      (fun a ha => by
        rcases List.mem_append.1 ha with h | h
        · simp only [idArgs, List.mem_map] at h
          obtain ⟨_, _, rfl⟩ := h
          simp [Atom.lmax]
        · simp at h; subst h; simp [Atom.lmax])
      (fun _ _ => hgB_mono H b grid (by omega : C4 ≤ C))
      (by
        rw [argVals, List.map_append, ← argVals, argVals_idArgs (hgArgs_length H b aK aP aG grid)]
        congr 1)
      (fun _ h => h)
  have hmat := matE (k := 30) hP (hgArgs_length H b aK aP aG grid) g3 g4
  have hs := seqE hP g1 (seqE hP g2 hmat)
  refine wmono (omono hs ?_) ?_ le_rfl
  · exact (gates_enc _ _).symm
  · have := portsEnc_length_le H b grid
    nlinarith

end

end HorG

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
