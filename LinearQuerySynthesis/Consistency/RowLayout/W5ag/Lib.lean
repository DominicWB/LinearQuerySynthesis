import LinearQuerySynthesis.Consistency.TerminalRows.W5ag.Lib
import LinearQuerySynthesis.Consistency.Candidates.TW5.Point2
import LinearQuerySynthesis.Consistency.RowLayout.W3i.TwinLibE
set_option autoImplicit false

/-! # A small kit for twins at one argument list (`PT`) -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5ag

open Exec Gen TW5


theorem hmono_true : HMono (fun _ => True) := fun _ _ _ _ => trivial


section PT3

variable {L : List ℤ} {Q : Mem → Prop}


/-- A twin at `L` run below one more bound variable (any value). -/
theorem shift1 {T : LProg} {v : List ℤ} {WT BT : ℕ} (hT : PT T L Q v WT BT) :
    IsTwin (shiftP T L.length 1) (L.length + 1) (fun ys m => ∃ y : ℤ, ys = L ++ [y] ∧ Q m)
      (fun _ _ => v) (fun _ => WT) (fun _ => BT) where
  ws := ws_shiftP hT.ws
  run ys m _ := by
    rintro ⟨y, rfl, hq⟩
    rw [run_shiftP T rfl (by simp) m]; exact hT.run L m rfl ⟨rfl, hq⟩
  work ys m _ := by
    rintro ⟨y, rfl, hq⟩
    rw [work_shiftP T rfl (by simp) m]; exact hT.work L m rfl ⟨rfl, hq⟩
  fits Z ys m _ := by
    rintro ⟨y, rfl, hq⟩ hB hE hM h1 h2
    rw [fits_shiftP T rfl (by simp) Z m, run_shiftP T rfl (by simp) m]
    exact hT.fits Z L m rfl ⟨rfl, hq⟩ hB (fun x hx => hE x (List.mem_append_left _ hx)) hM h1 h2

/-- **Count an output**: run `T`, discard its output (keep its heap), continue with its length. -/
theorem pt_count {T body : LProg} {v o : List ℤ} {WT BT WB BB : ℕ} (hQ : HMono Q)
    (hT : PT T L Q v WT BT) (hb : PT body (L ++ [(v.length : ℤ)]) Q o WB BB) :
    PT (.count (shiftP T L.length 1) body) L Q o (4 + WT + WB) (max BT BB) := by
  have hb' : IsTwin body (L.length + 1) (fun ys m => ys = L ++ [(v.length : ℤ)] ∧ Q m)
      (fun _ _ => o) (fun _ => WB) (fun _ => BB) := by
    have := hb; unfold PT at this; simpa using this
  have := IsTwin.count (pre := fun xs m => xs = L ∧ Q m) (shift1 hT) hb'
    (fun xs m _ hp => ⟨(m.buf.length : ℤ), by rw [hp.1], hp.2⟩)
    (fun xs m _ hp => by
      refine ⟨by rw [hp.1], hQ m _ hp.2 ?_⟩
      obtain ⟨t, ht⟩ := run_hprefix (shiftP T L.length 1) (xs ++ [(m.buf.length : ℤ)]) m
      exact ⟨t, ht.symm⟩)
    (fun _ => 4 + WT + WB) (fun _ => max BT BB) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => ⟨le_max_left _ _, le_max_right _ _⟩)
  exact this

/-- The output of a twin at `L` is no longer than its work. -/
theorem pt_len {T : LProg} {o : List ℤ} {W B : ℕ} (h : PT T L Q o W B) {m : Mem} (hq : Q m) :
    o.length ≤ W := by
  have h1 := run_len_work T L m
  have h2 := h.work L m rfl ⟨rfl, hq⟩
  rw [h.run L m rfl ⟨rfl, hq⟩, List.length_append] at h1
  omega

/-- A `PT` twin with `Q = True` in the target form (precondition `xs = L`). -/
theorem of_pt_true {P : LProg} {o : List ℤ} {W B W' B' : ℕ} (h : PT P L (fun _ => True) o W B)
    (hW : W ≤ W') (hB : B ≤ B') :
    IsTwin P L.length (fun xs _ => xs = L) (fun _ _ => o) (fun _ => W') (fun _ => B') :=
  weaken h (fun _ _ _ hp => ⟨hp, trivial⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => hW)
    (fun _ _ _ _ => hB)

end PT3



end W5ag

end LP

end IBC

end LinearQuerySynthesis
