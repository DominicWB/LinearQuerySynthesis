import LinearQuerySynthesis.Consistency.TerminalRows.W5ar.StackLen
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Out
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Mid0
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Mid1
import LinearQuerySynthesis.Consistency.TerminalRows.W5r.WcircWF
set_option autoImplicit false

/-!
Word widths of the compiled let-programs (`wout_length`), the circuit at width `0` (`wcirc_zero`),
wire bounds of the canonical circuits (`wcirc_reads`), the input words (`flat_eq`, `resize_eq`) and
the front flag-word length statement `frontF_length_all` (matching `E3.frontF_len` in
`TerminalRows/W5ar/StackLen.lean`, where `E3.frontA_len` gives the address-front word length and
`SubcubicWriter/W5w/G6Core.lean` gives the combined `front_length` under the level-frame hypotheses).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open SLC RecordTerminalFront RecordTerminalJobs

theorem comp_out_len : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.comp_len :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.comp_len

/-- **Every register word of a compiled word program has `W` wires.** -/
theorem wout_length (W n : ℕ) (prog : List WIns) (m : ℕ) : (wout W n prog m).length = W := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.wout_len, *]

/-- **At width `0` the canonical circuit is its two constants.** -/
theorem wcirc_zero (n : ℕ) (prog : List WIns) : wcirc 0 n prog = [.const 0, .const 1] := by
  have h := SLC.comp_len (W := 0) (z0 := n * 0) (z1 := n * 0 + 1) prog (n * 0 + 2) (inWords 0) n
    (fun i => by simp [inWords])
  have h' : (SLC.comp 0 (n * 0) (n * 0 + 1) (n * 0 + 2) (inWords 0) n prog).1 = [] :=
    List.length_eq_zero_iff.mp (by simpa using h)
  simp only [wcirc, h']

theorem letsProg_wwf (n : ℕ) (es : List WExp) (hok : LetsOK es n) : WWF n (letsProg n es) := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.ConnTwin.letsProg_wwf, *]

/-- **The gates of a canonical circuit read only its own wires.** -/
theorem wcirc_reads (W n : ℕ) (prog : List WIns) (hwf : WWF n prog) :
    ∀ g ∈ wcirc W n prog, g.Reads (n * W + (wcirc W n prog).length) := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · rw [wcirc_zero]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> trivial
  · obtain ⟨h1, -⟩ := wcirc_drop_WF hW hwf
    have hlen : (wcirc W n prog).length = ((wcirc W n prog).drop 2).length + 2 := by simp [wcirc]
    intro g hg
    have hg' : g = .const 0 ∨ g = .const 1 ∨ g ∈ (wcirc W n prog).drop 2 := by
      simpa [wcirc] using hg
    rcases hg' with rfl | rfl | hg'
    · trivial
    · trivial
    · have := h1 g hg'
      rw [hlen]
      have e : n * W + (((wcirc W n prog).drop 2).length + 2) = n * W + 2 + ((wcirc W n prog).drop 2).length :=
        by ring
      rw [e]; exact this

theorem floor_reads (d Q E w : ℕ) :
    ∀ g ∈ WiredTerminalFloor.code d Q E w, g.Reads (2 * d * w + (WiredTerminalFloor.code d Q E w).length) :=
  wcirc_reads w (2 * d) _ (letsProg_wwf _ _ (WiredTerminalFloor.valid d Q E).letsOK)

theorem phase_reads (M prec b : ℕ) :
    ∀ g ∈ WiredTerminalPhase.code M prec b,
      g.Reads (2 * WiredTerminalPhase.width M prec b + (WiredTerminalPhase.code M prec b).length) :=
  wcirc_reads _ 2 _ (letsProg_wwf _ _ (AngC.Ang_ok _ prec b (by decide) (by decide)))

/-! ## The input words -/

theorem flat_eq (V n : ℕ) (P : ℕ → List ℕ) (hP : ∀ i < n, (P i).length = V) :
    RecordTerminalBatch.flat V n P = (List.range n).flatMap P := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.ConnTwin.flat_of_len, *]

/-- **A resized word, cell by cell.** -/
theorem resize_eq (p : List ℕ) (V : ℕ) :
    WiredScreen.resize p V = (List.range V).map fun t => p.getD (min t (p.length - 1)) 0 := by
  apply List.ext_getElem
  · simp [WiredScreen.resize_length]
  · intro t h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [← List.getD_eq_getElem _ 0 h1]
    rw [WiredScreen.resize_length] at h1
    unfold WiredScreen.resize
    split
    · rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left h1, ← List.getD_eq_getElem?_getD]
      congr 1; omega
    · rename_i hV
      rw [List.getD_eq_getElem?_getD]
      by_cases ht : t < p.length
      · rw [List.getElem?_append_left ht, ← List.getD_eq_getElem?_getD]; congr 1; omega
      · rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
        rw [ite_eq_left (by omega)]
        simp only [Option.getD_some, topW]
        congr 1; omega

/-! ## The front's sizes -/


/--  The floor words have width `s.wf`, for every `j`. -/
theorem frontF_length_all : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.E3.frontF_len :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.E3.frontF_len


end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
