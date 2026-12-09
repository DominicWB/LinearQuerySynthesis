import LinearQuerySynthesis.Consistency.RowLayout.W5bg.Loc
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.Facts
set_option autoImplicit false

/-!
# 27-argument helpers for the row prefix let-program

Provides the list-index and 27-parameter argument-forwarding helpers `getD_app`, `a27`, `a27_ws`,
`a27_lmax`, and `argVals_a27` (followed by an empty `section Setup`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5bgF

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag IBC.LP.TC TwinRC RwC

theorem getD_app (L0 xs : List ℤ) (j : ℕ) : (L0 ++ xs).getD (L0.length + j) 0 = xs.getD j 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5q.getD_append_len, *]

/-- The first 27 levels. -/
def a27 : List Atom := (List.range 27).map av

theorem a27_ws (k : ℕ) (hk : 27 ≤ k) : ∀ a ∈ a27, a.WS k := by
  intro a ha
  simp only [a27, List.mem_map, List.mem_range] at ha
  obtain ⟨j, hj, rfl⟩ := ha
  simp [Atom.WS]; omega

theorem a27_lmax : argsLmax a27 = 0 := by decide

theorem argVals_a27 (P0 rest : List ℤ) (h : P0.length = 27) : argVals (P0 ++ rest) a27 = P0 := by
  apply List.ext_getElem
  · simp [argVals, a27, h]
  · intro j h1 h2
    simp only [argVals, a27, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply,
      Atom.ev]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h2]


section Setup

variable (L0 : List ℤ) (R : RPar) (o : ℕ) (pl ml : List ℕ)


end Setup

end W5bgF

end RandomSubcubic

end LinearQuerySynthesis
