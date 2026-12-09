import LinearQuerySynthesis.Consistency.GenA2Core
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.P_TW11Lab

set_option autoImplicit false

/-!
* `labels_sum`, `labels_fin`, `labels_unit`, `labels_prod`: the enumeration order of `⊕`, `Fin`, `Unit`, `×`.
* `tab_num`: `(labels A).map (c + num ·)` is the run `[c, c + |A|)`; `tab_fin`: the same over `Fin m`.
* `runsN`: a list of runs `(start, length)`, flattened.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW11

open Elem Elem.GenQ

universe u v

section Lab

variable {A : Type u} {B : Type v} [Enum A] [Enum B]






theorem labels_unit : Enum.labels Unit = [()] := rfl






end Lab

/-! ### Runs -/




theorem runsN_append (rs ss : List (ℕ × ℕ)) : runsN (rs ++ ss) = runsN rs ++ runsN ss := by
  simp [runsN]


/-- Every run of a table below `N` with a positive length ends at most at `N`. -/
theorem runsN_bound {rs : List (ℕ × ℕ)} {N : ℕ} (h : ∀ x ∈ runsN rs, x < N) :
    ∀ r ∈ rs, 0 < r.2 → r.1 + r.2 ≤ N := by
  intro r hr hpos
  have hm : r.1 + (r.2 - 1) ∈ runsN rs := by
    simp only [runsN, List.mem_flatMap]
    exact ⟨r, hr, List.mem_range'_1.2 ⟨by omega, by omega⟩⟩
  have := h _ hm
  omega

end TW11

end GenA2

end RS

end Refined

end LinearQuerySynthesis
