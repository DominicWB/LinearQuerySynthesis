import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Glue
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinComb
import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Lib

set_option autoImplicit false

/-!
Built only from proved combinators (`Glue`: `seq`, `bind`, `hget`, `hlen`, `push`, `loop`,
`weaken`; `TwinGlue`).

* `letsP L body`: the binders `L` (one machine operation each), then `body`; `letsEnv L xs` the
  environment they leave; **`lets_twin`**.
* `stLoopP`: a loop whose state is the last two heap cells: push `x₀, y₀`; `c` times read the last
  two cells `x, y`, run binders and push the two new cells; read the last two cells and run `body`.
  **`stLoop_twin`**: the body sees `x, y` of the `c`-th iterate of the step map.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen

/-! ### Straight-line programs -/






theorem letsEnv_length : ∀ (L : List Stp) (xs : List ℤ), (letsEnv L xs).length = xs.length + L.length
  | [], xs => by simp [letsEnv]
  | (o, a, b) :: L, xs => by
    simp only [letsEnv, letsEnv_length L, List.length_append, List.length_cons, List.length_nil]
    omega






theorem lmax_letsP : ∀ (L : List Stp) (body : LProg), body.lmax ≤ (letsP L body).lmax
  | [], _ => le_refl _
  | (_, _, _) :: L, body => (lmax_letsP L body).trans (le_max_right _ _)






















end TN

end LP

end IBC

end LinearQuerySynthesis

