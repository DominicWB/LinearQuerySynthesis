import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Glue2
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point

set_option autoImplicit false

/-!
`PT P L Q o W B`: the twin of `P` at the arguments `L` (the precondition `xs = L ∧ Q m`), writing
the constant `o`. For data-dependent programs: the data are fixed outside, the heap facts are `Q`.
Combinators following the program: `pt_outs`, `pt_skip`, `pt_seq`, `pt_bind`, `pt_hget`,
`pt_iteT`, `pt_iteF`, `pt_loop`, `pt_mono`. `getD_snoc`: reading the bound variables.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen



theorem getD_snoc (L : List ℤ) (x : ℤ) (j : ℕ) :
    (L ++ [x]).getD j 0 = if j = L.length then x else L.getD j 0 := by
  split_ifs with h
  · subst h; exact getD_snoc_eq L x
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact getD_append_lt h
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega : (L ++ [x]).length ≤ j),
        List.getElem?_eq_none (by omega : L.length ≤ j)]

section PT

variable {L : List ℤ} {Q : Mem → Prop}












end PT

end TW5

end LP

end IBC

end LinearQuerySynthesis

