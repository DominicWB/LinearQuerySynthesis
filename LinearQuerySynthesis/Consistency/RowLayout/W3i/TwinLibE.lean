import LinearQuerySynthesis.Consistency.TerminalRows.W5q.AngGen
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinIfaceDefs
set_option autoImplicit false

/-!
Proof of `IsTwin.foldS` of `TwinIface.lean`, under the same name. `foldSP` copies the state `s xs 0`
to the heap (`IsTwin.mat`), pushes its address and length, and loops: `iterP` reads the address and the
length from the heap top (`readTop`), calls `step` on `xs, i, address, length`, copies the new state
to the heap and pushes its address and length; at the end the last state goes to the output (`outHP`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2 Elem

/-! ### Heap slices and the heap top -/

theorem getD_len_add (l l' : List ℤ) (j : ℕ) : (l ++ l').getD (l.length + j) 0 = l'.getD j 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5q.getD_append_len, *]




section ReadTop

variable {d : ℕ} {env : List ℤ}


end ReadTop







section FoldPre

variable (k : ℕ) (pre : List ℤ → Mem → Prop) (K : List ℤ → ℕ) (s : List ℤ → ℕ → List ℤ)


end FoldPre



end LP

end IBC

end LinearQuerySynthesis

