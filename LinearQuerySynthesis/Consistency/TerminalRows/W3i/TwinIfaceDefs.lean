import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinComb
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinMat
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue
set_option autoImplicit false

/-!
* `matEnv`, `matMem`: what `matP` (copy to heap, then continue) binds and leaves.
* `outHP`: a heap slice to the output.
* `adjTag`, `adjRow`, `rowP`, `revRowsP`: rows of a fixed stride, read backwards, the first cell of
  each row mapped `1 ↔ 2` (`T ↔ T†`); `adjCP` (stride 3: `encC`) and `adjNLP` (stride `K + 3`: `encNL`).
* `nopAdj`, `nopAdjL`: the adjoint of numbered entries, and the value lemmas `encC_adj`, `encNL_adjL`,
  `num_adj`, `adj_map`.
* `readTop`, `iterP`, `foldSP`: a fold whose state (a list) lives on the heap top.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2 Elem

/-! ### Copy to heap -/

/-- The three values `matP` binds after `T` wrote `v` and left the memory `m₁`: the length of `v`, the
heap length after the copy, the address of the copy. -/
def matEnv (m₁ : Mem) (v : List ℤ) : List ℤ :=
  [(v.length : ℤ), ((m₁.heap.length + v.length : ℕ) : ℤ), (m₁.heap.length : ℤ)]

/-- The memory `matP` continues with: the old output, the heap of `T` followed by the copy. -/
def matMem (m m₁ : Mem) (v : List ℤ) : Mem := ⟨m.buf, m₁.heap ++ v⟩

/-! ### A heap slice to the output -/

/-- Parameters `[a, len]`: output the heap cells `a, …, a + len - 1`. -/
def outHP : LProg := .loop (.var 1) (.bind .add (.var 0) (.var 2) (.hget (.var 3) (.out (.var 4))))







end LP

end IBC

end LinearQuerySynthesis
