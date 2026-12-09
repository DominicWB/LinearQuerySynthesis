import LinearQuerySynthesis.Consistency.Candidates.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPMem
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPTop
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPLoop
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPSpec
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPBase
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.L0
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.GenA2Statements
set_option autoImplicit false

/-!
* `LProg.subst σ`: every variable `i` replaced by the atom `σ i`. `LProg.call P k d args`: `P`, written
  over `k` parameters (levels `0, …, k - 1`), placed at depth `d` of a caller with the parameters
  `args` (its own level `k + j` becomes the caller's level `d + j`). `run_call`, `work_call`,
  `fits_call`: the call runs, works and fits as `P` on the values of `args`.
* `IsTwin T k pre out W B`: started with `k` parameters `xs` and a memory `m` with `pre xs m`, `T` appends
  `out xs m` to the output, works at most `W xs`, and fits at every width `Z ≥ B xs` at which the
  parameters and the memory fit with room for `W xs` more entries.
* `HeapAt m a l`: the list `l` sits in the heap at address `a` (inputs of a twin).
* `encG`, `encC`, `encN`: the fixed-width encodings of gates, circuits and entries.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen



section Subst

variable {σ : ℕ → Atom} {env vals : List ℤ}


end Subst


section Call

variable {k d : ℕ} {args : List Atom} {env : List ℤ}


end Call




/-! ### Encodings -/

open Refined.RS.GenA2 Elem




/-- **The tags `Fin a × Fin 8`** (`TgE n` at `a = J + 1`) numbered `8 j + c`. -/
def tgP {a : ℕ} (t : Fin a × Fin 8) : ℤ := 8 * (t.1 : ℤ) + (t.2 : ℤ)


end LP

end IBC

end LinearQuerySynthesis

