import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPMem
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

/-- **A gate as three numbers**: `H i ↦ [0, i, 0]`, `T i ↦ [1, i, 0]`, `T† i ↦ [2, i, 0]`,
`CNOT c t ↦ [3, c, t]`. -/
def encG : EG ℕ → List ℤ
  | .H i => [0, (i : ℤ), 0]
  | .T i => [1, (i : ℤ), 0]
  | .Tdg i => [2, (i : ℤ), 0]
  | .CNOT c t => [3, (c : ℤ), (t : ℤ)]

/-- **A numbered circuit**: its gates, three numbers each. -/
def encC (c : List (EG ℕ)) : List ℤ := c.flatMap encG


end LP

end IBC

end LinearQuerySynthesis

