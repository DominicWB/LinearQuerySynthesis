import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Glue
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2

set_option autoImplicit false

/-!
* `outs as`: write the values of the atoms `as` (a constant template); `outs_run`, `outs_work`,
  `outs_fits`, `outs_ws`, `outs_lmax`.
* `ofFits`: a twin from its run, work and `Fits` (the memory bound by `memB_run`).
* Stable preconditions (`Stable`: kept by every run, e.g. parameters and heap facts): `seqS`, `loopS`
  (the work is the sum over the iterations), `callS`.
* Heap reads of encoded lists: `heapAt_encL`, `encL_getD`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen



/-- The `i`-th parameter as a natural number. -/
def px (xs : List ℤ) (i : ℕ) : ℕ := (xs.getD i 0).toNat

















section St

variable {k : ℕ} {pre : List ℤ → Mem → Prop}




end St

end TW5

end LP

end IBC

end LinearQuerySynthesis

