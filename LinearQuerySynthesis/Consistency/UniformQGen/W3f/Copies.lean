import LinearQuerySynthesis.Consistency.UniformQGen.W3f.PoolNat
import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.Copies

/-!
# Compiled copies of the preparation circuits

The package marks the preparation circuits `noncomputable` (`pSubWC`, `LHh.lpXorC`, `LHh.lpHhC`,
`hhC`, `crC`, `phC`, `udC`, `pOpsW`); the reason is the placement `gψ` of the gadget round (built
from `compEquiv`, a choice) and the round itself. The copies below have the same bodies, with the
round compiled (`roundW0`) and the placement as the function `gψF gw = Sum.elim Subtype.val gw`;
they are `def`s Lean compiles, and equal to the package's (`*_eq`: by `rfl`, or by `roundW0_eq`,
`gψF_eq` for the two rotations).
-/

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace CopyW

open Elem Elem.GenQ CoefG PrepG PrepGW LX NatW

section Copies

variable (K₁ q Kh r β : ℕ) (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
  [DecidableEq P]






theorem lpHhC0_eq (pp : PPar) (pa : LHh.LXorA pp ↪ P) :
    lpHhC0 WT pp pa = LHh.lpHhC pp WT pa := rfl











end Copies

end CopyW

end GenA2

end RS

end Refined

end LinearQuerySynthesis

