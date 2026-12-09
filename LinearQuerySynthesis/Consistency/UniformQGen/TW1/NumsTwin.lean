import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.NumsFin

-- Proves `nums_twin` from `numsP_twin` (`UniformQGen/TwinNum/NumsFin.lean`).

set_option autoImplicit false

/-!
# Parameter-numbers twin (`nums_twin`)

Derives `nums_twin` from `numsP_twin` (`UniformQGen/TwinNum/NumsFin.lean`) for the encoded
numbered parameter list at its call site in `genA2G`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP
open Elem Elem.GenQ

-- parameter `m` is unused in the memory-free precondition
set_option linter.unusedVariables false in
theorem nums_twin : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ),
    IsTwin T 2 (fun xs m => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => [((numsE n p).sE : ℤ), (numsE n p).width, (numsE n p).width3, (numsE n p).resp, (numsE n p).k1, (numsE n p).eL, (numsE n p).eE, (numsE n p).nR, (numsE n p).rq0, (numsE n p).data.length] ++ encL (numsE n p).data ++ [((numsE n p).addrIn.length : ℤ)] ++ encL (numsE n p).addrIn)
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  exact numsP_twin

end GenA2

end RS

end Refined

end LinearQuerySynthesis

