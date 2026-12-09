import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Eus

-- `eusL` imported via `UniformQGen.TwinNum.Eus`.

set_option autoImplicit false

/-! Supporting definitions and lemmas (`eus_twin`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP
open Elem Elem.GenQ

-- the interface statement's binder `m` is unused (memory-free precondition): linter off for it only
set_option linter.unusedVariables false in
theorem eus_twin : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ),
    IsTwin T 2 (fun xs m => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encL (eusL (Prm.L n p)))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  exact ⟨TN.eusP, 2 ^ 20, 2, fun n p => TN.eusP_twin n p⟩

end GenA2

end RS

end Refined

end LinearQuerySynthesis

