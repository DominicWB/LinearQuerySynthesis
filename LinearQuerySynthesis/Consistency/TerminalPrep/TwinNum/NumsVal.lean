import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Cards
import LinearQuerySynthesis.Consistency.GenA2U5aNum
import LinearQuerySynthesis.Consistency.GenA2U5a
import LinearQuerySynthesis.Consistency.GenA2Statements
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
The data wires are `0, …, n - 1`; the address wires are the word buffer and the address fields
(`card (WL J) + u`), then the history (`(v / gW) sE + K₁ + v % gW`); the response is
`card (WL J) + KM + card AW`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TNC

open Elem Elem.GenQ NatW PrepGW Bin WireA


variable (n p : ℕ)


/-- The bits of a history block, `OW.gW n p`. -/
abbrev gWN : ℕ := estar (Prm.L n p) + fieldDeg n * eSF (Prm.L n p)


end TNC

end GenA2

end RS

end Refined

end LinearQuerySynthesis
