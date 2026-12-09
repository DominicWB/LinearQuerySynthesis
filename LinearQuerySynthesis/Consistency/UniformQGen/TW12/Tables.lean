import LinearQuerySynthesis.Consistency.UniformQGen.TW12.Chain
import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.Tables

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-! Supporting definitions and lemmas (`νTM_inj`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW12

open IBC IBC.LP IBC.LP.TW12K Elem Elem.GenQ NatW PrepGW PrepG TwinRC TwinLX LX CopyW TW11




section T

variable (n p : ℕ)























end T

/-!  ### The interface statements -/
























theorem νTM_inj (n p : ℕ) : Function.Injective (νTM n p) := νTM_injective n p

end TW12

end GenA2

end RS

end Refined

end LinearQuerySynthesis

