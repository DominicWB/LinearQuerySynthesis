import LinearQuerySynthesis.Consistency.UniformQGen.TW12.U1Defs
import LinearQuerySynthesis.Consistency.UniformQGen.TW12.Tables
import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.U1Stmt

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW TwinRC TwinLX LX CopyW

noncomputable section

/-! ### The statements -/




theorem νTM_inj (n p : ℕ) : Function.Injective (νTM n p) := by
  apply TW12.νTM_inj

end

end GenA2

end RS

end Refined

end LinearQuerySynthesis
