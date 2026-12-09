import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Iface
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cIface
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Glue2

set_option autoImplicit false

/-! # Counted twins of the screen -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-! ## Definitions -/

/-- **A lane of the selector**: its flag, its code bits (`0`/`1`), its payload. -/
def encLane {K : ℕ} (l : WiredChoice.Lane K) : List ℕ :=
  l.flag :: ((List.ofFn l.word).map ZMod.val ++ l.payload)


























end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
