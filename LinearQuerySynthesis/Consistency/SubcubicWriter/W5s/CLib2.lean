import LinearQuerySynthesis.Consistency.SubcubicWriter.W5s.CLib
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.CLib2

set_option autoImplicit false

/-! Supporting definitions and lemmas (`envB_mem`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC

section Glue

variable {k : ℕ} {pre : List ℤ → Mem → Prop}


end Glue



theorem envB_mem {Z : ℕ} {xs : List ℤ} (hE : EnvB Z xs) {x : ℤ} (hx : x ∈ xs) : x.natAbs < 2 ^ Z := hE x hx


end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis
