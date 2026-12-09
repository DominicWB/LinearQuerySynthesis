import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.Ifc

set_option autoImplicit false

/-! # The size of the row-stage template on the real definition -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1m

open Refined

/--
 **The size of the row-stage template** (`F1bStmtZ`'s frame `b + a + 8 (szXP q + 1) < 2^Z`), on the
definition.
-/
theorem progRBX_szXP_real : F1bW1i.szXP WRowBT.progRBX = 28218 := by decide +kernel

/-- The same for the bit-level decoder template. -/
theorem levBX_szXP_real : F1bW1i.szXP GenS.DecT.levBX = 7327 := by decide +kernel

end W1m

end IBC

end LinearQuerySynthesis

