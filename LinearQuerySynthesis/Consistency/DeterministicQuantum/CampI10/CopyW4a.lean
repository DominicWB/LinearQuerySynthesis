import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Refined.WireFull
import LinearQuerySynthesis.Refined.LinW
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowBounds
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.ExactSize

/-! Supporting definitions and lemmas (`insCost_div`). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace XC

open SLC


end XC

namespace XC

open SLC


/-- A division at word length `W` costs `8W² + 6W + 2` gates. -/
theorem insCost_div (W i j : ℕ) : insCost W (.div i j) = 8 * W ^ 2 + 6 * W + 2 := by
  simp only [insCost]; ring



end XC

namespace WireRS

open SLC SLC.WExp XC Exec Bin

section ParamFacts

variable (n p r : ℕ)


end ParamFacts

end WireRS

end Refined

end LinearQuerySynthesis
