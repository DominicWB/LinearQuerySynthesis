import LinearQuerySynthesis.Consistency.Generation.Camp.W1gf.TabW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Isqrt

set_option autoImplicit false

/-! Supporting definitions and lemmas (`genLv`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gf

/-- **The level loader of the first stage.** -/
theorem genLv : W1jB.GenLv := genLv_of_isqrt W1x.isqrtSub

end W1gf

end IBC

end LinearQuerySynthesis

