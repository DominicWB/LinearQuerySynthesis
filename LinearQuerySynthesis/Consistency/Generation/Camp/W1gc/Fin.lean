import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Cb13
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.RootTab

set_option autoImplicit false

/-! Supporting definitions and lemmas (`genCb`, `genWTb`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open W1jB

/-- **`GenCb`** (target). -/
theorem genCb : GenCb := genCb_of W1x.rootTabW

/-- **`GenWTb`** (target). -/
theorem genWTb : GenWTb := genWTb_of W1x.rootTabW

end W1gc

end IBC

end LinearQuerySynthesis

