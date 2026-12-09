import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11f.Cost
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11e.F

/-! Supporting definitions and lemmas (`fmulCnt`). -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace YC

namespace CostD

/-- **The product count** (`YC.fmulL_length`, at most `4 m²` gates). -/
theorem fmulCnt : FMulCnt := fun m rd a b k => YC.fmulL_length m rd a b k

end CostD

end YC

end Refined

end LinearQuerySynthesis
