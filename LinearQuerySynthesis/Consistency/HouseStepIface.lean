/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.HouseStepIface` (`stepBound_of_qrStep_bound`). -/
import LinearQuerySynthesis.Consistency.HouseQRRunGen
import LinearQuerySynthesis.Consistency.HouseHH2e

/-! ## Proposition G.1: the single-step bound in the form consumed by the QR induction -/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

variable {N : ℕ}

/-- The interface in the form consumed by `runK_inv`. -/
theorem stepBound_of_qrStep_bound {t : ℕ}
    (ht : 2 ^ 10 * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4) : StepBound N t (2 ^ 10) :=
  fun st j _ hW hM htri => qrStep_bound ht st j hW hM htri

end Householder

end LinearQuerySynthesis
