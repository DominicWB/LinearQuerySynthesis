import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowBounds
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.RowWS
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.RowSRange
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements

/-! Supporting definitions and lemmas (`sum_range_ite_le`). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LinearQuerySynthesis

namespace SLC

namespace WExp



end WExp


/-- A sum over `range n` with one exceptional index. -/
theorem sum_range_ite_le (n a c : ℕ) : ∑ u ∈ Finset.range n, (if u = a then c else 0) ≤ c := by
  rw [Finset.sum_ite_eq']
  split_ifs <;> omega


end SLC

namespace AngC

open SLC SLC.WExp



end AngC

namespace GtC

open SLC SLC.WExp



end GtC

namespace RwC

namespace RPar

open SLC SLC.WExp Exec FbC

variable (R : RPar)





end RPar

end RwC

end LinearQuerySynthesis
