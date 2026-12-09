import LinearQuerySynthesis.Consistency.SubcubicWriter.W5g.ColCountA
import LinearQuerySynthesis.Consistency.SubcubicSchedule
import LinearQuerySynthesis.Consistency.SubcubicCounts.ColCount

/-! Supporting definitions and lemmas (`sizeSelf`). -/
namespace LinearQuerySynthesis.RandomSubcubic.ColCount
open SLC Exec OracleRecords WiredProduct RecordDispatchStage WiredChain ComplexFeedbackInput
open RecordColumn RecordColumn.Arrays ColumnWords ColumnSelect ColumnAdjoint RecordTerminalJobs
open ColumnKinds RecursiveSchedule RecordRoot RecordLevelBody ComplexWireChain
set_option synthInstance.maxSize 8192
attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ









/-! ### Sizes and powers -/



theorem sizeSelf (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self





/-! ### The phase array -/



/-! Field-read and clamp bounds, internal-column bounds, kept/padded block bounds, and scheduled column budgets are exported below. -/

/-! Internal-column block bounds. -/

/-! Kept and padded block bounds. -/

/-! Column-part budget assembly. -/

/-! Scheduled configuration frame bounds. -/





end LinearQuerySynthesis.RandomSubcubic.ColCount

