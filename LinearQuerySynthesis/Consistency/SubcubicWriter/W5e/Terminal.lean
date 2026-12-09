import LinearQuerySynthesis.Consistency.SubcubicCounts.LeafSpec
import LinearQuerySynthesis.Consistency.SubcubicCounts.Defs
import LinearQuerySynthesis.RandomSubcubic.RecordDispatchProgram
import LinearQuerySynthesis.RandomSubcubic.JointOutputFile
import LinearQuerySynthesis.RandomSubcubic.SameFormula
import LinearQuerySynthesis.RandomSubcubic.RecursiveTape
import LinearQuerySynthesis.RandomSubcubic.PhysicalBank
import LinearQuerySynthesis.Consistency.SubcubicCounts.Terminal

/-!
The circuit (`RecordTerminalLeaf.circuit`) reads the level-0 state pins only: an array-size guard,
two tag tests, three field reads of the numbered register (column, offset, label), the column
selection, the package's terminal stack, and a final mask by the guard flag. The recipe is not
used: the leaf word does not depend on the bank or the engine.
-/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
--
open RecursiveSchedule RecordRoot RecordDispatchStage Exponent
set_option synthInstance.maxSize 8192

-- `instQ`, `walk`: from `Defs`.
attribute [local instance] instQ


theorem final_values (C₀ n p : ℕ) : RecordPrecision.Values (final C₀ n p) (precision n p) :=
  RecordPrecision.configured (RecordPrecision.scheduled (RecordPrecision.fields _ _) C₀ n) _ n _




end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile

