import LinearQuerySynthesis.Consistency.SubcubicWriter.W5w.MStmt
import LinearQuerySynthesis.RandomSubcubic.RecordCostLedger
import LinearQuerySynthesis.Consistency.SubcubicCounts.MGateCount

/-! Supporting definitions and lemmas (`idn`). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ

namespace GateCount

/-- The cleared formula satisfies the base identity (as in `SameFormula.works`). -/
theorem idn {x : ℝ} (f : Fixed x) : Bilinear.BaseIdentity (Rational.clear f.formula) :=
  Bilinear.base_of_certificate _ (Rational.certificate_clear _ f.coeffs)


section
variable {x : ℝ} (f : Fixed x) (cf S C₀ n p : ℕ)
  (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix)




end
end GateCount
end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile

