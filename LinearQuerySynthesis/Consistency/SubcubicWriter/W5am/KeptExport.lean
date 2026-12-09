import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.KeptMain
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColSubDefs

set_option autoImplicit false

/-!
Declares and proves `KeptExport.kept_twin`, `KeptExport.kept0_twin`, and `KeptExport.kept1_twin` matching the interface
from `ColSubJS` with standard axioms only.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KeptExport

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds ColTwin

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

noncomputable section

/-- The kept block `RecordColumnKept.block q` at any first wire `q`. -/
theorem kept_twin : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i q : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i q)
      (fun _ _ => encGtL (RecordColumnKept.block (final C₀ n p) (exponent C₀ n p) i q))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (q + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) :=
  KeptTwin.kept_block_twin

/-- Its pins of kinds 0 and 4 `RecordColumnKept.pins0 q`. -/
theorem kept0_twin : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i q : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i q)
      (fun _ _ => encL (RecordColumnKept.pins0 (final C₀ n p) (exponent C₀ n p) i q))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (q + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) :=
  KeptTwin.kept0_twin_proved

/-- Its pins of kinds 1 and 5 `RecordColumnKept.pins1 q`. -/
theorem kept1_twin : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i q : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i q)
      (fun _ _ => encL (RecordColumnKept.pins1 (final C₀ n p) (exponent C₀ n p) i q))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (q + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) :=
  KeptTwin.kept1_twin_proved


end

end KeptExport

end RandomSubcubic

end LinearQuerySynthesis
