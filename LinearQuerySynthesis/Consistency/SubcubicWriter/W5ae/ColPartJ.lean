import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColPins
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColSubJS

set_option autoImplicit false

/-! # The column-part twins at levels `i < J` (`colGates_twin_lt`, `colPins_twin_lt`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds

attribute [-instance] Refined.instEnumPiFin


end ColTwin

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload

abbrev colGates_twin_lt_stmt : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encGtL ((SubcubicFile.colPart H).gates b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

abbrev colPins_twin_lt_stmt : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ) (k : Fin 8), i < (final C₀ n p).J →
    IsTwin T 30 (fun xs m => xs = colArgs C₀ n p i b aC aπ ++ [((k : ℕ) : ℤ)] ∧ ColHeap H aC aπ m)
      (fun _ _ => encL ((SubcubicFile.colPart H).pins b k))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis

