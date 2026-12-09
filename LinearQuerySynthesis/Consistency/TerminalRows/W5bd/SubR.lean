import LinearQuerySynthesis.Consistency.TerminalRows.W5q.G3C
import LinearQuerySynthesis.Consistency.TerminalRows.W5p.FRPins
import LinearQuerySynthesis.Consistency.TerminalRows.W5af.RowSubJ
-- Field-read twins (`fieldGatesR_twin`, `fieldPinsR_twin`) and register-word identity (`regPins_eq`)
-- over `FieldRead` for the row-layout component.
--

set_option autoImplicit false

/-!
# Row field-read twins and register-word identity (`RowTwin.SubR`)

Proves the three row field-read results over `SubcubicCounts.FieldRead`:

* `fieldGatesR_twin`, `fieldPinsR_twin`: gate-list and output-pin twins for a field read;
* `regPins_eq`: register-word equality (`TerminalRows/W5q/G3C.lean`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

open IBC IBC.LP SLC TwinRC GateTwin OracleRecords RecordDispatchStage RecursiveSchedule BodyTwin
open IBC.LP.TC

attribute [-instance] Refined.instEnumPiFin

namespace SubR

/--
**(R)** `fieldGatesD_twin`, over `FieldRead` (
proof is over the local copy).
-/
theorem fieldGatesR_twin : ∃ (T : LProg) (C : ℕ), ∀ (base U D M : ℕ) (reg : List ℕ) (a : ℕ),
    IsTwin T 7 (fun xs m => xs = [(base : ℤ), (U : ℤ), (D : ℤ), (M : ℤ), (a : ℤ), (reg.length : ℤ),
          (FieldRead.bits U D M : ℤ)] ∧ HeapAt m a (encL reg))
      (fun _ _ => encGtL (FieldRead.gates base U D M reg))
      (fun _ => C * (FieldRead.bits U D M + reg.length + 1) ^ 3)
      (fun _ => (base + C * (FieldRead.bits U D M + reg.length + 1) ^ 3).size +
        C * (FieldRead.bits U D M + 1)) :=
  TermTwin.FR.fieldGatesD_twin

/-- **(R)** `fieldPinsD_twin`, over `FieldRead`. -/
theorem fieldPinsR_twin : ∃ (T : LProg) (C : ℕ), ∀ (base U D M B : ℕ) (reg : List ℕ) (a : ℕ),
    IsTwin T 8 (fun xs m => xs = [(base : ℤ), (U : ℤ), (D : ℤ), (M : ℤ), (B : ℤ), (a : ℤ),
          (reg.length : ℤ), (FieldRead.bits U D M : ℤ)] ∧ HeapAt m a (encL reg))
      (fun _ _ => encL (FieldRead.pins base U D M B reg))
      (fun _ => C * (FieldRead.bits U D M + reg.length + B + 1) ^ 3)
      (fun _ => (base + C * (FieldRead.bits U D M + reg.length + 1) ^ 3).size +
        C * (FieldRead.bits U D M + 1)) :=
  TermTwin.FR.fieldPinsD_twin

/-- **(R)** The register word of the level state. -/
theorem regPins_eq : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.word_reg :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.word_reg

end SubR

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis

