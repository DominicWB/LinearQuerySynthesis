import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.BSubDefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColSubDefs

set_option autoImplicit false

/-! # Component propositions consumed by the column-stage assembly (`BRows`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

noncomputable section

/-!  ## A1, A2 (the split) -/

/-- A1's `phase_twin`. -/
def RowPhase : Prop := ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ),
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

/-- A1's `refs_twin`. -/
def RowRefs : Prop := ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ),
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encAP (phS (final C₀ n p) (exponent C₀ n p) i b).phase.refs)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

/-- A2's `reads_twin`. -/
def RowReads : Prop := ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ),
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

/-- A2's `idx_twin`. -/
def RowIdx : Prop := ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ),
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (idxP (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

/-- A2's `pinO_twin`. -/
def RowPinO : Prop := ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ),
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (pinO (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

/-- A2's `pinL_twin`. -/
def RowPinL : Prop := ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ),
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (pinL (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

end

end ColTwin

namespace PlanTwin

open IBC IBC.LP SLC TwinRC HornerTwin RecordColumn RecordColumn.Arrays ColumnWords

/-! ## Section definitions (`RowStage`, `RowNegL`, `RowAdjPins`, `BRows`) -/

/-- The common form of a plan-stage statement with value `V G`. -/
def RowStage (V : ∀ {P : RecordColumn.Shape} {d : ℕ}, Plan P d → List ℤ) : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (P : RecordColumn.Shape) (d : ℕ) (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ),
    IsTwin T 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧
        PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => V G)
      (fun _ => planWork G wa wz c j) (fun _ => planFit G wa wz c j)

/--  `negL_twin`. -/
def RowNegL : Prop := ∃ (T : LProg) (c j : ℕ), ∀ (d base W aA : ℕ) (a : ComplexFeedbackInput.ArrayPins d),
    IsTwin T 4 (fun xs m => xs = [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ)] ∧ HeapAt m aA (encAP a) ∧
        ∀ i j k, (a i j k).length = W)
      (fun _ _ => encGtL (ColumnAdjoint.negL base W a))
      (fun _ => c * (d + 1) ^ 2 * (W + 1) ^ j)
      (fun _ => (base + c * (d + 1) ^ 2 * (W + 1) ^ j).size + c)

/--  `adjPins_twin`. -/
def RowAdjPins : Prop := ∃ (T : LProg) (c j : ℕ), ∀ (d base W aA : ℕ) (a : ComplexFeedbackInput.ArrayPins d),
    IsTwin T 4 (fun xs m => xs = [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ)] ∧ HeapAt m aA (encAP a) ∧
        ∀ i j k, (a i j k).length = W)
      (fun _ _ => encAP (ColumnAdjoint.adjPins base W a))
      (fun _ => c * (d + 1) ^ 2 * (W + 1) ^ j)
      (fun _ => (base + c * (d + 1) ^ 2 * (W + 1) ^ j).size + c)

/-- **Row interfaces used by the internal-column assembly** (besides the proved kit and `affine_twin`). -/
structure BRows : Prop where
  phase : ColTwin.RowPhase
  refs : ColTwin.RowRefs
  reads : ColTwin.RowReads
  idx : ColTwin.RowIdx
  pinO : ColTwin.RowPinO
  pinL : ColTwin.RowPinL
  floors : RowStage fun G => encGtL G.floorsG
  phaseG : RowStage fun G => encGtL G.phaseG
  c1 : RowStage fun G => encGtL G.c₁.code
  c1out : RowStage fun G => encL G.c₁.out
  c2 : RowStage fun G => encGtL G.c₂.code
  c2out : RowStage fun G => encL G.c₂.out
  negL : RowNegL
  adjPins : RowAdjPins

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
