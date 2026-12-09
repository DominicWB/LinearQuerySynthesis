import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.AdjPins
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.PhPure
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.Kit

set_option autoImplicit false

/-! Supporting definitions and lemmas (`negL_twin`, `adjPins_twin`, `Ap_length`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

open IBC IBC.LP SLC TwinRC HornerTwin ColumnWords

/-- **The negation layer** `ColumnAdjoint.negL base W a`. -/
theorem negL_twin : ∃ (T : LProg) (c j : ℕ), ∀ (d base W aA : ℕ) (a : ComplexFeedbackInput.ArrayPins d),
    IsTwin T 4 (fun xs m => xs = [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ)] ∧ HeapAt m aA (encAP a) ∧
        ∀ i j k, (a i j k).length = W)
      (fun _ _ => encGtL (ColumnAdjoint.negL base W a))
      (fun _ => c * (d + 1) ^ 2 * (W + 1) ^ j)
      (fun _ => (base + c * (d + 1) ^ 2 * (W + 1) ^ j).size + c) :=
  W5at.negL_twin_of Kit.resize_twin

/-- **The pins of the conjugate transpose** `ColumnAdjoint.adjPins base W a`. -/
theorem adjPins_twin : ∃ (T : LProg) (c j : ℕ), ∀ (d base W aA : ℕ) (a : ComplexFeedbackInput.ArrayPins d),
    IsTwin T 4 (fun xs m => xs = [(d : ℤ), (base : ℤ), (W : ℤ), (aA : ℤ)] ∧ HeapAt m aA (encAP a) ∧
        ∀ i j k, (a i j k).length = W)
      (fun _ _ => encAP (ColumnAdjoint.adjPins base W a))
      (fun _ => c * (d + 1) ^ 2 * (W + 1) ^ j)
      (fun _ => (base + c * (d + 1) ^ 2 * (W + 1) ^ j).size + c) :=
  W5at.adjPins_twin_of Kit.resize_twin

/-- The phase-residue ports have the angle module's width. -/
theorem Ap_length {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (t : ℕ) :
    (G.Ap t).length = Wp G.w G.prec G.bB :=
  W5at.Ap_length G t

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

