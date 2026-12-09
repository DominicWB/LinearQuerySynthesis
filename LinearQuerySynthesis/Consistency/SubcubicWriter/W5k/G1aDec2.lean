import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aDec
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aDec2

set_option autoImplicit false

/-! Supporting definitions and lemmas (`decode_twin_concrete`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin






section Dec

variable {m g K a h0 : ℕ} {w : Fin K → ZMod 2}





/-- **The gate word of a code word** (`decode_twin_concrete` of the interface). -/
theorem decode_twin_concrete : ∃ (T : LProg) (C : ℕ), ∀ (m g K : ℕ) (w : Fin K → ZMod 2) (a : ℕ),
    IsTwin T 4 (fun xs mm => xs = [(m : ℤ), (g : ℤ), (K : ℤ), (a : ℤ)] ∧ HeapAt mm a (encBits w))
      (fun _ _ => encGs (GateFields.decode m g w))
      (fun _ => C * (g + 1) * (K + 1)) (fun _ => (m + 1).size + C) := by
  refine ⟨decP, 40, fun m g K w a => of_pt dec_pt ?_ ?_ (by omega)⟩
  · rw [encGs_decode]
  · have e1 : 1 + (1 + (1 + (1 + (1 + (2 + g * (2 + ((2 + K * 23) + 28) + 2)))))) = 7 + 34 * g + 23 * (g * K) := by
      ring
    have e2 : 40 * (g + 1) * (K + 1) = 40 * (g * K) + 40 * g + 40 * K + 40 := by ring
    rw [e1, e2]; omega

end Dec

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
