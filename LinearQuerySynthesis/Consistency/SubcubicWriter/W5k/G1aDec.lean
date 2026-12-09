import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aPTP
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aDec

set_option autoImplicit false

/-!
`decode_twin_concrete`: `g` rounds; round `i` divides `N / R^i` by the radix `R` bit by bit (`stp`, the remainder
threaded through the heap: the last pushed cell) and emits the gate of the digit `N / R^i % R` (`emitG`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-! ## Arithmetic of the operations on naturals -/



theorem app_eq_nat (p q : ℕ) : Op.app .eq (p : ℤ) (q : ℤ) = ((if p = q then 1 else 0 : ℕ) : ℤ) := by
  unfold Op.app; by_cases h : p = q <;> simp [h]














section Dec

variable {m g K a h0 : ℕ} {w : Fin K → ZMod 2}


end Dec

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
