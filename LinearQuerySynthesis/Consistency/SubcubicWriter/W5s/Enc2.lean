import LinearQuerySynthesis.Consistency.SubcubicWriter.W5s.Enc
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Enc2

set_option autoImplicit false

/-! Supporting definitions and lemmas (`pv10`, `pv14`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TW5

























/-! ## The payload program -/

















section PayV

variable (W a Q B : ℕ)

theorem pv10 : Op.app .mul ((2 ^ a : ℕ) : ℤ) ((Q + 1 : ℕ) : ℤ) = ((2 ^ a * (Q + 1) : ℕ) : ℤ) := by
  simp only [Op.app]; push_cast; ring
theorem pv14 : Op.app .add ((2 ^ (5 * a) : ℕ) : ℤ) (Q : ℤ) = ((2 ^ (5 * a) + Q : ℕ) : ℤ) := by
  simp only [Op.app]; push_cast; ring







end PayV


end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

