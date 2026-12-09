import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11i.Lev
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampD11.Defs
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11g.ColD

/-! # Target `LIn.LevD_fix` -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

namespace DPar

open SLC YC

variable (D : DPar)

namespace LIn

variable {D} {n pg o : ℕ} {G : ℕ → ℤ} {z : BGrid D.L (fieldDeg n)}

/-- Auxiliary specification `LevD_fix`. -/
theorem LevD_fix (S : D.LIn n pg o G z) : YIsFix (D.LevD pg o) G o := by
  exact yIsFix_of_eqEvD S.fix S.LevD_eq

end LIn

end DPar

end DecC

end Refined

end LinearQuerySynthesis
