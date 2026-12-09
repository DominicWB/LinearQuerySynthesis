import LinearQuerySynthesis.Consistency.GenA2Chain
import LinearQuerySynthesis.Consistency.GenA2KillArith
import LinearQuerySynthesis.Consistency.GenA2U5aChain
import LinearQuerySynthesis.Consistency.GenA2U5aNum
import LinearQuerySynthesis.Consistency.GenA2U5a
import LinearQuerySynthesis.Consistency.GenA2Statements
import LinearQuerySynthesis.Consistency.GenA2Top
/-! Supporting definitions and lemmas (`KE`, `WL`, `EWXE`). -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ



/-! ### The level types and the components of the chain at level `i` -/

section Lvl

variable (n p : ℕ)


/-- The word width of the lookups of the chain. -/
abbrev KE : ℕ := Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)

/-- **The wires of level `i`**: its register wires, the shared pool and the reference. -/
abbrev WL (i : ℕ) : Type := WRE n p i ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p))

/-- The encoder wires of a stage. -/
abbrev EWXE : Type := EWX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
  (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)


noncomputable section

variable (i : ℕ)


end

end Lvl


/-! Output/stage number interfaces (`Nums`, `numsE`) live in `UniformQGen/W3j/Iface.lean`. -/


/-! Remaining canonical-numbering component interfaces (`A2Gen`) live in `UniformQGen/W3j/Iface.lean`. -/


/-! Canonical `A2Gen` instance `u5` is constructed in `UniformQGen/W3j/U5Inst.lean`. -/

end GenA2

end RS

end Refined

end LinearQuerySynthesis
