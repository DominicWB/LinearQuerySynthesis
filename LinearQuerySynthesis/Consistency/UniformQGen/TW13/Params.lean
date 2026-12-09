import LinearQuerySynthesis.Consistency.UniformQGen.TW13.Poly
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Params

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
TwinNum's `prmV_twin` writes all scalars of the chain (`2 K₁`, `4 qQ`, `5 Kh`, `6 rCh`, `8 d₀`); a
chain copies them to the heap once (`prmA`) and reads a cell (`readA`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW




theorem prmV_K₁ (n p : ℕ) : (prmV n p).getD 2 0 = (Prm.K₁ n p : ℤ) := by simp [prmV]
theorem prmV_d₀ (n p : ℕ) : (prmV n p).getD 8 0 = (Prm.d₀ n : ℤ) := by simp [prmV]


end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
