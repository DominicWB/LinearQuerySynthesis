import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1bVHolds
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.Assemble

set_option autoImplicit false

/-!
# The hinted `F1bVH` from the hinted instruction layer `B2VH`

* `f1bVH_of_B2VH`: `D12.F1bVH` from `D12.B2VH` alone (explicit constant `KX 12 12 KB = 2 KB + 4192`).
* `f1bVH_of_B2VH_exists`: the same from `∃ P K, D12.B2VH P K` (discharged by `b2VH_exists` in `W12a/B2VHHolds.lean`).
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

namespace TwoW

/--  **`F1bVH` from `B2VH` alone** (F1a discharged; constant `KX 12 12 KB = 2 KB + 4192`). -/
theorem f1bVH_of_B2VH {PB : XK → ℕ → ℕ → Prog} {KB : ℕ} (hB : D12.B2VH PB KB) : D12.F1bVH :=
  HV.f1bVH_of f1aNE_D f1aZE_D hB

/--  **`F1bVH`** from the existence of the hinted instruction layer. -/
theorem f1bVH_of_B2VH_exists (hB : ∃ (P : XK → ℕ → ℕ → Prog) (K : ℕ), D12.B2VH P K) : D12.F1bVH := by
  obtain ⟨PB, KB, h⟩ := hB
  exact f1bVH_of_B2VH h

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

