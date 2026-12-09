import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.B2VH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.MainH

set_option autoImplicit false

/-!  # `D12.CstVH` and `D12.B2VH` hold (the hinted constant twin and instruction layer) -/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

/-- **The hinted constant twin exists** (`CstW12a.cstVH_holds`). -/
theorem cstVH_exists : ∃ (P : ℕ → ℕ → Prog) (K : ℕ), CstVH P K := ⟨_, _, CstW12a.cstVH_holds⟩

/--  **The hinted instruction layer exists** (the twins, `B2V.b2VH_of`, `cstVH_exists`). -/
theorem b2VH_exists : ∃ (P : XK → ℕ → ℕ → Prog) (K : ℕ), B2VH P K :=
  B2V.b2VH_exists_of_cstVH cstVH_exists

end D12

end IBC

end LinearQuerySynthesis

