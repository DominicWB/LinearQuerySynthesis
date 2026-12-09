import LinearQuerySynthesis.Consistency.UniformQGen.TW7.CfTop

/-! Supporting definitions and lemmas (`cf_twin_lin`, `cf_twin`). -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP
open Elem Elem.GenQ

/-- **Stronger form**: the twin `cfTwinP` with work and bit bound `2^24 (n + p + 1)`. -/
theorem cf_twin_lin (n p : ℕ) :
    IsTwin CfP.cfTwinP 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encCF (cfE n p))
      (fun _ => 16777216 * (n + p + 1)) (fun _ => 16777216 * (n + p + 1)) :=
  (CfP.cfTop_twin n p).mono (fun _ _ _ h => ⟨h, trivial⟩) (fun _ _ _ _ => (CfT.cfI_eq n p).symm)
    (fun _ => le_rfl) (fun _ => le_rfl)

set_option linter.unusedVariables false in
-- the interface statement names the unused memory binder `m`
theorem cf_twin : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ),
    IsTwin T 2 (fun xs m => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encCF (cfE n p))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) :=
  ⟨CfP.cfTwinP, 16777216, 1, fun n p => (cf_twin_lin n p).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => by rw [pow_one]) (fun _ => le_rfl)⟩

end GenA2

end RS

end Refined

end LinearQuerySynthesis

