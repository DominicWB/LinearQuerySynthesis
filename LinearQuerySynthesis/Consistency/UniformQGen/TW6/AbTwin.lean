import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinIface
import LinearQuerySynthesis.Consistency.UniformQGen.TW6.AbTop4

set_option autoImplicit false

/-! Supporting definitions and lemmas (`ab_twin_explicit`, `ab_twin`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW6

open Refined.RS

/-- **The twin T-ab with explicit constants**: work at most `10^6 (n + p + 1)^3`, width bound
`10^6 (n + p + 1)`. -/
theorem ab_twin_explicit (n p : ℕ) :
    IsTwin abT 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encAB (Refined.RS.GenA2.abE (rCh n p) (Refined.estar (Prm.L n p))))
      (fun _ => 1000000 * (n + p + 1) ^ 3) (fun _ => 1000000 * (n + p + 1)) where
  ws := by
    simp [abT, abTail, abTail2, abTail3, abOutB, haOutP, haStepP, haFinP, sqrtP, clogP, schedP, schStepP,
      schCntP, powTabP, TW6.iterP, TW6.withLast, LProg.WS, Atom.WS]
  run := by
    intro xs m _ hxs
    subst hxs
    exact (top_spec n p m).1
  work := by
    intro xs m _ hxs
    subst hxs
    exact le_trans (top_spec n p m).2.1 (W0_le n p)
  fits := by
    intro Z xs m _ hxs hB hE hM h1 h2
    subst hxs
    have hW := W0_le n p
    have hF := (top_spec n p m).2.2 Z (by omega) (by omega) (by omega)
    refine ⟨hF, memB_run abT _ m (lit_of_lmax abT ?_) hE hM hF⟩
    have h15 : 2 ^ 15 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hl : abT.lmax ≤ 16384 := by decide
    omega

end TW6

end LP

end IBC

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP

-- Coefficient twin `ab_twin`; parameter `m` is unused in the memory-free precondition.
set_option linter.unusedVariables false in
theorem ab_twin : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ),
    IsTwin T 2 (fun xs m => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encAB (abE (rCh n p) (estar (Prm.L n p))))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) :=
  ⟨IBC.LP.TW6.abT, 1000000, 3, IBC.LP.TW6.ab_twin_explicit⟩

end GenA2

end RS

end Refined

end LinearQuerySynthesis

