import LinearQuerySynthesis.Consistency.UniformQGen.TW18.Top

-- `prefN` imported via `UniformQGen.TW18.Defs`.

set_option autoImplicit false

/-! Supporting definitions and lemmas (`pref_twin`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP
open Elem Elem.GenQ

theorem pref_twin : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (o a : ℕ),
    IsTwin T 4 (fun xs m => xs = [(n : ℤ), (p : ℤ), (o : ℤ), (a : ℤ)] ∧ (HeapAt m a (encAB (abE (rCh n p) (estar (Prm.L n p))))))
      (fun _ _ => encC (prefN (rCh n p) (Prm.L n p) (abE (rCh n p) (estar (Prm.L n p))) (fun q => o + num q)))
      (fun _ => 64 * 3 * (prefN (rCh n p) (Prm.L n p) (abE (rCh n p) (estar (Prm.L n p))) (fun q => o + num q)).length + C * (n + p + o + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨T, C, j, h⟩ := pref_twin_strong
  exact ⟨T, C, j, fun n p o a => (h n p o a).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => Nat.le_add_left _ _) (fun _ => le_refl _)⟩

end GenA2

end RS

end Refined

end LinearQuerySynthesis

