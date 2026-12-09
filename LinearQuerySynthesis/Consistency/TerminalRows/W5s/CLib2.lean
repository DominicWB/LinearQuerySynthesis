import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lib
import LinearQuerySynthesis.SelCirc.Input
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.CLib
set_option autoImplicit false

/-! Supporting definitions and lemmas (`bindV`, `lt_pow_of_size`, `size_mono`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC

section Glue

variable {k : ℕ} {pre : List ℤ → Mem → Prop}

/-- **A scalar bind** of a known value, with a caller-given fit bound. -/
theorem bindV (o : Op) (a b : Atom) (ha : a.WS k) (hb' : b.WS k) {s : ℤ}
    (hval : ∀ xs m, xs.length = k → pre xs m → o.app (a.ev xs) (b.ev xs) = s) {bV : ℕ}
    (hfit : ∀ Z xs m, xs.length = k → pre xs m → bV ≤ Z → EnvB Z xs → s.natAbs < 2 ^ Z)
    {body : LProg} {out : List ℤ} {wB bB : ℕ}
    (hb : IsTwin body (k + 1) (ExtS pre k s) (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (.bind o a b body) k pre (fun _ _ => out) (fun _ => wB + 1) (fun _ => max bB bV) := by
  refine TW5.bind o a b ha hb' hb (fun xs m hl hp => ⟨xs, by rw [hval xs m hl hp], hl, hp⟩)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_max_left _ _) ?_
  intro Z xs m hl hp hB hE _ _ _
  rw [hval xs m hl hp]
  exact hfit Z xs m hl hp (le_of_max_le_right hB) hE

end Glue

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (lt_of_size_le)

theorem lt_pow_of_size {x y c Z : ℕ} (h : x ≤ y) (hZ : y.size + c ≤ Z) : x < 2 ^ Z :=
  lt_of_le_of_lt h (lt_of_size_le hZ)


theorem size_mono {x y : ℕ} (h : x ≤ y) : x.size ≤ y.size := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.SelC.size_le_of_le, *]

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis
