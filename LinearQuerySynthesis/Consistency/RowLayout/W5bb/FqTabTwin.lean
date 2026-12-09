import LinearQuerySynthesis.Consistency.RowLayout.W5bb.FqTabB
import LinearQuerySynthesis.Consistency.RowLayout.W5bb.FqTabC
set_option autoImplicit false

/-!
# The twin of the decoder tables

`fqTab_twin_strong`: the program `fqTabP` writes `(fqTab ⟨0, s, L, P, 0, 0⟩).flatten` from `[s, L, P]`
(`P` prime) with work `19 (s + 1) (L + 1)` and fit width `2 · size P`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace FqTabTw

open Exec Gen

theorem fqTab_flatten (s L P : ℕ) :
    (TC.fqTab ⟨0, s, L, P, 0, 0⟩).flatten =
      (List.range s).map (fun a => (((a + 1) % P : ℕ) : ℤ)) ++
        ((List.range (s * L)).map (fun i => ((((i / L + 1) ^ (i % L + 1)) % P : ℕ) : ℤ)) ++
          (List.range (L + 1)).map fun j => (iv P j : ℤ)) := by
  simp only [TC.fqTab, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

/-- **The tables of the decoder (`fqTab_twin_strong`)**: the explicit program
`fqTabP`, work `19 (s + 1) (L + 1)` (no factor `size P + 1`), fit width `2 · size P` (no term
`size ((s + 1) (L + 1))`). -/
theorem fqTab_twin_strong (s L P : ℕ) (hP : P.Prime) :
    IsTwin fqTabP 3 (fun xs _ => xs = [(s : ℤ), (L : ℤ), (P : ℤ)])
      (fun _ _ => (TC.fqTab ⟨0, s, L, P, 0, 0⟩).flatten)
      (fun _ => 19 * (s + 1) * (L + 1)) (fun _ => 2 * P.size) := by
  have hsz : 1 ≤ P.size := Nat.size_pos.2 hP.pos
  have hBC := TW5.seq (twin_fqB s L P hP.pos) (twin_fqC s L P hP) (fun _ _ _ h => ⟨h, h⟩)
    (fun _ _ _ _ => rfl)
  have hT := TW5.seq (twin_fqA s L P) hBC (fun _ _ _ h => ⟨h, h⟩) (fun _ _ _ _ => rfl)
  refine TW5.weaken hT (fun _ _ _ h => h) (fun _ _ _ _ => (fqTab_flatten s L P).symm) ?_ ?_
  · intro _ _ _ _
    have e : 19 * (s + 1) * (L + 1) = 19 * (s * L) + 19 * s + 19 * L + 19 := by ring
    have e2 : s * (8 + 12 * L) = 8 * s + 12 * (s * L) := by ring
    rw [e, e2]
    generalize s * L = q
    omega
  · intro _ _ _ _
    omega

end FqTabTw

end LP

end IBC

end LinearQuerySynthesis

