import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPLoop
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.GenA2Statements
set_option autoImplicit false

/-!
`prog T`: read `n`, `p` (registers `0`, `1` of `Input.ofLists [n, p] []`), run the list program `T`
on the environment `[n, p]`, then write every number of the output at the width
`wQ n p = 128 (n + p + 1)`. `writes_of_lp`: if `T` writes `code n p`, its values have
`O(n + p)` bits and its work is `O((n + p + 1)^k)`, then `prog T` writes `serN (wQ n p) (code n p)` in
time `(4c + 9) · Cw c D · (n + p + 1)^(k + 2)` (explicit constant, `D` the depth and the largest
literal of `T`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2

/-! ### Monotonicity in the width; literals -/


/-- The largest literal of an atom. -/
def Atom.lmax : Atom → ℕ
  | .lit k => k.natAbs
  | .var _ => 0

/-- **The largest literal** of a list program. -/
def LProg.lmax : LProg → ℕ
  | .skip => 0
  | .seq p q => max p.lmax q.lmax
  | .out a => a.lmax
  | .push a => a.lmax
  | .bind _ a b body => max (max a.lmax b.lmax) body.lmax
  | .loop c body => max c.lmax body.lmax
  | .ite c p q => max c.lmax (max p.lmax q.lmax)
  | .hget a body => max a.lmax body.lmax
  | .count p body => max p.lmax body.lmax
  | .hlen body => body.lmax
  | .blen body => body.lmax
  | .bget a body => max a.lmax body.lmax

theorem atom_lit_of {Z : ℕ} (a : Atom) (h : a.lmax < 2 ^ Z) : a.Lit Z := by
  cases a with
  | lit k => exact h
  | var _ => trivial

theorem lit_of_lmax {Z : ℕ} : ∀ P : LProg, P.lmax < 2 ^ Z → P.Lit Z
  | .skip, _ => trivial
  | .seq p q, h => by
    simp only [LProg.lmax] at h
    exact ⟨lit_of_lmax p (by omega), lit_of_lmax q (by omega)⟩
  | .out a, h => atom_lit_of a h
  | .push a, h => atom_lit_of a h
  | .bind _ a b body, h => by
    simp only [LProg.lmax] at h
    exact ⟨atom_lit_of a (by omega), atom_lit_of b (by omega), lit_of_lmax body (by omega)⟩
  | .loop c body, h => by
    simp only [LProg.lmax] at h
    exact ⟨atom_lit_of c (by omega), lit_of_lmax body (by omega)⟩
  | .ite c p q, h => by
    simp only [LProg.lmax] at h
    exact ⟨atom_lit_of c (by omega), lit_of_lmax p (by omega), lit_of_lmax q (by omega)⟩
  | .hget a body, h => by
    simp only [LProg.lmax] at h
    exact ⟨atom_lit_of a (by omega), lit_of_lmax body (by omega)⟩
  | .count p body, h => by
    simp only [LProg.lmax] at h
    exact ⟨lit_of_lmax p (by omega), lit_of_lmax body (by omega)⟩
  | .hlen body, h => lit_of_lmax body h
  | .blen body, h => lit_of_lmax body h
  | .bget a body, h => by
    simp only [LProg.lmax] at h
    exact ⟨atom_lit_of a (by omega), lit_of_lmax body (by omega)⟩







end LP

end IBC

end LinearQuerySynthesis

