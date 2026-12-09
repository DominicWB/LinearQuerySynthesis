import LinearQuerySynthesis.Consistency.UniformQGen.TW3.UnVal

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
Shared leaf-twin predicates `ColLeaf`, `RowLeaf`, and `G4Leaf` used by both the leaf proofs (`TwinLibA`) and the reduction (`TwinIface`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL

/-! ### The leaves -/

/-- **The column-preparation leaf.** -/
def ColLeaf : Prop :=
  ∃ (T : LProg) (C j : ℕ), ∀ (n p i : ℕ) (ta tb : Fin 8),
    IsTwin T 5 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ), ((ta : ℕ) : ℤ), ((tb : ℕ) : ℤ)] ∧ i + 1 ≤ Prm.J n)
      (fun _ _ => encNLU tgP (colE n p i (tgAt (Prm.J n) i ta) (tgAt (Prm.J n) i tb)))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- **The row-preparation leaf** (before the adjoint). -/
def RowLeaf : Prop :=
  ∃ (T : LProg) (C j : ℕ), ∀ (n p i : ℕ) (ta tb : Fin 8),
    IsTwin T 5 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ), ((ta : ℕ) : ℤ), ((tb : ℕ) : ℤ)] ∧ i + 1 ≤ Prm.J n)
      (fun _ _ => encNLU tgP (rowE n p i (tgAt (Prm.J n) i ta) (tgAt (Prm.J n) i tb)))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

/-- **The degree-test leaf.** -/
def G4Leaf : Prop :=
  ∃ (T : LProg) (C j : ℕ), ∀ (n p i : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ Prm.J n)
      (fun _ _ => encC (g4E n p i)) (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))

end GenA2

end RS

end Refined

end LinearQuerySynthesis
