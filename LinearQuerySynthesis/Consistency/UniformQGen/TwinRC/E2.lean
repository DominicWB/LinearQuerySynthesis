import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.E1
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E2

set_option autoImplicit false

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.E2` (`hW_twin`, `selW_twin`). -/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC Refined.CoefG

/-! ### A one-qubit word on every wire -/



/-- **(e) The uniform preparation** `hW` on numbered wires. -/
theorem hW_twin : ∃ (T : LProg) (C : ℕ), ∀ (X : Type) [Fintype X] [DecidableEq X] (r : ℕ)
    (ρ : Wg X r → ℕ) (aG : ℕ),
    IsTwin T 2 (fun xs m => xs = [(r : ℤ), (aG : ℤ)] ∧ HeapAt m aG (tblG ρ))
      (fun _ _ => encC (ECirc.map ρ (hW (X := X) (r := r))))
      (fun _ => C * (r + 1)) (fun _ => C) :=
  ⟨hWP, 14, fun X _ _ r ρ aG => (hWTw r ρ aG).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => by norm_num)⟩

/-! ### The selection -/





attribute [local simp] czT headT yT zT phT tH tT tTd tCX tXW

section Sel

variable {X : Type} [Fintype X] [DecidableEq X] (r : ℕ) (cw : Fin (2 * r + 5) ↪ X) (k : PK)
  (ρ : Wg X r → ℕ) (aC aG : ℕ)


end Sel

/-- **(e) The selection** `selW cw k` on numbered wires (constant size). -/
theorem selW_twin : ∃ (T : LProg) (C : ℕ), ∀ (X : Type) [Fintype X] [DecidableEq X] (r : ℕ)
    (cw : Fin (2 * r + 5) ↪ X) (k : PK) (ρ : Wg X r → ℕ) (aC aG : ℕ),
    IsTwin T 4 (fun xs m => xs = [(r : ℤ), (pkN k : ℤ), (aC : ℤ), (aG : ℤ)] ∧
        HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ))
      (fun _ _ => encC (ECirc.map ρ (selW cw k)))
      (fun _ => C) (fun _ => C) :=
  ⟨selP, 170, fun X _ _ r cw k ρ aC aG => (selTw r cw k ρ aC aG).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => by norm_num)⟩

end TwinRC

end LinearQuerySynthesis
