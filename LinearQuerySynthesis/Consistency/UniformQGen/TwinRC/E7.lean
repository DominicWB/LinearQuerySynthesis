import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.E6
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E7

set_option autoImplicit false

/-!
* `reTw`, `refl0Tw`, `refl1Tw`: `reP neg` over `[r, aG]`; `refl0W_twin`, `refl1W_twin`.
* `vWTw`: `vWP` over `[r, pkN k, aC, aG]` writes `vW cw k`; `vW_twin`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC Refined.CoefG


section Refl

variable {X : Type} [Fintype X] [DecidableEq X] (r : ℕ) (ρ : Wg X r → ℕ) (aG : ℕ)




end Refl

/-- **(e) The reflection about the clean workspace** `refl0W` on injectively numbered wires. -/
theorem refl0W_twin : ∃ (T : LProg) (C : ℕ), ∀ (X : Type) [Fintype X] [DecidableEq X] (r : ℕ)
    (ρ : Wg X r → ℕ) (aG : ℕ),
    IsTwin T 2 (fun xs m => xs = [(r : ℤ), (aG : ℤ)] ∧ HeapAt m aG (tblG ρ) ∧ Function.Injective ρ)
      (fun _ _ => encC (ECirc.map ρ (refl0W (X := X) (r := r))))
      (fun _ => C * (r + 1)) (fun _ => C) :=
  ⟨reP false, 6400, fun X _ _ r ρ aG => (refl0Tw r ρ aG).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => by norm_num)⟩

/-- **(e) The negated reflection** `refl1W` on injectively numbered wires. -/
theorem refl1W_twin : ∃ (T : LProg) (C : ℕ), ∀ (X : Type) [Fintype X] [DecidableEq X] (r : ℕ)
    (ρ : Wg X r → ℕ) (aG : ℕ),
    IsTwin T 2 (fun xs m => xs = [(r : ℤ), (aG : ℤ)] ∧ HeapAt m aG (tblG ρ) ∧ Function.Injective ρ)
      (fun _ _ => encC (ECirc.map ρ (refl1W (X := X) (r := r))))
      (fun _ => C * (r + 1)) (fun _ => C) :=
  ⟨reP true, 6400, fun X _ _ r ρ aG => (refl1Tw r ρ aG).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => by norm_num)⟩

section V

variable {X : Type} [Fintype X] [DecidableEq X] (r : ℕ) (cw : Fin (2 * r + 5) ↪ X) (k : PK)
  (ρ : Wg X r → ℕ) (aC aG : ℕ)





end V

/-- **(e) The coefficient-selected rotation** `vW cw k` on injectively numbered wires. -/
theorem vW_twin : ∃ (T : LProg) (C : ℕ), ∀ (X : Type) [Fintype X] [DecidableEq X] (r : ℕ)
    (cw : Fin (2 * r + 5) ↪ X) (k : PK) (ρ : Wg X r → ℕ) (aC aG : ℕ),
    IsTwin T 4 (fun xs m => xs = [(r : ℤ), (pkN k : ℤ), (aC : ℤ), (aG : ℤ)] ∧
        HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ) ∧ Function.Injective ρ)
      (fun _ _ => encC (ECirc.map ρ (vW cw k)))
      (fun _ => C * (r + 1)) (fun _ => C) :=
  ⟨vWP, 6100, fun X _ _ r cw k ρ aC aG => (vWTw r cw k ρ aC aG).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => by norm_num)⟩

end TwinRC

end LinearQuerySynthesis
