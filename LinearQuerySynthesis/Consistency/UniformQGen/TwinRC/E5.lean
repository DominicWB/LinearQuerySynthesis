import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.E4
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E5

set_option autoImplicit false

/-!
`flP` over `[r, aC, aG]`: materialise `encGtL (cmpG r)` and the table `tbl (12r + 14) (ρ ∘ cmpPos cw)`
on the heap (`IsTwin.mat`), then one Bennett block (`phB`) into the failure bit `ρ wF`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC Refined.CoefG





section Flip

variable {X : Type} [Fintype X] [DecidableEq X] (r : ℕ) (cw : Fin (2 * r + 5) ↪ X) (ρ : Wg X r → ℕ)
  (aC aG : ℕ)







theorem flipTw (hρ : Function.Injective ρ) : IsTwin flP 3
    (fun xs m => xs = [(r : ℤ), aC, aG] ∧ HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ) ∧
      Function.Injective ρ)
    (fun _ _ => encC (ECirc.map ρ (flipC cw))) (fun _ => 5900 * (r + 1)) (fun _ => 16) := by
  refine (flTw r cw ρ aC aG).mono (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun _ _ _ _ => ?_)
    (fun _ => le_refl _) (fun _ => le_refl _)
  rw [flipC, GenQ.RCirc.lower_map hρ, GenQ.bennett_map, cmpOut_eq]
  rfl

end Flip

/-- **(e) The comparison** `flipC cw` on injectively numbered wires. -/
theorem flipC_twin : ∃ (T : LProg) (C : ℕ), ∀ (X : Type) [Fintype X] [DecidableEq X] (r : ℕ)
    (cw : Fin (2 * r + 5) ↪ X) (ρ : Wg X r → ℕ) (aC aG : ℕ),
    IsTwin T 3 (fun xs m => xs = [(r : ℤ), (aC : ℤ), (aG : ℤ)] ∧
        HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ) ∧ Function.Injective ρ)
      (fun _ _ => encC (ECirc.map ρ (flipC cw)))
      (fun _ => C * (r + 1)) (fun _ => C) := by
  refine ⟨flP, 5900, fun X _ _ r cw ρ aC aG => ?_⟩
  by_cases hρ : Function.Injective ρ
  · exact (flipTw r cw ρ aC aG hρ).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
      (fun _ => by norm_num)
  · exact ((flTw r cw ρ aC aG).mono (out' := fun _ _ => encC (ECirc.map ρ (flipC cw)))
      (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun _ _ _ h => absurd h.2.2.2 hρ) (fun _ => le_refl _)
      (fun _ => by norm_num))

end TwinRC

end LinearQuerySynthesis
