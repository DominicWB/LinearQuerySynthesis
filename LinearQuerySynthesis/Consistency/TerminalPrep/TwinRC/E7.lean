import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E6
set_option autoImplicit false

/-!
* `reTw`, `refl0Tw`, `refl1Tw`: `reP neg` over `[r, aG]`; `refl0W_twin`, `refl1W_twin`.
* `vWTw`: `vWP` over `[r, pkN k, aC, aG]` writes `vW cw k`; `vW_twin`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC Refined.CoefG

/-- **The coefficient-selected rotation** `vW cw k`, over `[r, pkN k, aC, aG]`. -/
def vWP : LProg :=
  .seq (hWP.call 2 4 [V 0, V 3]) (.seq selP (.seq (flP.call 3 4 [V 0, V 2, V 3]) (hWP.call 2 4 [V 0, V 3])))

section Refl

variable {X : Type} [Fintype X] [DecidableEq X] (r : ℕ) (ρ : Wg X r → ℕ) (aG : ℕ)

theorem reTw (neg : Bool) : IsTwin (reP neg) 2 (fun xs m => xs = [(r : ℤ), (aG : ℤ)] ∧ HeapAt m aG (tblG ρ))
    (fun _ _ => encC (phaseC (ρ ∘ ztPos) (r + 2) (zgs neg (r + 2) (r + 2)) (oN neg r) (ρ wR)))
    (fun _ => 6400 * (r + 1)) (fun _ => 16) := by
  have lG : ∀ m : Mem, HeapAt m aG (tblG ρ) → aG + (10 * r + 13) ≤ m.heap.length := fun m h => by
    have := h.1; rw [length_tblG] at this; unfold nW at this; exact this
  have hT := (zt2Tw (r + 2) (r + 2) neg).callT (d := 3) (args := [V 2, V 2]) rfl (by simp [ws_V])
    (fun xs m => xs = [(r : ℤ), (aG : ℤ), (r : ℤ) + 2] ∧ HeapAt m aG (tblG ρ))
    (fun ys m _ h => ⟨by rw [h.1]; simp [argVals], le_refl _⟩)
    (fun _ => 18 * (r + 2 + 1)) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨by omega, by simp [lit_V]⟩)
  have hM := IsTwin.mat hT (reBTw r ρ aG neg) ?_ (fun _ => 6300 * (r + 1)) (fun _ => 16) ?_
    (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)
  · exact hM.bind .add (a := V 0) (b := L 2) (ws_V (by norm_num)) ws_L
      (fun xs _ _ hp => ⟨by rw [hp.1]; simp [Op.app], hp.2⟩) (fun _ => 6400 * (r + 1)) (fun _ => 16)
      (fun _ _ _ _ => by omega)
      (fun Z xs m _ hp hB _ hM _ _ => by
        have := lG m hp.2
        have := hM.2.2.2
        refine ⟨?_, hB⟩
        rw [hp.1]
        simp [Op.app]
        omega)
  · rintro xs m - ⟨rfl, hG⟩
    refine ⟨((((zt2P neg).call 2 3 [V 2, V 2]).run [(r : ℤ), aG, (r : ℤ) + 2] m).heap.length,
      (((zt2P neg).call 2 3 [V 2, V 2]).run [(r : ℤ), aG, (r : ℤ) + 2] m).heap.length + 3 * lenZ neg r), ?_,
      heapAt_matOld hG _, heapAt_matNew _ _ _⟩
    simp [matEnv, length_encGtL, length_zgs]
  · rintro xs m - -
    rw [length_encGtL, length_zgs]
    cases neg <;> simp [lenZ] <;> omega

theorem refl0Tw : IsTwin (reP false) 2
    (fun xs m => xs = [(r : ℤ), (aG : ℤ)] ∧ HeapAt m aG (tblG ρ) ∧ Function.Injective ρ)
    (fun _ _ => encC (ECirc.map ρ (refl0W (X := X) (r := r)))) (fun _ => 6400 * (r + 1)) (fun _ => 16) :=
  (reTw r ρ aG false).mono (fun _ _ _ h => ⟨h.1, h.2.1⟩)
    (fun _ _ _ h => by rw [refl0W, GenQ.phaseC_map h.2.2]; simp [zgs, oN]) (fun _ => le_refl _)
    (fun _ => le_refl _)

theorem refl1Tw : IsTwin (reP true) 2
    (fun xs m => xs = [(r : ℤ), (aG : ℤ)] ∧ HeapAt m aG (tblG ρ) ∧ Function.Injective ρ)
    (fun _ _ => encC (ECirc.map ρ (refl1W (X := X) (r := r)))) (fun _ => 6400 * (r + 1)) (fun _ => 16) :=
  (reTw r ρ aG true).mono (fun _ _ _ h => ⟨h.1, h.2.1⟩)
    (fun _ _ _ h => by rw [refl1W, GenQ.phaseC_map h.2.2]; simp [zgs, oN]) (fun _ => le_refl _)
    (fun _ => le_refl _)

end Refl


section V

variable {X : Type} [Fintype X] [DecidableEq X] (r : ℕ) (cw : Fin (2 * r + 5) ↪ X) (k : PK)
  (ρ : Wg X r → ℕ) (aC aG : ℕ)

/-- The precondition of the rotation and the round. -/
def preV (xs : List ℤ) (m : Mem) : Prop :=
  xs = [(r : ℤ), (pkN k : ℤ), (aC : ℤ), (aG : ℤ)] ∧ HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ) ∧
    Function.Injective ρ

omit [Fintype X] [DecidableEq X] in
theorem preV_keep : ∀ xs m, xs.length = 4 → preV r cw k ρ aC aG xs m →
    ∀ (P : LProg) (env : List ℤ), preV r cw k ρ aC aG xs (P.run env m) :=
  fun _ _ _ h P env => ⟨h.1, HeapAt.run h.2.1 P env, HeapAt.run h.2.2.1 P env, h.2.2.2⟩

omit [Fintype X] [DecidableEq X] in
theorem hWVTw : IsTwin (hWP.call 2 4 [V 0, V 3]) 4 (preV r cw k ρ aC aG)
    (fun _ _ => encC (ECirc.map ρ (hW (X := X) (r := r)))) (fun _ => 14 * (r + 1)) (fun _ => 16) :=
  (hWTw r ρ aG).callT rfl (by simp [ws_V]) _ (fun ys m _ h => ⟨by rw [h.1]; simp [argVals], h.2.2.1⟩)
    _ _ (fun _ _ _ _ => le_refl _) (fun _ _ _ _ _ hB => ⟨by omega, by simp [lit_V]⟩)

theorem vWTw : IsTwin vWP 4 (preV r cw k ρ aC aG) (fun _ _ => encC (ECirc.map ρ (vW cw k)))
    (fun _ => 6100 * (r + 1)) (fun _ => 16) := by
  have hS := (selTw r cw k ρ aC aG).mono (pre' := preV r cw k ρ aC aG) (B' := fun _ => 16)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => by norm_num)
  have hF := ((flTw r cw ρ aC aG).callT (d := 4) (args := [V 0, V 2, V 3]) rfl (by simp [ws_V])
    (preV r cw k ρ aC aG) (fun ys m _ h => ⟨by rw [h.1]; simp [argVals], h.2.1, h.2.2.1⟩)
    (fun _ => 5900 * (r + 1)) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [lit_V]⟩)).mono (out' := fun _ _ => encC (ECirc.map ρ (flipC cw)))
    (fun _ _ _ h => h) (fun _ _ _ h => by
      rw [flipC, GenQ.RCirc.lower_map h.2.2.2, GenQ.bennett_map, cmpOut_eq]
      rfl) (fun _ => le_refl _) (fun _ => le_refl _)
  have kp := preV_keep r cw k ρ aC aG
  refine ((hWVTw r cw k ρ aC aG).seq (hS.seq (hF.seq (hWVTw r cw k ρ aC aG) (fun xs m hl h => kp xs m hl h _ _))
    (fun xs m hl h => kp xs m hl h _ _)) (fun xs m hl h => kp xs m hl h _ _)).mono (fun _ _ _ h => h) ?_
    (fun _ => by omega) (fun _ => le_refl _)
  intro xs m _ _
  simp only [vW, ECirc.map, List.map_append, encC_append, List.append_assoc]

end V


end TwinRC

end LinearQuerySynthesis
