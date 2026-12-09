import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E7
set_option autoImplicit false

/-!
`roundWP` over `[r, pkN k, aC, aG]` writes `roundW cw k = vW ++ refl0W ++ adj vW ++ refl1W ++ vW`:
the middle adjoint materialises `vW` on the heap and reverses it (`adjC_twin`, at a run-time address).
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC Refined.CoefG

theorem length_encC (c : List (EG ℕ)) : (encC c).length = 3 * c.length :=
  length_flatMap_w _ 3 length_encG c

/-- The adjoint of a heap-held circuit, the address chosen at run time. -/
theorem adjX (c : List (EG ℕ)) :
    IsTwin adjCP 2 (fun xs m => ∃ a : ℕ, xs = [(a : ℤ), (c.length : ℤ)] ∧ HeapAt m a (encC c))
      (fun _ _ => encC (ECirc.adj c)) (fun _ => 36 * c.length + 4) (fun _ => 2) :=
  IsTwin.ex (adjC_twin c 0).ws fun a => adjC_twin c a

/-- The adjoint stage, over `[r, pkN k, aC, aG, lV, eV, sV]`. -/
def adB : LProg := .bind .div (V 4) (L 3) (adjCP.call 2 8 [V 6, V 7])

/-- The middle of the round: `adj (vW cw k)`, over `[r, pkN k, aC, aG]`. -/
def adVP : LProg := matP 4 (shiftP vWP 4 1) adB

/-- **One amplification round** `roundW cw k`, over `[r, pkN k, aC, aG]`. -/
def roundWP : LProg :=
  .seq vWP (.seq ((reP false).call 2 4 [V 0, V 3]) (.seq adVP (.seq ((reP true).call 2 4 [V 0, V 3]) vWP)))

section Round

variable {X : Type} [Fintype X] [DecidableEq X] (r : ℕ) (cw : Fin (2 * r + 5) ↪ X) (k : PK)
  (ρ : Wg X r → ℕ) (aC aG : ℕ)

omit [Fintype X] [DecidableEq X] in
theorem adBTw (c : List (EG ℕ)) : IsTwin adB 7
    (fun ys m => ∃ q : ℕ × ℕ, ys = [(r : ℤ), (pkN k : ℤ), (aC : ℤ), (aG : ℤ), 3 * (c.length : ℤ), (q.2 : ℤ),
      (q.1 : ℤ)] ∧ HeapAt m q.1 (encC c))
    (fun _ _ => encC (ECirc.adj c)) (fun _ => 1 + (36 * c.length + 4)) (fun _ => 16) := by
  have h8 := (adjX c).callT (d := 8) (args := [V 6, V 7]) rfl (by simp [ws_V])
    (fun ys m => ∃ q : ℕ × ℕ, ys = [(r : ℤ), (pkN k : ℤ), (aC : ℤ), (aG : ℤ), 3 * (c.length : ℤ), (q.2 : ℤ),
      (q.1 : ℤ), (c.length : ℤ)] ∧ HeapAt m q.1 (encC c))
    (by rintro ys m - ⟨q, rfl, h⟩; exact ⟨q.1, by simp [argVals], h⟩)
    (fun _ => 36 * c.length + 4) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨by omega, by simp [lit_V]⟩)
  exact h8.bind .div (a := V 4) (b := L 3) (ws_V (by norm_num)) ws_L
    (fun ys m _ ⟨q, hys, h⟩ => ⟨q, by subst hys; simp [Op.app], h⟩)
    (fun _ => 1 + (36 * c.length + 4)) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (fun Z ys m _ ⟨q, hys, _⟩ hB hE _ _ _ => by
      have := hE _ (show 3 * (c.length : ℤ) ∈ ys by subst hys; simp)
      subst hys
      refine ⟨?_, hB⟩
      simp [Op.app]
      omega)

theorem adVTw : IsTwin adVP 4 (preV r cw k ρ aC aG)
    (fun _ _ => encC (ECirc.adj (ECirc.map ρ (vW cw k)))) (fun _ => 57000 * (r + 1)) (fun _ => 16) := by
  have hl := length_vW_le cw k
  refine IsTwin.mat (vWTw r cw k ρ aC aG) (adBTw r k aC aG (ECirc.map ρ (vW cw k))) ?_ _ _ ?_
    (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)
  · rintro xs m - ⟨rfl, -⟩
    refine ⟨((vWP.run [(r : ℤ), (pkN k : ℤ), (aC : ℤ), (aG : ℤ)] m).heap.length,
      (vWP.run [(r : ℤ), (pkN k : ℤ), (aC : ℤ), (aG : ℤ)] m).heap.length + 3 * (vW cw k).length), ?_,
      heapAt_matNew _ _ _⟩
    simp [matEnv, length_encC]
  · rintro xs m - -
    rw [length_encC, ECirc.length_map]
    omega

theorem roundTw : IsTwin roundWP 4 (preV r cw k ρ aC aG) (fun _ _ => encC (ECirc.map ρ (roundW cw k)))
    (fun _ => 82000 * (r + 1)) (fun _ => 16) := by
  have kp := preV_keep r cw k ρ aC aG
  have h0 := (refl0Tw r ρ aG).callT (d := 4) (args := [V 0, V 3]) rfl (by simp [ws_V]) (preV r cw k ρ aC aG)
    (fun ys m _ h => ⟨by rw [h.1]; simp [argVals], h.2.2.1, h.2.2.2⟩) (fun _ => 6400 * (r + 1)) (fun _ => 16)
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ _ hB => ⟨hB, by simp [lit_V]⟩)
  have h1 := (refl1Tw r ρ aG).callT (d := 4) (args := [V 0, V 3]) rfl (by simp [ws_V]) (preV r cw k ρ aC aG)
    (fun ys m _ h => ⟨by rw [h.1]; simp [argVals], h.2.2.1, h.2.2.2⟩) (fun _ => 6400 * (r + 1)) (fun _ => 16)
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ _ hB => ⟨hB, by simp [lit_V]⟩)
  have hV := vWTw r cw k ρ aC aG
  refine (hV.seq (h0.seq ((adVTw r cw k ρ aC aG).seq (h1.seq hV (fun xs m hl h => kp xs m hl h _ _))
    (fun xs m hl h => kp xs m hl h _ _)) (fun xs m hl h => kp xs m hl h _ _))
    (fun xs m hl h => kp xs m hl h _ _)).mono (fun _ _ _ h => h) ?_ (fun _ => by omega) (fun _ => le_refl _)
  intro xs m _ _
  simp only [roundW, ECirc.map, List.map_append, encC_append, List.append_assoc, adj_map]

end Round

/-- **(e) One amplification round** `roundW cw k` on injectively numbered wires. -/
theorem roundW_twin : ∃ (T : LProg) (C : ℕ), ∀ (X : Type) [Fintype X] [DecidableEq X] (r : ℕ)
    (cw : Fin (2 * r + 5) ↪ X) (k : PK) (ρ : Wg X r → ℕ) (aC aG : ℕ),
    IsTwin T 4 (fun xs m => xs = [(r : ℤ), (pkN k : ℤ), (aC : ℤ), (aG : ℤ)] ∧
        HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ) ∧ Function.Injective ρ)
      (fun _ _ => encC (ECirc.map ρ (roundW cw k)))
      (fun _ => C * (r + 1)) (fun _ => C) :=
  ⟨roundWP, 82000, fun X _ _ r cw k ρ aC aG => (roundTw r cw k ρ aC aG).mono (fun _ _ _ h => h)
    (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => by norm_num)⟩

end TwinRC

end LinearQuerySynthesis
