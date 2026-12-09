import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E1
set_option autoImplicit false

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E2` (`onWsTw`, `onWs_twin`, `czT`, `headT`, `yT`, `zT`, ...). -/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC Refined.CoefG

/-! ### A one-qubit word on every wire -/

theorem onWsTw (k : ℕ) (w : List OG) (ρ : Fin k → ℕ) (aT aW : ℕ) :
    IsTwin onWsP 4 (fun xs m => xs = [(k : ℤ), (aT : ℤ), (aW : ℤ), (w.length : ℤ)] ∧
        HeapAt m aT (encL (List.ofFn ρ)) ∧ HeapAt m aW (encOGL w))
      (fun _ _ => encC (ECirc.map ρ (onWs fun _ : Fin k => w)))
      (fun _ => 16 * ((k + 1) * (w.length + 1))) (fun _ => 3) := by
  refine (IsTwin.loop (owWTw k w ρ aT aW) (V 0) (show 0 < 4 by omega) (fun _ => k)
    (fun _ => 14 * (w.length + 1)) (fun xs _ _ hp => by rw [hp.1]; simp)
    (fun xs _ j _ hp hj => ⟨j, hj, by rw [hp.1]; simp, hp.2⟩)
    (fun _ _ _ _ hp _ => ⟨hp.1, HeapAt.run hp.2.1 _ _, HeapAt.run hp.2.2 _ _⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => 3) (fun _ _ _ _ _ _ => le_refl _)).mono (fun _ _ _ h => h) ?_
    (fun _ => by ring_nf; omega) (fun _ => le_refl _)
  rintro xs m - ⟨rfl, -⟩
  rw [encC_onWs]
  apply List.flatMap_congr
  intro j _
  simp

/-- **(e) A one-qubit word on every wire** `onWs (fun _ => w)`, on numbered wires. -/
theorem onWs_twin : ∃ (T : LProg) (C : ℕ), ∀ (k : ℕ) (w : List OG) (ρ : Fin k → ℕ) (aT aW : ℕ),
    IsTwin T 4 (fun xs m => xs = [(k : ℤ), (aT : ℤ), (aW : ℤ), (w.length : ℤ)] ∧
        HeapAt m aT (encL (List.ofFn ρ)) ∧ HeapAt m aW (encOGL w))
      (fun _ _ => encC (ECirc.map ρ (onWs fun _ : Fin k => w)))
      (fun _ => C * ((k + 1) * (w.length + 1))) (fun _ => C) :=
  ⟨onWsP, 16, fun k w ρ aT aW => (onWsTw k w ρ aT aW).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => by norm_num)⟩


/-! ### The selection -/

/-- `CZ c t`. -/
def czT (c t : Atom) : List Atom := tH t ++ tCX c t ++ tH t

/-- The signs. -/
def headT (b sa sb : Atom) : List Atom := tXW b ++ czT b sa ++ tXW b ++ czT b sb

/-- The tails `-iP` of the three kinds. -/
def yT (b t : Atom) : List Atom := czT b t ++ tCX b t
def zT (b t : Atom) : List Atom := tTd b ++ tTd b ++ czT b t
def phT (b : Atom) : List Atom := tTd b ++ tTd b

/-- **The selection** `selW cw k`, over `[r, pkN k, aC, aG]`. -/
def selP : LProg :=
  .hget (V 3) (.bind .mul (L 2) (V 0) (.bind .add (V 2) (V 5) (.bind .add (V 6) (L 2) (.hget (V 7)
    (.bind .add (V 6) (L 3) (.hget (V 9) (.bind .add (V 6) (L 4) (.hget (V 11)
      (.seq (emit (headT (V 4) (V 8) (V 10)))
        (.ite (V 1) (.bind .sub (V 1) (L 1) (.ite (V 13) (emit (phT (V 4))) (emit (zT (V 4) (V 12)))))
          (emit (yT (V 4) (V 12)))))))))))))

attribute [local simp] czT headT yT zT phT tH tT tTd tCX tXW

section Sel

variable {X : Type} [Fintype X] [DecidableEq X] (r : ℕ) (cw : Fin (2 * r + 5) ↪ X) (k : PK)
  (ρ : Wg X r → ℕ) (aC aG : ℕ)

omit [Fintype X] [DecidableEq X] in
theorem selTw : IsTwin selP 4 (fun xs m => xs = [(r : ℤ), (pkN k : ℤ), (aC : ℤ), (aG : ℤ)] ∧
      HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ))
    (fun _ _ => encC (ECirc.map ρ (selW cw k))) (fun _ => 170) (fun _ => 5) := by
  have rds : ∀ m : Mem, HeapAt m aC (tblC cw ρ) → HeapAt m aG (tblG ρ) →
      (aG + 0 < m.heap.length ∧ m.heap.getD (aG + 0) 0 = (ρ (.inr ⟨0, by unfold nW; omega⟩) : ℤ)) ∧
      (aC + (2 * r + 2) < m.heap.length ∧
        m.heap.getD (aC + (2 * r + 2)) 0 = (ρ (.inl (cw ⟨2 * r + 2, by omega⟩)) : ℤ)) ∧
      (aC + (2 * r + 3) < m.heap.length ∧
        m.heap.getD (aC + (2 * r + 3)) 0 = (ρ (.inl (cw ⟨2 * r + 3, by omega⟩)) : ℤ)) ∧
      (aC + (2 * r + 4) < m.heap.length ∧
        m.heap.getD (aC + (2 * r + 4)) 0 = (ρ (.inl (cw ⟨2 * r + 4, by omega⟩)) : ℤ)) := by
    intro m hC hG
    refine ⟨readT hG (by rw [length_tblG]; unfold nW; omega) (getD_tblG ρ _),
      readT hC (by rw [length_tblC]; omega) (getD_tblC cw ρ _),
      readT hC (by rw [length_tblC]; omega) (getD_tblC cw ρ _),
      readT hC (by rw [length_tblC]; omega) (getD_tblC cw ρ _)⟩
  have t0 : ((aG : ℤ)).toNat = aG + 0 := by omega
  have t2 : ((aC : ℤ) + 2 * (r : ℤ) + 2).toNat = aC + (2 * r + 2) := by omega
  have t3 : ((aC : ℤ) + 2 * (r : ℤ) + 3).toNat = aC + (2 * r + 3) := by omega
  have t4 : ((aC : ℤ) + 2 * (r : ℤ) + 4).toNat = aC + (2 * r + 4) := by omega
  refine isTwin_of (by simp [selP, LProg.WS, Atom.WS, emit]) ?_ ?_ ?_
    (fun _ => by simp [selP, LProg.lmax, Atom.lmax, emit])
  · rintro _ m - ⟨rfl, hC, hG⟩
    obtain ⟨⟨-, g0⟩, ⟨-, g2⟩, ⟨-, g3⟩, ⟨-, g4⟩⟩ := rds m hC hG
    simp only [selP, LProg.run, ev_V, ev_L, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, t0, t2, t3, t4, g0, g2, g3, g4]
    cases k <;> simp [pkN, encC, IBC.LP.encG, selW, selHead, tailW, xW, czW, sdgW, ECirc.map, EG.map, wβ, wU,
      wSa, wSb, wT, iSa, iSb, iT]
  · rintro _ m - ⟨rfl, hC, hG⟩
    obtain ⟨⟨-, g0⟩, ⟨-, g2⟩, ⟨-, g3⟩, ⟨-, g4⟩⟩ := rds m hC hG
    simp only [selP, LProg.work, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, t0, t2, t3, t4, g0, g2, g3, g4]
    cases k <;> simp [pkN]
  · rintro Z _ m - ⟨rfl, hC, hG⟩ hB - hM hb -
    obtain ⟨⟨a0, g0⟩, ⟨a2, g2⟩, ⟨a3, g3⟩, ⟨a4, g4⟩⟩ := rds m hC hG
    have := hM.2.2.2
    have := two_le_pow (show 3 ≤ Z by omega)
    simp only [selP, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, t0, t2, t3, t4, g0, g2, g3, g4]
    cases k <;> simp [pkN, fits_emit_iff] <;> omega

end Sel


end TwinRC

end LinearQuerySynthesis
