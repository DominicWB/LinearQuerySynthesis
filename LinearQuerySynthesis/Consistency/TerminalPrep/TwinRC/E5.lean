import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E4
set_option autoImplicit false

/-!
`flP` over `[r, aC, aG]`: materialise `encGtL (cmpG r)` and the table `tbl (12r + 14) (ρ ∘ cmpPos cw)`
on the heap (`IsTwin.mat`), then one Bennett block (`phB`) into the failure bit `ρ wF`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC Refined.CoefG

/-- **One Bennett block, the addresses chosen at run time.** -/
theorem phBX (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt) (o a : ℕ) :
    IsTwin phB 6 (fun xs m => ∃ q : ℕ × ℕ, prePh pos N k gs o a q.1 q.2 xs m)
      (fun _ _ => encC (RCirc.lower (bennett pos k gs [(o, a)]))) (fun _ => 417 * (gs.length + 1))
      (fun _ => 3) :=
  IsTwin.ex (phBTw pos N k gs o a 0 0).ws fun q => phBTw pos N k gs o a q.1 q.2

/-- The last stage of the comparison, over `[r, aC, aG, lG, eG, sG, lP, eP, sP]`. -/
def fb2 : LProg :=
  .bind .div (V 3) (L 3) (.bind .sub (V 6) (V 9) (.bind .sub (V 6) (L 1) (.bind .add (V 2) (V 0)
    (.bind .add (V 12) (L 1) (.hget (V 13) (phB.call 6 15 [V 10, V 8, V 5, V 9, V 11, V 14]))))))

/-- The middle stage: the position table, then `fb2`. -/
def fb1 : LProg := matP 6 (shiftP (posP.call 3 6 [V 0, V 1, V 2]) 6 1) fb2

/-- **The comparison** `flipC cw` on numbered wires, over `[r, aC, aG]`. -/
def flP : LProg := matP 3 (shiftP (cmpP.call 1 3 [V 0]) 3 1) fb1

section Flip

variable {X : Type} [Fintype X] [DecidableEq X] (r : ℕ) (cw : Fin (2 * r + 5) ↪ X) (ρ : Wg X r → ℕ)
  (aC aG : ℕ)

/-- The heap facts of the last stage (`q = (sG, eG, sP, eP)`). -/
def facts (q : ℕ × ℕ × ℕ × ℕ) (m : Mem) : Prop :=
  HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ) ∧ HeapAt m q.1 (encGtL (cmpG r)) ∧
    HeapAt m q.2.2.1 (tbl (12 * r + 14) (ρ ∘ cmpPos cw))

/-- The parameters of the last stage. -/
def base (q : ℕ × ℕ × ℕ × ℕ) : List ℤ :=
  [(r : ℤ), aC, aG, 27 * (r : ℤ) + 33, (q.2.1 : ℤ), (q.1 : ℤ), 12 * (r : ℤ) + 14, (q.2.2.2 : ℤ), (q.2.2.1 : ℤ)]

/-- The precondition of stage `e` (the values computed so far). -/
def stg (e : List ℤ) (ys : List ℤ) (m : Mem) : Prop :=
  ∃ q, ys = base r aC aG q ++ e ∧ facts r cw ρ aC aG q m

omit [Fintype X] [DecidableEq X] in
theorem fb2Tw : IsTwin fb2 9 (stg r cw ρ aC aG [])
    (fun _ _ => encC (RCirc.lower (bennett (ρ ∘ cmpPos cw) (3 * r + 3) (cmpG r) [(12 * r + 13, ρ wF)])))
    (fun _ => 7 + 417 * (9 * r + 12)) (fun _ => 16) := by
  have lG : ∀ m : Mem, HeapAt m aG (tblG ρ) → aG + (10 * r + 13) ≤ m.heap.length := fun m h => by
    have := h.1; rw [length_tblG] at this; unfold nW at this; exact this
  have e6 := (phBX (ρ ∘ cmpPos cw) (12 * r + 14) (3 * r + 3) (cmpG r) (12 * r + 13) (ρ wF)).callT (d := 15)
    (args := [V 10, V 8, V 5, V 9, V 11, V 14]) rfl (by simp [ws_V])
    (stg r cw ρ aC aG [((9 * r + 11 : ℕ) : ℤ), ((3 * r + 3 : ℕ) : ℤ), ((12 * r + 13 : ℕ) : ℤ),
      ((aG + r : ℕ) : ℤ), ((aG + r + 1 : ℕ) : ℤ), (ρ wF : ℤ)])
    (by
      rintro ys m - ⟨q, rfl, hC, hG, hS, hP⟩
      refine ⟨(q.2.2.1, q.1), ⟨by simp [argVals, base, length_cmpG], hP, hS, ?_, ?_, ?_⟩⟩
      · simpa [kC] using cmpG_WF r
      · rw [length_cmpG]; omega
      · omega)
    (fun _ => 417 * (9 * r + 12)) (fun _ => 16) (fun _ _ _ _ => by rw [length_cmpG])
    (fun _ _ _ _ _ hB => ⟨by omega, by simp [lit_V]⟩)
  have e5 := e6.hget (a := V 13) (ws_V (by norm_num))
    (pre := stg r cw ρ aC aG [((9 * r + 11 : ℕ) : ℤ), ((3 * r + 3 : ℕ) : ℤ), ((12 * r + 13 : ℕ) : ℤ),
      ((aG + r : ℕ) : ℤ), ((aG + r + 1 : ℕ) : ℤ)])
    (by
      rintro ys m - ⟨q, rfl, hF⟩
      obtain ⟨-, g⟩ := readT hF.2.1 (j := r + 1) (by rw [length_tblG]; unfold nW; omega)
        (getD_tblG ρ (by unfold nW; omega))
      refine ⟨q, ?_, hF⟩
      simp only [base, List.cons_append, List.nil_append, ev_V, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast, Nat.add_assoc, g]
      rfl)
    (fun _ => 2 + 417 * (9 * r + 12)) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (fun Z ys m _ ⟨q, hys, hF⟩ hB _ hM _ _ => by
      have := lG m hF.2.1
      have := hM.2.2.2
      subst hys
      refine ⟨?_, hB⟩
      simp [base]
      omega)
  have e4 := e5.bind .add (a := V 12) (b := L 1) (ws_V (by norm_num)) ws_L
    (pre := stg r cw ρ aC aG [((9 * r + 11 : ℕ) : ℤ), ((3 * r + 3 : ℕ) : ℤ), ((12 * r + 13 : ℕ) : ℤ),
      ((aG + r : ℕ) : ℤ)])
    (fun ys m _ ⟨q, hys, hF⟩ => ⟨q, by subst hys; simp [base, Op.app], hF⟩)
    (fun _ => 3 + 417 * (9 * r + 12)) (fun _ => 16) (fun _ _ _ _ => by omega)
    (fun Z ys m _ ⟨q, hys, hF⟩ hB _ hM _ _ => by
      have := lG m hF.2.1
      have := hM.2.2.2
      subst hys
      refine ⟨?_, hB⟩
      simp [base, Op.app]
      omega)
  have e3 := e4.bind .add (a := V 2) (b := V 0) (ws_V (by norm_num)) (ws_V (by norm_num))
    (pre := stg r cw ρ aC aG [((9 * r + 11 : ℕ) : ℤ), ((3 * r + 3 : ℕ) : ℤ), ((12 * r + 13 : ℕ) : ℤ)])
    (fun ys m _ ⟨q, hys, hF⟩ => ⟨q, by subst hys; simp [base, Op.app], hF⟩)
    (fun _ => 4 + 417 * (9 * r + 12)) (fun _ => 16) (fun _ _ _ _ => by omega)
    (fun Z ys m _ ⟨q, hys, hF⟩ hB _ hM _ _ => by
      have := lG m hF.2.1
      have := hM.2.2.2
      subst hys
      refine ⟨?_, hB⟩
      simp [base, Op.app]
      omega)
  have e2 := e3.bind .sub (a := V 6) (b := L 1) (ws_V (by norm_num)) ws_L
    (pre := stg r cw ρ aC aG [((9 * r + 11 : ℕ) : ℤ), ((3 * r + 3 : ℕ) : ℤ)])
    (fun ys m _ ⟨q, hys, hF⟩ => ⟨q, by subst hys; simp [base, Op.app]; omega, hF⟩)
    (fun _ => 5 + 417 * (9 * r + 12)) (fun _ => 16) (fun _ _ _ _ => by omega)
    (fun Z ys m _ ⟨q, hys, hF⟩ hB hE _ _ _ => by
      have := hE _ (show 12 * (r : ℤ) + 14 ∈ ys by subst hys; simp [base])
      subst hys
      refine ⟨?_, hB⟩
      simp [base, Op.app]
      omega)
  have e1 := e2.bind .sub (a := V 6) (b := V 9) (ws_V (by norm_num)) (ws_V (by norm_num))
    (pre := stg r cw ρ aC aG [((9 * r + 11 : ℕ) : ℤ)])
    (fun ys m _ ⟨q, hys, hF⟩ => ⟨q, by subst hys; simp [base, Op.app]; omega, hF⟩)
    (fun _ => 6 + 417 * (9 * r + 12)) (fun _ => 16) (fun _ _ _ _ => by omega)
    (fun Z ys m _ ⟨q, hys, hF⟩ hB hE _ _ _ => by
      have := hE _ (show 12 * (r : ℤ) + 14 ∈ ys by subst hys; simp [base])
      subst hys
      refine ⟨?_, hB⟩
      simp [base, Op.app]
      omega)
  exact e1.bind .div (a := V 3) (b := L 3) (ws_V (by norm_num)) ws_L (pre := stg r cw ρ aC aG [])
    (fun ys m _ ⟨q, hys, hF⟩ => ⟨q, by subst hys; simp [base, Op.app]; omega, hF⟩)
    (fun _ => 7 + 417 * (9 * r + 12)) (fun _ => 16) (fun _ _ _ _ => by omega)
    (fun Z ys m _ ⟨q, hys, hF⟩ hB hE _ _ _ => by
      have := hE _ (show 27 * (r : ℤ) + 33 ∈ ys by subst hys; simp [base])
      subst hys
      refine ⟨?_, hB⟩
      simp [base, Op.app]
      omega)

theorem fb1Tw : IsTwin fb1 6
    (fun ys m => ∃ q : ℕ × ℕ, ys = [(r : ℤ), aC, aG, 27 * (r : ℤ) + 33, (q.2 : ℤ), (q.1 : ℤ)] ∧
      HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ) ∧ HeapAt m q.1 (encGtL (cmpG r)))
    (fun _ _ => encC (RCirc.lower (bennett (ρ ∘ cmpPos cw) (3 * r + 3) (cmpG r) [(12 * r + 13, ρ wF)])))
    (fun _ => 5500 * (r + 1)) (fun _ => 16) := by
  have hT := (posTw r cw ρ aC aG).callT (d := 6) (args := [V 0, V 1, V 2]) rfl (by simp [ws_V])
    (fun ys m => ∃ q : ℕ × ℕ, ys = [(r : ℤ), aC, aG, 27 * (r : ℤ) + 33, (q.2 : ℤ), (q.1 : ℤ)] ∧
      HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ) ∧ HeapAt m q.1 (encGtL (cmpG r)))
    (by rintro ys m - ⟨q, rfl, hC, hG, -⟩; exact ⟨by simp [argVals], hC, hG⟩)
    (fun _ => 340 * (r + 1)) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨by omega, by simp [lit_V]⟩)
  refine IsTwin.mat hT (fb2Tw r cw ρ aC aG) ?_ _ _ ?_ (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)
  · rintro xs m - ⟨q, rfl, hC, hG, hS⟩
    refine ⟨(q.1, q.2, ((posP.call 3 6 [V 0, V 1, V 2]).run [(r : ℤ), aC, aG, 27 * (r : ℤ) + 33, q.2, q.1]
      m).heap.length, ((posP.call 3 6 [V 0, V 1, V 2]).run [(r : ℤ), aC, aG, 27 * (r : ℤ) + 33, q.2, q.1]
      m).heap.length + (12 * r + 14)), ?_, heapAt_matOld hC _, heapAt_matOld hG _, heapAt_matOld hS _,
      heapAt_matNew _ _ _⟩
    simp [base, matEnv, length_tbl]
  · rintro xs m - -
    rw [length_tbl]
    ring_nf
    omega

theorem flTw : IsTwin flP 3
    (fun xs m => xs = [(r : ℤ), aC, aG] ∧ HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ))
    (fun _ _ => encC (RCirc.lower (bennett (ρ ∘ cmpPos cw) (3 * r + 3) (cmpG r) [(12 * r + 13, ρ wF)])))
    (fun _ => 5900 * (r + 1)) (fun _ => 16) := by
  have hT := (cmpTw r).callT (d := 3) (args := [V 0]) rfl (by simp [ws_V])
    (fun xs m => xs = [(r : ℤ), aC, aG] ∧ HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ))
    (by rintro ys m - ⟨rfl, -⟩; simp [argVals])
    (fun _ => 108 * (r + 1)) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ _ hB => ⟨hB, by simp [lit_V]⟩)
  refine IsTwin.mat hT (fb1Tw r cw ρ aC aG) ?_ _ _ ?_ (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)
  · rintro xs m - ⟨rfl, hC, hG⟩
    refine ⟨(((cmpP.call 1 3 [V 0]).run [(r : ℤ), aC, aG] m).heap.length,
      ((cmpP.call 1 3 [V 0]).run [(r : ℤ), aC, aG] m).heap.length + 3 * (9 * r + 11)), ?_,
      heapAt_matOld hC _, heapAt_matOld hG _, heapAt_matNew _ _ _⟩
    simp [matEnv, length_encGtL, length_cmpG]
    omega
  · rintro xs m - -
    rw [length_encGtL, length_cmpG]
    ring_nf
    omega


end Flip


end TwinRC

end LinearQuerySynthesis
