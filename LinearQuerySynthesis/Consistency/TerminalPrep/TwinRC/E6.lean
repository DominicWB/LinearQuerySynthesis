import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E5
set_option autoImplicit false

/-!
* `zt2Tw neg`: `zt2P neg` over `[m, i]` (`m ≤ i`) writes the zero test, negated when `neg`, with a
  constant bit width (the largest wire number is computed before the loop).
* `reTw neg`: `reP neg` over `[r, aG]` writes the phase oracle of the zero test on numbered wires;
  `refl0W_twin`, `refl1W_twin`.
* `vWTw`: `vWP` over `[r, pkN k, aC, aG]` writes `vW cw k`; `vW_twin`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC Refined.CoefG

theorem skipTw {k : ℕ} (pre : List ℤ → Mem → Prop) (B : ℕ) :
    IsTwin .skip k pre (fun _ _ => []) (fun _ => 0) (fun _ => B) :=
  isTwin_of trivial (fun _ _ _ _ => by simp [LProg.run]) (fun _ _ _ _ => by simp [LProg.work])
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ => by simp [LProg.lmax])

/-! ### The zero test with a constant bit width -/

/-- The gates of the zero test, negated when `neg`. -/
def zgs (neg : Bool) (m i : ℕ) : List Gt := ztG m i ++ if neg then [Gt.not (m + 2 * i)] else []

/-- One input, over `[m, i, m + i, m + 2i, j]`. -/
def zt2B : LProg :=
  .bind .mul (L 2) (V 4) (.bind .add (V 0) (V 5) (.bind .add (V 6) (L 1) (emit [L 1, V 4, L 0, L 2, V 6, V 7])))

/-- **The zero test** `zgs neg m i`, over `[m, i]`. -/
def zt2P (neg : Bool) : LProg :=
  .bind .add (V 0) (V 1) (.bind .add (V 2) (V 1) (.seq (emit [L 0, L 1, L 0])
    (.seq (.loop (V 1) zt2B) (if neg then emit [L 1, V 3, L 0] else .skip))))

section Zt

variable (m i : ℕ)

theorem zt2BTw : IsTwin zt2B 5
    (fun ys _ => ∃ j < i, ys = [(m : ℤ), (i : ℤ), (m : ℤ) + i, (m : ℤ) + 2 * i, (j : ℤ)])
    (fun ys _ => encGtL (ztStep m (ys.getD 4 0).toNat)) (fun _ => 15) (fun _ => 3) := by
  refine isTwin_of (by simp [zt2B, LProg.WS, Atom.WS, emit]) ?_ ?_ ?_
    (fun _ => by simp [zt2B, LProg.lmax, Atom.lmax, emit])
  · rintro _ mm - ⟨j, -, rfl⟩
    simp [zt2B, LProg.run, Op.app, ztStep, encGtL, encGt]
  · rintro _ mm - ⟨j, -, rfl⟩
    simp [zt2B, LProg.work]
  · rintro Z _ mm - ⟨j, hj, rfl⟩ - hE - hb -
    have h2 := hE _ (show (m : ℤ) + 2 * i ∈ _ by simp)
    simp [zt2B, LProg.Fits, Op.app, fits_emit_iff]
    omega

theorem zt2Tw (neg : Bool) : IsTwin (zt2P neg) 2 (fun xs _ => xs = [(m : ℤ), (i : ℤ)] ∧ m ≤ i)
    (fun _ _ => encGtL (zgs neg m i)) (fun _ => 18 * (i + 1)) (fun _ => 3) := by
  set P4 : List ℤ → Mem → Prop := fun xs _ => xs = [(m : ℤ), (i : ℤ), (m : ℤ) + i, (m : ℤ) + 2 * i] with hP4
  have hL := IsTwin.loop (zt2BTw m i) (V 1) (show 1 < 4 by omega) (fun _ => i) (fun _ => 15) (pre := P4)
    (fun xs _ _ hp => by rw [hp]; simp) (fun xs _ j _ hp hj => ⟨j, hj, by rw [hp]; simp⟩)
    (fun _ _ _ _ hp _ => hp) (fun _ _ _ _ _ _ => le_refl _) (fun _ => 3) (fun _ _ _ _ _ _ => le_refl _)
  have hE := emitTw (k := 4) P4 [L 0, L 1, L 0] (by simp [Atom.WS]) 3 (by simp [lmaxL, Atom.lmax])
  have hT : IsTwin (if neg then emit [L 1, V 3, L 0] else .skip) 4 P4
      (fun _ _ => if neg then [1, (m : ℤ) + 2 * i, 0] else []) (fun _ => 6) (fun _ => 3) := by
    cases neg
    · exact (skipTw P4 3).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => by omega) (fun _ => le_refl _)
    · exact (emitTw (k := 4) P4 [L 1, V 3, L 0] (by simp [Atom.WS]) 3 (by simp [lmaxL, Atom.lmax])).mono
        (fun _ _ _ h => h) (fun xs _ _ h => by rw [h]; simp) (fun _ => le_refl _) (fun _ => le_refl _)
  have hS := hE.seq (hL.seq hT (fun _ _ _ h => h)) (fun _ _ _ h => h)
  have h2 := hS.bind .add (a := V 2) (b := V 1) (ws_V (by norm_num)) (ws_V (by norm_num))
    (pre := fun xs _ => xs = [(m : ℤ), (i : ℤ), (m : ℤ) + i] ∧ m ≤ i)
    (fun xs _ _ hp => by rw [hp.1]; simp [Op.app, hP4]; ring) (fun _ => 17 + 17 * i) (fun _ => 3)
    (fun _ _ _ _ => by simp; omega)
    (fun Z xs _ _ hp hB _ _ hb _ => ⟨by rw [hp.1]; simp [Op.app]; omega, hB⟩)
  refine (h2.bind .add (a := V 0) (b := V 1) (ws_V (by norm_num)) (ws_V (by norm_num))
    (fun xs _ _ hp => ⟨by rw [hp.1]; simp [Op.app], hp.2⟩) (fun _ => 18 * (i + 1)) (fun _ => 3)
    (fun _ _ _ _ => by omega)
    (fun Z xs _ _ hp hB _ _ hb _ => ⟨by rw [hp.1]; simp [Op.app]; omega, hB⟩)).mono (fun _ _ _ h => h) ?_
    (fun _ => le_refl _) (fun _ => le_refl _)
  rintro _ mm - ⟨rfl, -⟩
  rw [zgs, ztG_eq, encGtL, List.flatMap_append, List.flatMap_append, List.flatMap_assoc]
  simp only [List.append_assoc]
  refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) (List.flatMap_congr fun j _ => by simp [encGtL]) ?_)
  cases neg <;> simp [encGt]

end Zt

/-! ### The reflections -/

/-- The phase oracle, the addresses chosen at run time. -/
theorem phaseX (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt) (o a : ℕ) :
    IsTwin phaseG 6 (fun xs m => ∃ q : ℕ × ℕ, prePh pos N k gs o a q.1 q.2 xs m)
      (fun _ _ => encC (phaseC pos k gs o a)) (fun _ => 858 * (gs.length + 1)) (fun _ => 3) :=
  IsTwin.ex (phaseTw pos N k gs o a 0 0).ws fun q => phaseTw pos N k gs o a q.1 q.2

/-- The output wire of the zero test. -/
def oN (neg : Bool) (r : ℕ) : ℕ := if neg then r + 2 + (2 * (r + 2) + 1) else r + 2 + 2 * (r + 2)

/-- The number of its gates. -/
def lenZ (neg : Bool) (r : ℕ) : ℕ := 2 * r + 5 + if neg then 1 else 0

theorem length_zgs (neg : Bool) (r : ℕ) : (zgs neg (r + 2) (r + 2)).length = lenZ neg r := by
  cases neg <;> simp [zgs, lenZ, length_ztG] <;> ring

/-- The phase stage, over `[r, aG, r + 2, lZ, eZ, sZ]`. -/
def reB : LProg :=
  .bind .div (V 3) (L 3) (.bind .add (V 2) (V 6) (.bind .sub (V 7) (L 1) (.bind .mul (L 10) (V 0)
    (.bind .add (V 9) (L 12) (.bind .add (V 1) (V 10) (.hget (V 11) (phaseG.call 6 13 [V 2, V 1, V 5, V 6, V 8, V 12])))))))

/-- **The phase oracle of the zero test** on numbered wires, over `[r, aG]`. -/
def reP (neg : Bool) : LProg :=
  .bind .add (V 0) (L 2) (matP 3 (shiftP ((zt2P neg).call 2 3 [V 2, V 2]) 3 1) reB)

section Refl

variable {X : Type} [Fintype X] [DecidableEq X] (r : ℕ) (ρ : Wg X r → ℕ) (aG : ℕ) (neg : Bool)

theorem heapAt_tblZ {m : Mem} (h : HeapAt m aG (tblG ρ)) {N : ℕ} (hN : N ≤ nW r) :
    HeapAt m aG (tbl N (ρ ∘ ztPos)) := by
  refine ⟨by rw [length_tbl]; have := h.1; rw [length_tblG] at this; omega, fun j hj => ?_⟩
  rw [length_tbl] at hj
  rw [h.2 j (by rw [length_tblG]; omega), getD_tblG ρ (by omega), getD_tbl N _ hj, Function.comp_apply,
    ztPos_lt (by omega)]

/-- The stage precondition of `reB` (`q = (sZ, eZ)`). -/
def stR (e : List ℤ) (ys : List ℤ) (m : Mem) : Prop :=
  ∃ q : ℕ × ℕ, ys = [(r : ℤ), aG, (r : ℤ) + 2, 3 * (lenZ neg r : ℤ), (q.2 : ℤ), (q.1 : ℤ)] ++ e ∧
    HeapAt m aG (tblG ρ) ∧ HeapAt m q.1 (encGtL (zgs neg (r + 2) (r + 2)))

theorem reBTw : IsTwin reB 6 (stR r ρ aG neg [])
    (fun _ _ => encC (phaseC (ρ ∘ ztPos) (r + 2) (zgs neg (r + 2) (r + 2)) (oN neg r) (ρ wR)))
    (fun _ => 8 + 858 * (lenZ neg r + 1)) (fun _ => 16) := by
  have lG : ∀ m : Mem, HeapAt m aG (tblG ρ) → aG + (10 * r + 13) ≤ m.heap.length := fun m h => by
    have := h.1; rw [length_tblG] at this; unfold nW at this; exact this
  have hlen : (lenZ neg r : ℤ) = 2 * (r : ℤ) + 5 + if neg then 1 else 0 := by cases neg <;> simp [lenZ]
  have ho : (oN neg r : ℤ) = (r : ℤ) + 2 + lenZ neg r - 1 := by cases neg <;> simp [oN, lenZ] <;> ring
  have e6 := (phaseX (ρ ∘ ztPos) (r + 2 + lenZ neg r) (r + 2) (zgs neg (r + 2) (r + 2)) (oN neg r)
    (ρ wR)).callT (d := 13) (args := [V 2, V 1, V 5, V 6, V 8, V 12]) rfl (by simp [ws_V])
    (stR r ρ aG neg [(lenZ neg r : ℤ), ((r + 2 + lenZ neg r : ℕ) : ℤ), (oN neg r : ℤ), 10 * (r : ℤ),
      10 * (r : ℤ) + 12, (aG : ℤ) + (10 * (r : ℤ) + 12), (ρ wR : ℤ)])
    (by
      rintro ys m - ⟨q, rfl, hG, hS⟩
      refine ⟨(aG, q.1), ⟨by simp [argVals, length_zgs], heapAt_tblZ r ρ aG hG (by unfold nW lenZ; split <;> omega),
        hS, ?_, by rw [length_zgs], by unfold oN lenZ; split <;> omega⟩⟩
      cases neg
      · simpa [zgs] using ztG_WF (r + 2) (r + 2)
      · simp only [zgs, ↓reduceIte]
        refine WF_append (ztG_WF _ _) ?_
        intro j hj
        simp only [List.length_singleton, Nat.lt_one_iff] at hj
        subst hj
        simp [Gt.Reads, length_ztG])
    (fun _ => 858 * (lenZ neg r + 1)) (fun _ => 16) (fun _ _ _ _ => by rw [length_zgs])
    (fun _ _ _ _ _ hB => ⟨by omega, by simp [lit_V]⟩)
  have e5 := e6.hget (a := V 11) (ws_V (by norm_num))
    (pre := stR r ρ aG neg [(lenZ neg r : ℤ), ((r + 2 + lenZ neg r : ℕ) : ℤ), (oN neg r : ℤ), 10 * (r : ℤ),
      10 * (r : ℤ) + 12, (aG : ℤ) + (10 * (r : ℤ) + 12)])
    (by
      rintro ys m - ⟨q, rfl, hG, hS⟩
      obtain ⟨-, g⟩ := readT hG (j := 10 * r + 12) (by rw [length_tblG]; unfold nW; omega)
        (getD_tblG ρ (by unfold nW; omega))
      refine ⟨q, ?_, hG, hS⟩
      have t : ((aG : ℤ) + (10 * (r : ℤ) + 12)).toNat = aG + (10 * r + 12) := by omega
      simp only [List.cons_append, List.nil_append, ev_V, List.getD_cons_succ, List.getD_cons_zero, t, g]
      simp only [List.cons.injEq, and_true, true_and, Nat.cast_inj]
      show ρ _ = ρ wR
      congr 1)
    (fun _ => 2 + 858 * (lenZ neg r + 1)) (fun _ => 16) (fun _ _ _ _ => le_refl _)
    (fun Z ys m _ ⟨q, hys, hG, _⟩ hB _ hM _ _ => by
      have := lG m hG
      have := hM.2.2.2
      subst hys
      refine ⟨?_, hB⟩
      simp
      omega)
  have e4 := e5.bind .add (a := V 1) (b := V 10) (ws_V (by norm_num)) (ws_V (by norm_num))
    (pre := stR r ρ aG neg [(lenZ neg r : ℤ), ((r + 2 + lenZ neg r : ℕ) : ℤ), (oN neg r : ℤ), 10 * (r : ℤ),
      10 * (r : ℤ) + 12])
    (fun ys m _ ⟨q, hys, hF⟩ => ⟨q, by subst hys; simp [Op.app], hF⟩)
    (fun _ => 3 + 858 * (lenZ neg r + 1)) (fun _ => 16) (fun _ _ _ _ => by omega)
    (fun Z ys m _ ⟨q, hys, hG, _⟩ hB _ hM _ _ => by
      have := lG m hG
      have := hM.2.2.2
      subst hys
      refine ⟨?_, hB⟩
      simp [Op.app]
      omega)
  have e3 := e4.bind .add (a := V 9) (b := L 12) (ws_V (by norm_num)) ws_L
    (pre := stR r ρ aG neg [(lenZ neg r : ℤ), ((r + 2 + lenZ neg r : ℕ) : ℤ), (oN neg r : ℤ), 10 * (r : ℤ)])
    (fun ys m _ ⟨q, hys, hF⟩ => ⟨q, by subst hys; simp [Op.app], hF⟩)
    (fun _ => 4 + 858 * (lenZ neg r + 1)) (fun _ => 16) (fun _ _ _ _ => by omega)
    (fun Z ys m _ ⟨q, hys, hG, _⟩ hB _ hM _ _ => by
      have := lG m hG
      have := hM.2.2.2
      subst hys
      refine ⟨?_, hB⟩
      simp [Op.app]
      omega)
  have e2 := e3.bind .mul (a := L 10) (b := V 0) ws_L (ws_V (by norm_num))
    (pre := stR r ρ aG neg [(lenZ neg r : ℤ), ((r + 2 + lenZ neg r : ℕ) : ℤ), (oN neg r : ℤ)])
    (fun ys m _ ⟨q, hys, hF⟩ => ⟨q, by subst hys; simp [Op.app], hF⟩)
    (fun _ => 5 + 858 * (lenZ neg r + 1)) (fun _ => 16) (fun _ _ _ _ => by omega)
    (fun Z ys m _ ⟨q, hys, hG, _⟩ hB _ hM _ _ => by
      have := lG m hG
      have := hM.2.2.2
      subst hys
      refine ⟨?_, hB⟩
      simp [Op.app]
      omega)
  have e1 := e2.bind .sub (a := V 7) (b := L 1) (ws_V (by norm_num)) ws_L
    (pre := stR r ρ aG neg [(lenZ neg r : ℤ), ((r + 2 + lenZ neg r : ℕ) : ℤ)])
    (fun ys m _ ⟨q, hys, hF⟩ => ⟨q, by subst hys; simp [Op.app]; omega, hF⟩)
    (fun _ => 6 + 858 * (lenZ neg r + 1)) (fun _ => 16) (fun _ _ _ _ => by omega)
    (fun Z ys m _ ⟨q, hys, hG, _⟩ hB _ hM _ _ => by
      have := lG m hG
      have := hM.2.2.2
      subst hys
      refine ⟨?_, hB⟩
      simp [Op.app, lenZ]
      split <;> omega)
  have e0 := e1.bind .add (a := V 2) (b := V 6) (ws_V (by norm_num)) (ws_V (by norm_num))
    (pre := stR r ρ aG neg [(lenZ neg r : ℤ)])
    (fun ys m _ ⟨q, hys, hF⟩ => ⟨q, by subst hys; simp [Op.app], hF⟩)
    (fun _ => 7 + 858 * (lenZ neg r + 1)) (fun _ => 16) (fun _ _ _ _ => by omega)
    (fun Z ys m _ ⟨q, hys, hG, _⟩ hB _ hM _ _ => by
      have := lG m hG
      have := hM.2.2.2
      subst hys
      refine ⟨?_, hB⟩
      simp [Op.app, lenZ]
      split <;> omega)
  exact e0.bind .div (a := V 3) (b := L 3) (ws_V (by norm_num)) ws_L (pre := stR r ρ aG neg [])
    (fun ys m _ ⟨q, hys, hF⟩ => ⟨q, by subst hys; simp [Op.app], hF⟩)
    (fun _ => 8 + 858 * (lenZ neg r + 1)) (fun _ => 16) (fun _ _ _ _ => by omega)
    (fun Z ys m _ ⟨q, hys, hG, _⟩ hB hE _ _ _ => by
      have := hE _ (show 3 * (lenZ neg r : ℤ) ∈ ys by subst hys; simp)
      subst hys
      refine ⟨?_, hB⟩
      simp [Op.app]
      omega)

end Refl

end TwinRC

end LinearQuerySynthesis
