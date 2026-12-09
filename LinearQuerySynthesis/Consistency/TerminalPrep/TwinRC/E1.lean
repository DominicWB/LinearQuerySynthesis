import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.D
set_option autoImplicit false

/-!
* `ztTw`: `ztP` over `[m, i]` writes `encGtL (ztG m i)`.
* `hWTw`: `hWP` over `[r, aG]` writes the Hadamard layer `hW` on numbered wires.
* `onWsTw`: `onWsP` over `[k, aT, aW, |w|]` writes `onWs (fun _ => w)` on numbered wires.
* `selTw`: `selP` over `[r, pkN k, aC, aG]` writes `selW cw k` on numbered wires.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC Refined.CoefG

/-! ### Tools -/

theorem emitTw {k : ℕ} (pre : List ℤ → Mem → Prop) (as : List Atom) (hws : ∀ a ∈ as, a.WS k) (B : ℕ)
    (hB : lmaxL as ≤ B) :
    IsTwin (emit as) k pre (fun xs _ => as.map (Atom.ev xs)) (fun _ => 2 * as.length) (fun _ => B) :=
  isTwin_of (ws_emit as hws) (fun xs m _ _ => by simp) (fun _ _ _ _ => by simp)
    (fun Z xs m _ _ _ _ _ hb _ => by rw [fits_emit_iff]; omega) (fun _ => by rw [lmax_emit]; exact hB)

theorem flatMap_ofFn {α β : Type*} {n : ℕ} (f : Fin n → α) (g : α → List β) :
    (List.ofFn f).flatMap g = (List.range n).flatMap fun i => if h : i < n then g (f ⟨i, h⟩) else [] := by
  rw [List.ofFn_eq_map, List.flatMap_map, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  simp [i.2]

theorem length_tblG {X : Type} {r : ℕ} (ρ : Wg X r → ℕ) : (tblG ρ).length = nW r := by simp [tblG, encL]

theorem getD_tblG {X : Type} {r : ℕ} (ρ : Wg X r → ℕ) {j : ℕ} (hj : j < nW r) :
    (tblG ρ).getD j 0 = (ρ (.inr ⟨j, hj⟩) : ℤ) := by
  simp [tblG, encL, List.getD_eq_getElem?_getD, hj]

theorem length_tblC {X : Type} {r : ℕ} (cw : Fin (2 * r + 5) ↪ X) (ρ : Wg X r → ℕ) :
    (tblC cw ρ).length = 2 * r + 5 := by simp [tblC, encL]

theorem getD_tblC {X : Type} {r : ℕ} (cw : Fin (2 * r + 5) ↪ X) (ρ : Wg X r → ℕ) {j : ℕ}
    (hj : j < 2 * r + 5) : (tblC cw ρ).getD j 0 = (ρ (.inl (cw ⟨j, hj⟩)) : ℤ) := by
  simp only [tblC, encL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn, hj, dite_true,
    Option.map_some, Option.getD_some]

/-- A read of a heap-held table. -/
theorem readT {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) {j : ℕ} (hj : j < l.length) {v : ℤ}
    (hv : l.getD j 0 = v) : a + j < m.heap.length ∧ m.heap.getD (a + j) 0 = v := by
  have := HeapAt.read h hj
  exact ⟨this.1, this.2.trans hv⟩


/-! ### The zero test -/

/-- The gates of input `j` of the zero test. -/
def ztStep (m j : ℕ) : List Gt := [Gt.not j, Gt.and (m + 2 * j) (m + 2 * j + 1)]

theorem ztG_eq (m : ℕ) : ∀ i, ztG m i = [Gt.const 1] ++ (List.range i).flatMap (ztStep m)
  | 0 => rfl
  | i + 1 => by
    rw [ztG, ztG_eq m i, List.range_succ, List.flatMap_append, List.append_assoc]
    simp [ztStep]


/-! ### The Hadamard layer -/

/-- One Hadamard, over `[r, aG, r + 1, i]`. -/
def hWB : LProg := .bind .add (V 1) (V 3) (.hget (V 4) (emit (tH (V 5))))

/-- **The uniform preparation** `hW` on numbered wires, over `[r, aG]`. -/
def hWP : LProg := .bind .add (V 0) (L 1) (.loop (V 2) hWB)

section HW

variable {X : Type} [Fintype X] [DecidableEq X] (r : ℕ) (ρ : Wg X r → ℕ) (aG : ℕ)

omit [Fintype X] [DecidableEq X] in
theorem hWBTw : IsTwin hWB 4
    (fun ys m => ∃ i < r + 1, ys = [(r : ℤ), (aG : ℤ), ((r : ℤ) + 1), (i : ℤ)] ∧ HeapAt m aG (tblG ρ))
    (fun ys _ => [0, (tblG ρ).getD (ys.getD 3 0).toNat 0, 0]) (fun _ => 9) (fun _ => 3) := by
  have rd : ∀ (m : Mem) (i : ℕ), i < r + 1 → HeapAt m aG (tblG ρ) →
      aG + i < m.heap.length ∧ m.heap.getD (aG + i) 0 = (tblG ρ).getD i 0 := fun m i hi h =>
    readT h (by rw [length_tblG]; unfold nW; omega) rfl
  refine isTwin_of (by simp [hWB, LProg.WS, Atom.WS, emit, tH]) ?_ ?_ ?_
    (fun _ => by simp [hWB, LProg.lmax, Atom.lmax, emit, tH])
  · rintro _ m - ⟨i, hi, rfl, h⟩
    have t : ((aG : ℤ) + (i : ℤ)).toNat = aG + i := by omega
    simp only [hWB, LProg.run, ev_V, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, t, (rd m i hi h).2]
    simp [tH]
  · rintro _ m - ⟨i, hi, rfl, h⟩
    simp [hWB, LProg.work, tH]
  · rintro Z _ m - ⟨i, hi, rfl, h⟩ - - hM hb -
    have t : ((aG : ℤ) + (i : ℤ)).toNat = aG + i := by omega
    have := (rd m i hi h).1
    have := hM.2.2.2
    simp [hWB, LProg.Fits, Op.app, t, fits_emit_iff, tH]
    omega

omit [Fintype X] [DecidableEq X] in
theorem encC_hW : encC (ECirc.map ρ (hW (X := X) (r := r))) =
    (List.range (r + 1)).flatMap fun i => [0, (tblG ρ).getD i 0, 0] := by
  rw [Refined.CoefG.hW, hLayer, ECirc.map, List.map_map, List.map_ofFn, encC, flatMap_ofFn]
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  simp only [hi, dite_true]
  rw [getD_tblG ρ (by unfold nW; omega)]
  rfl

omit [Fintype X] [DecidableEq X] in
theorem hWTw : IsTwin hWP 2 (fun xs m => xs = [(r : ℤ), (aG : ℤ)] ∧ HeapAt m aG (tblG ρ))
    (fun _ _ => encC (ECirc.map ρ (hW (X := X) (r := r)))) (fun _ => 14 * (r + 1)) (fun _ => 3) := by
  have hL := IsTwin.loop (hWBTw r ρ aG) (V 2) (show 2 < 3 by omega) (fun _ => r + 1) (fun _ => 9)
    (pre := fun xs m => xs = [(r : ℤ), (aG : ℤ), (r : ℤ) + 1] ∧ HeapAt m aG (tblG ρ))
    (fun xs _ _ hp => by rw [hp.1]; simp) (fun xs _ i _ hp hi => ⟨i, hi, by rw [hp.1]; simp, hp.2⟩)
    (fun _ _ _ _ hp _ => ⟨hp.1, HeapAt.run hp.2 _ _⟩) (fun _ _ _ _ _ _ => le_refl _) (fun _ => 3)
    (fun _ _ _ _ _ _ => le_refl _)
  refine (hL.bind .add (ws_V (by norm_num)) ws_L (fun xs m _ hp => ⟨by rw [hp.1]; simp [Op.app], hp.2⟩)
    (fun _ => 14 * (r + 1)) (fun _ => 3) (fun _ _ _ _ => by omega) ?_).mono (fun _ _ _ h => h) ?_
    (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro Z _ m - ⟨rfl, h⟩ hB - hM hb -
    refine ⟨?_, hB⟩
    have := h.1
    rw [length_tblG] at this
    have := hM.2.2.2
    simp [Op.app]
    unfold nW at *
    omega
  · rintro _ m - ⟨rfl, -⟩
    rw [encC_hW]
    simp [Op.app]

end HW

/-! ### A one-qubit word on every wire -/

/-- The number of a one-qubit gate as an output template. -/
def ogE (g : OG) (t : ℤ) : List ℤ := [encOG g, t, 0]

/-- One gate of the word, over `[k, aT, aW, wl, j, aT + j, t, i]`. -/
def owB : LProg :=
  .bind .add (V 2) (V 7) (.hget (V 8) (.ite (V 9)
    (.bind .sub (V 9) (L 1) (.ite (V 10) (emit (tTd (V 6))) (emit (tT (V 6))))) (emit (tH (V 6)))))

/-- One wire, over `[k, aT, aW, wl, j]`. -/
def owW : LProg := .bind .add (V 1) (V 4) (.hget (V 5) (.loop (V 3) owB))

/-- **A one-qubit word on every wire**, over `[k, aT, aW, wl]`. -/
def onWsP : LProg := .loop (V 0) owW

section OnWs

variable (k : ℕ) (w : List OG) (ρ : Fin k → ℕ) (aT aW : ℕ)


theorem owBTw (j t : ℕ) : IsTwin owB 8
    (fun ys m => ∃ i < w.length, ys = [(k : ℤ), (aT : ℤ), (aW : ℤ), (w.length : ℤ), (j : ℤ), (aT : ℤ) + j,
      (t : ℤ), (i : ℤ)] ∧ HeapAt m aW (encOGL w))
    (fun ys _ => ogE (w.getD (ys.getD 7 0).toNat .H) t) (fun _ => 12) (fun _ => 3) := by
  have rd : ∀ (m : Mem) (i : ℕ), i < w.length → HeapAt m aW (encOGL w) →
      aW + i < m.heap.length ∧ m.heap.getD (aW + i) 0 = encOG (w.getD i .H) := fun m i hi h =>
    readT h (by simp [encOGL, hi]) (by simp [encOGL, List.getD_eq_getElem?_getD, hi])
  refine isTwin_of (by simp [owB, LProg.WS, Atom.WS, emit, tH, tT, tTd]) ?_ ?_ ?_
    (fun _ => by simp [owB, LProg.lmax, Atom.lmax, emit, tH, tT, tTd])
  · rintro _ m - ⟨i, hi, rfl, h⟩
    have tt : ((aW : ℤ) + (i : ℤ)).toNat = aW + i := by omega
    have r2 := (rd m i hi h).2
    simp only [owB, LProg.run, ev_V, ev_L, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, tt, r2, Int.toNat_natCast]
    generalize w.getD i .H = g
    cases g <;> simp [encOG, ogE, tH, tT, tTd]
  · rintro _ m - ⟨i, hi, rfl, h⟩
    have tt : ((aW : ℤ) + (i : ℤ)).toNat = aW + i := by omega
    have r2 := (rd m i hi h).2
    simp only [owB, LProg.work, ev_V, ev_L, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, tt, r2]
    generalize w.getD i .H = g
    cases g <;> simp [encOG, tH, tT, tTd]
  · rintro Z _ m - ⟨i, hi, rfl, h⟩ hB - hM hb -
    have tt : ((aW : ℤ) + (i : ℤ)).toNat = aW + i := by omega
    have := (rd m i hi h).1
    have := hM.2.2.2
    have := two_le_pow hB
    have r2 := (rd m i hi h).2
    simp only [owB, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, tt, r2]
    generalize w.getD i .H = g
    cases g <;> simp [encOG, fits_emit_iff, tH, tT, tTd] <;> omega

theorem owWTw : IsTwin owW 5
    (fun ys m => ∃ j < k, ys = [(k : ℤ), (aT : ℤ), (aW : ℤ), (w.length : ℤ), (j : ℤ)] ∧
      HeapAt m aT (encL (List.ofFn ρ)) ∧ HeapAt m aW (encOGL w))
    (fun ys _ => (List.range w.length).flatMap fun i =>
      ogE (w.getD i .H) ((encL (List.ofFn ρ)).getD (ys.getD 4 0).toNat 0)) (fun _ => 14 * (w.length + 1))
    (fun _ => 3) := by
  have rd : ∀ (m : Mem) (j : ℕ), j < k → HeapAt m aT (encL (List.ofFn ρ)) →
      aT + j < m.heap.length ∧ m.heap.getD (aT + j) 0 = (encL (List.ofFn ρ)).getD j 0 := fun m j hj h =>
    readT h (by simp [encL, hj]) rfl
  have hv : ∀ j, j < k → ∃ t : ℕ, (encL (List.ofFn ρ)).getD j 0 = (t : ℤ) := fun j hj =>
    ⟨ρ ⟨j, hj⟩, by simp [encL, List.getD_eq_getElem?_getD, hj]⟩
  -- the loop over the word, for a fixed wire number `t`
  have hL : ∀ (j t : ℕ), IsTwin (.loop (V 3) owB) 7
      (fun ys m => ys = [(k : ℤ), (aT : ℤ), (aW : ℤ), (w.length : ℤ), (j : ℤ), (aT : ℤ) + j, (t : ℤ)] ∧
        HeapAt m aW (encOGL w))
      (fun _ _ => (List.range w.length).flatMap fun i => ogE (w.getD i .H) t)
      (fun _ => 2 + w.length * 14) (fun _ => 3) := fun j t =>
    (IsTwin.loop (owBTw k w aT aW j t) (V 3) (show 3 < 7 by omega) (fun _ => w.length) (fun _ => 12)
      (fun xs _ _ hp => by rw [hp.1]; simp) (fun xs _ i _ hp hi => ⟨i, hi, by rw [hp.1]; simp, hp.2⟩)
      (fun _ _ _ _ hp _ => ⟨hp.1, HeapAt.run hp.2 _ _⟩) (fun _ _ _ _ _ _ => le_refl _) (fun _ => 3)
      (fun _ _ _ _ _ _ => le_refl _)).mono (fun _ _ _ h => h) (fun xs _ _ hp => by
        apply List.flatMap_congr; intro i _; rw [hp.1]; simp) (fun _ => le_refl _) (fun _ => le_refl _)
  refine isTwin_of (by simp [owW, owB, LProg.WS, Atom.WS, emit, tH, tT, tTd]) ?_ ?_ ?_
    (fun _ => by simp [owW, owB, LProg.lmax, Atom.lmax, emit, tH, tT, tTd])
  · rintro _ m - ⟨j, hj, rfl, hT, hW⟩
    obtain ⟨t, ht⟩ := hv j hj
    have tt : ((aT : ℤ) + (j : ℤ)).toNat = aT + j := by omega
    have e := (hL j t).run [(k : ℤ), aT, aW, w.length, j, (aT : ℤ) + j, t] m rfl ⟨rfl, hW⟩
    simp only [owW, LProg.run, ev_V, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, tt, (rd m j hj hT).2, ht] at e ⊢
    rw [e]
    simp only [Int.toNat_natCast, ht]
  · rintro _ m - ⟨j, hj, rfl, hT, hW⟩
    obtain ⟨t, ht⟩ := hv j hj
    have tt : ((aT : ℤ) + (j : ℤ)).toNat = aT + j := by omega
    have e := (hL j t).work [(k : ℤ), aT, aW, w.length, j, (aT : ℤ) + j, t] m rfl ⟨rfl, hW⟩
    simp only [owW, LProg.work, ev_V, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, tt, (rd m j hj hT).2, ht] at e ⊢
    omega
  · rintro Z _ m - ⟨j, hj, rfl, hT, hW⟩ hB hE hM hb hh
    obtain ⟨t, ht⟩ := hv j hj
    have tt : ((aT : ℤ) + (j : ℤ)).toNat = aT + j := by omega
    have r1 := (rd m j hj hT).1
    have hl := hM.2.2.2
    have hti : (t : ℤ).natAbs < 2 ^ Z := by
      rw [← ht, ← (rd m j hj hT).2]; exact getD_lt_of hM.2.1 _
    have F := ((hL j t).fits Z [(k : ℤ), aT, aW, w.length, j, (aT : ℤ) + j, t] m rfl ⟨rfl, hW⟩ hB
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hE _ (by simp)
        · exact hE _ (by simp)
        · exact hE _ (by simp)
        · exact hE _ (by simp)
        · exact hE _ (by simp)
        · show ((aT : ℤ) + (j : ℤ)).natAbs < 2 ^ Z
          omega
        · exact hti)
      hM (by omega) (by omega)).1
    simp only [owW, LProg.Fits, ev_V, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, tt, (rd m j hj hT).2, ht]
    refine ⟨by omega, by omega, F⟩

theorem encC_onWs : encC (ECirc.map ρ (onWs fun _ : Fin k => w)) =
    (List.range k).flatMap fun j => (List.range w.length).flatMap fun i =>
      ogE (w.getD i .H) ((encL (List.ofFn ρ)).getD j 0) := by
  rw [onWs, ECirc.map, encC, List.map_flatMap, List.flatMap_assoc,
    ← List.map_coe_finRange_eq_range (n := k), List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  have hj : (encL (List.ofFn ρ)).getD j 0 = (ρ j : ℤ) := by
    simp only [encL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn, j.2, dite_true,
      Option.map_some, Option.getD_some]
  rw [hj, onW, List.map_map, List.flatMap_map,
    ← flatMap_range_getD (fun a => IBC.LP.encG ((EG.map ρ ∘ OG.toEG j) a)) OG.H w]
  apply List.flatMap_congr
  intro i _
  generalize w.getD i .H = g
  cases g <;> rfl

end OnWs

end TwinRC

end LinearQuerySynthesis
