import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircM
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E2
set_option autoImplicit false

/-!
* Closed forms of `muxW`, `muxOut`, `notW`, `addW` on consecutive wires; `cmpG_eq`, `cmpOut_eq`.
* `cmpTw`: `cmpP` over `[r]` writes `encGtL (cmpG r)`, work `108 (r + 1)`, width `5`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC Refined.CoefG

/-! ### Closed forms -/

theorem muxW_range' : ∀ (n k c s t : ℕ), muxW k c (List.range' s n) (List.range' t n) =
    (List.range n).flatMap fun i => [Gt.xor (s + i) (t + i), Gt.and c (k + 3 * i), Gt.xor (t + i) (k + 3 * i + 1)]
  | 0, _, _, _, _ => rfl
  | n + 1, k, c, s, t => by
    rw [List.range'_succ, List.range'_succ, muxW, muxW_range' n (k + 3) c (s + 1) (t + 1),
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.add_zero, Nat.mul_zero]
    congr 1
    apply List.flatMap_congr
    intro i _
    simp only [List.cons.injEq, Gt.xor.injEq, Gt.and.injEq, and_true, true_and]
    omega

theorem muxOut_range' : ∀ (n k s t : ℕ), muxOut k (List.range' s n) (List.range' t n) =
    (List.range n).map fun i => k + 3 * i + 2
  | 0, _, _, _ => rfl
  | n + 1, k, s, t => by
    rw [List.range'_succ, List.range'_succ, muxOut, muxOut_range' n (k + 3) (s + 1) (t + 1),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.mul_zero, Nat.add_zero, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    omega

theorem notW_eq : ∀ (k : ℕ) (l : List ℕ), notW k l = l.map Gt.not := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinLX.TW9.notW_eq, *]

theorem addW_range' : ∀ (as : List ℕ) (k b : ℕ), 1 ≤ k →
    addW k as (List.range' b as.length) (k - 1) =
      (List.range as.length).flatMap fun i => fullAdd (k + 5 * i) (as.getD i 0) (b + i) (k + 5 * i - 1)
  | [], _, _, _ => rfl
  | a :: as, k, b, hk => by
    rw [List.length_cons, List.range'_succ, addW, show k + 4 = k + 5 - 1 by omega,
      addW_range' as (k + 5) (b + 1) (by omega), List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero]
    congr 1
    apply List.flatMap_congr
    intro i _
    rw [List.getD_cons_succ]
    congr 1 <;> omega

/-- The `i`-th input of the sum: `u` bit `i` (wire `i + 1`), and the zero top bit (wire `3r + 3`). -/
def uE (r i : ℕ) : ℕ := if i < r then i + 1 else 3 * r + 3

theorem getD_uIn_ext {r i : ℕ} (hi : i < r + 1) : (uIn r ++ [kC r]).getD i 0 = uE r i := by
  unfold uE
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simp [uIn, h]), uIn, List.getD_eq_getElem?_getD, List.getElem?_range' h]
    simp only [Option.getD_some]
    omega
  · rw [List.getD_append_right _ _ _ _ (by simp [uIn]; omega)]
    simp only [uIn, List.length_range', show i - r = 0 by omega, List.getD_cons_zero, kC]

/-- The multiplexer of bit `i`. -/
def muxS (r i : ℕ) : List Gt :=
  [Gt.xor (2 * r + 2 + i) (r + 1 + i), Gt.and 0 (3 * r + 4 + 3 * i), Gt.xor (r + 1 + i) (3 * r + 5 + 3 * i)]

/-- The full adder of bit `i`. -/
def addS (r i : ℕ) : List Gt := fullAdd (7 * r + 9 + 5 * i) (uE r i) (6 * r + 7 + i) (7 * r + 8 + 5 * i)

/-- **The comparator, closed form.** -/
theorem cmpG_eq (r : ℕ) : cmpG r = [Gt.const 0] ++ (List.range (r + 1)).flatMap (muxS r) ++
    (List.range (r + 1)).map (fun i => Gt.not (3 * r + 6 + 3 * i)) ++ [Gt.const 1] ++
    (List.range (r + 1)).flatMap (addS r) := by
  have hl : (uIn r ++ [kC r]).length = r + 1 := length_uIn_ext r
  have ha := addW_range' (uIn r ++ [kC r]) (kL r + (r + 1) + 1) (kL r) (by omega)
  rw [hl, show kL r + (r + 1) + 1 - 1 = kL r + (r + 1) by omega] at ha
  rw [cmpG, leW, length_thrW, ha, thrW, bIn, aIn, muxW_range', muxOut_range', notW_eq, List.map_map]
  simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq, true_and]
  congr 1
  · apply List.flatMap_congr
    intro i _
    simp only [muxS, kM, kC, List.cons.injEq, Gt.xor.injEq, and_true, true_and]
    omega
  · congr 1
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, Gt.not.injEq, kM, kC]
      omega
    · congr 1
      apply List.flatMap_congr
      intro i hi
      rw [List.mem_range] at hi
      rw [getD_uIn_ext hi, addS]
      simp only [kL, kM, kC]
      congr 1 <;> omega

/-- **The output wire of the comparator is its last wire.** -/
theorem cmpOut_eq (r : ℕ) : cmpOut r = 12 * r + 13 := by
  have h := cmpOut_lt r
  rw [length_cmpG] at h
  have : ∀ (as : List ℕ) (k b : ℕ), 1 ≤ k → as ≠ [] →
      addCarry k as (List.range' b as.length) (k - 1) = k + 5 * as.length - 1 := by
    intro as
    induction as with
    | nil => intro _ _ _ h; exact absurd rfl h
    | cons a as ih =>
      intro k b hk _
      rw [List.length_cons, List.range'_succ, addCarry]
      rcases as with _ | ⟨a', as'⟩
      · simp [addCarry]
      · rw [show k + 4 = k + 5 - 1 by omega, ih (k + 5) (b + 1) (by omega) (by simp)]
        simp only [List.length_cons]
        omega
  have e := this (uIn r ++ [kC r]) (kL r + (r + 1) + 1) (kL r) (by omega) (by simp)
  rw [length_uIn_ext, show kL r + (r + 1) + 1 - 1 = kL r + (r + 1) by omega] at e
  rw [cmpOut, leOut, length_thrW, e]
  simp only [kL, kM, kC]
  omega

/-! ### The program -/

/-- Bit `i` of the multiplexer, over `[r, 13r, M, R, i]`. -/
def muxB : LProg :=
  .bind .add (V 0) (V 4) (.bind .add (V 5) (L 1) (.bind .add (V 6) (V 0) (.bind .add (V 7) (L 1)
    (.bind .mul (L 3) (V 4) (.bind .mul (L 3) (V 0) (.bind .add (V 9) (V 10) (.bind .add (V 11) (L 4)
      (.bind .add (V 11) (L 5) (emit [L 3, V 8, V 6, L 2, L 0, V 12, L 3, V 6, V 13])))))))))

/-- Bit `i` of the negation, over `[r, 13r, M, R, i]`. -/
def notB : LProg :=
  .bind .mul (L 3) (V 4) (.bind .mul (L 3) (V 0) (.bind .add (V 5) (V 6) (.bind .add (V 7) (L 6)
    (emit [L 1, V 8, L 0]))))

/-- The full adder template on input `a`. -/
def faT (a : Atom) : List Atom := [L 3, a, V 14, L 3, V 8, V 9, L 2, a, V 14, L 2, V 8, V 9, L 3, V 10, V 11]

/-- Bit `i` of the sum, over `[r, 13r, M, R, i]`. -/
def addB : LProg :=
  .bind .mul (L 5) (V 4) (.bind .mul (L 7) (V 0) (.bind .add (V 6) (V 5) (.bind .add (V 7) (L 9)
    (.bind .add (V 7) (L 8) (.bind .add (V 7) (L 11) (.bind .add (V 7) (L 12) (.bind .mul (L 6) (V 0)
      (.bind .add (V 12) (V 4) (.bind .add (V 13) (L 7) (.bind .lt (V 4) (V 0)
        (.ite (V 15) (.bind .add (V 4) (L 1) (emit (faT (V 16))))
          (.bind .mul (L 3) (V 0) (.bind .add (V 16) (L 3) (emit (faT (V 17))))))))))))))))

/-- **The comparator** `cmpG r` on the output, over `[r]`. -/
def cmpP : LProg :=
  .bind .mul (L 13) (V 0) (.bind .add (V 1) (L 16) (.bind .add (V 0) (L 1)
    (.seq (emit [L 0, L 0, L 0]) (.seq (.loop (V 3) muxB) (.seq (.loop (V 3) notB)
      (.seq (emit [L 0, L 1, L 0]) (.loop (V 3) addB)))))))

section Cmp

variable (r : ℕ)

/-- The precondition of a bit. -/
def preCB (ys : List ℤ) (_ : Mem) : Prop :=
  ∃ i < r + 1, ys = [(r : ℤ), 13 * (r : ℤ), 13 * (r : ℤ) + 16, (r : ℤ) + 1, (i : ℤ)]

theorem muxBTw : IsTwin muxB 5 (preCB r) (fun ys _ => encGtL (muxS r (ys.getD 4 0).toNat)) (fun _ => 27)
    (fun _ => 16) := by
  refine isTwin_of (by simp [muxB, LProg.WS, Atom.WS, emit]) ?_ ?_ ?_
    (fun _ => by simp [muxB, LProg.lmax, Atom.lmax, emit])
  · rintro _ m - ⟨i, -, rfl⟩
    simp [muxB, LProg.run, Op.app, muxS, encGtL, encGt]
    omega
  · rintro _ m - ⟨i, -, rfl⟩
    simp [muxB, LProg.work]
  · rintro Z _ m - ⟨i, hi, rfl⟩ - hE - hb -
    have hM := hE _ (show 13 * (r : ℤ) + 16 ∈ _ by simp)
    simp [muxB, LProg.Fits, Op.app, fits_emit_iff]
    omega

theorem notBTw : IsTwin notB 5 (preCB r) (fun ys _ => encGtL [Gt.not (3 * r + 6 + 3 * (ys.getD 4 0).toNat)])
    (fun _ => 10) (fun _ => 16) := by
  refine isTwin_of (by simp [notB, LProg.WS, Atom.WS, emit]) ?_ ?_ ?_
    (fun _ => by simp [notB, LProg.lmax, Atom.lmax, emit])
  · rintro _ m - ⟨i, -, rfl⟩
    simp [notB, LProg.run, Op.app, encGtL, encGt]
    omega
  · rintro _ m - ⟨i, -, rfl⟩
    simp [notB, LProg.work]
  · rintro Z _ m - ⟨i, hi, rfl⟩ - hE - hb -
    have hM := hE _ (show 13 * (r : ℤ) + 16 ∈ _ by simp)
    simp [notB, LProg.Fits, Op.app, fits_emit_iff]
    omega

theorem addBTw : IsTwin addB 5 (preCB r) (fun ys _ => encGtL (addS r (ys.getD 4 0).toNat)) (fun _ => 44)
    (fun _ => 16) := by
  refine isTwin_of (by simp [addB, faT, LProg.WS, Atom.WS, emit]) ?_ ?_ ?_
    (fun _ => by simp [addB, faT, LProg.lmax, Atom.lmax, emit])
  · rintro _ m - ⟨i, -, rfl⟩
    simp only [addB, LProg.run, ev_V, ev_L, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero]
    by_cases h : i < r
    · simp [h, faT, addS, uE, fullAdd, encGtL, encGt]
      omega
    · simp [h, faT, addS, uE, fullAdd, encGtL, encGt]
      omega
  · rintro _ m - ⟨i, -, rfl⟩
    simp only [addB, LProg.work, ev_V, ev_L, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero]
    by_cases h : i < r
    · simp [h, faT]
    · simp [h, faT]
  · rintro Z _ m - ⟨i, hi, rfl⟩ - hE - hb -
    have hM := hE _ (show 13 * (r : ℤ) + 16 ∈ _ by simp)
    simp only [addB, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero]
    by_cases h : i < r
    · have hlt : (i : ℤ) < (r : ℤ) := by omega
      have hZ0 : Z ≠ 0 := fun h0 => by subst h0; simp at hb
      simp [hlt, faT, fits_emit_iff]
      omega
    · have hlt : ¬ (i : ℤ) < (r : ℤ) := by omega
      simp [hlt, faT, fits_emit_iff]
      omega

/-- The precondition of the loops. -/
def preC (ys : List ℤ) (_ : Mem) : Prop :=
  ys = [(r : ℤ), 13 * (r : ℤ), 13 * (r : ℤ) + 16, (r : ℤ) + 1]

theorem loopC {body : LProg} {f : ℕ → List ℤ} {Wb : ℕ}
    (h : IsTwin body 5 (preCB r) (fun ys _ => f (ys.getD 4 0).toNat) (fun _ => Wb) (fun _ => 16)) :
    IsTwin (.loop (V 3) body) 4 (preC r) (fun _ _ => (List.range (r + 1)).flatMap f)
      (fun _ => 2 + (r + 1) * (Wb + 2)) (fun _ => 16) :=
  (IsTwin.loop h (V 3) (show 3 < 4 by omega) (fun _ => r + 1) (fun _ => Wb)
    (fun xs _ _ hp => by rw [hp]; simp) (fun xs _ i _ hp hi => ⟨i, hi, by rw [hp]; simp⟩)
    (fun _ _ _ _ hp _ => hp) (fun _ _ _ _ _ _ => le_refl _) (fun _ => 16)
    (fun _ _ _ _ _ _ => le_refl _)).mono (fun _ _ _ h => h)
    (fun xs _ _ hp => by apply List.flatMap_congr; intro i _; rw [hp]; simp) (fun _ => le_refl _)
    (fun _ => le_refl _)

theorem cmpTw : IsTwin cmpP 1 (fun xs _ => xs = [(r : ℤ)]) (fun _ _ => encGtL (cmpG r))
    (fun _ => 108 * (r + 1)) (fun _ => 16) := by
  have e1 := emitTw (k := 4) (preC r) [L 0, L 0, L 0] (by simp [Atom.WS]) 16 (by simp [lmaxL, Atom.lmax])
  have e2 := emitTw (k := 4) (preC r) [L 0, L 1, L 0] (by simp [Atom.WS]) 16 (by simp [lmaxL, Atom.lmax])
  have hS := e1.seq ((loopC r (f := fun i => encGtL (muxS r i)) (muxBTw r)).seq
    ((loopC r (f := fun i => encGtL [Gt.not (3 * r + 6 + 3 * i)]) (notBTw r)).seq
    (e2.seq (loopC r (f := fun i => encGtL (addS r i)) (addBTw r))
    (fun _ _ _ h => h)) (fun _ _ _ h => h)) (fun _ _ _ h => h)) (fun _ _ _ h => h)
  have hB3 := hS.bind .add (a := V 0) (b := L 1) (ws_V (by norm_num)) ws_L
    (pre := fun xs _ => xs = [(r : ℤ), 13 * (r : ℤ), 13 * (r : ℤ) + 16])
    (fun xs _ _ hp => by rw [hp]; simp [Op.app, preC]) (fun _ => 1 + 87 * (r + 1) + 18) (fun _ => 16)
    (fun _ _ _ _ => by simp; ring_nf; omega)
    (fun Z xs _ _ hp hB hE _ hb _ => by
      refine ⟨?_, hB⟩
      have := hE _ (show (r : ℤ) ∈ xs by rw [hp]; simp)
      rw [hp]; simp [Op.app]; omega)
  have hB2 := hB3.bind .add (a := V 1) (b := L 16) (ws_V (by norm_num)) ws_L
    (pre := fun xs _ => xs = [(r : ℤ), 13 * (r : ℤ)])
    (fun xs _ _ hp => by rw [hp]; simp [Op.app]) (fun _ => 2 + 87 * (r + 1) + 18) (fun _ => 16)
    (fun _ _ _ _ => by omega)
    (fun Z xs _ _ hp hB hE _ hb _ => by
      refine ⟨?_, hB⟩
      rw [hp]; simp [Op.app]; omega)
  have hB1 := hB2.bind .mul (a := L 13) (b := V 0) ws_L (ws_V (by norm_num))
    (pre := fun xs _ => xs = [(r : ℤ)])
    (fun xs _ _ hp => by rw [hp]; simp [Op.app]) (fun _ => 108 * (r + 1)) (fun _ => 16)
    (fun _ _ _ _ => by omega)
    (fun Z xs _ _ hp hB hE _ hb _ => by
      refine ⟨?_, hB⟩
      rw [hp]; simp [Op.app]; omega)
  refine hB1.mono (fun _ _ _ h => h) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  rintro _ m - rfl
  rw [cmpG_eq]
  simp only [encGtL, List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.flatMap_assoc, List.map_cons, List.map_nil, ev_L, List.append_assoc]
  rfl

end Cmp

end TwinRC

end LinearQuerySynthesis
