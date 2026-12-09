import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9LE
import LinearQuerySynthesis.Consistency.TerminalRows.W5r.FrontPure
set_option autoImplicit false

/-!
* `fcode_twin`: from `[d, Q, E, w]`, `encGtL (WiredTerminalFloor.code d Q E w)` (the floor block's
 encoding `fenc_twin`, copied to the heap, then `wcircLets_twin`; width `0` separately);
* `pcode_twin`: from `[M, prec, b]`, `encGtL (WiredTerminalPhase.code M prec b)` (the phase width by
 binds, `angEnc_twin`, then `wcircLets_twin`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC TwinRC

/-! ## More pinned combinators -/

theorem PT.ite_pos {k : ℕ} {X : List ℤ} {P : Mem → Prop} {p q : LProg} {c : Atom} {o : List ℤ} {W B : ℕ}
    (hc : c.WS k) (hq : q.WS k) (hX : c.ev X ≠ 0) (hp : PT p k X P o W B) :
    PT (.ite c p q) k X P o (1 + W) B where
  ws := ⟨hc, hp.ws, hq⟩
  run xs m hl h := by
    obtain ⟨rfl, hm⟩ := h
    show (if c.ev xs ≠ 0 then p.run xs m else q.run xs m).buf = _
    rw [ite_eq_left hX]; exact hp.run _ m hl ⟨rfl, hm⟩
  work xs m hl h := by
    obtain ⟨rfl, hm⟩ := h
    show 1 + (if c.ev xs ≠ 0 then p.work xs m else q.work xs m) ≤ _
    rw [ite_eq_left hX]; have := hp.work _ m hl ⟨rfl, hm⟩; omega
  fits Z xs m hl h hB hE hM h1 h2 := by
    obtain ⟨rfl, hm⟩ := h
    show (if c.ev xs ≠ 0 then p.Fits Z xs m else q.Fits Z xs m) ∧
      MemB Z (if c.ev xs ≠ 0 then p.run xs m else q.run xs m)
    rw [ite_eq_left hX, ite_eq_left hX]
    exact hp.fits Z _ m hl ⟨rfl, hm⟩ hB hE hM (by omega) (by omega)

theorem PT.ite_neg {k : ℕ} {X : List ℤ} {P : Mem → Prop} {p q : LProg} {c : Atom} {o : List ℤ} {W B : ℕ}
    (hc : c.WS k) (hp : p.WS k) (hX : c.ev X = 0) (hq : PT q k X P o W B) :
    PT (.ite c p q) k X P o (1 + W) B where
  ws := ⟨hc, hp, hq.ws⟩
  run xs m hl h := by
    obtain ⟨rfl, hm⟩ := h
    show (if c.ev xs ≠ 0 then p.run xs m else q.run xs m).buf = _
    rw [ite_eq_right (not_not.2 hX)]; exact hq.run _ m hl ⟨rfl, hm⟩
  work xs m hl h := by
    obtain ⟨rfl, hm⟩ := h
    show 1 + (if c.ev xs ≠ 0 then p.work xs m else q.work xs m) ≤ _
    rw [ite_eq_right (not_not.2 hX)]; have := hq.work _ m hl ⟨rfl, hm⟩; omega
  fits Z xs m hl h hB hE hM h1 h2 := by
    obtain ⟨rfl, hm⟩ := h
    show (if c.ev xs ≠ 0 then p.Fits Z xs m else q.Fits Z xs m) ∧
      MemB Z (if c.ev xs ≠ 0 then p.run xs m else q.run xs m)
    rw [ite_eq_right (not_not.2 hX), ite_eq_right (not_not.2 hX)]
    exact hq.fits Z _ m hl ⟨rfl, hm⟩ hB hE hM (by omega) (by omega)

/-- The output of a pinned twin is at most its work. -/
theorem PT.len_le {T : LProg} {k : ℕ} {X : List ℤ} {P : Mem → Prop} {o : List ℤ} {W B : ℕ}
    (h : PT T k X P o W B) (hX : X.length = k) (m : Mem) (hm : P m) : o.length ≤ W := by
  have e := h.run X m hX ⟨rfl, hm⟩
  have l := run_len_work T X m
  have w := h.work X m hX ⟨rfl, hm⟩
  rw [e, List.length_append] at l
  omega

/-! ## Lengths of encodings -/

theorem encWE_length : ∀ e : WExp, (TwinLX.encWE e).length = 4 * e.size := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinLX.TW9.length_encWE, *]

theorem encLEs_e_length : ∀ es : List WExp,
    (TwinLX.encLEs (es.map Refined.LX.LE.e)).length = 4 * (letsSize es + es.length)
  | [] => rfl
  | e :: es => by
    have := encLEs_e_length es
    simp only [TwinLX.encLEs, List.map_cons, List.flatMap_cons, List.length_append, TwinLX.encLE,
      encWE_length] at this ⊢
    simp only [letsSize, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    rw [this]; simp; ring

theorem encAng_length_le (W prec b : ℕ) :
    (TwinLX.encLEs ((AngC.Ang W prec b 0 1 2).map Refined.LX.LE.e)).length ≤
      4 * ((3 * b + 8) * (3 * b + 20) + (3 * b + 8)) := by
  rw [encLEs_e_length, AngC.Ang_length]
  have h1 := AngC.letsSize_Ang W prec b 0 1 2
  have h2 : AngC.nA b ≤ 3 * b + 8 := by simp only [AngC.nA, AngC.nS]; omega
  omega

/-! ## The floor block's gates -/

/-- The program of the floor block's gates (`TL` the program of `wcircLets_twin`), parameters
`[d, Q, E, w]`. -/
def fcodeP (TL : LProg) : LProg :=
  chain [.bd .mul (.lit 2) (.var 0)]
    (matP 5 (shiftP (fencP.call 3 5 [.var 0, .var 1, .var 2]) 5 1)
      (.ite (.var 3) (TL.call 4 8 [.var 3, .var 4, .var 7, .var 5])
        (outsP [.lit 0, .lit 0, .lit 0, .lit 0, .lit 1, .lit 0])))

theorem encGtL_wcirc_zero (n : ℕ) (prog : List WIns) : encGtL (wcirc 0 n prog) = [0, 0, 0, 0, 1, 0] := by
  rw [wcirc_zero]; rfl

theorem fcode_PT {TL : LProg} {CL : ℕ}
    (hL : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin TL 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => CL * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => CL)) (d Q E w : ℕ) :
    PT (fcodeP TL) 4 [(d : ℤ), (Q : ℤ), (E : ℤ), (w : ℤ)] (fun _ => True)
      (encGtL (WiredTerminalFloor.code d Q E w))
      (1 + (100 * (d + 1) ^ 2 + 7 * (fenc d Q E).length +
        (1 + max (CL * (2 * d + (fenc d Q E).length + 1) * (w + 1) ^ 2) 12) + 10))
      (max (max (fB d E) 0) (max CL 1)) := by
  set X5 : List ℤ := [(d : ℤ), (Q : ℤ), (E : ℤ), (w : ℤ), 2 * (d : ℤ)] with hX5
  have hF := PT.call (X := X5) (P := fun _ => True) (k := 4 + 1) (fenc_twin d Q E) [.var 0, .var 1, .var 2]
    rfl (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev, hX5]) (fenc d Q E)
    (fun _ _ => fenc_eq d Q E) (100 * (d + 1) ^ 2) (max (fB d E) 0) le_rfl
    (by simp [TW5.argsLmax, Atom.lmax])
  have hbody : ∀ h a : ℕ, PT (.ite (.var 3) (TL.call 4 8 [.var 3, .var 4, .var 7, .var 5])
        (outsP [.lit 0, .lit 0, .lit 0, .lit 0, .lit 1, .lit 0])) (4 + 1 + 3)
      (X5 ++ [((fenc d Q E).length : ℤ), (h : ℤ), (a : ℤ)]) (fun m => True ∧ HeapAt m a (fenc d Q E))
      (encGtL (WiredTerminalFloor.code d Q E w))
      (1 + max (CL * (2 * d + (fenc d Q E).length + 1) * (w + 1) ^ 2) 12) (max CL 1) := by
    intro h a
    have hws : (TL.call 4 8 [.var 3, .var 4, .var 7, .var 5]).WS 8 := by
      simpa using ws_call (k := 4) (d := 8) (args := [.var 3, .var 4, .var 7, .var 5]) rfl
        (by simp [Atom.WS]) TL 0 (by simpa using (hL 1 0 [] 0).ws)
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have hq := PT.outs (k := 4 + 1 + 3) (X := X5 ++ [((fenc d Q E).length : ℤ), (h : ℤ), (a : ℤ)])
        (P := fun m => True ∧ HeapAt m a (fenc d Q E)) [.lit 0, .lit 0, .lit 0, .lit 0, .lit 1, .lit 0]
        (by simp [Atom.WS]) (max CL 1) (by simp [Atom.lmax]) (encGtL (WiredTerminalFloor.code d Q E 0))
        (by rw [WiredTerminalFloor.code, encGtL_wcirc_zero]; rfl)
      exact (PT.ite_neg (by simp [Atom.WS]) hws (by simp [hX5, Atom.ev]) hq).mono (fun _ h => h) rfl
        (by simp only [List.length_cons, List.length_nil]; omega) le_rfl
    · have hp := PT.call (X := X5 ++ [((fenc d Q E).length : ℤ), (h : ℤ), (a : ℤ)])
        (P := fun m => True ∧ HeapAt m a (fenc d Q E)) (k := 4 + 1 + 3)
        (hL w (2 * d) (WiredTerminalFloor.block d Q E) a) [.var 3, .var 4, .var 7, .var 5] rfl
        (by simp [Atom.WS]) (fun m hm => ⟨by simp [argVals, Atom.ev, hX5, fenc_eq], by rw [fenc_eq]; exact hm.2,
          (WiredTerminalFloor.valid d Q E).letsOK, hw⟩)
        (encGtL (WiredTerminalFloor.code d Q E w)) (fun _ _ => rfl)
        (CL * (2 * d + (fenc d Q E).length + 1) * (w + 1) ^ 2) (max CL 0) (by rw [fenc_eq])
        (by simp [TW5.argsLmax, Atom.lmax])
      exact (PT.ite_pos (by simp [Atom.WS]) (outsP_ws (by simp [Atom.WS])) (by simp [hX5, Atom.ev]; omega)
        hp).mono (fun _ h => h) rfl (by simp) (by simp)
  have hlet := PT.let hmp_true hF hbody
  refine (PT.chain (ss := [.bd .mul (.lit 2) (.var 0)]) hlet (by simp [cWS, Stp.WS, Atom.WS])
    (fun m _ => by simp [cEnv, Stp.val, Atom.ev, Op.app, hX5]) (fun Z m _ hB hE _ => ?_)).mono
    (fun _ h => h) rfl (by simp [cCost, Stp.cost]) le_rfl
  have hd : (d : ℤ).natAbs < 2 ^ Z := hE _ (by simp)
  have hb : fB d E ≤ Z := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB
  simp only [cOK, Stp.OK, Atom.ev, Op.app, List.getD_cons_zero, and_true]
  exact natAbs_lt_two_pow (B := fB d E) (by unfold fB; omega) hb

theorem fenc_length_le (d Q E : ℕ) : (fenc d Q E).length ≤ 100 * (d + 1) ^ 2 :=
  (fenc_PT d Q E).len_le rfl ⟨[], []⟩ trivial

/-- **The floor block's gates** (uniform program). -/
theorem fcode_twin : ∃ (T : LProg) (C : ℕ), ∀ d Q E w : ℕ,
    IsTwin T 4 (fun xs _ => xs = [(d : ℤ), (Q : ℤ), (E : ℤ), (w : ℤ)])
      (fun _ _ => encGtL (WiredTerminalFloor.code d Q E w))
      (fun _ => C * (d + w + 1) ^ 4) (fun _ => C * (d + E + 1)) := by
  obtain ⟨TL, CL, hL⟩ := GateTwin.wcircLets_twin
  refine ⟨fcodeP TL, 103 * CL + 1000, fun d Q E w => ?_⟩
  have h := fcode_PT hL d Q E w
  have hf := fenc_length_le d Q E
  set S := d + w + 1 with hS
  refine TW5.weaken h (fun _ _ _ hx => ⟨hx, trivial⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => ?_)
  · have h1 : (d + 1) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (w + 1) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : 2 * d + (fenc d Q E).length + 1 ≤ 103 * S ^ 2 := by
      have : d ≤ S ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) S)
      have : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    have h4 : CL * (2 * d + (fenc d Q E).length + 1) * (w + 1) ^ 2 ≤ 103 * CL * S ^ 4 := by
      calc CL * (2 * d + (fenc d Q E).length + 1) * (w + 1) ^ 2 ≤ CL * (103 * S ^ 2) * S ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h2
        _ = 103 * CL * S ^ 4 := by ring
    have h5 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have e : (103 * CL + 1000) * S ^ 4 = 103 * CL * S ^ 4 + 1000 * S ^ 4 := by ring
    rw [e]
    have : max (CL * (2 * d + (fenc d Q E).length + 1) * (w + 1) ^ 2) 12 ≤ 103 * CL * S ^ 4 + 12 :=
      max_le (by omega) (by omega)
    have h6 : 1 ≤ S ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · simp only [fB]
    have e : (103 * CL + 1000) * (d + E + 1) = 103 * CL * (d + E + 1) + 1000 * (d + E + 1) := by ring
    rw [e]
    have : CL ≤ 103 * CL * (d + E + 1) := by nlinarith
    omega

/-! ## The phase block's gates -/

def pSS : List Stp :=
  [.bd .mul (.lit 2) (.var 0), .bd .add (.var 1) (.lit 3), .bd .add (.var 2) (.lit 1), .bd .mul (.var 4) (.var 5),
    .bd .add (.var 3) (.var 6), .bd .add (.var 7) (.lit 10)]

/-- The program of the phase block's gates (`TA` the program of `angEnc_twin`, `TL` of
`wcircLets_twin`), parameters `[M, prec, b]`. -/
def pcodeP (TA TL : LProg) : LProg :=
  chain pSS (matP 9 (shiftP (TA.call 3 9 [.var 8, .var 1, .var 2]) 9 1) (TL.call 4 12 [.var 8, .lit 2, .var 11, .var 9]))

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
