import LinearQuerySynthesis.Consistency.TerminalRows.W5q.AngGen
import LinearQuerySynthesis.Consistency.TerminalRows.W5t.Lib
import LinearQuerySynthesis.Consistency.TerminalRows.W5t.Rows
import LinearQuerySynthesis.Refined.SelPerm
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aLib
set_option autoImplicit false

/-!
* `rdF k iw io it body`: bind element `t` of the heap word at `off` (width `w ≠ 0`, resized:
  index `min t (w - 1)`), then run `body` (`pt_rd`).
* `rdQ k iW ia iq it ac body`: the same for word `2 q + c` of a table of words of width `W` at `a`
  (`encAP`-style), with `body (lit 0)` when `W = 0` (`pt_rdQ`).
* `encAP_getD`: the cells of `encAP`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

@[simp] theorem getD_app_len (L e : List ℤ) (r : ℕ) : (L ++ e).getD (L.length + r) 0 = e.getD r 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5q.getD_append_len, *]

@[simp] theorem getD_app_len0 (L e : List ℤ) : (L ++ e).getD L.length 0 = e.getD 0 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5q.getD_append_len0, *]

theorem envB_left {Z : ℕ} {L e : List ℤ} (h : EnvB Z (L ++ e)) : EnvB Z L :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem envB_getD {Z : ℕ} {L : List ℤ} (h : EnvB Z L) {i x : ℕ} (hi : i < L.length) (e : L.getD i 0 = x) :
    x < 2 ^ Z := by
  have := h _ (getD_mem hi); rw [e] at this; simpa using this

/-! ## One element -/

/-- Bind element `t` of the resized heap word at `off`, width `w` (levels: `k` = `w - 1`, `k + 1`,
`k + 2` = `min t (w - 1)`, `k + 3` = the address, `k + 4` = the element). -/
def rdF (k iw io it : ℕ) (body : LProg) : LProg :=
  .bind .monus (.var iw) (.lit 1) (.bind .monus (.var it) (.var k) (.bind .monus (.var it) (.var (k + 1))
    (.bind .add (.var io) (.var (k + 2)) (.hget (.var (k + 3)) body))))

theorem pt_rd {L : List ℤ} {Q : Mem → Prop} {body : LProg} {o : List ℤ} {Wb Bb : ℕ}
    {k iw io it w off t : ℕ} {v : ℤ} (hk : L.length = k)
    (hiw : iw < L.length) (hio : io < L.length) (hit : it < L.length)
    (ew : L.getD iw 0 = w) (eo : L.getD io 0 = off) (et : L.getD it 0 = t)
    (hval : ∀ m, Q m → m.heap.getD (off + min t (w - 1)) 0 = v)
    (hadr : ∀ m, Q m → off + min t (w - 1) < m.heap.length)
    (hb : PT body (L ++ [((w - 1 : ℕ) : ℤ), ((t - (w - 1) : ℕ) : ℤ), ((min t (w - 1) : ℕ) : ℤ),
      ((off + min t (w - 1) : ℕ) : ℤ), v]) Q o Wb Bb) :
    PT (rdF k iw io it body) L Q o (1 + (1 + (1 + (1 + (2 + Wb))))) Bb := by
  subst hk
  refine pt_bind .monus (.var iw) (.lit 1) (by simp [Atom.WS, hiw]) trivial (x := ((w - 1 : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, ew, monus_one]) ?_
    (fun Z m _ hE _ _ _ => by have := envB_getD hE hiw ew; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .monus (.var it) (.var L.length) (by simp [Atom.WS]; omega) (by simp [Atom.WS])
    (x := ((t - (w - 1) : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, getD_append_lt hit, et, getD_app_len0, List.getD_cons_zero, monus_nat]) ?_
    (fun Z m _ hE _ _ _ => by have := envB_getD (envB_left hE) hit et; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .monus (.var it) (.var (L.length + 1)) (by simp [Atom.WS]; omega) (by simp [Atom.WS])
    (x := ((min t (w - 1) : ℕ) : ℤ)) ?_ ?_
    (fun Z m _ hE _ _ _ => by have := envB_getD (envB_left (envB_left hE)) hit et; simp only [Int.natAbs_natCast]; omega)
  · simp only [Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_lt hit, et, getD_app_len,
      List.getD_cons_succ, List.getD_cons_zero, monus_nat]
    congr 1; omega
  refine pt_bind .add (.var io) (.var (L.length + 2)) (by simp [Atom.WS]; omega) (by simp [Atom.WS])
    (x := ((off + min t (w - 1) : ℕ) : ℤ)) ?_ ?_
    (fun Z m _ _ _ hQ h2 => by have := hadr m hQ; simp only [Int.natAbs_natCast]; omega)
  · simp only [Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_lt hio, eo, getD_app_len,
      List.getD_cons_succ, List.getD_cons_zero, Nat.cast_add]
  have e4 : (((L ++ [((w - 1 : ℕ) : ℤ)]) ++ [((t - (w - 1) : ℕ) : ℤ)]) ++ [((min t (w - 1) : ℕ) : ℤ)]) ++
      [((off + min t (w - 1) : ℕ) : ℤ)] = L ++ [((w - 1 : ℕ) : ℤ), ((t - (w - 1) : ℕ) : ℤ),
        ((min t (w - 1) : ℕ) : ℤ), ((off + min t (w - 1) : ℕ) : ℤ)] := by simp
  refine pt_hget (.var (L.length + 3)) (by simp [Atom.WS]) (x := v) (fun m hQ => ?_) (fun m hQ => ?_) ?_
  · simp only [e4, Atom.ev, getD_app_len, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact hval m hQ
  · simp only [e4, Atom.ev, getD_app_len, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact hadr m hQ
  · rw [e4]; simpa using hb

/-! ## One element of a word table -/

/-- Element `t` of word `2 q + c` of the table of words of width `W` at `a`, resized; `body` gets the
element as an atom (`lit 0` if `W = 0`). -/
def rdQ (k iW ia iq it : ℕ) (ac : Atom) (body : Atom → LProg) : LProg :=
  .ite (.var iW)
    (.bind .mul (.var iq) (.lit 2) (.bind .add (.var k) ac (.bind .mul (.var (k + 1)) (.var iW)
      (.bind .add (.var ia) (.var (k + 2)) (rdF (k + 4) iW (k + 3) it (body (.var (k + 8))))))))
    (body (.lit 0))

theorem pt_rdQ {L : List ℤ} {Q : Mem → Prop} {o : List ℤ} {Wb Bb : ℕ} {k iW ia iq it W a q t c : ℕ}
    {ac : Atom} {body : Atom → LProg} {v : ℤ} (hk : L.length = k)
    (hiW : iW < L.length) (hia : ia < L.length) (hiq : iq < L.length) (hit : it < L.length)
    (eW : L.getD iW 0 = W) (ea : L.getD ia 0 = a) (eq : L.getD iq 0 = q) (et : L.getD it 0 = t)
    (hac : ac.WS L.length) (eac : ac.ev L = c)
    (hws0 : (body (.lit 0)).WS L.length) (hws1 : (body (.var (L.length + 8))).WS (L.length + 9))
    (hval : W ≠ 0 → ∀ m, Q m → m.heap.getD (a + (q * 2 + c) * W + min t (W - 1)) 0 = v)
    (hadr : W ≠ 0 → ∀ m, Q m → a + (q * 2 + c) * W + min t (W - 1) < m.heap.length)
    (hz : W = 0 → PT (body (.lit 0)) L Q o Wb Bb)
    (hnz : W ≠ 0 → PT (body (.var (L.length + 8))) (L ++ [((q * 2 : ℕ) : ℤ), ((q * 2 + c : ℕ) : ℤ),
      (((q * 2 + c) * W : ℕ) : ℤ), ((a + (q * 2 + c) * W : ℕ) : ℤ), ((W - 1 : ℕ) : ℤ),
      ((t - (W - 1) : ℕ) : ℤ), ((min t (W - 1) : ℕ) : ℤ), ((a + (q * 2 + c) * W + min t (W - 1) : ℕ) : ℤ), v])
      Q o Wb Bb) :
    PT (rdQ k iW ia iq it ac body) L Q o (11 + Wb) Bb := by
  subst hk
  by_cases hW : W = 0
  · refine pt_mono (pt_iteF (.var iW) (by simp [Atom.WS, hiW]) (by show L.getD iW 0 = 0; rw [eW, hW]; rfl)
      (hz hW) ?_) (by omega) le_rfl
    simp only [rdF, LProg.WS, Atom.WS, true_and]
    constructorm* _ ∧ _
    all_goals first | omega | exact atom_ws_mono (by omega) hac
  have hadr' := hadr hW
  have hqW : q * 2 + c ≤ (q * 2 + c) * W := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hW)
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + Wb)))))))))) (pt_iteT (.var iW)
    (by simp [Atom.WS, hiW]) (by show L.getD iW 0 ≠ 0; rw [eW]; exact_mod_cast hW) ?_ hws0) (by omega) le_rfl
  refine pt_bind .mul (.var iq) (.lit 2) (by simp [Atom.WS, hiq]) trivial (x := ((q * 2 : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, eq, Nat.cast_mul, Nat.cast_ofNat]) ?_
    (fun Z m _ _ _ hQ h2 => by have := hadr' m hQ; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .add (.var L.length) ac (by simp [Atom.WS]) (atom_ws_mono (by simp) hac)
    (x := ((q * 2 + c : ℕ) : ℤ))
    (by show (Atom.var L.length).ev _ + ac.ev _ = _
        rw [atom_ev_append rfl hac, eac]; simp only [Atom.ev, getD_app_len0, List.getD_cons_zero, Nat.cast_add]) ?_
    (fun Z m _ _ _ hQ h2 => by have := hadr' m hQ; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .mul (.var (L.length + 1)) (.var iW) (by simp [Atom.WS]) (by simp [Atom.WS]; omega)
    (x := (((q * 2 + c) * W : ℕ) : ℤ)) ?_ ?_
    (fun Z m _ _ _ hQ h2 => by have := hadr' m hQ; simp only [Int.natAbs_natCast]; omega)
  · simp only [Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_lt hiW, eW, getD_app_len,
      List.getD_cons_succ, List.getD_cons_zero, Nat.cast_mul]
  refine pt_bind .add (.var ia) (.var (L.length + 2)) (by simp [Atom.WS]; omega) (by simp [Atom.WS])
    (x := ((a + (q * 2 + c) * W : ℕ) : ℤ)) ?_ ?_
    (fun Z m _ _ _ hQ h2 => by have := hadr' m hQ; simp only [Int.natAbs_natCast]; omega)
  · simp only [Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_append_lt hia, ea, getD_app_len,
      List.getD_cons_succ, List.getD_cons_zero, Nat.cast_add]
  have e4 : (((L ++ [((q * 2 : ℕ) : ℤ)]) ++ [((q * 2 + c : ℕ) : ℤ)]) ++ [(((q * 2 + c) * W : ℕ) : ℤ)]) ++
      [((a + (q * 2 + c) * W : ℕ) : ℤ)] = L ++ [((q * 2 : ℕ) : ℤ), ((q * 2 + c : ℕ) : ℤ),
        (((q * 2 + c) * W : ℕ) : ℤ), ((a + (q * 2 + c) * W : ℕ) : ℤ)] := by simp
  rw [e4]
  refine pt_rd (by simp) (by simp; omega) (by simp) (by simp; omega)
    (by rw [getD_append_lt hiW, eW]) (by simp only [getD_app_len, List.getD_cons_succ, List.getD_cons_zero])
    (by rw [getD_append_lt hit, et]) (hval hW) hadr' ?_
  have e := hnz hW
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using e

/-! ## The cells of `encAP` -/

theorem map_val_finRange' : type_of% @_root_.LinearQuerySynthesis.Refined.SelC.finRange_map_val :=
  @_root_.LinearQuerySynthesis.Refined.SelC.finRange_map_val

export _root_.LinearQuerySynthesis.RandomSubcubic.GuardTwin (finRange_flatMap)

export _root_.LinearQuerySynthesis.RandomSubcubic.GuardTwin (finRange_flatMap_length)

export _root_.LinearQuerySynthesis.RandomSubcubic.GuardTwin (finRange_flatMap_getD)

theorem encAP_length {s : ℕ} (P : ComplexFeedbackInput.ArrayPins s) (W : ℕ) (hP : ∀ x y c, (P x y c).length = W) :
    (encAP P).length = s * (s * (2 * W)) := by
  unfold encAP
  refine finRange_flatMap_length s _ _ (fun x => ?_)
  refine finRange_flatMap_length s _ _ (fun y => ?_)
  refine finRange_flatMap_length 2 _ _ (fun c => ?_)
  simp [encL, hP]

theorem encAP_getD {s : ℕ} (P : ComplexFeedbackInput.ArrayPins s) (W : ℕ) (hP : ∀ x y c, (P x y c).length = W)
    (x y : Fin s) (c : Fin 2) (u : ℕ) (hu : u < W) :
    (encAP P).getD (((x * s + y) * 2 + c) * W + u) 0 = (((P x y c).getD u 0 : ℕ) : ℤ) := by
  have e : ((x * s + y) * 2 + c) * W + u = x * (s * (2 * W)) + (y * (2 * W) + (c * W + u)) := by ring
  have hcu : c * W + u < 2 * W := by
    have : (c : ℕ) * W + W ≤ 2 * W := by
      have := c.2; nlinarith
    omega
  have hyu : y * (2 * W) + (c * W + u) < s * (2 * W) := by
    have : (y : ℕ) * (2 * W) + 2 * W ≤ s * (2 * W) := by
      have := y.2; nlinarith
    omega
  unfold encAP
  rw [e, finRange_flatMap_getD s _ (s * (2 * W)) 0 (fun x' => ?_) x _ hyu,
    finRange_flatMap_getD s _ (2 * W) 0 (fun y' => ?_) y _ hcu,
    finRange_flatMap_getD 2 _ W 0 (fun c' => by simp [encL, hP]) c _ hu, encL_getD]
  · refine finRange_flatMap_length 2 _ _ (fun c' => ?_); simp [encL, hP]
  · refine finRange_flatMap_length s _ _ (fun y' => ?_)
    refine finRange_flatMap_length 2 _ _ (fun c' => ?_); simp [encL, hP]

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
