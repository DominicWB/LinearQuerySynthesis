import LinearQuerySynthesis.Consistency.TerminalRows.W5t.Lib
set_option autoImplicit false

/-!
`RecordTerminalColumn.row P U z j = flat U (2 d) (pin P U z j)`: for `j < d`, word `(i, j, c)` of the
array (the cells `r < u` from the heap, `0` above), for `j ≥ d` the constant `z`. The twin pushes
`2^0, …, 2^k` (`tabP`), then writes the `2^k` rows by four loops `j, i, c, r` (none when `U = 0`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GuardTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC

/-!  ## The cells of `encAP` (after `G1aRead`) -/

theorem finRange_flatMap_length {α : Type} (n : ℕ) (g : Fin n → List α) (w : ℕ) (hg : ∀ j, (g j).length = w) :
    ((List.finRange n).flatMap g).length = n * w := by
  rw [finRange_flatMap n g (fun j => if h : j < n then g ⟨j, h⟩ else []) (fun j hj => by simp [hj])]
  exact flatMap_range_length _ w n (fun j hj => by simp [hj, hg])

theorem finRange_flatMap_getD {α : Type} (n : ℕ) (g : Fin n → List α) (w : ℕ) (d : α)
    (hg : ∀ j, (g j).length = w) (j : Fin n) (u : ℕ) (hu : u < w) :
    ((List.finRange n).flatMap g).getD (j * w + u) d = (g j).getD u d := by
  rw [finRange_flatMap n g (fun j => if h : j < n then g ⟨j, h⟩ else []) (fun j hj => by simp [hj]),
    flatMap_range_getD _ w d n (fun j hj => by simp [hj, hg]) j u j.2 hu]
  simp [j.2]

theorem encAP_len {s : ℕ} (P : ComplexFeedbackInput.ArrayPins s) (W : ℕ) (hP : ∀ x y c, (P x y c).length = W) :
    (TermTwin.encAP P).length = s * (s * (2 * W)) := by
  unfold TermTwin.encAP
  refine finRange_flatMap_length s _ _ (fun x => ?_)
  refine finRange_flatMap_length s _ _ (fun y => ?_)
  refine finRange_flatMap_length 2 _ _ (fun c => ?_)
  simp [encL, hP]

theorem encAP_cell {s : ℕ} (P : ComplexFeedbackInput.ArrayPins s) (W : ℕ) (hP : ∀ x y c, (P x y c).length = W)
    (x y : Fin s) (c : Fin 2) (u : ℕ) (hu : u < W) :
    (TermTwin.encAP P).getD (((x * s + y) * 2 + c) * W + u) 0 = (((P x y c).getD u 0 : ℕ) : ℤ) := by
  have e : ((x * s + y) * 2 + c) * W + u = x * (s * (2 * W)) + (y * (2 * W) + (c * W + u)) := by ring
  have hcu : c * W + u < 2 * W := by
    have : (c : ℕ) * W + W ≤ 2 * W := by
      have := c.2; nlinarith
    omega
  have hyu : y * (2 * W) + (c * W + u) < s * (2 * W) := by
    have : (y : ℕ) * (2 * W) + 2 * W ≤ s * (2 * W) := by
      have := y.2; nlinarith
    omega
  unfold TermTwin.encAP
  rw [e, finRange_flatMap_getD s _ (s * (2 * W)) 0 (fun x' => ?_) x _ hyu,
    finRange_flatMap_getD s _ (2 * W) 0 (fun y' => ?_) y _ hcu,
    finRange_flatMap_getD 2 _ W 0 (fun c' => by simp [encL, hP]) c _ hu, encL_getD]
  · refine finRange_flatMap_length 2 _ _ (fun c' => ?_); simp [encL, hP]
  · refine finRange_flatMap_length s _ _ (fun y' => ?_)
    refine finRange_flatMap_length 2 _ _ (fun c' => ?_); simp [encL, hP]

/-! ## The rows in four loops -/

theorem pin_cell {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) (U z j i c : ℕ) (hj : j < d) (hi : i < d)
    (hc : c < 2) : RecordTerminalColumn.pin P U z j (i * 2 + c) = P ⟨i, hi⟩ ⟨j, hj⟩ ⟨c, hc⟩ := by
  unfold RecordTerminalColumn.pin
  split
  swap
  · rename_i h; exact absurd ⟨hj, by omega⟩ h
  congr 1
  · exact Fin.ext (by simp; omega)
  · exact Fin.ext (by simp; omega)

theorem pin_out {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) (U z j s : ℕ) (hj : ¬ j < d) :
    RecordTerminalColumn.pin P U z j s = List.replicate U z := by
  unfold RecordTerminalColumn.pin
  split
  · rename_i h; exact absurd h.1 hj
  · rfl

theorem row_eq {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) (U z j : ℕ) :
    encL (RecordTerminalColumn.row P U z j) =
      (List.range d).flatMap fun i => (List.range 2).flatMap fun c => (List.range U).flatMap fun r =>
        [(((RecordTerminalColumn.pin P U z j (i * 2 + c)).getD r 0 : ℕ) : ℤ)] := by
  unfold RecordTerminalColumn.row RecordTerminalBatch.flat
  rw [ofFn_divmod (2 * d) U (fun s r => (RecordTerminalColumn.pin P U z j s).getD r 0), Nat.mul_comm 2 d,
    flatMap_range_mul _ 2 d, encL_flatMap]
  refine List.flatMap_congr (fun i _ => ?_)
  rw [encL_flatMap]
  refine List.flatMap_congr (fun c _ => ?_)
  rw [flatMap_single]
  simp [encL]

/-- The cell `(j, i, c, r)` (levels `10, …, 13`) over `[d, U, z, k, u, a, h0, h0 + k, 2^k, 2]`. -/
def selEntP : LProg :=
  .bind .lt (.var 10) (.var 0) <|
  .ite (.var 14)
    (.bind .lt (.var 13) (.var 4) <|
      .ite (.var 15)
        (.bind .mul (.var 11) (.var 0) <| .bind .add (.var 16) (.var 10) <| .bind .mul (.var 17) (.lit 2) <|
          .bind .add (.var 18) (.var 12) <| .bind .mul (.var 19) (.var 4) <| .bind .add (.var 5) (.var 20) <|
          .bind .add (.var 21) (.var 13) <| .hget (.var 22) (outs [.var 23]))
        (outs [.lit 0]))
    (outs [.var 2])

/-- After the table of `2^t` (address at level `6`). -/
def selBodyP : LProg :=
  .bind .add (.var 6) (.var 3) <| .hget (.var 7) <| .bind .add (.lit 2) (.lit 0) <|
  .ite (.var 1) (.loop (.var 8) (.loop (.var 0) (.loop (.var 9) (.loop (.var 1) selEntP)))) .skip

/-- **The rows twin** over `[d, U, z, k, u, a]`. -/
def selP : LProg := tabP .mul 2 (.lit 1) (.var 3) 6 selBodyP

/-- The table `2^i`. -/
def powTab (k : ℕ) : List ℤ := (List.range (k + 1)).map fun i => ((2 ^ i : ℕ) : ℤ)

theorem powTab_getD {k i : ℕ} (hi : i ≤ k) : (powTab k).getD i 0 = ((2 ^ i : ℕ) : ℤ) := by
  simp [powTab, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hi]

theorem powTab_length (k : ℕ) : (powTab k).length = k + 1 := by simp [powTab]

/-- The heap facts after the table. -/
def selQ {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) (a h0 k : ℕ) (m : Mem) : Prop :=
  HeapAt m a (TermTwin.encAP P) ∧ HeapAt m h0 (powTab k)

theorem hs_selQ {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) (a h0 k : ℕ) : HS (selQ P a h0 k) :=
  hs_and (hs_heapAt _ _) (hs_heapAt _ _)

/-- The environment of a cell. -/
def selEnv (d U z k u a h0 j i c r : ℕ) : List ℤ :=
  [(d : ℤ), (U : ℤ), (z : ℤ), (k : ℤ), (u : ℤ), (a : ℤ)] ++ [(h0 : ℤ)] ++ [((h0 + k : ℕ) : ℤ)] ++
    [((2 ^ k : ℕ) : ℤ)] ++ [(2 : ℤ)] ++ [(j : ℤ)] ++ [(i : ℤ)] ++ [(c : ℤ)] ++ [(r : ℤ)]

/-- The value of cell `(j, i, c, r)` of the rows. -/
def selVal {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) (U z j i c r : ℕ) : List ℤ :=
  [(((RecordTerminalColumn.pin P U z j (i * 2 + c)).getD r 0 : ℕ) : ℤ)]

theorem selEnt_pt {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) (U z k u a h0 j i c r : ℕ)
    (hP : ∀ x y c, (P x y c).length = u) (hi : i < d) (hc : c < 2) (hr : r < U) :
    PT selEntP (selEnv d U z k u a h0 j i c r) (selQ P a h0 k) (selVal P U z j i c r) 20 2 := by
  have hlen := encAP_len P u hP
  by_cases hj : j < d
  · by_cases hru : r < u
    · have e1 : i * d + j < d * d := by nlinarith
      have e3 : ((i * d + j) * 2 + c) * u + r < d * (d * (2 * u)) := by
        have h := Nat.mul_le_mul_right u (show (i * d + j) * 2 + c + 1 ≤ d * d * 2 by omega)
        rw [Nat.succ_mul] at h
        have : d * (d * (2 * u)) = d * d * 2 * u := by ring
        omega
      have e4 : (i * d + j) * 2 + c ≤ ((i * d + j) * 2 + c) * u := Nat.le_mul_of_pos_right _ (by omega)
      have hT : ∀ m, selQ P a h0 k m → a + (((i * d + j) * 2 + c) * u + r) < m.heap.length := fun m hq => by
        have := hq.1.1; rw [hlen] at this; omega
      have bnd : ∀ X : ℕ, X ≤ a + (((i * d + j) * 2 + c) * u + r) → ∀ (Z : ℕ) (m : Mem), MemB Z m →
          selQ P a h0 k m → ((X : ℕ) : ℤ).natAbs < 2 ^ Z := fun X hX Z m hM hq => by
        have := hT m hq; have := hM.2.2.2; simp only [Int.natAbs_natCast]; omega
      refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 2)))))))))))) ?_
        (by norm_num) le_rfl
      · refine pt_bind .lt (.var 10) (.var 0) (by simp [Atom.WS, selEnv]) (by simp [Atom.WS, selEnv]) (x := 1)
          (by simp [selEnv, Atom.ev, Op.app, hj]) ?_ (fun Z m hB _ _ _ _ => by simpa using one_lt_pow (by omega))
        refine pt_iteT (.var 14) (by simp [Atom.WS, selEnv]) (by simp [selEnv, Atom.ev]) ?_
          (by simp [outs, LProg.WS, Atom.WS, selEnv])
        refine pt_bind .lt (.var 13) (.var 4) (by simp [Atom.WS, selEnv]) (by simp [Atom.WS, selEnv]) (x := 1)
          (by simp [selEnv, Atom.ev, Op.app, hru]) ?_ (fun Z m hB _ _ _ _ => by simpa using one_lt_pow (by omega))
        refine pt_iteT (.var 15) (by simp [Atom.WS, selEnv]) (by simp [selEnv, Atom.ev]) ?_
          (by simp [outs, LProg.WS, Atom.WS, selEnv])
        refine pt_bind .mul (.var 11) (.var 0) (by simp [Atom.WS, selEnv]) (by simp [Atom.WS, selEnv])
          (x := ((i * d : ℕ) : ℤ)) (by simp [selEnv, Atom.ev, Op.app]) ?_
          (fun Z m _ _ hM hq _ => bnd _ (by omega) Z m hM hq)
        refine pt_bind .add (.var 16) (.var 10) (by simp [Atom.WS, selEnv]) (by simp [Atom.WS, selEnv])
          (x := ((i * d + j : ℕ) : ℤ)) (by simp [selEnv, Atom.ev, Op.app]) ?_
          (fun Z m _ _ hM hq _ => bnd _ (by omega) Z m hM hq)
        refine pt_bind .mul (.var 17) (.lit 2) (by simp [Atom.WS, selEnv]) trivial
          (x := (((i * d + j) * 2 : ℕ) : ℤ)) (by simp [selEnv, Atom.ev, Op.app]) ?_
          (fun Z m _ _ hM hq _ => bnd _ (by omega) Z m hM hq)
        refine pt_bind .add (.var 18) (.var 12) (by simp [Atom.WS, selEnv]) (by simp [Atom.WS, selEnv])
          (x := (((i * d + j) * 2 + c : ℕ) : ℤ)) (by simp [selEnv, Atom.ev, Op.app]) ?_
          (fun Z m _ _ hM hq _ => bnd _ (by omega) Z m hM hq)
        refine pt_bind .mul (.var 19) (.var 4) (by simp [Atom.WS, selEnv]) (by simp [Atom.WS, selEnv])
          (x := ((((i * d + j) * 2 + c) * u : ℕ) : ℤ)) (by simp [selEnv, Atom.ev, Op.app]) ?_
          (fun Z m _ _ hM hq _ => bnd _ (by omega) Z m hM hq)
        refine pt_bind .add (.var 5) (.var 20) (by simp [Atom.WS, selEnv]) (by simp [Atom.WS, selEnv])
          (x := ((a + ((i * d + j) * 2 + c) * u : ℕ) : ℤ)) (by simp [selEnv, Atom.ev, Op.app]) ?_
          (fun Z m _ _ hM hq _ => bnd _ (by omega) Z m hM hq)
        refine pt_bind .add (.var 21) (.var 13) (by simp [Atom.WS, selEnv]) (by simp [Atom.WS, selEnv])
          (x := ((a + (((i * d + j) * 2 + c) * u + r) : ℕ) : ℤ)) (by simp [selEnv, Atom.ev, Op.app]; ring) ?_
          (fun Z m _ _ hM hq _ => bnd _ le_rfl Z m hM hq)
        refine pt_hget (.var 22) (by simp [Atom.WS, selEnv]) (x := (((P ⟨i, hi⟩ ⟨j, hj⟩ ⟨c, hc⟩).getD r 0 : ℕ) : ℤ))
          (fun m hq => ?_) (fun m hq => ?_) ?_
        · simp only [selEnv, Atom.ev, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
          rw [hq.1.2 _ (by rw [hlen]; omega)]
          exact encAP_cell P u hP ⟨i, hi⟩ ⟨j, hj⟩ ⟨c, hc⟩ r hru
        · simp only [selEnv, Atom.ev, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
          exact hT m hq
        exact pt_eq (pt_mono (pt_outs [.var 23] (by simp [Atom.WS, selEnv])) (by simp) (by simp [argsLmax, Atom.lmax]))
          (by simp [selVal, selEnv, Atom.ev, pin_cell P U z j i c hj hi hc])
    · refine pt_mono (W := 1 + (1 + (1 + (1 + 2)))) ?_ (by norm_num) le_rfl
      · refine pt_bind .lt (.var 10) (.var 0) (by simp [Atom.WS, selEnv]) (by simp [Atom.WS, selEnv]) (x := 1)
          (by simp [selEnv, Atom.ev, Op.app, hj]) ?_ (fun Z m hB _ _ _ _ => by simpa using one_lt_pow (by omega))
        refine pt_iteT (.var 14) (by simp [Atom.WS, selEnv]) (by simp [selEnv, Atom.ev]) ?_
          (by simp [outs, LProg.WS, Atom.WS, selEnv])
        refine pt_bind .lt (.var 13) (.var 4) (by simp [Atom.WS, selEnv]) (by simp [Atom.WS, selEnv]) (x := 0)
          (by simp [selEnv, Atom.ev, Op.app, hru]) ?_ (fun Z m hB _ _ _ _ => by simp)
        refine pt_iteF (.var 15) (by simp [Atom.WS, selEnv]) (by simp [selEnv, Atom.ev]) ?_
          (by simp [outs, LProg.WS, Atom.WS, selEnv])
        have : (P ⟨i, hi⟩ ⟨j, hj⟩ ⟨c, hc⟩)[r]? = none := List.getElem?_eq_none (by rw [hP]; omega)
        exact pt_eq (pt_mono (pt_outs [.lit 0] (by simp [Atom.WS, selEnv])) (by simp) (by simp [argsLmax, Atom.lmax]))
          (by simp [selVal, Atom.ev, pin_cell P U z j i c hj hi hc, this])
  · refine pt_mono (W := 1 + (1 + 2)) ?_ (by norm_num) le_rfl
    · refine pt_bind .lt (.var 10) (.var 0) (by simp [Atom.WS, selEnv]) (by simp [Atom.WS, selEnv]) (x := 0)
        (by simp [selEnv, Atom.ev, Op.app, hj]) ?_ (fun Z m hB _ _ _ _ => by simp)
      refine pt_iteF (.var 14) (by simp [Atom.WS, selEnv]) (by simp [selEnv, Atom.ev]) ?_
        (by simp [outs, LProg.WS, Atom.WS, selEnv])
      exact pt_eq (pt_mono (pt_outs [.var 2] (by simp [Atom.WS, selEnv])) (by simp) (by simp [argsLmax, Atom.lmax]))
        (by simp [selVal, selEnv, Atom.ev, pin_out P U z j _ hj, List.getD_eq_getElem?_getD, hr])

/-- The loops of the body. -/
def selLoops : LProg := .loop (.var 8) (.loop (.var 0) (.loop (.var 9) (.loop (.var 1) selEntP)))

theorem selBody_pre {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) (U z k u a h0 : ℕ) {o : List ℤ} {Wc : ℕ}
    (hc : PT (.ite (.var 1) selLoops .skip)
      ([(d : ℤ), (U : ℤ), (z : ℤ), (k : ℤ), (u : ℤ), (a : ℤ)] ++ [(h0 : ℤ)] ++ [((h0 + k : ℕ) : ℤ)] ++
        [((2 ^ k : ℕ) : ℤ)] ++ [(2 : ℤ)]) (selQ P a h0 k) o Wc 2) :
    PT selBodyP ([(d : ℤ), (U : ℤ), (z : ℤ), (k : ℤ), (u : ℤ), (a : ℤ)] ++ [(h0 : ℤ)]) (selQ P a h0 k)
      o (1 + (2 + (1 + Wc))) 2 := by
  refine pt_bind .add (.var 6) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((h0 + k : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ hM hq _ => ?_)
  swap
  · have h1 := hq.2.1; rw [powTab_length] at h1; have := hM.2.2.2; simp only [Int.natAbs_natCast]; omega
  refine pt_hget (.var 7) (by simp [Atom.WS]) (x := ((2 ^ k : ℕ) : ℤ)) (fun m hq => ?_) (fun m hq => ?_) ?_
  · simp only [Atom.ev, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    rw [hq.2.2 _ (by rw [powTab_length]; omega), powTab_getD le_rfl]
  · simp only [Atom.ev, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    have h1 := hq.2.1; rw [powTab_length] at h1; omega
  refine pt_bind .add (.lit 2) (.lit 0) trivial trivial (x := 2) (by simp [Atom.ev, Op.app]) hc
    (fun Z m hB _ _ _ _ => ?_)
  have : 2 ^ 1 < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  simpa using this

/-- The body after the table: `2^k` rows, each `d · 2 · U` cells (nothing when `U = 0`). -/
theorem selBody_pt {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) (U z k u a h0 : ℕ)
    (hP : ∀ x y c, (P x y c).length = u) :
    PT selBodyP ([(d : ℤ), (U : ℤ), (z : ℤ), (k : ℤ), (u : ℤ), (a : ℤ)] ++ [(h0 : ℤ)]) (selQ P a h0 k)
      (GateTwin.encRows (RecordTerminalColumn.row P U z) k) (100 * 2 ^ k * (d * U + 1)) 2 := by
  have hS := (hs_selQ P a h0 k).stable
  have hR : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  by_cases hU : U = 0
  · refine pt_mono (selBody_pre P U z k u a h0 (pt_eq (pt_iteF (.var 1) (by simp [Atom.WS])
      (by simp [Atom.ev, hU]) (pt_mono pt_skip le_rfl (Nat.zero_le _))
      (by simp [selLoops, selEntP, outs, LProg.WS, Atom.WS])) ?_)) ?_ le_rfl
    · simp [GateTwin.encRows, RecordTerminalColumn.row, RecordTerminalBatch.flat, hU, encL]
    · have h1 : 1 ≤ 2 ^ k * (d * U + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [Nat.mul_assoc]; omega
  · have hU1 : 1 ≤ U := by omega
    have hloops : PT selLoops ([(d : ℤ), (U : ℤ), (z : ℤ), (k : ℤ), (u : ℤ), (a : ℤ)] ++ [(h0 : ℤ)] ++
        [((h0 + k : ℕ) : ℤ)] ++ [((2 ^ k : ℕ) : ℤ)] ++ [(2 : ℤ)]) (selQ P a h0 k)
        ((List.range (2 ^ k)).flatMap fun j => (List.range d).flatMap fun i => (List.range 2).flatMap fun c =>
          (List.range U).flatMap fun r => selVal P U z j i c r)
        (2 + 2 ^ k * (2 + d * (2 + 2 * (2 + U * (20 + 2) + 2) + 2) + 2)) 2 := by
      refine pt_mono (pt_loop (.var 8) (by simp [Atom.WS]) rfl (C := 2 ^ k) (by simp only [Atom.ev,
        List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]) hS
        (by simp [selEntP, outs, LProg.WS, Atom.WS]) _ (fun _ => 2 + d * (2 + 2 * (2 + U * (20 + 2) + 2) + 2)) 2
        (fun j _ => ?_)) (by simp) le_rfl
      refine pt_mono (pt_loop (.var 0) (by simp [Atom.WS]) rfl (C := d) (by simp [Atom.ev]) hS
        (by simp [selEntP, outs, LProg.WS, Atom.WS]) _ (fun _ => 2 + 2 * (2 + U * (20 + 2) + 2)) 2
        (fun i hi => ?_)) (by simp) le_rfl
      refine pt_mono (pt_loop (.var 9) (by simp [Atom.WS]) rfl (C := 2) (by simp [Atom.ev]) hS
        (by simp [selEntP, outs, LProg.WS, Atom.WS]) _ (fun _ => 2 + U * (20 + 2)) 2
        (fun c hc => ?_)) (by simp) le_rfl
      refine pt_mono (pt_loop (.var 1) (by simp [Atom.WS]) rfl (C := U) (by simp [Atom.ev]) hS
        (by simp [selEntP, outs, LProg.WS, Atom.WS]) (fun r => selVal P U z j i c r) (fun _ => 20) 2
        (fun r hr => ?_)) (by simp) le_rfl
      exact selEnt_pt P U z k u a h0 j i c r hP hi hc hr
    refine pt_mono (selBody_pre P U z k u a h0 (pt_eq (pt_iteT (.var 1) (by simp [Atom.WS])
      (by simp [Atom.ev, hU]) hloops (by simp [LProg.WS])) ?_)) ?_ le_rfl
    · simp only [GateTwin.encRows, row_eq, selVal]
    · have hdU : d ≤ d * U := Nat.le_mul_of_pos_right d hU1
      nlinarith [Nat.mul_le_mul_left (2 ^ k) hdU]

/-- The rows twin at one argument list. -/
theorem sel_pt {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) (U z k u a : ℕ)
    (hP : ∀ x y c, (P x y c).length = u) :
    PT selP [(d : ℤ), (U : ℤ), (z : ℤ), (k : ℤ), (u : ℤ), (a : ℤ)] (fun m => HeapAt m a (TermTwin.encAP P))
      (GateTwin.encRows (RecordTerminalColumn.row P U z) k) (108 * 2 ^ k * (d * U + 1)) (k + 3) := by
  have hR : k < 2 ^ k := Nat.lt_two_pow_self
  refine pt_mono (pt_tab (o := .mul) (v := 2) (x0 := .lit 1) (c := .var 3) (k := 6) (body := selBodyP) rfl
    (hs_heapAt _ _) trivial (by simp [Atom.WS]) rfl (fun i => ((2 ^ i : ℕ) : ℤ)) (K := k) (by simp [Atom.ev])
    (by simp [Atom.ev]) (fun i => ?_) (Bt := k + 1) (fun Z hB _ i hi => ?_)
    (fun h => selBody_pt P U z k u a h hP)) ?_ ?_
  · simp only [Op.app]; push_cast; ring
  · have h1 : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hi
    have h2 : 2 ^ k < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    simp only [Int.natAbs_natCast]; omega
  · have h1 : 2 ^ k ≤ 2 ^ k * (d * U + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_assoc 108, Nat.mul_assoc 100]; omega
  · simp only [Atom.lmax, Int.natAbs_one]; omega


end GuardTwin

end RandomSubcubic

end LinearQuerySynthesis
