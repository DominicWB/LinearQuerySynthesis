import LinearQuerySynthesis.Consistency.TerminalRows.W5r.FrontPT
set_option autoImplicit false

/-!
* `fenc_eq`: the TwinLX encoding of `WiredTerminalFloor.block d Q E` in closed form `fenc d Q E`;
  `fenc_twin`: one list program writes it from `[d, Q, E]`.
* `pow_twin`: one list program writes `2^0, …, 2^(n-1)` from `[n]`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC

/-! ## Closed form -/

def fstep (i : ℕ) : List ℤ :=
  [4, 2 * (i : ℤ), 2 * (i : ℤ), 0, 4, 2 * (i : ℤ) + 1, 2 * (i : ℤ) + 1, 0, 2, -2, -1, 0, 2, -4, -1, 0]

def fentry (Q E k : ℕ) : List ℤ :=
  [1, (Q : ℤ), 0, 0, 1, 0, 0, 0] ++ ((List.range k).flatMap fstep ++
    [4, -2 - 4 * (k : ℤ), -1, 0, 5, -1, 2 * (E : ℤ) + 2, 0, 6, -1, 0, 0])

/-- **The floor block's encoding.** -/
def fenc (d Q E : ℕ) : List ℤ := (List.range (d + 1)).flatMap (fentry Q E)

theorem size_acc (k : ℕ) : (WiredTerminalFloor.acc k).size = 4 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [WiredTerminalFloor.acc, WExp.size, WiredTerminalFloor.sq, ih]; omega

@[simp] theorem opd_var (n t : ℕ) : TwinLX.opd n (.var t) = (t : ℤ) := rfl
@[simp] theorem opd_cst (n : ℕ) (c : ℤ) : TwinLX.opd n (.cst c) = -(n : ℤ) := rfl
@[simp] theorem opd_add (n : ℕ) (a b : WExp) : TwinLX.opd n (.add a b) = -(n : ℤ) := rfl
@[simp] theorem opd_mul (n : ℕ) (a b : WExp) : TwinLX.opd n (.mul a b) = -(n : ℤ) := rfl
@[simp] theorem opd_sar (n : ℕ) (a : WExp) (c : ℕ) : TwinLX.opd n (.sar a c) = -(n : ℤ) := rfl

theorem opd_acc (n k : ℕ) : TwinLX.opd n (WiredTerminalFloor.acc k) = -(n : ℤ) := by cases k <;> rfl

theorem encWE_acc (k : ℕ) :
    TwinLX.encWE (WiredTerminalFloor.acc k) = [1, 0, 0, 0] ++ (List.range k).flatMap fstep := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ← List.append_assoc, ← ih]
    simp only [WiredTerminalFloor.acc, TwinLX.encWE, WiredTerminalFloor.sq, opd_var, opd_mul, opd_add,
      opd_acc, WExp.size, fstep, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.append_assoc, List.cons_append]
    push_cast; rfl

theorem encLE_term (Q E k : ℕ) :
    TwinLX.encLE (.e (WiredTerminalFloor.term Q E k)) = fentry Q E k := by
  simp only [WiredTerminalFloor.term, TwinLX.encLE, TwinLX.encWE, encWE_acc, opd_acc, opd_cst, opd_mul,
    opd_sar, size_acc, fentry, List.append_assoc, List.cons_append, List.nil_append]
  push_cast
  ring_nf

theorem fenc_eq (d Q E : ℕ) :
    TwinLX.encLEs ((WiredTerminalFloor.block d Q E).map Refined.LX.LE.e) = fenc d Q E := by
  rw [TwinLX.encLEs, WiredTerminalFloor.block,
    Gen.ofFn_eq_range (d + 1) (fun k => WiredTerminalFloor.term Q E k), List.map_map, List.flatMap_map,
    fenc]
  exact List.flatMap_congr (fun k _ => encLE_term Q E k)

/-! ## The program -/

theorem natAbs_lt_two_pow {v : ℤ} {B Z : ℕ} (h : v.natAbs ≤ B) (hB : B ≤ Z) : v.natAbs < 2 ^ Z :=
  lt_of_le_of_lt (h.trans hB) Nat.lt_two_pow_self

def fInnerP : LProg :=
  chain [.bd .mul (.lit 2) (.var 5), .bd .add (.var 6) (.lit 1)]
    (outsP [.lit 4, .var 6, .var 6, .lit 0, .lit 4, .var 7, .var 7, .lit 0, .lit 2, .lit (-2), .lit (-1),
      .lit 0, .lit 2, .lit (-4), .lit (-1), .lit 0])

def fTailP : LProg :=
  chain [.bd .mul (.lit 4) (.var 4), .bd .sub (.lit (-2)) (.var 5), .bd .mul (.lit 2) (.var 2),
      .bd .add (.var 7) (.lit 2)]
    (outsP [.lit 4, .var 6, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 8, .lit 0, .lit 6, .lit (-1), .lit 0,
      .lit 0])

def fBodyP : LProg :=
  .seq (outsP [.lit 1, .var 1, .lit 0, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0])
    (.seq (.loop (.var 4) fInnerP) fTailP)

/-- The program of `fenc` (parameters `[d, Q, E]`). -/
def fencP : LProg := chain [.bd .add (.var 0) (.lit 1)] (.loop (.var 3) fBodyP)

/-- The fit width of `fenc`. -/
def fB (d E : ℕ) : ℕ := 4 * d + 2 * E + 8

theorem fInner_PT (d Q E k i : ℕ) (hk : k ≤ d) (hi : i < k) :
    PT fInnerP 6 ([(d : ℤ), (Q : ℤ), (E : ℤ), (d : ℤ) + 1] ++ [(k : ℤ)] ++ [(i : ℤ)]) (fun _ => True)
      (fstep i) 34 (fB d E) := by
  have h := PT.outs (k := 6 + 2) (P := fun _ => True)
    (X := [(d : ℤ), (Q : ℤ), (E : ℤ), (d : ℤ) + 1, (k : ℤ), (i : ℤ), 2 * (i : ℤ), 2 * (i : ℤ) + 1])
    [.lit 4, .var 6, .var 6, .lit 0, .lit 4, .var 7, .var 7, .lit 0, .lit 2, .lit (-2), .lit (-1),
      .lit 0, .lit 2, .lit (-4), .lit (-1), .lit 0]
    (by simp [Atom.WS]) (fB d E) (by simp [Atom.lmax, fB]) (fstep i) (by simp [Atom.ev, fstep])
  refine PT.chain (ss := [.bd .mul (.lit 2) (.var 5), .bd .add (.var 6) (.lit 1)]) h
    (by simp [cWS, Stp.WS, Atom.WS]) (fun m _ => by simp [cEnv, Stp.val, Atom.ev, Op.app])
    (fun Z m _ hB _ _ => ?_)
  simp only [cOK, Stp.OK, Stp.val, Atom.ev, Op.app, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, List.cons_append, List.nil_append, Option.getD_some, and_true]
  exact ⟨natAbs_lt_two_pow (B := fB d E) (by unfold fB; omega) hB,
    natAbs_lt_two_pow (B := fB d E) (by unfold fB; omega) hB⟩

theorem fTail_PT (d Q E k : ℕ) (hk : k ≤ d) :
    PT fTailP 5 ([(d : ℤ), (Q : ℤ), (E : ℤ), (d : ℤ) + 1] ++ [(k : ℤ)]) (fun _ => True)
      [4, -2 - 4 * (k : ℤ), -1, 0, 5, -1, 2 * (E : ℤ) + 2, 0, 6, -1, 0, 0] 28 (fB d E) := by
  have h := PT.outs (k := 5 + 4) (P := fun _ => True)
    (X := [(d : ℤ), (Q : ℤ), (E : ℤ), (d : ℤ) + 1, (k : ℤ), 4 * (k : ℤ), -2 - 4 * (k : ℤ), 2 * (E : ℤ),
      2 * (E : ℤ) + 2])
    [.lit 4, .var 6, .lit (-1), .lit 0, .lit 5, .lit (-1), .var 8, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]
    (by simp [Atom.WS]) (fB d E) (by simp [Atom.lmax, fB]) _ rfl
  refine PT.chain (ss := [.bd .mul (.lit 4) (.var 4), .bd .sub (.lit (-2)) (.var 5),
      .bd .mul (.lit 2) (.var 2), .bd .add (.var 7) (.lit 2)]) h
    (by simp [cWS, Stp.WS, Atom.WS]) (fun m _ => by simp [cEnv, Stp.val, Atom.ev, Op.app])
    (fun Z m _ hB _ _ => ?_)
  simp only [cOK, Stp.OK, Stp.val, Atom.ev, Op.app, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, List.cons_append, List.nil_append, Option.getD_some, and_true]
  refine ⟨natAbs_lt_two_pow (B := fB d E) (by unfold fB; omega) hB,
    natAbs_lt_two_pow (B := fB d E) (by unfold fB; omega) hB,
    natAbs_lt_two_pow (B := fB d E) (by unfold fB; omega) hB,
    natAbs_lt_two_pow (B := fB d E) (by unfold fB; omega) hB⟩

theorem fBody_PT (d Q E k : ℕ) (hk : k < d + 1) :
    PT fBodyP 5 ([(d : ℤ), (Q : ℤ), (E : ℤ), (d : ℤ) + 1] ++ [(k : ℤ)]) (fun _ => True)
      (fentry Q E k) (46 + 36 * d) (fB d E) := by
  have hA := PT.outs (k := 5) (P := fun _ => True)
    (X := [(d : ℤ), (Q : ℤ), (E : ℤ), (d : ℤ) + 1] ++ [(k : ℤ)])
    [.lit 1, .var 1, .lit 0, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0] (by simp [Atom.WS]) (fB d E)
    (by simp [Atom.lmax, fB]) [1, (Q : ℤ), 0, 0, 1, 0, 0, 0] (by simp [Atom.ev])
  have hL := PT.loop hmp_true k (.var 4) (by simp [Atom.WS]) rfl (by simp) (by simp [Atom.ev])
    (by simp [fInnerP, chain, LProg.WS, Atom.WS, outsP]) fstep 34 (fB d E)
    (fun i hi => fInner_PT d Q E k i (by omega) hi)
  refine (PT.seq hmp_true hA (PT.seq hmp_true hL (fTail_PT d Q E k (by omega)))).mono (fun _ h => h)
    (by simp [fentry]) (by simp only [List.length_cons, List.length_nil]; nlinarith) (by simp)

/-- **The floor block's encoding, pinned.** -/
theorem fenc_PT (d Q E : ℕ) :
    PT fencP 3 [(d : ℤ), (Q : ℤ), (E : ℤ)] (fun _ => True) (fenc d Q E) (100 * (d + 1) ^ 2) (fB d E) := by
  have hL := PT.loop hmp_true (d + 1) (.var 3) (X := [(d : ℤ), (Q : ℤ), (E : ℤ), (d : ℤ) + 1])
    (by simp [Atom.WS]) rfl (by simp) (by simp [Atom.ev])
    (by simp [fBodyP, fInnerP, fTailP, chain, LProg.WS, Atom.WS, outsP]) (fentry Q E) (46 + 36 * d) (fB d E)
    (fun k hk => fBody_PT d Q E k hk)
  refine (PT.chain (ss := [.bd .add (.var 0) (.lit 1)]) hL (by simp [cWS, Stp.WS, Atom.WS])
    (fun m _ => by simp [cEnv, Stp.val, Atom.ev, Op.app]) (fun Z m _ hB _ _ => ?_)).mono (fun _ h => h) rfl
    ?_ le_rfl
  · simp only [cOK, Stp.OK, Atom.ev, Op.app, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, and_true]
    exact natAbs_lt_two_pow (B := fB d E) (by unfold fB; omega) hB
  · simp only [cCost, Stp.cost]; nlinarith

/-- **The floor block's encoding** (uniform program, memory-free precondition). -/
theorem fenc_twin (d Q E : ℕ) :
    IsTwin fencP 3 (fun xs _ => xs = [(d : ℤ), (Q : ℤ), (E : ℤ)])
      (fun _ _ => TwinLX.encLEs ((WiredTerminalFloor.block d Q E).map Refined.LX.LE.e))
      (fun _ => 100 * (d + 1) ^ 2) (fun _ => fB d E) :=
  TW5.weaken (fenc_PT d Q E) (fun _ _ _ h => ⟨h, trivial⟩) (fun _ _ _ _ => (fenc_eq d Q E).symm)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

/-! ## Powers of two -/

/-- At `[n, i]`: `1` if `i = 0`, else twice the last output cell. -/
def powBodyP : LProg :=
  .ite (.var 1) (.blen (.bind .sub (.var 2) (.lit 1) (.bget (.var 3) (.bind .mul (.var 4) (.lit 2) (.out (.var 5))))))
    (.out (.lit 1))

/-- The program of the powers `2^0, …, 2^(n-1)` (parameter `[n]`). -/
def powP : LProg := .loop (.var 0) powBodyP

def pows (n : ℕ) : List ℤ := (List.range n).map fun t => (2 : ℤ) ^ t

theorem powBody_twin (n : ℕ) :
    IsTwin powBodyP 2 (fun ys m => ∃ i : ℕ, ys = [(n : ℤ), (i : ℤ)] ∧ i < n ∧
        (0 < i → ∃ l, m.buf = l ++ [(2 : ℤ) ^ (i - 1)]))
      (fun ys _ => [(2 : ℤ) ^ (ys.getD 1 0).toNat]) (fun _ => 8) (fun _ => n + 2) := by
  refine TW5.ofFits (by simp [powBodyP, LProg.WS, Atom.WS]) ?_ ?_ ?_
    (fun _ => by simp [powBodyP, LProg.lmax, Atom.lmax])
  · rintro ys m - ⟨i, rfl, hi, hl⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp [powBodyP, LProg.run, Atom.ev]
    · obtain ⟨l, hl⟩ := hl hpos
      have hne : (i : ℤ) ≠ 0 := by omega
      simp only [powBodyP, LProg.run, Atom.ev, Op.app, hne, ne_eq, not_false_eq_true, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, List.cons_append,
        List.nil_append, Option.getD_some, Int.toNat_natCast]
      rw [hl]
      have e : (((l ++ [(2 : ℤ) ^ (i - 1)]).length : ℤ) - 1).toNat = l.length := by simp
      rw [e, List.getElem?_append_right (le_refl _), Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      rw [← pow_succ, Nat.sub_add_cancel hpos]
  · rintro ys m - ⟨i, rfl, hi, hl⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp [powBodyP, LProg.work, Atom.ev]
    · simp [powBodyP, LProg.work, Atom.ev, show i ≠ 0 by omega]
  · rintro Z ys m - ⟨i, rfl, hi, hl⟩ hB _ hM h1 _
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp only [powBodyP, LProg.Fits, Atom.ev]
      simp; omega
    · obtain ⟨l, hl⟩ := hl hpos
      have hne : (i : ℤ) ≠ 0 := by omega
      have hb := hM.2.2.1
      simp only [powBodyP, LProg.Fits, Atom.ev, Op.app, hne, ne_eq, not_false_eq_true, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, List.cons_append,
        List.nil_append, Option.getD_some]
      rw [hl] at hb h1 ⊢
      have e : (((l ++ [(2 : ℤ) ^ (i - 1)]).length : ℤ) - 1).toNat = l.length := by simp
      rw [e, List.getElem?_append_right (le_refl _), Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some, List.length_append, List.length_singleton]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [← pow_succ, Nat.sub_add_cancel hpos, Int.natAbs_pow]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **The powers of two** `2^0, …, 2^(n-1)`. -/
theorem pow_twin (n : ℕ) :
    IsTwin powP 1 (fun xs _ => xs = [(n : ℤ)]) (fun _ _ => pows n) (fun _ => 2 + 10 * n)
      (fun _ => n + 2) := by
  refine TW5.loop (.var 0) (by simp [Atom.WS]) (powBody_twin n)
    (fun _ m i m' => m'.buf = m.buf ++ pows i) (fun _ i => [(2 : ℤ) ^ i])
    (fun _ _ _ _ => by simp [pows]) ?_ ?_ ?_ ?_ rfl
  · rintro xs m i m' - rfl hi hI
    simp only [Atom.ev, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      Int.toNat_natCast] at hi
    refine ⟨⟨i, rfl, hi, fun hpos => ⟨m.buf ++ pows (i - 1), ?_⟩⟩, by simp, ?_⟩
    · rw [hI, List.append_assoc]
      congr 1
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp [pows, List.range_succ]
    · rw [show ([(n : ℤ)] ++ [(i : ℤ)]) = [(n : ℤ), (i : ℤ)] from rfl,
        (powBody_twin n).run _ _ rfl ⟨i, rfl, hi, fun hpos => ?_⟩, hI]
      · simp [pows, List.range_succ]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        exact ⟨m.buf ++ pows j, by rw [hI, List.append_assoc]; simp [pows, List.range_succ]⟩
  · rintro xs m - rfl
    simp [Atom.ev, pows, List.map_eq_flatMap]
  · rintro xs m - rfl
    simp only [Atom.ev, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      Int.toNat_natCast]
    have := sum_range_le n 10 (fun j => 8 + 2) (fun _ _ => le_rfl)
    simp at this ⊢; omega
  · rintro xs m i - rfl - ; exact le_rfl

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
