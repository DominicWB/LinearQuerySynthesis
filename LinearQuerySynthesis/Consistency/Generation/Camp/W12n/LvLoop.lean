import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.LvKit

set_option autoImplicit false

/-!
# The loop over the levels

`lvLoop B body` runs, for `k = 0, …, J n - 1` (count in register `B + 15`): the atoms of level `k` (`lvAt`), the
`body`, then the steps of the two running sums (`nB k` and `nE k`, by the evaluator on `cnE`)
into registers `B + 10`, `B + 11`, and `k:= k + 1` in register `B + 4`.

* `accF f a i = a + f 0 + … + f (i - 1)`; `iB_acc`, `oc_acc`: `WireC.iB` and `WireCA.oc` are such
 sums; `accF_add`;
* `LvSt`: the registers of the loop (`n, p, r, J` in `B … B + 3`, the sums, `z` in `B + 12`, `Z` in `B + 13`, a
 carried value `w` in `B + 14`, the registers below `B` as in a base state `s0`);
* `LvBody`: what a body must do (from the 13 atoms of level `k`, take a property `U k` of the arrays and the
 tape to `U (k + 1)`, keep the registers below `B + 23`, within `cb`);
* **`lvIter_spec`**, **`lvLoop_spec`**: one level and the loop, with explicit times `cIt`, `cLoop`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12n

open Exec Gen Refined W1jB W1ga W12m

/-! ### Running sums -/

/-- `accF f a i = a + f 0 + … + f (i - 1)`. -/
def accF (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | i + 1 => accF f a i + f i

theorem iB_acc (n p r : ℕ) : ∀ i, WireC.iB n p r i = accF (WireC.nB n p) (WireC.iB n p r 0) i
  | 0 => rfl
  | i + 1 => by rw [accF, ← iB_acc n p r i]; rfl

theorem oc_acc (n p r : ℕ) : ∀ i, WireCA.oc n p r i = accF (WireCA.nE n p r) (WireCA.oc n p r 0) i
  | 0 => rfl
  | i + 1 => by rw [accF, ← oc_acc n p r i]; rfl

theorem accF_add (f : ℕ → ℕ) (a b : ℕ) : ∀ i, accF f (a + b) i = accF f a i + b
  | 0 => rfl
  | i + 1 => by rw [accF, accF, accF_add f a b i]; omega

/-! ### The loop -/

/-- The registers of the level loop. -/
def LvSt (B n p x y z w : ℕ) (s0 s : St) : Prop :=
  (∀ j < B, s.reg j = s0.reg j) ∧ s.reg B = n ∧ s.reg (B + 1) = p ∧ s.reg (B + 2) = RS.rCh n p ∧
    s.reg (B + 3) = Prm.J n ∧ s.reg (B + 10) = x ∧ s.reg (B + 11) = y ∧ s.reg (B + 12) = z ∧
    s.reg (B + 13) = ZT n p ∧ s.reg (B + 14) = w

/-- **A body of the level loop.** -/
def LvBody (B n p x0 y0 z : ℕ) (s0 : St) (U : ℕ → (ℕ → ℕ → ℤ) → List Bool → Prop) (body : Prog)
    (cb : ℕ) : Prop :=
  ∀ k < Prm.J n, ∀ t : St,
    AtomsAt t B (asP n p k ++ [accF (WireC.nB n p) x0 k, accF (WireCA.nE n p (RS.rCh n p)) y0 k, z]) (B + 13)
      (ZT n p) →
    t.reg (B + 4) = k → (∀ j < B, t.reg j = s0.reg j) → U k t.arr t.out →
    U (k + 1) (body.run t).val.arr (body.run t).val.out ∧ (∀ j < B + 23, (body.run t).val.reg j = t.reg j) ∧
      (body.run t).cost ≤ cb

/-- One level. -/
def lvIter (B : ℕ) (body : Prog) : Prog := Prog.seqs [
  lvAt B, body,
  evP B 10 (B + 13) (B + 128) (B + 21) (ge cnE 0),
  evP B 10 (B + 13) (B + 128) (B + 22) (ge cnE 1),
  .ins (.op .add (.reg (B + 10)) (.reg (B + 10)) (.reg (B + 21))),
  .ins (.op .add (.reg (B + 11)) (.reg (B + 11)) (.reg (B + 22))),
  .ins (.op .add (.reg (B + 4)) (.reg (B + 4)) (.imm 1))]

/-- **The loop over the levels** (count in register `B + 15`). -/
def lvLoop (B : ℕ) (body : Prog) : Prog := .rep (.reg (B + 15)) (lvIter B body)

/-- The time of one level. -/
def cIt (n p Y cb : ℕ) : ℕ :=
  cLvAt n p Y + cb + 8 * ((ge cnE 0).ops + 1) * AE.opC (ZT n p) * cB Y +
    8 * ((ge cnE 1).ops + 1) * AE.opC (ZT n p) * cB Y + 3 * sc Y (ZT n p)

/-- The time of the loop. -/
def cLoop (n p Y cb : ℕ) : ℕ := 2 * (Y + n + 10) + 2 + Prm.J n * (cB (Y + n + 10) + cIt n p Y cb)

theorem cnE_nB (n p k : ℕ) : (ge cnE 0).eval (asP n p k) = WireC.nB n p k := by
  rw [ge_eval _ _ (by decide), asP_eq, cnE_val]; rfl

theorem cnE_nE (n p k : ℕ) : (ge cnE 1).eval (asP n p k) = WireCA.nE n p (RS.rCh n p) k := by
  rw [ge_eval _ _ (by decide), asP_eq, cnE_val]; rfl

theorem cnE_ops0 : (ge cnE 0).ops ≤ 131 := by decide
theorem cnE_ops1 : (ge cnE 1).ops ≤ 131 := by decide

theorem getD_app10 (l : List ℕ) (x y z : ℕ) (hl : l.length = 10) (m : ℕ) (hm : m < 10) :
    (l ++ [x, y, z]).getD m 0 = l.getD m 0 := by
  rw [List.getD_append _ _ _ _ (by omega)]

theorem getD_app_hi (l : List ℕ) (x y z : ℕ) (hl : l.length = 10) :
    (l ++ [x, y, z]).getD 10 0 = x ∧ (l ++ [x, y, z]).getD 11 0 = y ∧ (l ++ [x, y, z]).getD 12 0 = z := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [List.getD_append_right _ _ _ _ (by omega), hl] <;> rfl

/-- **One level of the loop.** -/
theorem lvIter_spec (B Y n p x0 y0 z w : ℕ) (s0 : St) (U : ℕ → (ℕ → ℕ → ℤ) → List Bool → Prop) (body : Prog)
    (cb : ℕ) (hY : B + 5000 < 2 ^ Y) (hB : 1 ≤ B) (hn : s0.reg 0 = n)
    (hx : ∀ k ≤ Prm.J n, accF (WireC.nB n p) x0 k < 2 ^ ZT n p)
    (hy : ∀ k ≤ Prm.J n, accF (WireCA.nE n p (RS.rCh n p)) y0 k < 2 ^ ZT n p)
    (hb : LvBody B n p x0 y0 z s0 U body cb) (k : ℕ) (hk : k < Prm.J n) (t : St)
    (ht : LvSt B n p (accF (WireC.nB n p) x0 k) (accF (WireCA.nE n p (RS.rCh n p)) y0 k) z w s0 t)
    (h4 : t.reg (B + 4) = k) (hU : U k t.arr t.out) :
    (LvSt B n p (accF (WireC.nB n p) x0 (k + 1)) (accF (WireCA.nE n p (RS.rCh n p)) y0 (k + 1)) z w s0
        ((lvIter B body).run t).val ∧
      ((lvIter B body).run t).val.reg (B + 4) = k + 1 ∧
      U (k + 1) ((lvIter B body).run t).val.arr ((lvIter B body).run t).val.out) ∧
    ((lvIter B body).run t).cost ≤ cIt n p Y cb := by
  obtain ⟨hlo, hB0, hB1, hB2, hB3, hB10, hB11, hB12, hB13, hB14⟩ := ht
  have hJ := Prm.J_le n
  have hR : ∀ m, m ≤ 4999 → B + m < 2 ^ Y := fun m hm => by omega
  have hZ := two_le_ZT n p
  have hZn : 180 * n + 2 ≤ ZT n p := by unfold ZT; simp only [pow_one]; omega
  set x := accF (WireC.nB n p) x0 k with hxdef
  set y := accF (WireCA.nE n p (RS.rCh n p)) y0 k with hydef
  -- step 1: the atoms
  obtain ⟨⟨a1, a2, a3, a4⟩, c1⟩ := lvAt_spec B Y n p k hY hk t (by rw [hlo 0 (by omega), hn]) hB0 hB1 hB2 hB3
    h4 hB13
  set t1 := ((lvAt B).run t).val with ht1
  have hP10 : (asP n p k).length = 10 := rfl
  have hAt13 : AtomsAt t1 B (asP n p k ++ [x, y, z]) (B + 13) (ZT n p) := by
    refine ⟨fun m hm => ?_, a1.2⟩
    simp only [List.length_append, hP10, List.length_cons, List.length_nil] at hm
    obtain ⟨g10, g11, g12⟩ := getD_app_hi (asP n p k) x y z hP10
    by_cases h10 : m < 10
    · rw [getD_app10 _ x y z hP10 m h10]; exact a1.1 m (by rw [hP10]; exact h10)
    · rcases (show m = 10 ∨ m = 11 ∨ m = 12 by omega) with rfl | rfl | rfl
      · rw [g10, a2 _ (by omega), hB10]
      · rw [g11, a2 _ (by omega), hB11]
      · rw [g12, a2 _ (by omega), hB12]
  -- step 2: the body
  obtain ⟨u1, u2, c2⟩ := hb k hk t1 hAt13 (by rw [a2 _ (by omega), h4])
    (fun j hj => by rw [a2 j (by omega), hlo j hj]) (by rw [a3, a4]; exact hU)
  set t2 := (body.run t1).val with ht2
  have k2 : ∀ j, j < B + 23 → (j < B + 5 ∨ (B + 10 ≤ j ∧ j < B + 16) ∨ (B + 21 ≤ j ∧ j < B + 128)) →
      t2.reg j = t.reg j := fun j h1 h2 => by rw [u2 j h1, a2 j h2]
  have hAt2 : AtomsAt t2 B (asP n p k) (B + 13) (ZT n p) := by
    refine ⟨fun m hm => ?_, by rw [u2 _ (by omega), a1.2]⟩
    rw [hP10] at hm
    rw [u2 _ (by omega)]; exact a1.1 m (by rw [hP10]; exact hm)
  -- step 3: nB k
  have hw0 : B + 128 + scr (ge cnE 0) < 2 ^ Y := by
    unfold scr; have := cnE_ops0
    exact lt_of_le_of_lt (show B + 128 + (4 * (ge cnE 0).ops + 8) ≤ B + 4999 by omega) (hR 4999 le_rfl)
  have hw1 : B + 128 + scr (ge cnE 1) < 2 ^ Y := by
    unfold scr; have := cnE_ops1
    exact lt_of_le_of_lt (show B + 128 + (4 * (ge cnE 1).ops + 8) ≤ B + 4999 by omega) (hR 4999 le_rfl)
  have hL0 := cnE_lt n p k hk _ (ge_mem (show 0 < cnE.length by decide))
  have hL1 := cnE_lt n p k hk _ (ge_mem (show 1 < cnE.length by decide))
  obtain ⟨⟨f1, f2, f3, f4⟩, c3⟩ := evP_spec B 10 (B + 13) (B + 128) (B + 21) (ge cnE 0) (asP n p k) (ZT n p) Y
    rfl (by omega) (by omega) hZ hL0 (hR 21 (by omega)) hw0 t2 hAt2
  set t3 := ((evP B 10 (B + 13) (B + 128) (B + 21) (ge cnE 0)).run t2).val with ht3
  have hAt3 : AtomsAt t3 B (asP n p k) (B + 13) (ZT n p) := by
    refine ⟨fun m hm => ?_, by rw [f2 _ (by omega) (Or.inl (by omega)), hAt2.2]⟩
    rw [hP10] at hm
    rw [f2 _ (by omega) (Or.inl (by omega))]; exact hAt2.1 m (by rw [hP10]; exact hm)
  -- step 4: nE k
  obtain ⟨⟨g1, g2, g3, g4⟩, c4⟩ := evP_spec B 10 (B + 13) (B + 128) (B + 22) (ge cnE 1) (asP n p k) (ZT n p) Y
    rfl (by omega) (by omega) hZ hL1 (hR 22 (by omega)) hw1 t3 hAt3
  set t4 := ((evP B 10 (B + 13) (B + 128) (B + 22) (ge cnE 1)).run t3).val with ht4
  have k4 : ∀ j, j < B + 21 → (j < B + 5 ∨ (B + 10 ≤ j ∧ j < B + 16)) → t4.reg j = t.reg j := fun j h1 h2 => by
    rw [g2 j (by omega) (Or.inl (by omega)), f2 j (by omega) (Or.inl (by omega)), k2 j (by omega) (by omega)]
  have v21 : t4.reg (B + 21) = (WireC.nB n p k : ℤ) := by
    rw [g2 _ (by omega) (Or.inl (by omega)), f1, cnE_nB]
  have v22 : t4.reg (B + 22) = (WireCA.nE n p (RS.rCh n p) k : ℤ) := by rw [g1, cnE_nE]
  have hnB : WireC.nB n p k < 2 ^ ZT n p := by rw [← cnE_nB]; exact AE.lt_of_Lt hZ _ hL0
  have hnE : WireCA.nE n p (RS.rCh n p) k < 2 ^ ZT n p := by rw [← cnE_nE]; exact AE.lt_of_Lt hZ _ hL1
  have hx1 : x + WireC.nB n p k < 2 ^ ZT n p := hx (k + 1) (by omega)
  have hy1 : y + WireCA.nE n p (RS.rCh n p) k < 2 ^ ZT n p := hy (k + 1) (by omega)
  -- step 5: the first sum
  have r4x : t4.reg (B + 10) = (x : ℤ) := by rw [k4 _ (by omega) (by omega), hB10]
  obtain ⟨e5, c5⟩ := opR_spec .add (B + 10) (.reg (B + 10)) (.reg (B + 21)) t4 (Y := Y) (D := ZT n p)
    (hR 10 (by omega)) ⟨hR 10 (by omega), by rw [r4x]; exact natAbs_cast_lt (by omega)⟩
    ⟨hR 21 (by omega), by rw [v21]; exact natAbs_cast_lt hnB⟩
    (by show (t4.reg (B + 10) + t4.reg (B + 21)).natAbs < _; rw [r4x, v21]
        exact natAbs_cast_lt (m := x + WireC.nB n p k) hx1 |>.trans_le' (by push_cast; rfl))
  set t5 := t4.setReg (B + 10) (Op.app .add (Arg.val t4 (.reg (B + 10))) (Arg.val t4 (.reg (B + 21)))) with ht5
  -- step 6: the second sum
  have r5y : t5.reg (B + 11) = (y : ℤ) := by rw [ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k4 _ (by omega) (by omega), hB11]
  have r5e : t5.reg (B + 22) = (WireCA.nE n p (RS.rCh n p) k : ℤ) := by rw [ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), v22]
  obtain ⟨e6, c6⟩ := opR_spec .add (B + 11) (.reg (B + 11)) (.reg (B + 22)) t5 (Y := Y) (D := ZT n p)
    (hR 11 (by omega)) ⟨hR 11 (by omega), by rw [r5y]; exact natAbs_cast_lt (by omega)⟩
    ⟨hR 22 (by omega), by rw [r5e]; exact natAbs_cast_lt hnE⟩
    (by show (t5.reg (B + 11) + t5.reg (B + 22)).natAbs < _; rw [r5y, r5e]
        exact natAbs_cast_lt (m := y + WireCA.nE n p (RS.rCh n p) k) hy1 |>.trans_le' (by push_cast; rfl))
  set t6 := t5.setReg (B + 11) (Op.app .add (Arg.val t5 (.reg (B + 11))) (Arg.val t5 (.reg (B + 22)))) with ht6
  -- step 7: the next level
  have r6k : t6.reg (B + 4) = (k : ℤ) := by
    rw [ht6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k4 _ (by omega) (by omega), h4]
  obtain ⟨e7, c7⟩ := opR_spec .add (B + 4) (.reg (B + 4)) (.imm 1) t6 (Y := Y) (D := ZT n p)
    (hR 4 (by omega)) ⟨hR 4 (by omega), by rw [r6k]; exact natAbs_cast_lt (lt_pow_of_le (by omega))⟩
    (by show (1 : ℤ).natAbs < _; simpa using lt_pow_of_le (show 1 ≤ ZT n p by omega))
    (by show (t6.reg (B + 4) + 1).natAbs < _; rw [r6k]
        exact natAbs_cast_lt (m := k + 1) (lt_pow_of_le (by omega)) |>.trans_le' (by push_cast; rfl))
  set t7 := t6.setReg (B + 4) (Op.app .add (Arg.val t6 (.reg (B + 4))) (Arg.val t6 (.imm 1))) with ht7
  -- the final state
  have k7 : ∀ j, j < B + 21 → (j < B + 4 ∨ (B + 12 ≤ j ∧ j < B + 16)) → t7.reg j = t.reg j := fun j h1 h2 => by
    rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      k4 j h1 (by omega)]
  let Qf : St → Prop := fun t' =>
    LvSt B n p (accF (WireC.nB n p) x0 (k + 1)) (accF (WireCA.nE n p (RS.rCh n p)) y0 (k + 1)) z w s0 t' ∧
      t'.reg (B + 4) = k + 1 ∧ U (k + 1) t'.arr t'.out
  have hfin : Qf t7 := by
    refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [k7 j (by omega) (by omega), hlo j hj]
    · rw [k7 _ (by omega) (by omega), hB0]
    · rw [k7 _ (by omega) (by omega), hB1]
    · rw [k7 _ (by omega) (by omega), hB2]
    · rw [k7 _ (by omega) (by omega), hB3]
    · rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
      show t4.reg (B + 10) + t4.reg (B + 21) = _
      rw [r4x, v21, accF]; push_cast; rfl
    · rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
      show t5.reg (B + 11) + t5.reg (B + 22) = _
      rw [r5y, r5e, accF]; push_cast; rfl
    · rw [k7 _ (by omega) (by omega), hB12]
    · rw [k7 _ (by omega) (by omega), hB13]
    · rw [k7 _ (by omega) (by omega), hB14]
    · rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show t6.reg (B + 4) + 1 = _; rw [r6k]
    · have ea : t7.arr = t2.arr := by
        rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, g3, f3]
      have eo : t7.out = t2.out := by
        rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, g4, f4]
      rw [ea, eo]; exact u1
  have key := chain (Q := Qf) rfl c1 <| chain (Q := Qf) rfl c2 <| chain (Q := Qf) rfl c3 <|
    chain (Q := Qf) rfl c4 <| chain (Q := Qf) e5 c5 <| chain (Q := Qf) e6 c6 <| chain (Q := Qf) e7 c7 <|
    chain_nil (Q := Qf) hfin
  refine ⟨key.1, key.2.trans ?_⟩
  unfold cIt
  simp only [sc]
  omega

/-- **The loop over the levels.** -/
theorem lvLoop_spec (B Y n p x0 y0 z w : ℕ) (s0 : St) (U : ℕ → (ℕ → ℕ → ℤ) → List Bool → Prop) (body : Prog)
    (cb : ℕ) (hY : B + 5000 < 2 ^ Y) (hB : 1 ≤ B) (hn : s0.reg 0 = n)
    (hx : ∀ k ≤ Prm.J n, accF (WireC.nB n p) x0 k < 2 ^ ZT n p)
    (hy : ∀ k ≤ Prm.J n, accF (WireCA.nE n p (RS.rCh n p)) y0 k < 2 ^ ZT n p)
    (hb : LvBody B n p x0 y0 z s0 U body cb) (t : St) (ht : LvSt B n p x0 y0 z w s0 t)
    (h4 : t.reg (B + 4) = 0) (h15 : t.reg (B + 15) = Prm.J n) (hU : U 0 t.arr t.out) :
    (LvSt B n p (accF (WireC.nB n p) x0 (Prm.J n)) (accF (WireCA.nE n p (RS.rCh n p)) y0 (Prm.J n)) z w s0
        ((lvLoop B body).run t).val ∧
      ((lvLoop B body).run t).val.reg (B + 4) = Prm.J n ∧
      U (Prm.J n) ((lvLoop B body).run t).val.arr ((lvLoop B body).run t).val.out) ∧
    ((lvLoop B body).run t).cost ≤ cLoop n p Y cb := by
  have hJ := Prm.J_le n
  obtain ⟨tb1, _, _⟩ := two_pow_big n
  have hW : 2 ^ (n + 10) ≤ 2 ^ (Y + n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hYW : 2 ^ Y ≤ 2 ^ (Y + n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let I : ℕ → St → Prop := fun k s =>
    LvSt B n p (accF (WireC.nB n p) x0 k) (accF (WireCA.nE n p (RS.rCh n p)) y0 k) z w s0 s ∧
      s.reg (B + 4) = k ∧ U k s.arr s.out
  have h := rep_spec (B + 15) (lvIter B body) (Prm.J n) (Y + n + 10) (cIt n p Y cb) I (by omega) (by omega)
    (by omega) (fun k hk s ⟨h1, h2, h3⟩ => lvIter_spec B Y n p x0 y0 z w s0 U body cb hY hB hn hx hy hb k hk s
      h1 h2 h3) t ⟨ht, h4, hU⟩ h15
  exact ⟨h.1, h.2⟩

end W12n

end IBC

end LinearQuerySynthesis

