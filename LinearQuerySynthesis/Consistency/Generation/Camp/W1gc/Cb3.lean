import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.LvKit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA1
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.Bound
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Cb2

set_option autoImplicit false

/-! Supporting definitions and lemmas (`setArr_arr'`, `Wp1`, `s_eq_it`, `s_eq_it2`, `p1Body_spec`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

theorem setArr_arr' (s : St) (A i : ℕ) (x : ℤ) (B : ℕ) :
    (s.setArr A i x).arr B = if B = A then Function.update (s.arr A) i x else s.arr B := by
  by_cases h : B = A
  · subst h; simp [St.setArr]
  · simp [St.setArr, h]

/-- The registers written by one level of pass 1. -/
def Wp1 (B j : ℕ) : Prop :=
  j = B + 12 ∨ j = B + 15 ∨ j = B + 16 ∨ j = B + 17 ∨ j = B + 18 ∨ j = B + 19 ∨ (B + 24 ≤ j ∧ j ≤ B + 29) ∨
    j = B + 34 ∨ j = B + 35

theorem s_eq_it (n k : ℕ) : Prm.s n (k + 1) = itS n (Prm.J n - k - 1) / 128 := by
  show scheduleNext^[Prm.J n - (k + 1)] (2 ^ n) / 128 = _; rw [Nat.sub_sub]

theorem s_eq_it2 (n k : ℕ) : Prm.s n (k + 1 + 1) = itS n (Prm.J n - k - 1 - 1) / 128 := by
  show scheduleNext^[Prm.J n - (k + 1 + 1)] (2 ^ n) / 128 = _; rw [Nat.sub_sub, Nat.sub_sub]


set_option maxHeartbeats 2000000 in
/-- **One level of pass 1.** -/
theorem p1Body_spec (B a Y n p k : ℕ) (hY : B + 128 + ScC < 2 ^ Y) (ha : a + 8 < 2 ^ Y)
    (hk : k < Prm.J n) (u : St) (h12 : u.reg (B + 12) = (k : ℤ))
    (h15 : u.reg (B + 15) = (WireC.iB n p (RS.rCh n p) k : ℤ)) (h16 : u.reg (B + 16) = (AddrC.kL n k : ℤ))
    (h17 : u.reg (B + 17) = (ocR n p (RS.rCh n p) k : ℤ)) (h20 : u.reg (B + 20) = (n : ℤ))
    (h21 : u.reg (B + 21) = (p : ℤ)) (h22 : u.reg (B + 22) = (RS.rCh n p : ℤ))
    (h23 : u.reg (B + 23) = (Prm.J n : ℤ)) (h33 : u.reg (B + 33) = (ZT n p : ℤ))
    (hAd : ∀ v ≤ Prm.J n, u.arr a v = (itS n v : ℤ)) :
    (((p1Body B a).run u).val.reg (B + 12) = ((k + 1 : ℕ) : ℤ) ∧
      ((p1Body B a).run u).val.reg (B + 15) = (WireC.iB n p (RS.rCh n p) (k + 1) : ℤ) ∧
      ((p1Body B a).run u).val.reg (B + 16) = (AddrC.kL n (k + 1) : ℤ) ∧
      ((p1Body B a).run u).val.reg (B + 17) = (ocR n p (RS.rCh n p) (k + 1) : ℤ) ∧
      (∀ m, 1 ≤ m → m ≤ 7 → ((p1Body B a).run u).val.arr (a + m) = Function.update (u.arr (a + m)) k (lvA n p k m)) ∧
      (∀ A, (A < a + 1 ∨ a + 7 < A) → ((p1Body B a).run u).val.arr A = u.arr A) ∧
      (∀ j, j < B + 128 → ¬ Wp1 B j → ((p1Body B a).run u).val.reg j = u.reg j) ∧
      ((p1Body B a).run u).val.out = u.out) ∧
      ((p1Body B a).run u).cost ≤ cp1 n p Y (Y + ZT n p) := by
  set Z := ZT n p with hZdef
  have hZe : Z = 1048576 * (n + p + 1) + 2 := by rw [hZdef]; unfold ZT; simp only [pow_one]
  set Yw := Y + Z with hYw
  have hYle : ∀ x, x < 2 ^ Y → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hZle : ∀ x, x < 2 ^ Z → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hR : ∀ j, j ≤ 128 + ScC → B + j < 2 ^ Yw := fun j hj => hYle _ (by omega)
  have hRY : ∀ j, j ≤ 128 + ScC → B + j < 2 ^ Y := fun j hj => by omega
  have hZpow : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hJ := Prm.J_le n
  have hn2 : 2 ^ n < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hkL : AddrC.kL n k ≤ 2 ^ n := _root_.LinearQuerySynthesis.IBC.W12n.kL_le n k (by omega)
  have hkL1 : AddrC.kL n (k + 1) ≤ 2 ^ n := _root_.LinearQuerySynthesis.IBC.W12n.kL_le n (k + 1) (by omega)
  have hs1 : Prm.s n (k + 1) ≤ 2 ^ n := _root_.LinearQuerySynthesis.Gen.AsmT.s_le_top n (k + 1)
  have hs2 : Prm.s n (k + 1 + 1) ≤ 2 ^ n := _root_.LinearQuerySynthesis.Gen.AsmT.s_le_top n (k + 1 + 1)
  have hkL1e : AddrC.kL n (k + 1) = AddrC.kL n k + Prm.s n (k + 1) := rfl
  have heS : Bin.PrmB.eS n p (k + 1) < 2 ^ Z := lt_of_le_of_lt (_root_.LinearQuerySynthesis.IBC.W12n.eS_le4096 n p (k + 1)) (lt_of_le_of_lt (by omega) hZpow)
  have hiB : WireC.iB n p (RS.rCh n p) (k + 1) < 2 ^ Z := lt_Z n p _ 397 (_root_.LinearQuerySynthesis.IBC.W12n.iB_le n p (k + 1) (by omega)) (by norm_num)
  have hiB0 : WireC.iB n p (RS.rCh n p) k < 2 ^ Z := lt_Z n p _ 397 (_root_.LinearQuerySynthesis.IBC.W12n.iB_le n p k (by omega)) (by norm_num)
  have hoc : ocR n p (RS.rCh n p) (k + 1) < 2 ^ Z :=
    lt_Z n p _ 420 ((ocR_le _ _ _ _).trans (oc_le n p (k + 1) (by omega))) (by norm_num)
  have hoc0 : ocR n p (RS.rCh n p) k < 2 ^ Z :=
    lt_Z n p _ 420 ((ocR_le _ _ _ _).trans (oc_le n p k (by omega))) (by norm_num)
  have hit1 : itS n (Prm.J n - k - 1) < 2 ^ Z := lt_of_le_of_lt (itS_le n _) hn2
  have hit2 : itS n (Prm.J n - k - 1 - 1) < 2 ^ Z := lt_of_le_of_lt (itS_le n _) hn2
  have hsc0 : scr (ge cpE 0) ≤ ScC := by
    have := scr_le_of_mem (ge_mem (es := cpE) (j := 0) (by decide)); unfold ScC; omega
  have hsc1 : scr (ge cnE 0) ≤ ScC := by
    have := scr_le_of_mem (ge_mem (es := cnE) (j := 0) (by decide)); unfold ScC; omega
  have hsc2 : scr (ge cnE 1) ≤ ScC := by
    have := scr_le_of_mem (ge_mem (es := cnE) (j := 1) (by decide)); unfold ScC; omega
  have cast_lt : ∀ {x : ℕ}, x < 2 ^ Z → ((x : ℕ) : ℤ).natAbs < 2 ^ Z := fun h => natAbs_cast_lt h
  -- step 1: atom i
  obtain ⟨e1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + 24) (B + 12) Yw Z (hR 24 (by omega)) (hR 12 (by omega)) u
    (by rw [h12]; exact cast_lt (lt_of_lt_of_le hk (by omega) |>.trans hZpow))
  set u1 := u.setReg (B + 24) (u.reg (B + 12)) with hu1
  -- step 2: atom kL k
  obtain ⟨e2, c2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + 25) (B + 16) Yw Z (hR 25 (by omega)) (hR 16 (by omega)) u1
    (by rw [hu1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h16]; exact cast_lt (lt_of_le_of_lt hkL hn2))
  set u2 := u1.setReg (B + 25) (u1.reg (B + 16)) with hu2
  have r2 : ∀ j, j ≠ B + 24 → j ≠ B + 25 → u2.reg j = u.reg j := fun j a b => by
    rw [hu2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ b, hu1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ a]
  -- step 3: J - k
  obtain ⟨e3, c3⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .monus (B + 18) (.reg (B + 23)) (.reg (B + 12)) u2 (Y := Yw) (D := Z) (hR 18 (by omega))
    ⟨hR 23 (by omega), by rw [r2 _ (by omega) (by omega), h23]; exact cast_lt (lt_of_le_of_lt (by omega) hZpow)⟩
    ⟨hR 12 (by omega), by rw [r2 _ (by omega) (by omega), h12]; exact cast_lt (lt_of_le_of_lt (by omega) hZpow)⟩
    (by show (max (u2.reg (B + 23) - u2.reg (B + 12)) 0).natAbs < _
        rw [r2 _ (by omega) (by omega), r2 _ (by omega) (by omega), h23, h12, monus_nat]
        exact cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set u3 := u2.setReg (B + 18) (Op.app .monus (Arg.val u2 (.reg (B + 23))) (Arg.val u2 (.reg (B + 12)))) with hu3
  have r3 : u3.reg (B + 18) = ((Prm.J n - k : ℕ) : ℤ) := by
    rw [hu3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show max (u2.reg (B + 23) - u2.reg (B + 12)) 0 = _
    rw [r2 _ (by omega) (by omega), r2 _ (by omega) (by omega), h23, h12, monus_nat]
  -- step 4: J - k - 1
  obtain ⟨e4, c4⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .monus (B + 18) (.reg (B + 18)) (.imm 1) u3 (Y := Yw) (D := Z) (hR 18 (by omega))
    ⟨hR 18 (by omega), by rw [r3]; exact cast_lt (lt_of_le_of_lt (by omega) hZpow)⟩
    (by show (1 : ℤ).natAbs < _; simp; omega)
    (by show (max (u3.reg (B + 18) - 1) 0).natAbs < _
        rw [r3, monus_one]; exact cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set u4 := u3.setReg (B + 18) (Op.app .monus (Arg.val u3 (.reg (B + 18))) (Arg.val u3 (.imm 1))) with hu4
  have r4 : u4.reg (B + 18) = ((Prm.J n - k - 1 : ℕ) : ℤ) := by
    rw [hu4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show max (u3.reg (B + 18) - 1) 0 = _; rw [r3, monus_one]
  have a4 : u4.arr = u.arr := rfl
  -- step 5: read itS n (J - k - 1)
  obtain ⟨e5, c5⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rdA_spec (B + 19) a (B + 18) Yw Z (hR 19 (by omega)) (hYle _ (by omega)) (hR 18 (by omega)) u4
    (Prm.J n - k - 1) r4 (hZle _ (lt_of_le_of_lt (by omega) hZpow))
    (by rw [a4, hAd _ (by omega)]; exact cast_lt hit1)
  set u5 := u4.setReg (B + 19) (u4.arr a (Prm.J n - k - 1)) with hu5
  have r5 : u5.reg (B + 19) = (itS n (Prm.J n - k - 1) : ℤ) := by
    rw [hu5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, a4, hAd _ (by omega)]
  -- step 6: sL k
  obtain ⟨e6, c6⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .div (B + 26) (.reg (B + 19)) (.imm 128) u5 (Y := Yw) (D := Z) (hR 26 (by omega))
    ⟨hR 19 (by omega), by rw [r5]; exact cast_lt hit1⟩
    (by show (128 : ℤ).natAbs < _; simpa using lt_of_le_of_lt (show 128 ≤ Z by omega) hZpow)
    (by show (u5.reg (B + 19) / 128).natAbs < _; rw [r5, _root_.LinearQuerySynthesis.IBC.W12n.div128_cast]
        exact cast_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hit1))
  set u6 := u5.setReg (B + 26) (Op.app .div (Arg.val u5 (.reg (B + 19))) (Arg.val u5 (.imm 128))) with hu6
  have r6 : u6.reg (B + 26) = (AddrC.sL n k : ℤ) := by
    rw [hu6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show u5.reg (B + 19) / 128 = _; rw [r5, _root_.LinearQuerySynthesis.IBC.W12n.div128_cast]
    show _ = ((Prm.s n (k + 1) : ℕ) : ℤ); rw [s_eq_it]
  -- step 7: J - k - 2
  have r6u : u6.reg (B + 18) = ((Prm.J n - k - 1 : ℕ) : ℤ) := by
    rw [hu6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r4]
  obtain ⟨e7, c7⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .monus (B + 18) (.reg (B + 18)) (.imm 1) u6 (Y := Yw) (D := Z) (hR 18 (by omega))
    ⟨hR 18 (by omega), by rw [r6u]; exact cast_lt (lt_of_le_of_lt (by omega) hZpow)⟩
    (by show (1 : ℤ).natAbs < _; simp; omega)
    (by show (max (u6.reg (B + 18) - 1) 0).natAbs < _
        rw [r6u, monus_one]; exact cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set u7 := u6.setReg (B + 18) (Op.app .monus (Arg.val u6 (.reg (B + 18))) (Arg.val u6 (.imm 1))) with hu7
  have r7 : u7.reg (B + 18) = ((Prm.J n - k - 1 - 1 : ℕ) : ℤ) := by
    rw [hu7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show max (u6.reg (B + 18) - 1) 0 = _; rw [r6u, monus_one]
  have a7 : u7.arr = u.arr := rfl
  -- step 8: read itS n (J - k - 2)
  obtain ⟨e8, c8⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rdA_spec (B + 19) a (B + 18) Yw Z (hR 19 (by omega)) (hYle _ (by omega)) (hR 18 (by omega)) u7
    (Prm.J n - k - 1 - 1) r7 (hZle _ (lt_of_le_of_lt (by omega) hZpow))
    (by rw [a7, hAd _ (by omega)]; exact cast_lt hit2)
  set u8 := u7.setReg (B + 19) (u7.arr a (Prm.J n - k - 1 - 1)) with hu8
  have r8 : u8.reg (B + 19) = (itS n (Prm.J n - k - 1 - 1) : ℤ) := by
    rw [hu8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, a7, hAd _ (by omega)]
  -- step 9: s n (k + 2)
  obtain ⟨e9, c9⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .div (B + 27) (.reg (B + 19)) (.imm 128) u8 (Y := Yw) (D := Z) (hR 27 (by omega))
    ⟨hR 19 (by omega), by rw [r8]; exact cast_lt hit2⟩
    (by show (128 : ℤ).natAbs < _; simpa using lt_of_le_of_lt (show 128 ≤ Z by omega) hZpow)
    (by show (u8.reg (B + 19) / 128).natAbs < _; rw [r8, _root_.LinearQuerySynthesis.IBC.W12n.div128_cast]
        exact cast_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hit2))
  set u9 := u8.setReg (B + 27) (Op.app .div (Arg.val u8 (.reg (B + 19))) (Arg.val u8 (.imm 128))) with hu9
  have r9 : u9.reg (B + 27) = (Prm.s n (k + 1 + 1) : ℤ) := by
    rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show u8.reg (B + 19) / 128 = _; rw [r8, _root_.LinearQuerySynthesis.IBC.W12n.div128_cast, s_eq_it2]
  -- register facts before step 10
  have r9f : ∀ j, j ≠ B + 18 → j ≠ B + 19 → j ≠ B + 26 → j ≠ B + 27 → u9.reg j = u2.reg j := fun j a b c d => by
    rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ d, hu8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ b, hu7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ a, hu6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ c,
      hu5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ b, hu4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ a, hu3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ a]
  have r9a : u9.reg (B + 25) = (AddrC.kL n k : ℤ) := by
    rw [r9f _ (by omega) (by omega) (by omega) (by omega), hu2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, hu1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h16]
  have r9b : u9.reg (B + 26) = (AddrC.sL n k : ℤ) := by
    rw [hu9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r6]
  -- step 10: kL (k + 1)
  obtain ⟨e10, c10⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .add (B + 28) (.reg (B + 25)) (.reg (B + 26)) u9 (Y := Yw) (D := Z) (hR 28 (by omega))
    ⟨hR 25 (by omega), by rw [r9a]; exact cast_lt (lt_of_le_of_lt hkL hn2)⟩
    ⟨hR 26 (by omega), by rw [r9b]; exact cast_lt (lt_of_le_of_lt hs1 hn2)⟩
    (by show (u9.reg (B + 25) + u9.reg (B + 26)).natAbs < _; rw [r9a, r9b]
        exact (cast_lt (x := AddrC.kL n (k + 1)) (lt_of_le_of_lt hkL1 hn2)).trans_le'
          (by rw [hkL1e]; push_cast; rfl))
  set u10 := u9.setReg (B + 28) (Op.app .add (Arg.val u9 (.reg (B + 25))) (Arg.val u9 (.reg (B + 26)))) with hu10
  have r10 : u10.reg (B + 28) = (AddrC.kL n (k + 1) : ℤ) := by
    rw [hu10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show u9.reg (B + 25) + u9.reg (B + 26) = _; rw [r9a, r9b, hkL1e]; push_cast; rfl
  have r10f : ∀ j, j ≠ B + 18 → j ≠ B + 19 → j ≠ B + 26 → j ≠ B + 27 → j ≠ B + 28 → j ≠ B + 24 → j ≠ B + 25 →
      u10.reg j = u.reg j := fun j a b c d e f g => by
    rw [hu10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ e, r9f j a b c d, r2 j f g]
  -- step 11: eS (k + 1)
  have A10 : AtomsAt u10 (B + 20) (asQ n p k) (B + 33) Z := by
    refine atomsQ_of u10 (B + 20) (B + 33) Z n p k ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [r10f _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h20]
    · rw [show B + 20 + 1 = B + 21 by omega, r10f _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega), h21]
    · rw [show B + 20 + 2 = B + 22 by omega, r10f _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega), h22]
    · rw [show B + 20 + 3 = B + 23 by omega, r10f _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega), h23]
    · rw [show B + 20 + 4 = B + 24 by omega, hu10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r9f _ (by omega) (by omega)
        (by omega) (by omega), hu2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, h12]
    · rw [show B + 20 + 5 = B + 25 by omega, hu10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r9a]
    · rw [show B + 20 + 6 = B + 26 by omega, hu10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r9b]
    · rw [show B + 20 + 7 = B + 27 by omega, hu10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r9]
    · rw [show B + 20 + 8 = B + 28 by omega, r10]
    · rw [r10f _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h33]
  obtain ⟨⟨f11a, f11b, f11c, f11d⟩, c11⟩ := evP_spec (B + 20) 9 (B + 33) (B + 128) (B + 29) (ge cpE 0) (asQ n p k) Z Y
    rfl (by omega) (by omega) (two_le_ZT n p) (cpE_lt n p k hk _ (ge_mem (by decide))) (hRY 29 (by omega))
    (by omega) u10 A10
  generalize hu11 : ((evP (B + 20) 9 (B + 33) (B + 128) (B + 29) (ge cpE 0)).run u10).val = u11 at f11a f11b f11c f11d
  have k11 : ∀ j, j ≠ B + 29 → j < B + 128 → u11.reg j = u10.reg j := fun j h1 h2 => f11b j h1 (Or.inl h2)
  have r11 : u11.reg (B + 29) = (Bin.PrmB.eS n p (k + 1) : ℤ) := by rw [f11a, cp0_eval]
  -- step 12: nB k
  have A11 : AtomsAt u11 (B + 20) (asP n p k) (B + 33) Z := by
    refine atomsP_of u11 (B + 20) (B + 33) Z n p k ⟨fun i hi => ?_, ?_⟩ (by rw [show B + 20 + 9 = B + 29 by omega, r11])
    · rw [k11 _ (by rw [asQ_eq] at hi; simp at hi; omega) (by rw [asQ_eq] at hi; simp at hi; omega)]
      exact A10.1 i hi
    · rw [k11 _ (by omega) (by omega)]; exact A10.2
  obtain ⟨⟨f12a, f12b, f12c, f12d⟩, c12⟩ := evP_spec (B + 20) 10 (B + 33) (B + 128) (B + 34) (ge cnE 0) (asP n p k) Z Y
    rfl (by omega) (by omega) (two_le_ZT n p) (cnE_lt n p k hk _ (ge_mem (by decide))) (hRY 34 (by omega))
    (by omega) u11 A11
  generalize hu12 : ((evP (B + 20) 10 (B + 33) (B + 128) (B + 34) (ge cnE 0)).run u11).val = u12 at f12a f12b f12c f12d
  have k12 : ∀ j, j ≠ B + 34 → j < B + 128 → u12.reg j = u11.reg j := fun j h1 h2 => f12b j h1 (Or.inl h2)
  -- step 13: nE k
  have A12 : AtomsAt u12 (B + 20) (asP n p k) (B + 33) Z :=
    ⟨fun i hi => by
      rw [k12 _ (by rw [asP_eq] at hi; simp at hi; omega) (by rw [asP_eq] at hi; simp at hi; omega)]
      exact A11.1 i hi, by rw [k12 _ (by omega) (by omega)]; exact A11.2⟩
  obtain ⟨⟨f13a, f13b, f13c, f13d⟩, c13⟩ := evP_spec (B + 20) 10 (B + 33) (B + 128) (B + 35) (ge cnE 1) (asP n p k) Z Y
    rfl (by omega) (by omega) (two_le_ZT n p) (cnE_lt n p k hk _ (ge_mem (by decide))) (hRY 35 (by omega))
    (by omega) u12 A12
  generalize hu13 : ((evP (B + 20) 10 (B + 33) (B + 128) (B + 35) (ge cnE 1)).run u12).val = u13 at f13a f13b f13c f13d
  have k13 : ∀ j, j ≠ B + 35 → j < B + 128 → u13.reg j = u12.reg j := fun j h1 h2 => f13b j h1 (Or.inl h2)
  -- the registers after step 13
  have k1013 : ∀ j, j ≠ B + 29 → j ≠ B + 34 → j ≠ B + 35 → j < B + 128 → u13.reg j = u10.reg j :=
    fun j a b c d => by rw [k13 j c d, k12 j b d, k11 j a d]
  have q12 : u13.reg (B + 12) = (k : ℤ) := by
    rw [k1013 _ (by omega) (by omega) (by omega) (by omega), r10f _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), h12]
  have q25 : u13.reg (B + 25) = (AddrC.kL n k : ℤ) := by
    rw [k1013 _ (by omega) (by omega) (by omega) (by omega), hu10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r9a]
  have q26 : u13.reg (B + 26) = (AddrC.sL n k : ℤ) := by
    rw [k1013 _ (by omega) (by omega) (by omega) (by omega), hu10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r9b]
  have q27 : u13.reg (B + 27) = (Prm.s n (k + 1 + 1) : ℤ) := by
    rw [k1013 _ (by omega) (by omega) (by omega) (by omega), hu10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r9]
  have q28 : u13.reg (B + 28) = (AddrC.kL n (k + 1) : ℤ) := by
    rw [k1013 _ (by omega) (by omega) (by omega) (by omega), r10]
  have q29 : u13.reg (B + 29) = (Bin.PrmB.eS n p (k + 1) : ℤ) := by
    rw [k13 _ (by omega) (by omega), k12 _ (by omega) (by omega), r11]
  have q15 : u13.reg (B + 15) = (WireC.iB n p (RS.rCh n p) k : ℤ) := by
    rw [k1013 _ (by omega) (by omega) (by omega) (by omega), r10f _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), h15]
  have q17 : u13.reg (B + 17) = (ocR n p (RS.rCh n p) k : ℤ) := by
    rw [k1013 _ (by omega) (by omega) (by omega) (by omega), r10f _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), h17]
  have q34 : u13.reg (B + 34) = (WireC.nB n p k : ℤ) := by rw [k13 _ (by omega) (by omega), f12a, cn0_eval]
  have q35 : u13.reg (B + 35) = (WireC.nE n p (RS.rCh n p) k : ℤ) := by rw [f13a, cn1_eval]
  have a13 : u13.arr = u.arr := by rw [f13c, f12c, f11c]; rfl
  have hkY : k < 2 ^ Yw := hZle _ (lt_of_lt_of_le hk (by omega) |>.trans hZpow)
  -- steps 14 to 20: the seven arrays
  obtain ⟨e14, c14⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec (a + 1) (B + 12) (B + 25) Yw Z (hYle _ (by omega)) (hR 12 (by omega)) (hR 25 (by omega))
    u13 k q12 hkY (by rw [q25]; exact cast_lt (lt_of_le_of_lt hkL hn2))
  set u14 := u13.setArr (a + 1) k (u13.reg (B + 25)) with hu14
  obtain ⟨e15, c15⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec (a + 2) (B + 12) (B + 26) Yw Z (hYle _ (by omega)) (hR 12 (by omega)) (hR 26 (by omega))
    u14 k (by rw [hu14, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, q12]) hkY (by rw [hu14, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, q26]; exact cast_lt (lt_of_le_of_lt hs1 hn2))
  set u15 := u14.setArr (a + 2) k (u14.reg (B + 26)) with hu15
  obtain ⟨e16, c16⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec (a + 3) (B + 12) (B + 27) Yw Z (hYle _ (by omega)) (hR 12 (by omega)) (hR 27 (by omega))
    u15 k (by rw [hu15, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hu14, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, q12]) hkY
    (by rw [hu15, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hu14, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, q27]; exact cast_lt (lt_of_le_of_lt hs2 hn2))
  set u16 := u15.setArr (a + 3) k (u15.reg (B + 27)) with hu16
  obtain ⟨e17, c17⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec (a + 4) (B + 12) (B + 28) Yw Z (hYle _ (by omega)) (hR 12 (by omega)) (hR 28 (by omega))
    u16 k (by rw [hu16, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hu15, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hu14, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, q12]) hkY
    (by rw [hu16, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hu15, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hu14, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, q28]; exact cast_lt (lt_of_le_of_lt hkL1 hn2))
  set u17 := u16.setArr (a + 4) k (u16.reg (B + 28)) with hu17
  have g17 : u17.reg = u13.reg := by rw [hu17, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hu16, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hu15, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hu14, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr]
  obtain ⟨e18, c18⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec (a + 5) (B + 12) (B + 29) Yw Z (hYle _ (by omega)) (hR 12 (by omega)) (hR 29 (by omega))
    u17 k (by rw [g17, q12]) hkY (by rw [g17, q29]; exact cast_lt heS)
  set u18 := u17.setArr (a + 5) k (u17.reg (B + 29)) with hu18
  obtain ⟨e19, c19⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec (a + 6) (B + 12) (B + 15) Yw Z (hYle _ (by omega)) (hR 12 (by omega)) (hR 15 (by omega))
    u18 k (by rw [hu18, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, g17, q12]) hkY (by rw [hu18, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, g17, q15]; exact cast_lt hiB0)
  set u19 := u18.setArr (a + 6) k (u18.reg (B + 15)) with hu19
  obtain ⟨e20, c20⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec (a + 7) (B + 12) (B + 17) Yw Z (hYle _ (by omega)) (hR 12 (by omega)) (hR 17 (by omega))
    u19 k (by rw [hu19, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hu18, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, g17, q12]) hkY
    (by rw [hu19, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hu18, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, g17, q17]; exact cast_lt hoc0)
  set u20 := u19.setArr (a + 7) k (u19.reg (B + 17)) with hu20
  have g20 : u20.reg = u13.reg := by rw [hu20, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hu19, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hu18, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, g17]
  -- steps 21 to 24: the accumulators and the counter
  obtain ⟨e21, c21⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + 16) (B + 28) Yw Z (hR 16 (by omega)) (hR 28 (by omega)) u20
    (by rw [g20, q28]; exact cast_lt (lt_of_le_of_lt hkL1 hn2))
  set u21 := u20.setReg (B + 16) (u20.reg (B + 28)) with hu21
  have g21 : ∀ j, j ≠ B + 16 → u21.reg j = u13.reg j := fun j h => by rw [hu21, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h, g20]
  obtain ⟨e22, c22⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .add (B + 15) (.reg (B + 15)) (.reg (B + 34)) u21 (Y := Yw) (D := Z) (hR 15 (by omega))
    ⟨hR 15 (by omega), by rw [g21 _ (by omega), q15]; exact cast_lt hiB0⟩
    ⟨hR 34 (by omega), by
      rw [g21 _ (by omega), q34]
      exact cast_lt (lt_of_le_of_lt (show WireC.nB n p k ≤ WireC.iB n p (RS.rCh n p) (k + 1) from
        (show WireC.iB n p (RS.rCh n p) (k + 1) = WireC.iB n p (RS.rCh n p) k + WireC.nB n p k from rfl) ▸
          Nat.le_add_left _ _) hiB)⟩
    (by show (u21.reg (B + 15) + u21.reg (B + 34)).natAbs < _
        rw [g21 _ (by omega), g21 _ (by omega), q15, q34]
        exact (cast_lt hiB).trans_le' (by
          rw [show WireC.iB n p (RS.rCh n p) (k + 1) = WireC.iB n p (RS.rCh n p) k + WireC.nB n p k from rfl];
          push_cast; rfl))
  set u22 := u21.setReg (B + 15) (Op.app .add (Arg.val u21 (.reg (B + 15))) (Arg.val u21 (.reg (B + 34)))) with hu22
  have g22 : ∀ j, j ≠ B + 16 → j ≠ B + 15 → u22.reg j = u13.reg j := fun j h1 h2 => by
    rw [hu22, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h2, g21 j h1]
  have hocS : ocR n p (RS.rCh n p) (k + 1) = ocR n p (RS.rCh n p) k + WireC.nE n p (RS.rCh n p) k := rfl
  obtain ⟨e23, c23⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .add (B + 17) (.reg (B + 17)) (.reg (B + 35)) u22 (Y := Yw) (D := Z) (hR 17 (by omega))
    ⟨hR 17 (by omega), by rw [g22 _ (by omega) (by omega), q17]; exact cast_lt hoc0⟩
    ⟨hR 35 (by omega), by
      rw [g22 _ (by omega) (by omega), q35]
      exact cast_lt (lt_of_le_of_lt (show WireC.nE n p (RS.rCh n p) k ≤ ocR n p (RS.rCh n p) (k + 1) by
        rw [hocS]; omega) hoc)⟩
    (by show (u22.reg (B + 17) + u22.reg (B + 35)).natAbs < _
        rw [g22 _ (by omega) (by omega), g22 _ (by omega) (by omega), q17, q35]
        exact (cast_lt hoc).trans_le' (by rw [hocS]; push_cast; rfl))
  set u23 := u22.setReg (B + 17) (Op.app .add (Arg.val u22 (.reg (B + 17))) (Arg.val u22 (.reg (B + 35)))) with hu23
  have g23 : ∀ j, j ≠ B + 16 → j ≠ B + 15 → j ≠ B + 17 → u23.reg j = u13.reg j := fun j h1 h2 h3 => by
    rw [hu23, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h3, g22 j h1 h2]
  obtain ⟨e24, c24⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .add (B + 12) (.reg (B + 12)) (.imm 1) u23 (Y := Yw) (D := Z) (hR 12 (by omega))
    ⟨hR 12 (by omega), by rw [g23 _ (by omega) (by omega) (by omega), q12]; exact cast_lt (lt_of_lt_of_le hk (by omega) |>.trans hZpow)⟩
    (by show (1 : ℤ).natAbs < _; simp; omega)
    (by show (u23.reg (B + 12) + 1).natAbs < _; rw [g23 _ (by omega) (by omega) (by omega), q12]
        exact (cast_lt (x := k + 1) (lt_of_le_of_lt (by omega) hZpow)).trans_le' (by push_cast; rfl))
  set u24 := u23.setReg (B + 12) (Op.app .add (Arg.val u23 (.reg (B + 12))) (Arg.val u23 (.imm 1))) with hu24
  have hevs : ∀ e ∈ [ge cpE 0, ge cnE 0, ge cnE 1],
      8 * (e.ops + 1) * AE.opC Z * cB Y ≤ 8 * (AE.opsL cpE + AE.opsL cnE + 1) * AE.opC Z * cB Y := by
    intro e he
    have hops : e.ops ≤ AE.opsL cpE + AE.opsL cnE := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact (_root_.LinearQuerySynthesis.IBC.W12m.ops_le_opsL (ge_mem (by decide))).trans (by omega)
      · exact (_root_.LinearQuerySynthesis.IBC.W12m.ops_le_opsL (ge_mem (by decide))).trans (by omega)
      · exact (_root_.LinearQuerySynthesis.IBC.W12m.ops_le_opsL (ge_mem (by decide))).trans (by omega)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have v11 := hevs (ge cpE 0) (by simp)
  have v12 := hevs (ge cnE 0) (by simp)
  have v13 := hevs (ge cnE 1) (by simp)
  -- the chain
  have key := _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e1 c1 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e2 c2 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e3 c3 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e4 c4 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e5 c5 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e6 c6 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e7 c7 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e8 c8 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e9 c9 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e10 c10 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) hu11 (c11.trans v11) <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) hu12 (c12.trans v12) <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) hu13 (c13.trans v13) <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e14 c14 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e15 c15 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e16 c16 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e17 c17 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e18 c18 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e19 c19 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e20 c20 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e21 c21 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e22 c22 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e23 c23 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u24) e24 c24 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain_nil (Q := fun t => t = u24) rfl
  have hval : ((p1Body B a).run u).val = u24 := key.1
  have g24 : ∀ j, j ≠ B + 16 → j ≠ B + 15 → j ≠ B + 17 → j ≠ B + 12 → u24.reg j = u13.reg j :=
    fun j h1 h2 h3 h4 => by rw [hu24, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h4, g23 j h1 h2 h3]
  have a24 : u24.arr = u20.arr := by rw [hu24, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hu23, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hu22, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hu21, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
  refine ⟨⟨?_, ?_, ?_, ?_, fun m hm1 hm7 => ?_, fun A hA => ?_, fun j hj hW => ?_, ?_⟩, ?_⟩
  · rw [hval, hu24, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show u23.reg (B + 12) + 1 = _
    rw [g23 _ (by omega) (by omega) (by omega), q12]; push_cast; rfl
  · rw [hval, hu24, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu23, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu22, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
    show u21.reg (B + 15) + u21.reg (B + 34) = _
    rw [g21 _ (by omega), g21 _ (by omega), q15, q34]; push_cast; rfl
  · rw [hval, hu24, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu23, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu22,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu21, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, g20, q28]
  · rw [hval, hu24, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hu23, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
    show u22.reg (B + 17) + u22.reg (B + 35) = _
    rw [g22 _ (by omega) (by omega), g22 _ (by omega) (by omega), q17, q35, hocS]; push_cast; rfl
  · rw [hval, a24]
    simp only [hu20, hu19, hu18, hu17, hu16, hu15, hu14, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, setArr_arr', a13, q25, q26, q27, q28, q29, q15,
      q17]
    rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp <;> rfl
  · rw [hval, a24, hu20, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (by omega), hu19, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (by omega), hu18,
      _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (by omega), hu17, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (by omega), hu16, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (by omega),
      hu15, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (by omega), hu14, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (by omega), a13]
  · simp only [Wp1, not_or, not_and, not_le] at hW
    obtain ⟨w12, w15, w16, w17, w18, w19, w2429, w34, w35⟩ := hW
    have hj24 : j < B + 24 ∨ B + 29 < j := by
      by_cases h : B + 24 ≤ j
      · exact Or.inr (w2429 h)
      · exact Or.inl (by omega)
    rw [hval, g24 j w16 w15 w17 w12, k1013 j (by omega) w34 w35 hj,
      r10f j w18 w19 (by omega) (by omega) (by omega) (by omega) (by omega)]
  · rw [hval, hu24, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hu23, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hu22, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hu21, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hu20, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, hu19,
      _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, hu18, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, hu17, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, hu16, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, hu15, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, hu14, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, f13d,
      f12d, f11d]; rfl
  · refine key.2.trans ?_
    clear * - hZdef
    unfold cp1
    rw [← hZdef]
    omega

end W1gc

end IBC

end LinearQuerySynthesis

