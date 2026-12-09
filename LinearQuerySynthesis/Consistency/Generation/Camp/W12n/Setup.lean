import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.LvLoop

set_option autoImplicit false

/-!
# The common setup of the column writers

`stP B`: from `n, p` in registers `0, 1`, the terminal atoms (`wt1`, the copy), `iB 0` by the
evaluator on `c0E`, then one pass of the level loop with an empty body for `nC = iB J`, then the start of
the loop proper: **`stP_spec`**: `LvSt B n p (iB 0) (ocA 0) nC (iB 0)` with the level `0` in register `B + 4` and
the count `J n` in register `B + 15`; the registers below `B`, the arrays and the tape kept; explicit time
`cSt n p Y`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12n

open Exec Gen Refined W1jB W1ga W12m

theorem pw_ZT (n p c : ℕ) (hc : c ≤ 1048576) : 2 ^ (c * (n + p + 1)) < 2 ^ ZT n p :=
  Nat.pow_lt_pow_right (by norm_num) (by unfold ZT; simp only [pow_one]; nlinarith)

theorem iB_lt (n p i : ℕ) (hi : i ≤ Prm.J n) : WireC.iB n p (RS.rCh n p) i < 2 ^ ZT n p :=
  lt_of_le_of_lt (iB_le n p i hi) (pw_ZT n p 397 (by norm_num))

theorem ocA_lt (n p i : ℕ) (hi : i ≤ Prm.J n) : WireCA.oc n p (RS.rCh n p) i < 2 ^ ZT n p :=
  lt_of_le_of_lt (ocA_le n p i hi) (pw_ZT n p 420 (by norm_num))

theorem c0E_iB (n p : ℕ) : (ge c0E 0).eval (asT n p) = WireC.iB n p (RS.rCh n p) 0 := by
  rw [ge_eval _ _ (by decide), show asT n p = [n, p, RS.rCh n p, Prm.J n, Prm.d₀ n, Prm.s n 1] from rfl, c0E_val]
  rfl

theorem c0E_ops : (ge c0E 0).ops ≤ 132 := by decide

theorem rE_ops' : rE.ops ≤ 7 := by decide

/-- **The setup**. -/
def stP (B : ℕ) : Prog := Prog.seqs [
  wt1 B,
  .ins (.mov (.reg (B + 13)) (.reg (B + 6))),
  evP B 6 (B + 6) (B + 128) (B + 14) (ge c0E 0),
  .ins (.mov (.reg (B + 10)) (.reg (B + 14))),
  .ins (.mov (.reg (B + 11)) (.imm 0)),
  .ins (.mov (.reg (B + 12)) (.imm 0)),
  .ins (.mov (.reg (B + 4)) (.imm 0)),
  .ins (.mov (.reg (B + 15)) (.reg (B + 3))),
  lvLoop B .skip,
  .ins (.mov (.reg (B + 12)) (.reg (B + 10))),
  .ins (.mov (.reg (B + 10)) (.reg (B + 14))),
  .ins (.op .add (.reg (B + 11)) (.reg (B + 12)) (.imm 2)),
  .ins (.mov (.reg (B + 4)) (.imm 0)),
  .ins (.mov (.reg (B + 15)) (.reg (B + 3)))]

/-- The time of the setup. -/
def cSt (n p Y : ℕ) : ℕ :=
  cw1 n p Y + 8 * ((ge c0E 0).ops + 1) * AE.opC (ZT n p) * cB Y + cLoop n p Y 0 +
    11 * (2 * (Y + ZT n p + 1)) + sc Y (ZT n p)

set_option maxHeartbeats 1000000 in
/-- **The setup meets its specification.** -/
theorem stP_spec (B Y n p : ℕ) (hB : 8 ≤ B) (hY : B + 5000 < 2 ^ Y) (s : St) (h0 : s.reg 0 = n)
    (h1 : s.reg 1 = p) :
    (LvSt B n p (WireC.iB n p (RS.rCh n p) 0) (WireCA.oc n p (RS.rCh n p) 0) (WireC.iB n p (RS.rCh n p) (Prm.J n))
        (WireC.iB n p (RS.rCh n p) 0) s ((stP B).run s).val ∧
      ((stP B).run s).val.reg (B + 4) = 0 ∧ ((stP B).run s).val.reg (B + 15) = Prm.J n ∧
      ((stP B).run s).val.arr = s.arr ∧ ((stP B).run s).val.out = s.out) ∧
    ((stP B).run s).cost ≤ cSt n p Y := by
  have hJ := Prm.J_le n
  have hR : ∀ m, m ≤ 4999 → B + m < 2 ^ Y := fun m hm => by omega
  have hZ := two_le_ZT n p
  set Z := ZT n p with hZdef
  have hZn : 180 * n + 2 ≤ Z := by rw [hZdef]; unfold ZT; simp only [pow_one]; omega
  have hZl : Z < 2 ^ Z := Nat.lt_two_pow_self
  set r := RS.rCh n p with hr
  have hJZ : Prm.J n < 2 ^ Z := lt_pow_of_le (by omega)
  -- step 1: the terminal atoms
  obtain ⟨⟨a1, a2, a3, a4⟩, c1⟩ := wt1_spec B Y n p hB (by unfold scr; have := rE_ops'; omega) s h0 h1
  set t1 := ((wt1 B).run s).val with ht1
  have q : ∀ m, m < 6 → t1.reg (B + m) = ((asT n p).getD m 0 : ℕ) := fun m hm => a1.1 m (by simp [asT]; omega)
  have q0 : t1.reg B = n := q 0 (by omega)
  have q1 : t1.reg (B + 1) = p := q 1 (by omega)
  have q2 : t1.reg (B + 2) = r := q 2 (by omega)
  have q3 : t1.reg (B + 3) = Prm.J n := q 3 (by omega)
  -- step 2: Z into B + 13
  obtain ⟨e2, c2⟩ := movR_spec (B + 13) (B + 6) Y Z (hR 13 (by omega)) (hR 6 (by omega)) t1
    (by rw [a1.2]; exact natAbs_cast_lt hZl)
  set t2 := t1.setReg (B + 13) (t1.reg (B + 6)) with ht2
  have k2 : ∀ j, j ≠ B + 13 → t2.reg j = t1.reg j := fun j hj => by rw [ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hj]
  -- step 3: iB 0
  have hAt : AtomsAt t2 B (asT n p) (B + 6) Z :=
    ⟨fun m hm => by rw [k2 _ (by simp [asT] at hm; omega)]; exact a1.1 m hm, by rw [k2 _ (by omega)]; exact a1.2⟩
  have hw : B + 128 + scr (ge c0E 0) < 2 ^ Y := by
    unfold scr; have := c0E_ops
    exact lt_of_le_of_lt (show B + 128 + (4 * (ge c0E 0).ops + 8) ≤ B + 4999 by omega) (hR 4999 le_rfl)
  obtain ⟨⟨f1, f2, f3, f4⟩, c3⟩ := evP_spec B 6 (B + 6) (B + 128) (B + 14) (ge c0E 0) (asT n p) Z Y rfl
    (by omega) (by omega) hZ (c0E_lt n p _ (ge_mem (by decide))) (hR 14 (by omega)) hw t2 hAt
  rw [c0E_iB] at f1
  set t3 := ((evP B 6 (B + 6) (B + 128) (B + 14) (ge c0E 0)).run t2).val with ht3
  have k3 : ∀ j, j ≠ B + 14 → j < B + 128 → t3.reg j = t2.reg j := fun j h1 h2 => f2 j h1 (Or.inl h2)
  have hiB0 : WireC.iB n p r 0 < 2 ^ Z := iB_lt n p 0 (by omega)
  -- steps 4 - 8
  obtain ⟨e4, c4⟩ := movR_spec (B + 10) (B + 14) Y Z (hR 10 (by omega)) (hR 14 (by omega)) t3
    (by rw [f1]; exact natAbs_cast_lt hiB0)
  set t4 := t3.setReg (B + 10) (t3.reg (B + 14)) with ht4
  obtain ⟨e5, c5⟩ := movI_spec (B + 11) 0 Y Z (hR 11 (by omega)) (by simp) t4
  set t5 := t4.setReg (B + 11) 0 with ht5
  obtain ⟨e6, c6⟩ := movI_spec (B + 12) 0 Y Z (hR 12 (by omega)) (by simp) t5
  set t6 := t5.setReg (B + 12) 0 with ht6
  obtain ⟨e7, c7⟩ := movI_spec (B + 4) 0 Y Z (hR 4 (by omega)) (by simp) t6
  set t7 := t6.setReg (B + 4) 0 with ht7
  have r7 : ∀ j, j ≠ B + 4 → j ≠ B + 10 → j ≠ B + 11 → j ≠ B + 12 → t7.reg j = t3.reg j := fun j a b c d => by
    rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ a, ht6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ d, ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ c, ht4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ b]
  have t7_3 : t7.reg (B + 3) = Prm.J n := by
    rw [r7 _ (by omega) (by omega) (by omega) (by omega), k3 _ (by omega) (by omega), k2 _ (by omega), q3]
  obtain ⟨e8, c8⟩ := movR_spec (B + 15) (B + 3) Y Z (hR 15 (by omega)) (hR 3 (by omega)) t7
    (by rw [t7_3]; exact natAbs_cast_lt hJZ)
  set t8 := t7.setReg (B + 15) (t7.reg (B + 3)) with ht8
  have r8 : ∀ j, j ≠ B + 4 → j ≠ B + 10 → j ≠ B + 11 → j ≠ B + 12 → j ≠ B + 15 → j ≠ B + 14 → j ≠ B + 13 →
      j < B + 128 → t8.reg j = t1.reg j := fun j a b c d e f g h => by
    rw [ht8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ e, r7 j a b c d, k3 j f h, k2 j g]
  -- step 9: the pass for nC
  have hst8 : LvSt B n p (WireC.iB n p r 0) 0 0 (WireC.iB n p r 0) s t8 := by
    refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r8 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a2 j hj]
    · rw [r8 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), q0]
    · rw [r8 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), q1]
    · rw [r8 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), q2]
    · rw [r8 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), q3]
    · rw [ht8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, f1]
    · rw [ht8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [ht8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [ht8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r7 _ (by omega) (by omega) (by omega) (by omega),
        k3 _ (by omega) (by omega), ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, a1.2]
    · rw [ht8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r7 _ (by omega) (by omega) (by omega) (by omega), f1]
  have hb : LvBody B n p (WireC.iB n p r 0) 0 0 s (fun _ a o => a = s.arr ∧ o = s.out) .skip 0 :=
    fun k _ t _ _ _ hU => ⟨hU, fun _ _ => rfl, le_rfl⟩
  have a8 : t8.arr = s.arr := by
    rw [ht8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht4,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, f3, ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, a3]
  have o8 : t8.out = s.out := by
    rw [ht8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht4,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, f4, ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, a4]
  have hx : ∀ k ≤ Prm.J n, accF (WireC.nB n p) (WireC.iB n p r 0) k < 2 ^ Z := fun k hk => by
    rw [← iB_acc]; exact iB_lt n p k hk
  have hy : ∀ k ≤ Prm.J n, accF (WireCA.nE n p r) 0 k < 2 ^ Z := fun k hk => by
    have e := accF_add (WireCA.nE n p r) 0 (WireCA.oc n p r 0) k
    rw [Nat.zero_add, ← oc_acc] at e
    have h2 : WireCA.oc n p r k < 2 ^ Z := ocA_lt n p k hk
    omega
  obtain ⟨⟨l1, _, l3⟩, c9⟩ := lvLoop_spec B Y n p (WireC.iB n p r 0) 0 0 (WireC.iB n p r 0) s _ .skip 0 hY
    (by omega) h0 hx hy hb t8 hst8 (by rw [ht8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
    (by rw [ht8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, t7_3]) ⟨a8, o8⟩
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := l1
  rw [← iB_acc] at m6
  set t9 := ((lvLoop B .skip).run t8).val with ht9
  have hnC : WireC.iB n p r (Prm.J n) < 2 ^ Z := iB_lt n p _ le_rfl
  -- steps 10 - 14
  obtain ⟨e10, c10⟩ := movR_spec (B + 12) (B + 10) Y Z (hR 12 (by omega)) (hR 10 (by omega)) t9
    (by rw [m6]; exact natAbs_cast_lt hnC)
  set t10 := t9.setReg (B + 12) (t9.reg (B + 10)) with ht10
  obtain ⟨e11, c11⟩ := movR_spec (B + 10) (B + 14) Y Z (hR 10 (by omega)) (hR 14 (by omega)) t10
    (by rw [ht10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), m10]; exact natAbs_cast_lt hiB0)
  set t11 := t10.setReg (B + 10) (t10.reg (B + 14)) with ht11
  have t11_12 : t11.reg (B + 12) = (WireC.iB n p r (Prm.J n) : ℤ) := by
    rw [ht11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, m6]
  have hoc0 : WireCA.oc n p r 0 < 2 ^ Z := ocA_lt n p 0 (by omega)
  obtain ⟨e12, c12⟩ := opR_spec .add (B + 11) (.reg (B + 12)) (.imm 2) t11 (Y := Y) (D := Z) (hR 11 (by omega))
    ⟨hR 12 (by omega), by rw [t11_12]; exact natAbs_cast_lt hnC⟩
    (by show (2 : ℤ).natAbs < _; simpa using lt_pow_of_le (show 2 ≤ Z by omega))
    (by show (t11.reg (B + 12) + 2).natAbs < _; rw [t11_12]
        exact natAbs_cast_lt (m := WireCA.oc n p r 0) hoc0 |>.trans_le' (by rfl))
  set t12 := t11.setReg (B + 11) (Op.app .add (Arg.val t11 (.reg (B + 12))) (Arg.val t11 (.imm 2))) with ht12
  obtain ⟨e13, c13⟩ := movI_spec (B + 4) 0 Y Z (hR 4 (by omega)) (by simp) t12
  set t13 := t12.setReg (B + 4) 0 with ht13
  have t13_3 : t13.reg (B + 3) = Prm.J n := by
    rw [ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht12, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      ht10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), m5]
  obtain ⟨e14, c14⟩ := movR_spec (B + 15) (B + 3) Y Z (hR 15 (by omega)) (hR 3 (by omega)) t13
    (by rw [t13_3]; exact natAbs_cast_lt hJZ)
  set t14 := t13.setReg (B + 15) (t13.reg (B + 3)) with ht14
  -- the final state
  have r14 : ∀ j, j ≠ B + 4 → j ≠ B + 10 → j ≠ B + 11 → j ≠ B + 12 → j ≠ B + 15 → t14.reg j = t9.reg j :=
    fun j a b c d e => by
    rw [ht14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ e, ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ a, ht12, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ c, ht11,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ b, ht10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ d]
  let Qf : St → Prop := fun t => LvSt B n p (WireC.iB n p r 0) (WireCA.oc n p r 0) (WireC.iB n p r (Prm.J n))
      (WireC.iB n p r 0) s t ∧ t.reg (B + 4) = 0 ∧ t.reg (B + 15) = Prm.J n ∧ t.arr = s.arr ∧ t.out = s.out
  have hfin : Qf t14 := by
    refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [r14 j (by omega) (by omega) (by omega) (by omega) (by omega), m1 j hj]
    · rw [r14 _ (by omega) (by omega) (by omega) (by omega) (by omega), m2]
    · rw [r14 _ (by omega) (by omega) (by omega) (by omega) (by omega), m3]
    · rw [r14 _ (by omega) (by omega) (by omega) (by omega) (by omega), m4]
    · rw [r14 _ (by omega) (by omega) (by omega) (by omega) (by omega), m5]
    · rw [ht14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht12, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        ht11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, ht10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), m10]
    · rw [ht14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht12, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
      show t11.reg (B + 12) + 2 = _
      rw [t11_12]; rfl
    · rw [ht14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht12, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        t11_12]
    · rw [r14 _ (by omega) (by omega) (by omega) (by omega) (by omega), m9]
    · rw [r14 _ (by omega) (by omega) (by omega) (by omega) (by omega), m10]
    · rw [ht14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
    · rw [ht14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, t13_3]
    · rw [ht14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht12, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht10,
        _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]; exact l3.1
    · rw [ht14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht12, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht10,
        _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]; exact l3.2
  have key := chain (Q := Qf) rfl c1 <| chain (Q := Qf) e2 c2 <| chain (Q := Qf) rfl c3 <|
    chain (Q := Qf) e4 c4 <| chain (Q := Qf) e5 c5 <| chain (Q := Qf) e6 c6 <| chain (Q := Qf) e7 c7 <|
    chain (Q := Qf) e8 c8 <| chain (Q := Qf) rfl c9 <| chain (Q := Qf) e10 c10 <| chain (Q := Qf) e11 c11 <|
    chain (Q := Qf) e12 c12 <| chain (Q := Qf) e13 c13 <| chain (Q := Qf) e14 c14 <| chain_nil (Q := Qf) hfin
  refine ⟨key.1, key.2.trans ?_⟩
  unfold cSt
  rw [← hZdef]
  simp only [sc]
  omega

end W12n

end IBC

end LinearQuerySynthesis

