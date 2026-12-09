import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.Bound
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA1

set_option autoImplicit false

/-!
# The schedule of a level and the level atoms on the machine

On the D1 machine, with the register block of a level at the base `B` (registers `B … B + 12` hold the 13 atoms
`asLA n p i`, register `B + 13` the value width `ZT n p`):

* `kL_eq`: `kL n i = itS n (J n - i)` for `i ≤ J n` (the dimension of level `i` is the iterate `J n - i` of the
 schedule from `2^n`);
* `dimP B k`: `itS n (J n - i - k)` into register `B + 16` (`x:= 1`, `2^n` by `dblS`, the count
 `J - i - k` by two `monus`, the schedule rounds `loopS`); **`dimP_spec`**: value, frame (registers outside
 `B + 16 … B + 20`, arrays, tape kept), explicit time `cDim n Y`;
* `lvAt B`: the atoms `kL i, sL i, s (i+2), kL (i+1)` by three `dimP`, two moves and two divisions, then
 `eS (i+1)` by the evaluator on the expression `cpE`; **`lvAt_spec`**: the ten atoms `asP n p i` in
 registers `B … B + 9`, frame, time `cLvAt n p Y`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12n

open Exec Gen Refined W1jB W1ga W12m

/-! ### The schedule at a level -/


/-- **The dimension of level `i` is the iterate `J n - i` of the schedule.** -/
theorem kL_eq (n : ℕ) : ∀ i, i ≤ Prm.J n → AddrC.kL n i = itS n (Prm.J n - i)
  | 0, _ => rfl
  | i + 1, hi => by
    have ih := kL_eq n i (by omega)
    have h256 : 256 ≤ itS n (Prm.J n - (i + 1)) := (ge256_iff n _).2 (by omega)
    have hu : Prm.J n - i = (Prm.J n - (i + 1)) + 1 := by omega
    have hstep : itS n (Prm.J n - i) =
        itS n (Prm.J n - (i + 1)) - itS n (Prm.J n - (i + 1)) / 128 := by
      rw [hu]
      show scheduleNext^[Prm.J n - (i + 1) + 1] (2 ^ n) = _
      rw [Function.iterate_succ_apply']
      exact _root_.LinearQuerySynthesis.scheduleNext_of_le h256
    have hle : itS n (Prm.J n - (i + 1)) / 128 ≤ itS n (Prm.J n - (i + 1)) := Nat.div_le_self _ _
    show AddrC.kL n i + Prm.s n (i + 1) = _
    rw [ih, hstep]
    show _ + itS n (Prm.J n - (i + 1)) / 128 = _
    omega

/-! ### One dimension -/

/-- `itS n (J - i - k)` into register `B + 16` (scratch `B + 16 … B + 20`). -/
def dimP (B k : ℕ) : Prog := Prog.seqs [
  .ins (.mov (.reg (B + 16)) (.imm 1)),
  dblS (B + 16),
  .ins (.op .monus (.reg (B + 20)) (.reg (B + 3)) (.reg (B + 4))),
  .ins (.op .monus (.reg (B + 20)) (.reg (B + 20)) (.imm (k : ℤ))),
  .ins (.mov (.reg (B + 17)) (.imm 0)),
  loopS (B + 16) (B + 17) (B + 18) (B + 19) (B + 20)]

/-- The time of `dimP`. -/
def cDim (n Y : ℕ) : ℕ :=
  2 * (Y + (n + 10) + 1) + ((Y + (n + 10) + 2) + n * (cB (n + 10) + 3 * (Y + (n + 10) + 1) + cB (n + 10))) +
    2 * sc Y (n + 10) + 2 * (Y + (n + 10) + 1) +
    ((Y + (n + 10) + 2) + Prm.J n * (6 * cB (n + 10) + 15 * (Y + (n + 10) + 1)))

/-- **One dimension of the schedule.** -/
theorem dimP_spec (B k Y n i : ℕ) (hk : k ≤ 2) (hY : B + 21 < 2 ^ Y) (hi : i ≤ Prm.J n) (s : St)
    (h0 : s.reg 0 = n) (h3 : s.reg (B + 3) = Prm.J n) (h4 : s.reg (B + 4) = i) :
    (((dimP B k).run s).val.reg (B + 16) = (itS n (Prm.J n - i - k) : ℤ) ∧
      (∀ j, (j < B + 16 ∨ B + 21 ≤ j) → ((dimP B k).run s).val.reg j = s.reg j) ∧
      ((dimP B k).run s).val.arr = s.arr ∧ ((dimP B k).run s).val.out = s.out) ∧
    ((dimP B k).run s).cost ≤ cDim n Y := by
  obtain ⟨tb1, tb2, tb3⟩ := two_pow_big n
  have hJ := Prm.J_le n
  have hR : ∀ m, m ≤ 21 → B + m < 2 ^ Y := fun m hm => by omega
  have hD1 : 1 < 2 ^ (n + 10) := by omega
  -- step 1
  obtain ⟨e1, c1⟩ := movI_spec (B + 16) 1 Y (n + 10) (hR 16 (by omega)) (by simp) s
  set s1 := s.setReg (B + 16) 1 with hs1
  -- step 2: 2^n
  obtain ⟨d1, d2, d3, d4, c2⟩ := dblS_spec n (B + 16) Y (n + 10) (hR 16 (by omega)) (by positivity) tb2
    (lt_pow_of_le (by omega)) s1 (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h0]) (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
  set s2 := ((dblS (B + 16)).run s1).val with hs2
  have r2 : ∀ j, j ≠ B + 16 → s2.reg j = s.reg j := fun j hj => by rw [d2 j hj, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hj]
  -- step 3: J - i
  have v3 : Op.app .monus (Arg.val s2 (.reg (B + 3))) (Arg.val s2 (.reg (B + 4))) = ((Prm.J n - i : ℕ) : ℤ) := by
    show max (s2.reg (B + 3) - s2.reg (B + 4)) 0 = _
    rw [r2 _ (by omega), r2 _ (by omega), h3, h4]; omega
  obtain ⟨e3, c3⟩ := opR_spec .monus (B + 20) (.reg (B + 3)) (.reg (B + 4)) s2 (Y := Y) (D := n + 10)
    (hR 20 (by omega))
    ⟨hR 3 (by omega), by rw [r2 _ (by omega), h3]; exact natAbs_cast_lt (by omega)⟩
    ⟨hR 4 (by omega), by rw [r2 _ (by omega), h4]; exact natAbs_cast_lt (by omega)⟩
    (by rw [v3]; exact natAbs_cast_lt (by omega))
  rw [v3] at e3
  set s3 := s2.setReg (B + 20) ((Prm.J n - i : ℕ) : ℤ) with hs3
  -- step 4: J - i - k
  have v4 : Op.app .monus (Arg.val s3 (.reg (B + 20))) (Arg.val s3 (.imm (k : ℤ))) =
      ((Prm.J n - i - k : ℕ) : ℤ) := by
    show max (s3.reg (B + 20) - (k : ℤ)) 0 = _
    rw [hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; omega
  obtain ⟨e4, c4⟩ := opR_spec .monus (B + 20) (.reg (B + 20)) (.imm (k : ℤ)) s3 (Y := Y) (D := n + 10)
    (hR 20 (by omega))
    ⟨hR 20 (by omega), by rw [hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; exact natAbs_cast_lt (by omega)⟩
    (by show (k : ℤ).natAbs < _; rw [Int.natAbs_natCast]; omega)
    (by rw [v4]; exact natAbs_cast_lt (by omega))
  rw [v4] at e4
  set s4 := s3.setReg (B + 20) ((Prm.J n - i - k : ℕ) : ℤ) with hs4
  -- step 5
  obtain ⟨e5, c5⟩ := movI_spec (B + 17) 0 Y (n + 10) (hR 17 (by omega)) (by simp) s4
  set s5 := s4.setReg (B + 17) 0 with hs5
  -- step 6: the rounds
  have r5x : s5.reg (B + 16) = ((2 ^ n : ℕ) : ℤ) := by
    rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), d1]
  obtain ⟨l1, _, l3, l4, l5, c6⟩ := loopS_spec2 n (B + 16) (B + 17) (B + 18) (B + 19) (B + 20) Y (n + 10)
    (Prm.J n - i - k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hR 16 (by omega))
    (hR 17 (by omega)) (hR 18 (by omega)) (hR 19 (by omega)) (hR 20 (by omega))
    (Nat.pow_lt_pow_right (by norm_num) (by omega)) (by omega) tb3 s5 r5x (by rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
    (by rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
  set s6 := ((loopS (B + 16) (B + 17) (B + 18) (B + 19) (B + 20)).run s5).val with hs6
  -- the final state
  let Qf : St → Prop := fun t => t.reg (B + 16) = (itS n (Prm.J n - i - k) : ℤ) ∧
    (∀ j, (j < B + 16 ∨ B + 21 ≤ j) → t.reg j = s.reg j) ∧ t.arr = s.arr ∧ t.out = s.out
  have hfin : Qf s6 := by
    refine ⟨l1, fun j hj => ?_, ?_, ?_⟩
    · rw [l3 j (by omega) (by omega) (by omega) (by omega), hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4,
        _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r2 j (by omega)]
    · rw [l4, hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, d3, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
    · rw [l5, hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, d4, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]
  have key := chain (Q := Qf) e1 c1 <| chain (Q := Qf) rfl c2 <| chain (Q := Qf) e3 c3 <|
    chain (Q := Qf) e4 c4 <| chain (Q := Qf) e5 c5 <| chain (Q := Qf) rfl c6 <| chain_nil (Q := Qf) hfin
  refine ⟨key.1, key.2.trans ?_⟩
  have hBv : (Prm.J n - i - k) * (6 * cB (n + 10) + 15 * (Y + (n + 10) + 1)) ≤
      Prm.J n * (6 * cB (n + 10) + 15 * (Y + (n + 10) + 1)) := Nat.mul_le_mul_right _ (by omega)
  unfold cDim
  have hsc : sc Y (n + 10) = 3 * (Y + (n + 10) + 1) + cB (n + 10) := rfl
  omega

/-! ### The atoms of a level -/

/-- The ten atoms `asP n p i` of level `i` into registers `B … B + 9`. -/
def lvAt (B : ℕ) : Prog := Prog.seqs [
  dimP B 0, .ins (.mov (.reg (B + 5)) (.reg (B + 16))),
  dimP B 1, .ins (.mov (.reg (B + 8)) (.reg (B + 16))),
  .ins (.op .div (.reg (B + 6)) (.reg (B + 16)) (.imm 128)),
  dimP B 2, .ins (.op .div (.reg (B + 7)) (.reg (B + 16)) (.imm 128)),
  evP B 9 (B + 13) (B + 128) (B + 9) (ge cpE 0)]

/-- The time of `lvAt`. -/
def cLvAt (n p Y : ℕ) : ℕ :=
  3 * cDim n Y + 2 * (2 * (Y + (n + 10) + 1)) + 2 * sc Y (n + 10) +
    8 * ((ge cpE 0).ops + 1) * AE.opC (ZT n p) * cB Y

theorem asP_eq (n p i : ℕ) : asP n p i = [n, p, RS.rCh n p, Prm.J n, i, AddrC.kL n i, AddrC.sL n i,
    Prm.s n (i + 1 + 1), AddrC.kL n (i + 1), Bin.PrmB.eS n p (i + 1)] := rfl

theorem asQ_eq (n p i : ℕ) : asQ n p i = [n, p, RS.rCh n p, Prm.J n, i, AddrC.kL n i, AddrC.sL n i,
    Prm.s n (i + 1 + 1), AddrC.kL n (i + 1)] := rfl

theorem cpE_ops : (ge cpE 0).ops = 27 := by decide

theorem cpE_eS (n p i : ℕ) : (ge cpE 0).eval (asQ n p i) = Bin.PrmB.eS n p (i + 1) := by
  rw [ge_eval _ _ (by decide), asQ_eq, cpE_val]; rfl

theorem itS_lt (n u : ℕ) : itS n u < 2 ^ (n + 10) :=
  lt_of_le_of_lt (itS_le n u) (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem div128_cast (x : ℕ) : ((x : ℤ) / 128) = ((x / 128 : ℕ) : ℤ) := by omega

/-- **The atoms of a level.** -/
theorem lvAt_spec (B Y n p i : ℕ) (hY : B + 5000 < 2 ^ Y) (hi : i < Prm.J n) (s : St)
    (h0 : s.reg 0 = n) (hB0 : s.reg B = n) (hB1 : s.reg (B + 1) = p) (hB2 : s.reg (B + 2) = RS.rCh n p)
    (h3 : s.reg (B + 3) = Prm.J n) (h4 : s.reg (B + 4) = i) (h13 : s.reg (B + 13) = ZT n p) :
    (AtomsAt ((lvAt B).run s).val B (asP n p i) (B + 13) (ZT n p) ∧
      (∀ j, (j < B + 5 ∨ (B + 10 ≤ j ∧ j < B + 16) ∨ (B + 21 ≤ j ∧ j < B + 128)) →
        ((lvAt B).run s).val.reg j = s.reg j) ∧
      ((lvAt B).run s).val.arr = s.arr ∧ ((lvAt B).run s).val.out = s.out) ∧
    ((lvAt B).run s).cost ≤ cLvAt n p Y := by
  have hJ := Prm.J_le n
  have hR : ∀ m, m ≤ 4999 → B + m < 2 ^ Y := fun m hm => by omega
  have hZ := two_le_ZT n p
  have h128 : (128 : ℤ).natAbs < 2 ^ (n + 10) := by have := (two_pow_big n).2.2; simp; omega
  -- step 1: kL i
  obtain ⟨⟨a1, a2, a3, a4⟩, c1⟩ := dimP_spec B 0 Y n i (by norm_num) (hR 21 (by omega)) hi.le s h0 h3 h4
  set t1 := ((dimP B 0).run s).val with ht1
  obtain ⟨e2, c2⟩ := movR_spec (B + 5) (B + 16) Y (n + 10) (hR 5 (by omega)) (hR 16 (by omega)) t1
    (by rw [a1]; exact natAbs_cast_lt (itS_lt n _))
  set t2 := t1.setReg (B + 5) (t1.reg (B + 16)) with ht2
  have v5 : t2.reg (B + 5) = (AddrC.kL n i : ℤ) := by
    rw [ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, a1, kL_eq n i hi.le, Nat.sub_zero]
  have k2 : ∀ j, j ≠ B + 5 → (j < B + 16 ∨ B + 21 ≤ j) → t2.reg j = s.reg j := fun j hj hj' => by
    rw [ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hj, a2 j hj']
  -- step 3: kL (i + 1)
  obtain ⟨⟨b1, b2, b3, b4⟩, c3⟩ := dimP_spec B 1 Y n i (by norm_num) (hR 21 (by omega)) hi.le t2
    (by rw [k2 0 (by omega) (by omega), h0]) (by rw [k2 _ (by omega) (by omega), h3])
    (by rw [k2 _ (by omega) (by omega), h4])
  set t3 := ((dimP B 1).run t2).val with ht3
  obtain ⟨e4, c4⟩ := movR_spec (B + 8) (B + 16) Y (n + 10) (hR 8 (by omega)) (hR 16 (by omega)) t3
    (by rw [b1]; exact natAbs_cast_lt (itS_lt n _))
  set t4 := t3.setReg (B + 8) (t3.reg (B + 16)) with ht4
  have v8 : t4.reg (B + 8) = (AddrC.kL n (i + 1) : ℤ) := by
    rw [ht4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, b1, kL_eq n (i + 1) (by omega), Nat.sub_sub]
  have r4x : t4.reg (B + 16) = (itS n (Prm.J n - i - 1) : ℤ) := by rw [ht4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), b1]
  -- step 5: sL i
  obtain ⟨e5, c5⟩ := opR_spec .div (B + 6) (.reg (B + 16)) (.imm 128) t4 (Y := Y) (D := n + 10)
    (hR 6 (by omega)) ⟨hR 16 (by omega), by rw [r4x]; exact natAbs_cast_lt (itS_lt n _)⟩ h128
    (by show (t4.reg (B + 16) / 128).natAbs < _; rw [r4x, div128_cast]
        exact natAbs_cast_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (itS_lt n _)))
  set t5 := t4.setReg (B + 6) (Op.app .div (Arg.val t4 (.reg (B + 16))) (Arg.val t4 (.imm 128))) with ht5
  have v6 : t5.reg (B + 6) = (AddrC.sL n i : ℤ) := by
    rw [ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
    show t4.reg (B + 16) / 128 = _
    rw [r4x, div128_cast]
    show _ = ((itS n (Prm.J n - (i + 1)) / 128 : ℕ) : ℤ)
    rw [Nat.sub_sub]
  -- step 6: the dimension of level i + 2
  have k5 : ∀ j, j ≠ B + 5 → j ≠ B + 6 → j ≠ B + 8 → (j < B + 16 ∨ B + 21 ≤ j) → t5.reg j = s.reg j :=
    fun j h5 h6 h8 hj => by
      rw [ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h6, ht4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h8, b2 j hj, k2 j h5 hj]
  obtain ⟨⟨d1, d2, d3, d4⟩, c6⟩ := dimP_spec B 2 Y n i (by norm_num) (hR 21 (by omega)) hi.le t5
    (by rw [k5 0 (by omega) (by omega) (by omega) (by omega), h0])
    (by rw [k5 _ (by omega) (by omega) (by omega) (by omega), h3])
    (by rw [k5 _ (by omega) (by omega) (by omega) (by omega), h4])
  set t6 := ((dimP B 2).run t5).val with ht6
  -- step 7: s (i + 2)
  obtain ⟨e7, c7⟩ := opR_spec .div (B + 7) (.reg (B + 16)) (.imm 128) t6 (Y := Y) (D := n + 10)
    (hR 7 (by omega)) ⟨hR 16 (by omega), by rw [d1]; exact natAbs_cast_lt (itS_lt n _)⟩ h128
    (by show (t6.reg (B + 16) / 128).natAbs < _; rw [d1, div128_cast]
        exact natAbs_cast_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (itS_lt n _)))
  set t7 := t6.setReg (B + 7) (Op.app .div (Arg.val t6 (.reg (B + 16))) (Arg.val t6 (.imm 128))) with ht7
  have v7 : t7.reg (B + 7) = (Prm.s n (i + 1 + 1) : ℤ) := by
    rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
    show t6.reg (B + 16) / 128 = _
    rw [d1, div128_cast]
    show _ = ((itS n (Prm.J n - (i + 1 + 1)) / 128 : ℕ) : ℤ)
    rw [show Prm.J n - i - 2 = Prm.J n - (i + 1 + 1) by omega]
  have k7 : ∀ j, j ≠ B + 5 → j ≠ B + 6 → j ≠ B + 7 → j ≠ B + 8 → (j < B + 16 ∨ B + 21 ≤ j) →
      t7.reg j = s.reg j := fun j h5 h6 h7 h8 hj => by
    rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h7, d2 j hj, k5 j h5 h6 h8 hj]
  have w5 : t7.reg (B + 5) = (AddrC.kL n i : ℤ) := by
    rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), d2 _ (by omega), ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht4,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), b2 _ (by omega), v5]
  have w6 : t7.reg (B + 6) = (AddrC.sL n i : ℤ) := by
    rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), d2 _ (by omega), v6]
  have w8 : t7.reg (B + 8) = (AddrC.kL n (i + 1) : ℤ) := by
    rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), d2 _ (by omega), ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), v8]
  -- step 8: eS (i + 1)
  have hAt : AtomsAt t7 B (asQ n p i) (B + 13) (ZT n p) := by
    refine ⟨fun m hm => ?_, by rw [k7 _ (by omega) (by omega) (by omega) (by omega) (by omega), h13]⟩
    rw [asQ_eq] at hm ⊢
    simp only [List.length_cons, List.length_nil] at hm
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | m
    · rw [Nat.add_zero, k7 _ (by omega) (by omega) (by omega) (by omega) (by omega), hB0]; rfl
    · rw [k7 _ (by omega) (by omega) (by omega) (by omega) (by omega), hB1]; rfl
    · rw [k7 _ (by omega) (by omega) (by omega) (by omega) (by omega), hB2]; rfl
    · rw [k7 _ (by omega) (by omega) (by omega) (by omega) (by omega), h3]; rfl
    · rw [k7 _ (by omega) (by omega) (by omega) (by omega) (by omega), h4]; rfl
    · exact w5
    · exact w6
    · exact v7
    · exact w8
    · omega
  have hw : B + 128 + scr (ge cpE 0) < 2 ^ Y := by unfold scr; rw [cpE_ops]; exact hR _ (by omega)
  obtain ⟨⟨f1, f2, f3, f4⟩, c8⟩ := evP_spec B 9 (B + 13) (B + 128) (B + 9) (ge cpE 0) (asQ n p i) (ZT n p) Y
    rfl (by omega) (by omega) hZ (cpE_lt n p i hi _ (ge_mem (by decide))) (hR 9 (by omega)) hw t7 hAt
  set t8 := ((evP B 9 (B + 13) (B + 128) (B + 9) (ge cpE 0)).run t7).val with ht8
  rw [cpE_eS] at f1
  -- the final state
  let Qf : St → Prop := fun t => AtomsAt t B (asP n p i) (B + 13) (ZT n p) ∧
      (∀ j, (j < B + 5 ∨ (B + 10 ≤ j ∧ j < B + 16) ∨ (B + 21 ≤ j ∧ j < B + 128)) → t.reg j = s.reg j) ∧
      t.arr = s.arr ∧ t.out = s.out
  have hfin : Qf t8 := by
    refine ⟨⟨fun m hm => ?_, ?_⟩, fun j hj => ?_, ?_, ?_⟩
    · rw [asP_eq] at hm ⊢
      simp only [List.length_cons, List.length_nil] at hm
      by_cases h9 : m = 9
      · subst h9; exact f1
      · rw [f2 _ (by omega) (Or.inl (by omega))]
        have := hAt.1 m (by rw [asQ_eq]; simp only [List.length_cons, List.length_nil]; omega)
        rw [this, asQ_eq]
        rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;> first | rfl | omega
    · rw [f2 _ (by omega) (Or.inl (by omega)), k7 _ (by omega) (by omega) (by omega) (by omega) (by omega), h13]
    · rw [f2 j (by omega) (Or.inl (by omega)), k7 j (by omega) (by omega) (by omega) (by omega) (by omega)]
    · rw [f3, ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, d3, ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, b3, ht2,
        _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, a3]
    · rw [f4, ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, d4, ht5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, b4, ht2,
        _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, a4]
  have key := chain (Q := Qf) rfl c1 <| chain (Q := Qf) e2 c2 <| chain (Q := Qf) rfl c3 <|
    chain (Q := Qf) e4 c4 <| chain (Q := Qf) e5 c5 <| chain (Q := Qf) rfl c6 <| chain (Q := Qf) e7 c7 <|
    chain (Q := Qf) rfl c8 <| chain_nil (Q := Qf) hfin
  refine ⟨key.1, key.2.trans ?_⟩
  unfold cLvAt
  simp only [sc]
  omega

end W12n

end IBC

end LinearQuerySynthesis

