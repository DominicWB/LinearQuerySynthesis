import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.WTbC
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.RowBnd
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.Glob
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.RRootTab
import LinearQuerySynthesis.FbCirc.Bounds

set_option autoImplicit false

/-!
# The root numerators of the column blocks at every level

The integer entries `6, 7` of `ColT.zprms (CC i)` are `wre - one` and `wim` of the root `rootQ bZ eK`, the same at
every level (`bZ`, `eK` do not depend on the level). Their tables (`envCA`'s integer tables `25`, `29`) are written
by `rtFP`: the setup, `bZ`, `eK`, the root-table writer (`rtP`, regenerated as `W12nR.rtP`) into two scratch
arrays, the entry `eK - 3` read, `2^bZ` subtracted for `wre`, the scratch arrays cleared (`clrW`), and the
value written into the cells `i < J n` (`wrLoop` with an empty body).

* `wreC`, `wimC`: the numerators; `rre_get`, `rim_get`: they are entry `eK - 3` of `AsmT.rreL bZ eK`,
 `AsmT.rimL bZ eK` (`eK ≥ 4`); `wC_le` (using `WRowBT.floor_root_le`): both at most `2^(bZ + 2)`;
* **`rt_W`**: `TabWS (rtF im)` at `BdA2` for both entries (`im = false`: `wre - one`, `im = true`: `wim`),
 within `2^99 · 1681 · BdA2 · cB Zi` (the root table costs `(eK + bZ)^3 log`, the `log` inside `vA2`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12n

open Exec Gen Refined W1jB W1ga W12m D12

/-- The root numerators of the column blocks. -/
def wreC (n p : ℕ) : ℤ := AngC.rre (Bin.PrmB.bZ n p) (AddrC.eK n p)
def wimC (n p : ℕ) : ℤ := AngC.rim (Bin.PrmB.bZ n p) (AddrC.eK n p)

/-- The value of a root table: `wre - one` (`im = false`) or `wim` (`im = true`). -/
def rtV (im : Bool) (n p : ℕ) : ℤ := if im then wimC n p else wreC n p - 2 ^ Bin.PrmB.bZ n p

/-- **The content of a root table.** -/
def rtF (im : Bool) (n p i : ℕ) : ℤ := if i < Prm.J n then rtV im n p else 0

theorem eK_ge (n p : ℕ) : 4 ≤ AddrC.eK n p := by
  have h := two_mul_lt_pow_estar (Prm.L n p)
  have hL : 5 ≤ Prm.L n p := by unfold Prm.L; omega
  by_contra hc
  have h3 : estar (Prm.L n p) ≤ 3 := by show AddrC.eK n p ≤ 3; omega
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h3
  omega

theorem bZ_ge (n p : ℕ) : 20 ≤ Bin.PrmB.bZ n p := by unfold Bin.PrmB.bZ; omega

theorem rre_get (n p : ℕ) : (AsmT.rreL (Bin.PrmB.bZ n p) (AddrC.eK n p)).getD (AddrC.eK n p - 3) 0 = wreC n p := by
  have h := eK_ge n p
  unfold AsmT.rreL
  rw [getD_map_range _ _ (by unfold AngC.nS; omega), show AddrC.eK n p - 3 + 3 = AddrC.eK n p by omega]; rfl

theorem rim_get (n p : ℕ) : (AsmT.rimL (Bin.PrmB.bZ n p) (AddrC.eK n p)).getD (AddrC.eK n p - 3) 0 = wimC n p := by
  have h := eK_ge n p
  unfold AsmT.rimL
  rw [getD_map_range _ _ (by unfold AngC.nS; omega), show AddrC.eK n p - 3 + 3 = AddrC.eK n p by omega]; rfl

theorem rreL_zero (n p i : ℕ) (hi : AddrC.eK n p ≤ i) : (AsmT.rreL (Bin.PrmB.bZ n p) (AddrC.eK n p)).getD i 0 = 0 :=
  List.getD_eq_default _ _ (by simp [AsmT.rreL, AngC.nS]; omega)

theorem rimL_zero (n p i : ℕ) (hi : AddrC.eK n p ≤ i) : (AsmT.rimL (Bin.PrmB.bZ n p) (AddrC.eK n p)).getD i 0 = 0 :=
  List.getD_eq_default _ _ (by simp [AsmT.rimL, AngC.nS]; omega)


theorem wC_le (n p : ℕ) : (wreC n p).natAbs ≤ 2 ^ (Bin.PrmB.bZ n p + 2) ∧
    (wimC n p).natAbs ≤ 2 ^ (Bin.PrmB.bZ n p + 2) :=
  _root_.LinearQuerySynthesis.Refined.WRowBT.floor_root_le _ _ (by have := bZ_ge n p; omega)

theorem bZ3_lt (n p : ℕ) : Bin.PrmB.bZ n p + 3 < ZT n p := by
  have h := cg_lt n p 14 (by norm_num)
  rw [cg_val n p 14 (by norm_num)] at h
  exact (pow_lt_pow_iff_right₀ (by norm_num : 1 < 2)).1 h

theorem eK_lt (n p : ℕ) : AddrC.eK n p < ZT n p := by
  have h := cg_lt n p 15 (by norm_num)
  rw [cg_val n p 15 (by norm_num)] at h
  exact (pow_lt_pow_iff_right₀ (by norm_num : 1 < 2)).1 h

theorem rtV_lt (im : Bool) (n p : ℕ) : (rtV im n p).natAbs < 2 ^ ZT n p := by
  obtain ⟨h1, h2⟩ := wC_le n p
  have hb := bZ3_lt n p
  have p1 : 2 ^ (Bin.PrmB.bZ n p + 3) ≤ 2 ^ ZT n p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e3 : 2 ^ (Bin.PrmB.bZ n p + 3) = 8 * 2 ^ Bin.PrmB.bZ n p := by rw [pow_add]; ring
  have e2 : 2 ^ (Bin.PrmB.bZ n p + 2) = 4 * 2 ^ Bin.PrmB.bZ n p := by rw [pow_add]; ring
  have hpos : 0 < 2 ^ Bin.PrmB.bZ n p := by positivity
  cases im
  · show (wreC n p - 2 ^ Bin.PrmB.bZ n p).natAbs < _
    have : ((2 : ℤ) ^ Bin.PrmB.bZ n p) = ((2 ^ Bin.PrmB.bZ n p : ℕ) : ℤ) := by push_cast; rfl
    rw [this]; omega
  · show (wimC n p).natAbs < _
    omega

/-! ### The writer -/

/-- The writer of a root table (`im = false`: `wre - one`, `im = true`: `wim`), scratch arrays `A1`, `A2`. -/
def rtFP (im : Bool) (b A A1 A2 : ℕ) : Prog := Prog.seqs [
  stP b, .ins (.mov (.reg (b + 4)) (.reg (b + 12))),
  evP b 5 (b + 13) (b + 128) (b + 32) (ge cgE 9),
  evP b 5 (b + 13) (b + 128) (b + 33) (ge cgE 10),
  W12nR.rtP (b + 32) A1 A2,
  evP b 5 (b + 13) (b + 128) (b + 24) (ge cgE 11),
  .ins (.mov (.reg (b + 50)) (.idx (if im then A2 else A1) (b + 24))),
  evP b 5 (b + 13) (b + 128) (b + 52) (ge cgE 12),
  .ins (.op .sub (.reg (b + 51)) (.reg (b + 50)) (if im then .imm 0 else .reg (b + 52))),
  evP b 5 (b + 13) (b + 128) (b + 25) (ge cgE 10),
  clrW A1 (b + 26) (b + 25), clrW A2 (b + 26) (b + 25),
  .ins (.mov (.reg (b + 27)) (.reg (b + 3))),
  wrLoop A (b + 28) (b + 51) (b + 27) .skip]

theorem cgE_ops_le (j : ℕ) (hj : j < 16) : (ge cgE j).ops ≤ 1000 := by
  interval_cases j <;> decide

/-- The time of the root writer. -/
def cRt (n p Y : ℕ) : ℕ :=
  cSt n p Y + 2 * (Y + ZT n p + 1) + 5 * (8 * 1001 * AE.opC (ZT n p) * cB Y) +
    W12nR.rtTime (Bin.PrmB.bZ n p) (AddrC.eK n p) Y + 5 * (Y + ZT n p + ZT n p + 1) + sc Y (ZT n p) +
    2 * (2 * (Y + ZT n p + (Y + ZT n p) + 1) + 2 * (Y + ZT n p) + 2 +
      AddrC.eK n p * (cB (Y + ZT n p) + (10 * (Y + ZT n p + (Y + ZT n p) + 1) + cB (Y + ZT n p)))) +
    2 * (Y + ZT n p + 1) +
    ((3 * (Y + n + 10) + 4) + Prm.J n * (3 * cB (Y + n + 10) + 0 + 10 * (Y + n + 10) + 2 * ZT n p + 8))

set_option maxHeartbeats 1000000 in
/-- **The root writer on the machine.** -/
theorem rt_run (im : Bool) (A A1 A2 b a Zi n p : ℕ) (hb : 8 ≤ b) (hA : A < a) (hA1 : A1 < a) (hA2 : A2 < a)
    (h01 : A ≠ A1) (h02 : A ≠ A2) (h12 : A1 ≠ A2) (hZi : b + a < 2 ^ Zi) (s : St) (h0 : s.reg 0 = n)
    (h1 : s.reg 1 = p) (hz : ∀ i, s.arr A i = 0) (hz1 : ∀ i, s.arr A1 i = 0) (hz2 : ∀ i, s.arr A2 i = 0) :
    ((∀ i, ((rtFP im b A A1 A2).run s).val.arr A i = rtF im n p i) ∧
      (∀ i, ((rtFP im b A A1 A2).run s).val.arr A1 i = 0) ∧ (∀ i, ((rtFP im b A A1 A2).run s).val.arr A2 i = 0) ∧
      (∀ j < b, ((rtFP im b A A1 A2).run s).val.reg j = s.reg j) ∧
      (∀ B < a, B ≠ A → B ≠ A1 → B ≠ A2 → ((rtFP im b A A1 A2).run s).val.arr B = s.arr B) ∧
      ((rtFP im b A A1 A2).run s).val.out = s.out) ∧
    ((rtFP im b A A1 A2).run s).cost ≤ cRt n p (Zi + 20) := by
  set Y := Zi + 20 with hYdef
  have hpow : 2 ^ Y = 2 ^ Zi * 1048576 := by rw [hYdef, pow_add]; norm_num
  have h1Z : 1 ≤ 2 ^ Zi := Nat.one_le_two_pow
  have hY : b + 5000 < 2 ^ Y := by omega
  have hR : ∀ m, m ≤ 4999 → b + m < 2 ^ Y := fun m hm => by omega
  have hZ := two_le_ZT n p
  have hJ := Prm.J_le n
  have hZn : 180 * n + 2 ≤ ZT n p := by unfold ZT; simp only [pow_one]; omega
  have hW : 2 ^ Y ≤ 2 ^ (Y + ZT n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hRW : ∀ m, m ≤ 4999 → b + m < 2 ^ (Y + ZT n p) := fun m hm => lt_of_lt_of_le (hR m hm) hW
  have hZW : ZT n p < 2 ^ (Y + ZT n p) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb3 := bZ3_lt n p
  have hek := eK_lt n p
  have hek4 := eK_ge n p
  -- steps 1, 2
  obtain ⟨⟨l1, l2, l3, l4, l5⟩, c1⟩ := stP_spec b Y n p hb hY s h0 h1
  set t1 := ((stP b).run s).val with ht1
  obtain ⟨e2, c2, hAt, k2, a2, o2⟩ := glob_at b Y n p hY s t1 l1
  set t2 := t1.setReg (b + 4) (t1.reg (b + 12)) with ht2
  -- an evaluation of a global number keeps the atoms
  have evg : ∀ (j d : ℕ) (t : St), j < 16 → 14 ≤ d → d < 128 → AtomsAt t b (asGA n p) (b + 13) (ZT n p) →
      (((evP b 5 (b + 13) (b + 128) (b + d) (ge cgE j)).run t).val.reg (b + d) =
          ((WCA9.prmG n p (RS.rCh n p) ++ [WCA9.BWA n p (RS.rCh n p), Bin.PrmB.bZ n p, AddrC.eK n p,
            AddrC.eK n p - 3, 2 ^ Bin.PrmB.bZ n p, 2 ^ WCA9.BWA n p (RS.rCh n p), 2 ^ (Bin.PrmB.bZ n p + 3),
            2 ^ AddrC.eK n p]).getD j 0 : ℕ) ∧
        (∀ i, i ≠ b + d → i < b + 128 → ((evP b 5 (b + 13) (b + 128) (b + d) (ge cgE j)).run t).val.reg i = t.reg i) ∧
        ((evP b 5 (b + 13) (b + 128) (b + d) (ge cgE j)).run t).val.arr = t.arr ∧
        ((evP b 5 (b + 13) (b + 128) (b + d) (ge cgE j)).run t).val.out = t.out) ∧
      ((evP b 5 (b + 13) (b + 128) (b + d) (ge cgE j)).run t).cost ≤ 8 * 1001 * AE.opC (ZT n p) * cB Y := by
    intro j d t hj hd1 hd2 ht
    have ho := cgE_ops_le j hj
    have hw : b + 128 + scr (ge cgE j) < 2 ^ Y := by
      unfold scr
      exact lt_of_le_of_lt (show b + 128 + (4 * (ge cgE j).ops + 8) ≤ b + 4999 by omega) (hR 4999 le_rfl)
    obtain ⟨⟨f1, f2, f3, f4⟩, fc⟩ := evP_spec b 5 (b + 13) (b + 128) (b + d) (ge cgE j) (asGA n p) (ZT n p) Y
      rfl (by omega) (by omega) hZ (cgE_lt n p _ (ge_mem (by rw [cgE_length]; exact hj))) (hR d (by omega)) hw t ht
    refine ⟨⟨by rw [f1, cg_val n p j hj], fun i hi hi' => f2 i hi (Or.inl hi'), f3, f4⟩, fc.trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have keepAt : ∀ (t t' : St), (∀ i, i < b + 14 → t'.reg i = t.reg i) → AtomsAt t b (asGA n p) (b + 13) (ZT n p) →
      AtomsAt t' b (asGA n p) (b + 13) (ZT n p) := fun t t' h ht =>
    ⟨fun m hm => by rw [h _ (by simp [asGA] at hm; omega)]; exact ht.1 m hm, by rw [h _ (by omega)]; exact ht.2⟩
  -- step 3, 4: bZ, eK
  obtain ⟨⟨f1, f2, f3, f4⟩, c3⟩ := evg 9 32 t2 (by norm_num) (by norm_num) (by norm_num) hAt
  set t3 := ((evP b 5 (b + 13) (b + 128) (b + 32) (ge cgE 9)).run t2).val with ht3
  have hAt3 := keepAt t2 t3 (fun i hi => f2 i (by omega) (by omega)) hAt
  obtain ⟨⟨g1, g2, g3, g4⟩, c4⟩ := evg 10 33 t3 (by norm_num) (by norm_num) (by norm_num) hAt3
  set t4 := ((evP b 5 (b + 13) (b + 128) (b + 33) (ge cgE 10)).run t3).val with ht4
  -- step 5: the root tables
  have t4_32 : t4.reg (b + 32) = (Bin.PrmB.bZ n p : ℤ) := by rw [g2 _ (by omega) (by omega), f1]; rfl
  have t4_33 : t4.reg (b + 33) = (AddrC.eK n p : ℤ) := by rw [g1]; rfl
  obtain ⟨⟨r1, r2, r3, r4, r5⟩, c5⟩ := W12nR.rootTab_spec (b + 32) A1 A2 Y h12 (by omega)
    (Bin.PrmB.bZ n p) (AddrC.eK n p) t4 ⟨t4_32, t4_33,
      fun i => by rw [g3, f3, a2, l4, hz1 i], fun i => by rw [g3, f3, a2, l4, hz2 i]⟩
  set t5 := ((W12nR.rtP (b + 32) A1 A2).run t4).val with ht5
  have k5 : ∀ i, i < b + 32 → t5.reg i = t2.reg i := fun i hi => by
    rw [r3 i (Or.inl hi), g2 i (by omega) (by omega), f2 i (by omega) (by omega)]
  have hAt5 := keepAt t2 t5 (fun i hi => k5 i (by omega)) hAt
  -- step 6: the index eK - 3
  obtain ⟨⟨m1, m2, m3, m4⟩, c6⟩ := evg 11 24 t5 (by norm_num) (by norm_num) (by norm_num) hAt5
  set t6 := ((evP b 5 (b + 13) (b + 128) (b + 24) (ge cgE 11)).run t5).val with ht6
  -- step 7: the read
  have hsrc : ∀ i, t6.arr (if im then A2 else A1) i =
      (if im then (AsmT.rimL (Bin.PrmB.bZ n p) (AddrC.eK n p)).getD i 0
        else (AsmT.rreL (Bin.PrmB.bZ n p) (AddrC.eK n p)).getD i 0) := fun i => by
    cases im
    · show t6.arr A1 i = _; rw [m3, r1]; rfl
    · show t6.arr A2 i = _; rw [m3, r2]; rfl
  have hread : t6.arr (if im then A2 else A1) (AddrC.eK n p - 3) = (if im then wimC n p else wreC n p) := by
    rw [hsrc]; cases im
    · exact rre_get n p
    · exact rim_get n p
  have hrv : (if im then wimC n p else wreC n p).natAbs < 2 ^ ZT n p := by
    obtain ⟨w1, w2⟩ := wC_le n p
    have : 2 ^ (Bin.PrmB.bZ n p + 2) < 2 ^ ZT n p := Nat.pow_lt_pow_right (by norm_num) (by omega)
    cases im
    · exact lt_of_le_of_lt w1 this
    · exact lt_of_le_of_lt w2 this
  obtain ⟨e7, c7⟩ := rdA_spec (b + 50) (if im then A2 else A1) (b + 24) (Y + ZT n p) (ZT n p) (hRW 50 (by omega))
    (by cases im <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega) (hRW 24 (by omega)) t6
    (AddrC.eK n p - 3) (by rw [m1]; rfl) (by omega) (by rw [hread]; exact hrv)
  rw [hread] at e7
  set t7 := t6.setReg (b + 50) (if im then wimC n p else wreC n p) with ht7
  have hAt7 := keepAt t2 t7 (fun i hi => by
    rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), m2 i (by omega) (by omega), k5 i (by omega)]) hAt
  -- step 8: 2^bZ
  obtain ⟨⟨q1, q2, q3, q4⟩, c8⟩ := evg 12 52 t7 (by norm_num) (by norm_num) (by norm_num) hAt7
  set t8 := ((evP b 5 (b + 13) (b + 128) (b + 52) (ge cgE 12)).run t7).val with ht8
  have t8_50 : t8.reg (b + 50) = (if im then wimC n p else wreC n p) := by
    rw [q2 _ (by omega) (by omega), ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  have t8_52 : t8.reg (b + 52) = ((2 ^ Bin.PrmB.bZ n p : ℕ) : ℤ) := by rw [q1]; rfl
  -- step 9: the value
  have hval : Op.app .sub (Arg.val t8 (.reg (b + 50))) (Arg.val t8 (if im then .imm 0 else .reg (b + 52))) =
      rtV im n p := by
    cases im
    · show t8.reg (b + 50) - t8.reg (b + 52) = _; rw [t8_50, t8_52]; push_cast; rfl
    · show t8.reg (b + 50) - 0 = _; rw [t8_50]; simp [rtV]
  have hbZ : 2 ^ Bin.PrmB.bZ n p < 2 ^ ZT n p := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨e9, c9⟩ := opR_spec .sub (b + 51) (.reg (b + 50)) (if im then .imm 0 else .reg (b + 52)) t8
    (Y := Y) (D := ZT n p) (hR 51 (by omega)) ⟨hR 50 (by omega), by rw [t8_50]; exact hrv⟩
    (by cases im
        · exact ⟨hR 52 (by omega), by rw [t8_52]; exact natAbs_cast_lt hbZ⟩
        · show (0 : ℤ).natAbs < _; simp)
    (by rw [hval]; exact rtV_lt im n p)
  rw [hval] at e9
  set t9 := t8.setReg (b + 51) (rtV im n p) with ht9
  have hAt9 := keepAt t2 t9 (fun i hi => by
    rw [ht9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q2 i (by omega) (by omega), ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      m2 i (by omega) (by omega), k5 i (by omega)]) hAt
  -- step 10: eK again (the count of the clearing)
  obtain ⟨⟨v1, v2, v3, v4⟩, c10⟩ := evg 10 25 t9 (by norm_num) (by norm_num) (by norm_num) hAt9
  set t10 := ((evP b 5 (b + 13) (b + 128) (b + 25) (ge cgE 10)).run t9).val with ht10
  -- steps 11, 12: clearing
  obtain ⟨x1, x2, x3, x4, c11⟩ := clrW_spec A1 (b + 26) (b + 25) (Y + ZT n p) (AddrC.eK n p) (by omega)
    (by omega) (hRW 26 (by omega)) (hRW 25 (by omega)) (by omega) (by omega) t10 (by rw [v1]; rfl)
  set t11 := ((clrW A1 (b + 26) (b + 25)).run t10).val with ht11
  obtain ⟨y1, y2, y3, y4, c12⟩ := clrW_spec A2 (b + 26) (b + 25) (Y + ZT n p) (AddrC.eK n p) (by omega)
    (by omega) (hRW 26 (by omega)) (hRW 25 (by omega)) (by omega) (by omega) t11
    (by rw [x3 _ (by omega), v1]; rfl)
  set t12 := ((clrW A2 (b + 26) (b + 25)).run t11).val with ht12
  -- the registers and arrays before the last loop
  have k12 : ∀ i, i ≠ b + 25 → i ≠ b + 26 → i < b + 128 → t12.reg i = t9.reg i := fun i a1 a2 a3 => by
    rw [y3 i a2, x3 i a2, v2 i a1 a3]
  have arr9 : t9.arr = t5.arr := by rw [ht9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, q3, ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, m3]
  have arr5 : ∀ B, B ≠ A1 → B ≠ A2 → t5.arr B = s.arr B := fun B b1 b2 => by
    rw [r4 B b1 b2, g3, f3, a2, l4]
  have z1 : ∀ i, t12.arr A1 i = 0 := fun i => by
    rw [y2 A1 h12, x1 i, v3, arr9, r1]
    by_cases hi : i < AddrC.eK n p
    · rw [itT hi]
    · rw [itF hi, rreL_zero n p i (by omega)]
  have z2 : ∀ i, t12.arr A2 i = 0 := fun i => by
    rw [y1 i]
    by_cases hi : i < AddrC.eK n p
    · rw [itT hi]
    · rw [itF hi, x2 A2 (Ne.symm h12), v3, arr9, r2, rimL_zero n p i (by omega)]
  have arr12 : ∀ B, B ≠ A1 → B ≠ A2 → t12.arr B = s.arr B := fun B b1 b2 => by
    rw [y2 B b2, x2 B b1, v3, arr9, arr5 B b1 b2]
  have out12 : t12.out = s.out := by
    rw [y4, x4, v4, ht9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, q4, ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, m4, r5, g4, f4, o2, l5]
  have t12_3 : t12.reg (b + 3) = Prm.J n := by
    rw [k12 _ (by omega) (by omega) (by omega), hAt9.1 3 (by simp [asGA])]; rfl
  have t12_51 : t12.reg (b + 51) = rtV im n p := by
    rw [k12 _ (by omega) (by omega) (by omega), ht9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  have lo12 : ∀ j < b, t12.reg j = s.reg j := fun j hj => by
    rw [k12 j (by omega) (by omega) (by omega), ht9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q2 j (by omega) (by omega),
      ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), m2 j (by omega) (by omega), k5 j (by omega), k2 j (by omega),
      l1.1 j hj]
  -- step 13: the count J
  obtain ⟨e13, c13⟩ := movR_spec (b + 27) (b + 3) Y (ZT n p) (hR 27 (by omega)) (hR 3 (by omega)) t12
    (by rw [t12_3]; exact natAbs_cast_lt (lt_pow_of_le (by omega)))
  set t13 := t12.setReg (b + 27) (t12.reg (b + 3)) with ht13
  -- step 14: the table
  have hWn : 2 ^ Y ≤ 2 ^ (Y + n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hJW : Prm.J n < 2 ^ (Y + n + 10) := lt_of_lt_of_le (show Prm.J n < 2 ^ (n + 10) by
    have := (two_pow_big n).1; omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
  let Jp : St → Prop := fun t => t.reg (b + 51) = rtV im n p ∧ (∀ j < b, t.reg j = s.reg j) ∧
    (∀ B, B ≠ A → t.arr B = t13.arr B) ∧ t.out = s.out
  have hloop := wrLoop_spec A (b + 28) (b + 51) (b + 27) .skip (Prm.J n) (Y + n + 10) (ZT n p) 0
    (fun _ => rtV im n p) Jp (by omega) (by omega) (lt_of_lt_of_le (hR 28 (by omega)) hWn)
    (lt_of_lt_of_le (hR 51 (by omega)) hWn) (lt_of_lt_of_le (hR 27 (by omega)) hWn) hJW (by omega)
    (fun _ _ => rtV_lt im n p)
    (fun t i x ⟨j1, j2, j3, j4⟩ => ⟨j1, j2, fun B hB => by rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hB, j3 B hB], j4⟩)
    (fun t x ⟨j1, j2, j3, j4⟩ => ⟨by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), j1],
      fun j hj => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), j2 j hj], j3, j4⟩)
    (fun k _ t ⟨hJt, hk⟩ => ⟨⟨hJt, hk, hJt.1, rfl⟩, le_rfl⟩)
  obtain ⟨⟨⟨j1, j2, j3, j4⟩, jA⟩, c14⟩ := hloop t13
    ⟨⟨by rw [ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), t12_51],
      fun j hj => by rw [ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), lo12 j hj], fun B _ => rfl,
      by rw [ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, out12]⟩,
     by rw [ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, t12_3], fun i => by rw [ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, arr12 A h01 h02, hz i]⟩
  set t14 := ((wrLoop A (b + 28) (b + 51) (b + 27) .skip).run t13).val with ht14
  -- the final state
  let Qf : St → Prop := fun t =>
    ((∀ i, t.arr A i = rtF im n p i) ∧ (∀ i, t.arr A1 i = 0) ∧ (∀ i, t.arr A2 i = 0) ∧
      (∀ j < b, t.reg j = s.reg j) ∧ (∀ B < a, B ≠ A → B ≠ A1 → B ≠ A2 → t.arr B = s.arr B) ∧ t.out = s.out)
  have hfin : Qf t14 := by
    refine ⟨fun i => by rw [jA i]; rfl, fun i => ?_, fun i => ?_, j2, fun B _ hB b1 b2 => ?_, j4⟩
    · rw [j3 A1 (Ne.symm h01), ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, z1 i]
    · rw [j3 A2 (Ne.symm h02), ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, z2 i]
    · rw [j3 B hB, ht13, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, arr12 B b1 b2]
  have key := chain (Q := Qf) rfl c1 <| chain (Q := Qf) e2 c2 <| chain (Q := Qf) rfl c3 <|
    chain (Q := Qf) rfl c4 <| chain (Q := Qf) rfl c5 <| chain (Q := Qf) rfl c6 <| chain (Q := Qf) e7 c7 <|
    chain (Q := Qf) rfl c8 <| chain (Q := Qf) e9 c9 <| chain (Q := Qf) rfl c10 <| chain (Q := Qf) rfl c11 <|
    chain (Q := Qf) rfl c12 <| chain (Q := Qf) e13 c13 <| chain (Q := Qf) rfl c14 <| chain_nil (Q := Qf) hfin
  refine ⟨key.1, key.2.trans ?_⟩
  unfold cRt
  simp only [sc] at c9 ⊢
  omega

/-! ### The time of the root writer -/


theorem rtTime_le (n p Y : ℕ) :
    W12nR.rtTime (Bin.PrmB.bZ n p) (AddrC.eK n p) Y ≤ 2 ^ 85 * (vA2 n p * Vu n p Y) := by
  have h1 := W12nR.rootTab_cost (Bin.PrmB.bZ n p) (AddrC.eK n p) Y
  have hb := bZ3_lt n p
  have he := eK_lt n p
  have hz := ZT_le' n p
  have hm : AddrC.eK n p + Bin.PrmB.bZ n p + 1 ≤ 2 ^ 22 * (n + p + 1) := by omega
  have hc : (AddrC.eK n p + Bin.PrmB.bZ n p + 1) ^ 3 ≤ 2 ^ 66 * (n + p + 1) ^ 3 := by
    calc (AddrC.eK n p + Bin.PrmB.bZ n p + 1) ^ 3 ≤ (2 ^ 22 * (n + p + 1)) ^ 3 := Nat.pow_le_pow_left hm 3
      _ = 2 ^ 66 * (n + p + 1) ^ 3 := by ring
  have hl := _root_.LinearQuerySynthesis.IBC.W1gc.log_bound n p (AddrC.eK n p + Bin.PrmB.bZ n p + 1) (by omega)
  calc W12nR.rtTime (Bin.PrmB.bZ n p) (AddrC.eK n p) Y
      ≤ 10000 * ((AddrC.eK n p + Bin.PrmB.bZ n p + 1) ^ 3 *
          (Nat.log 2 (AddrC.eK n p + Bin.PrmB.bZ n p + 1) + 1)) * cB Y := h1
    _ ≤ 10000 * ((2 ^ 66 * (n + p + 1) ^ 3) * (26 * vA2 n p)) * cB Y :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hl))
    _ = 260000 * 2 ^ 66 * (vA2 n p * Vu n p Y) := by unfold Vu; ring
    _ ≤ 2 ^ 85 * (vA2 n p * Vu n p Y) := Nat.mul_le_mul_right _ (by norm_num)

theorem cRt_le (n p Y : ℕ) : cRt n p Y ≤ 2 ^ 99 * (Mu n p Y * vA2 n p) := by
  obtain ⟨u1, u2, u3, u4, u5, _⟩ := units n p Y
  have hv := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hx := (cB_ge1 Y).1
  have hc1 := cSt_le n p Y
  have hr := rtTime_le n p Y
  have hz := ZT_le' n p
  have he := eK_lt n p
  have hzW : ZT n p ≤ 2 ^ 21 * Wu n p Y := by
    have : n + p + 1 ≤ Wu n p Y := u3.trans u2
    omega
  have e1 := evL_le n p Y 1001
  have hcz := cBZ0 n p
  have hcB1 : cB (Y + ZT n p) ≤ 2 * cB Y + 2 * cB (ZT n p) := _root_.LinearQuerySynthesis.IBC.W1gb.cB_add Y (ZT n p)
  have hin : cB (Y + ZT n p) + (10 * (Y + ZT n p + (Y + ZT n p) + 1) + cB (Y + ZT n p)) ≤ 2 ^ 53 * Wu n p Y := by
    omega
  have hclr : AddrC.eK n p * (cB (Y + ZT n p) + (10 * (Y + ZT n p + (Y + ZT n p) + 1) + cB (Y + ZT n p))) ≤
      2 ^ 21 * 2 ^ 53 * Vu n p Y := prod_le n p Y (by omega) hin
  have hcw := cBW n Y
  have hcn := cBn10 n p
  have hin2 : 3 * cB (Y + n + 10) + 0 + 10 * (Y + n + 10) + 2 * ZT n p + 8 ≤ 2 ^ 30 * Wu n p Y := by omega
  have hwl : Prm.J n * (3 * cB (Y + n + 10) + 0 + 10 * (Y + n + 10) + 2 * ZT n p + 8) ≤
      180 * 2 ^ 30 * Vu n p Y := prod_le n p Y (_root_.LinearQuerySynthesis.Refined.GateX.J_le n p) hin2
  have hsc := (sc_ZT n p Y).1
  have hMv : Mu n p Y ≤ Mu n p Y * vA2 n p := Nat.le_mul_of_pos_right _ hv
  have hVv : vA2 n p * Vu n p Y ≤ Mu n p Y * vA2 n p := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ u5
  unfold cRt
  omega

/-- A time `K · Mu · vA2` at the width `Zi + 20` is within `1681 K · BdA2 · cB Zi`. -/
theorem to_bdv (n p Zi K c : ℕ) (h : c ≤ K * (Mu n p (Zi + 20) * vA2 n p)) :
    c ≤ K * 1681 * BdA2 n p * cB Zi := by
  have h1 := Mu_le_BdA2 n p
  have h2 := _root_.LinearQuerySynthesis.IBC.W12m.cB_shift Zi
  calc c ≤ K * (Mu n p (Zi + 20) * vA2 n p) := h
    _ = K * ((n + 1) * (n + p + 1) ^ 3 * vA2 n p) * cB (Zi + 20) := by unfold Mu Vu; ring
    _ ≤ K * BdA2 n p * (1681 * cB Zi) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = K * 1681 * BdA2 n p * cB Zi := by ring

/-- **The root tables have writers at `BdA2`** (two scratch arrays). -/
theorem rt_W (im : Bool) : TabWS (rtF im) := by
  refine ⟨fun A A1 A2 b _ => rtFP im b A A1 A2, 2 ^ 99 * 1681,
    fun A A1 A2 b a Zi hb hA hA1 hA2 h01 h02 h12 hZ n p s ⟨h0, h1, hz, hz1, hz2⟩ => ?_⟩
  obtain ⟨h, hc⟩ := rt_run im A A1 A2 b a Zi n p hb hA hA1 hA2 h01 h02 h12 hZ s h0 h1 hz hz1 hz2
  exact ⟨h, to_bdv n p Zi (2 ^ 99) _ (hc.trans (cRt_le n p (Zi + 20)))⟩

end W12n

end IBC

end LinearQuerySynthesis

