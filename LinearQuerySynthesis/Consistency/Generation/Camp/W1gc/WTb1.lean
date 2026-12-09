import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Sched2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA1
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.WTbE

set_option autoImplicit false

/-!
`wt1 B` puts the six atoms `asT n p = [n, p, r, J n, d₀ n, s n 1]` into registers `B, …, B + 5` and the value
width `Z = 1048576 (n + p + 1) + 2` into register `B + 6`, from `n, p` in registers `0, 1`:
`n`, `p` copied, `Z` by four operations, `r = RS.rCh n p` by the evaluator (`evP_spec`), `J n` and `d₀ n` by
the schedule program (`schedP_spec`), `s n 1 = itS n (J n - 1) / 128` by the rounds of the schedule
(`loopS_spec2`). It writes registers `B, …, B + 11` and the scratch window from `B + 128` only.

* **`wt1_spec`**: the atoms, the frame (registers below `B`, every array, the tape) and the explicit time
 `cw1 n p Y` at index width `Y`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

/-! ### Sequences -/


theorem chain_nil : type_of% @_root_.LinearQuerySynthesis.IBC.W12m.chain_nil :=
  @_root_.LinearQuerySynthesis.IBC.W12m.chain_nil


theorem lt_pow_of_le : type_of% @_root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le :=
  @_root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le

/-! ### The program -/

/-- **Phase 1**: the atoms of the terminal stage. -/
def wt1 (B : ℕ) : Prog := Prog.seqs [
  .ins (.mov (.reg B) (.reg 0)),
  .ins (.mov (.reg (B + 1)) (.reg 1)),
  .ins (.op .add (.reg (B + 6)) (.reg B) (.reg (B + 1))),
  .ins (.op .add (.reg (B + 6)) (.reg (B + 6)) (.imm 1)),
  .ins (.op .mul (.reg (B + 6)) (.reg (B + 6)) (.imm 1048576)),
  .ins (.op .add (.reg (B + 6)) (.reg (B + 6)) (.imm 2)),
  evP B 2 (B + 6) (B + 128) (B + 2) rE,
  schedP (B + 4) (B + 3) (B + 9) (B + 10) (B + 11),
  .ins (.mov (.reg (B + 7)) (.imm 1)),
  dblS (B + 7),
  .ins (.op .monus (.reg (B + 11)) (.reg (B + 3)) (.imm 1)),
  .ins (.mov (.reg (B + 8)) (.imm 0)),
  loopS (B + 7) (B + 8) (B + 9) (B + 10) (B + 11),
  .ins (.op .div (.reg (B + 5)) (.reg (B + 7)) (.imm 128))]

/-- The charge of one simple step. -/
abbrev sc (Y Z : ℕ) : ℕ := 3 * (Y + Z + 1) + cB Z

/-- **The time of phase 1.** -/
def cw1 (n p Y : ℕ) : ℕ :=
  10 * sc Y (ZT n p) + 8 * (rE.ops + 1) * AE.opC (ZT n p) * cB Y +
    (181 * n + 5) * (7 * cB (n + 10) + 16 * (Y + n + 11)) +
    ((Y + (n + 10) + 2) + n * (cB (n + 10) + 3 * (Y + (n + 10) + 1) + cB (n + 10))) +
    ((Y + (n + 10) + 2) + (Prm.J n - 1) * (6 * cB (n + 10) + 15 * (Y + (n + 10) + 1)))

set_option maxHeartbeats 1000000 in
/-- **Phase 1 meets its specification.** -/
theorem wt1_spec (B Y n p : ℕ) (hB : 8 ≤ B) (hY : B + 128 + scr rE < 2 ^ Y) (s : St) (h0 : s.reg 0 = n)
    (h1 : s.reg 1 = p) :
    (AtomsAt ((wt1 B).run s).val B (asT n p) (B + 6) (ZT n p) ∧
      (∀ j < B, ((wt1 B).run s).val.reg j = s.reg j) ∧ ((wt1 B).run s).val.arr = s.arr ∧
      ((wt1 B).run s).val.out = s.out) ∧ ((wt1 B).run s).cost ≤ cw1 n p Y := by
  set Z := ZT n p with hZdef
  have hZ2 : 2 ≤ Z := two_le_ZT n p
  have hZe : Z = 1048576 * (n + p + 1) + 2 := by rw [hZdef]; unfold ZT; simp only [pow_one]
  have hTZ : n + p + 1 ≤ Z := by omega
  have hR : ∀ k, k ≤ 128 + scr rE → B + k < 2 ^ Y := fun k hk => by omega
  have hJ := Prm.J_le n
  obtain ⟨tb1, tb2, tb3⟩ := two_pow_big n
  have hnZ : 2 ^ n < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  -- step 1
  obtain ⟨e1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec B 0 Y Z (hR 0 (by omega)) (by omega) s (by rw [h0]; exact natAbs_cast_lt (lt_pow_of_le (by omega)))
  set s1 := s.setReg B (s.reg 0) with hs1
  have r1B : s1.reg B = n := by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, h0]
  -- step 2
  have r11 : s1.reg 1 = p := by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h1]
  obtain ⟨e2, c2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + 1) 1 Y Z (hR 1 (by omega)) (by omega) s1 (by rw [r11]; exact natAbs_cast_lt (lt_pow_of_le (by omega)))
  set s2 := s1.setReg (B + 1) (s1.reg 1) with hs2
  have r2B : s2.reg B = n := by rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r1B]
  have r2B1 : s2.reg (B + 1) = p := by rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, r11]
  -- step 3
  obtain ⟨e3, c3⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .add (B + 6) (.reg B) (.reg (B + 1)) s2 (Y := Y) (D := Z) (hR 6 (by omega))
    ⟨hR 0 (by omega), by rw [r2B]; exact natAbs_cast_lt (_root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (by omega))⟩
    ⟨hR 1 (by omega), by rw [r2B1]; exact natAbs_cast_lt (_root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (by omega))⟩
    (by show (s2.reg B + s2.reg (B + 1)).natAbs < _; rw [r2B, r2B1]
        exact natAbs_cast_lt (m := n + p) (_root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (by omega)) |>.trans_le' (by push_cast; rfl))
  set s3 := s2.setReg (B + 6) (Op.app .add (Arg.val s2 (.reg B)) (Arg.val s2 (.reg (B + 1)))) with hs3
  have r36 : s3.reg (B + 6) = ((n + p : ℕ) : ℤ) := by
    rw [hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show s2.reg B + s2.reg (B + 1) = _; rw [r2B, r2B1]; push_cast; rfl
  -- step 4
  obtain ⟨e4, c4⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .add (B + 6) (.reg (B + 6)) (.imm 1) s3 (Y := Y) (D := Z) (hR 6 (by omega))
    ⟨hR 6 (by omega), by rw [r36]; exact natAbs_cast_lt (_root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (by omega))⟩
    (by show (1 : ℤ).natAbs < _; simpa using _root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (show 1 ≤ Z by omega))
    (by show (s3.reg (B + 6) + 1).natAbs < _; rw [r36]
        exact (natAbs_cast_lt (m := n + p + 1) (_root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (by omega))).trans_le' (by push_cast; rfl))
  set s4 := s3.setReg (B + 6) (Op.app .add (Arg.val s3 (.reg (B + 6))) (Arg.val s3 (.imm 1))) with hs4
  have r46 : s4.reg (B + 6) = ((n + p + 1 : ℕ) : ℤ) := by
    rw [hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show s3.reg (B + 6) + 1 = _; rw [r36]; push_cast; rfl
  -- step 5
  have h1048576 : 1048576 * (n + p + 1) < 2 ^ Z := _root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (by rw [hZdef]; unfold ZT; simp only [pow_one]; omega)
  obtain ⟨e5, c5⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .mul (B + 6) (.reg (B + 6)) (.imm 1048576) s4 (Y := Y) (D := Z) (hR 6 (by omega))
    ⟨hR 6 (by omega), by rw [r46]; exact natAbs_cast_lt (_root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (by omega))⟩
    (by show (1048576 : ℤ).natAbs < _; simpa using _root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (show 1048576 ≤ Z by omega))
    (by show (s4.reg (B + 6) * 1048576).natAbs < _; rw [r46]
        exact (natAbs_cast_lt h1048576).trans_le' (by push_cast; rw [mul_comm]))
  set s5 := s4.setReg (B + 6) (Op.app .mul (Arg.val s4 (.reg (B + 6))) (Arg.val s4 (.imm 1048576))) with hs5
  have r56 : s5.reg (B + 6) = ((1048576 * (n + p + 1) : ℕ) : ℤ) := by
    rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show s4.reg (B + 6) * 1048576 = _; rw [r46]; push_cast; ring
  -- step 6
  obtain ⟨e6, c6⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .add (B + 6) (.reg (B + 6)) (.imm 2) s5 (Y := Y) (D := Z) (hR 6 (by omega))
    ⟨hR 6 (by omega), by rw [r56]; exact natAbs_cast_lt h1048576⟩
    (by show (2 : ℤ).natAbs < _; simpa using _root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (show 2 ≤ Z by omega))
    (by show (s5.reg (B + 6) + 2).natAbs < _; rw [r56]
        exact (natAbs_cast_lt (m := Z) Nat.lt_two_pow_self).trans_le'
          (by rw [hZdef]; unfold ZT; simp only [pow_one]; push_cast; rfl))
  set s6 := s5.setReg (B + 6) (Op.app .add (Arg.val s5 (.reg (B + 6))) (Arg.val s5 (.imm 2))) with hs6
  have r6Z : s6.reg (B + 6) = (Z : ℤ) := by
    rw [hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show s5.reg (B + 6) + 2 = _; rw [r56, hZdef]; unfold ZT; push_cast; ring
  have r6B : s6.reg B = n := by
    rw [hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r2B]
  have r6B1 : s6.reg (B + 1) = p := by
    rw [hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r2B1]
  have r6lo : ∀ j < B, s6.reg j = s.reg j := fun j hj => by
    rw [hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]
  have a6 : s6.arr = s.arr := rfl
  have o6 : s6.out = s.out := rfl
  -- step 7: r by the evaluator
  have hA7 : AtomsAt s6 B (as2 n p) (B + 6) Z := by
    refine ⟨fun i hi => ?_, r6Z⟩
    rcases i with _ | _ | i
    · simpa [as2] using r6B
    · simpa [as2] using r6B1
    · simp [as2] at hi
  obtain ⟨⟨f1, f2, f3, f4⟩, c7⟩ := evP_spec B 2 (B + 6) (B + 128) (B + 2) rE (as2 n p) Z Y rfl (by omega)
    (by omega) hZ2 (rE_lt n p) (hR 2 (by omega)) (by omega) s6 hA7
  set s7 := ((evP B 2 (B + 6) (B + 128) (B + 2) rE).run s6).val with hs7
  have k7 : ∀ j, j < B + 128 → j ≠ B + 2 → s7.reg j = s6.reg j := fun j hj hj2 => f2 j hj2 (Or.inl hj)
  have r7r : s7.reg (B + 2) = (RS.rCh n p : ℤ) := by rw [f1]; rfl
  -- step 8: J and d₀
  obtain ⟨g1, g2, g3, g4, g5, g6, c8⟩ := schedP_spec n (B + 4) (B + 3) (B + 9) (B + 10) (B + 11) Y
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (hR 4 (by omega)) (hR 3 (by omega)) (hR 9 (by omega)) (hR 10 (by omega)) (hR 11 (by omega)) s7
    (by rw [k7 0 (by omega) (by omega), r6lo 0 (by omega), h0])
  set s8 := ((schedP (B + 4) (B + 3) (B + 9) (B + 10) (B + 11)).run s7).val with hs8
  have k8 : ∀ j, j ≠ B + 3 → j ≠ B + 4 → j ≠ B + 9 → j ≠ B + 10 → j ≠ B + 11 → s8.reg j = s7.reg j :=
    fun j a b c d e => g4 j b a c d e
  -- step 9
  obtain ⟨e9, c9⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec (B + 7) 1 Y Z (hR 7 (by omega)) (by simpa using lt_pow_of_le (show 1 ≤ Z by omega)) s8
  set s9 := s8.setReg (B + 7) 1 with hs9
  -- step 10: 2^n
  obtain ⟨d1, d2, d3, d4, c10⟩ := dblS_spec n (B + 7) Y (n + 10) (hR 7 (by omega)) (by positivity) tb2
    (_root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (by omega)) s9
    (by rw [hs9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k8 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      k7 0 (by omega) (by omega), r6lo 0 (by omega), h0]) (by rw [hs9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
  set s10 := ((dblS (B + 7)).run s9).val with hs10
  -- step 11: J - 1
  have hmax : max ((Prm.J n : ℤ) - 1) 0 = ((Prm.J n - 1 : ℕ) : ℤ) := by
    rcases Nat.eq_zero_or_pos (Prm.J n) with h | h
    · rw [h]; simp
    · rw [max_eq_left (by omega)]; omega
  have r10J : s10.reg (B + 3) = (Prm.J n : ℤ) := by rw [d2 _ (by omega), hs9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), g1]
  obtain ⟨e11, c11⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .monus (B + 11) (.reg (B + 3)) (.imm 1) s10 (Y := Y) (D := Z) (hR 11 (by omega))
    ⟨hR 3 (by omega), by rw [r10J]; exact natAbs_cast_lt (_root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (by omega))⟩
    (by show (1 : ℤ).natAbs < _; simpa using _root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (show 1 ≤ Z by omega))
    (by show (max (s10.reg (B + 3) - 1) 0).natAbs < _; rw [r10J, hmax]
        exact natAbs_cast_lt (_root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (show Prm.J n - 1 ≤ Z by omega)))
  set s11 := s10.setReg (B + 11) (Op.app .monus (Arg.val s10 (.reg (B + 3))) (Arg.val s10 (.imm 1))) with hs11
  have r11B : s11.reg (B + 11) = ((Prm.J n - 1 : ℕ) : ℤ) := by
    rw [hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show max (s10.reg (B + 3) - 1) 0 = _; rw [r10J, hmax]
  -- step 12
  obtain ⟨e12, c12⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec (B + 8) 0 Y Z (hR 8 (by omega)) (by simp) s11
  set s12 := s11.setReg (B + 8) 0 with hs12
  -- step 13: the rounds
  have r12x : s12.reg (B + 7) = ((2 ^ n : ℕ) : ℤ) := by
    rw [hs12, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), d1]
  obtain ⟨l1, l2, l3, l4, l5, c13⟩ := _root_.LinearQuerySynthesis.IBC.W12m.loopS_spec2 n (B + 7) (B + 8) (B + 9) (B + 10) (B + 11) Y (n + 10)
    (Prm.J n - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hR 7 (by omega))
    (hR 8 (by omega)) (hR 9 (by omega)) (hR 10 (by omega)) (hR 11 (by omega))
    (Nat.pow_lt_pow_right (by norm_num) (by omega)) (by omega) tb3 s12 r12x (by rw [hs12, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
    (by rw [hs12, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r11B])
  set s13 := ((loopS (B + 7) (B + 8) (B + 9) (B + 10) (B + 11)).run s12).val with hs13
  -- step 14: s n 1
  have hit : itS n (Prm.J n - 1) ≤ 2 ^ n := itS_le n _
  obtain ⟨e14, c14⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .div (B + 5) (.reg (B + 7)) (.imm 128) s13 (Y := Y) (D := Z) (hR 5 (by omega))
    ⟨hR 7 (by omega), by rw [l1]; exact natAbs_cast_lt (lt_of_le_of_lt hit hnZ)⟩
    (by show (128 : ℤ).natAbs < _; simpa using _root_.LinearQuerySynthesis.IBC.W12m.lt_pow_of_le (show 128 ≤ Z by omega))
    (by show (s13.reg (B + 7) / 128).natAbs < _; rw [l1]
        have : ((itS n (Prm.J n - 1) : ℕ) : ℤ) / 128 = ((itS n (Prm.J n - 1) / 128 : ℕ) : ℤ) := by omega
        rw [this]; exact natAbs_cast_lt (lt_of_le_of_lt ((Nat.div_le_self _ _).trans hit) hnZ))
  set s14 := s13.setReg (B + 5) (Op.app .div (Arg.val s13 (.reg (B + 7))) (Arg.val s13 (.imm 128))) with hs14
  -- the facts of the final state, register by register
  have k9_13 : ∀ j, j ≠ B + 7 → j ≠ B + 8 → j ≠ B + 9 → j ≠ B + 10 → j ≠ B + 11 → s13.reg j = s8.reg j :=
    fun j a b c d e => by
      rw [l3 j a b c d, hs12, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ b, hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ e, d2 j a, hs9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ a]
  have kfin : ∀ j, j ≠ B + 5 → j ≠ B + 7 → j ≠ B + 8 → j ≠ B + 9 → j ≠ B + 10 → j ≠ B + 11 →
      s14.reg j = s8.reg j := fun j h5 a b c d e => by
    rw [hs14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h5, k9_13 j a b c d e]
  have q0 : s14.reg B = n := by
    rw [kfin B (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      k8 B (by omega) (by omega) (by omega) (by omega) (by omega), k7 B (by omega) (by omega), r6B]
  have q1 : s14.reg (B + 1) = p := by
    rw [kfin (B + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      k8 (B + 1) (by omega) (by omega) (by omega) (by omega) (by omega), k7 (B + 1) (by omega) (by omega), r6B1]
  have q2 : s14.reg (B + 2) = (RS.rCh n p : ℤ) := by
    rw [kfin (B + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      k8 (B + 2) (by omega) (by omega) (by omega) (by omega) (by omega), r7r]
  have q3 : s14.reg (B + 3) = (Prm.J n : ℤ) := by
    rw [kfin (B + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g1]
  have q4 : s14.reg (B + 4) = (Prm.d₀ n : ℤ) := by
    rw [kfin (B + 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g2]
  have q5 : s14.reg (B + 5) = (Prm.s n 1 : ℤ) := by
    rw [hs14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show s13.reg (B + 7) / 128 = _; rw [l1]
    show ((itS n (Prm.J n - 1) : ℕ) : ℤ) / 128 = ((itS n (Prm.J n - 1) / 128 : ℕ) : ℤ); omega
  have q6 : s14.reg (B + 6) = (Z : ℤ) := by
    rw [kfin (B + 6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      k8 (B + 6) (by omega) (by omega) (by omega) (by omega) (by omega), k7 (B + 6) (by omega) (by omega), r6Z]
  have qlo : ∀ j < B, s14.reg j = s.reg j := fun j hj => by
    rw [kfin j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      k8 j (by omega) (by omega) (by omega) (by omega) (by omega), k7 j (by omega) (by omega), r6lo j hj]
  have qa : s14.arr = s.arr := by
    rw [hs14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, l4, hs12, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, d3, hs9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, g5, f3, a6]
  have qo : s14.out = s.out := by
    rw [hs14, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, l5, hs12, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, d4, hs9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, g6, f4, o6]
  -- the chain
  let Qf : St → Prop := fun t => AtomsAt t B (asT n p) (B + 6) Z ∧ (∀ j < B, t.reg j = s.reg j) ∧
    t.arr = s.arr ∧ t.out = s.out
  have hfin : Qf s14 := by
    refine ⟨⟨fun i hi => ?_, q6⟩, qlo, qa, qo⟩
    rcases i with _ | _ | _ | _ | _ | _ | i
    · simpa [asT] using q0
    · simpa [asT] using q1
    · simpa [asT] using q2
    · simpa [asT] using q3
    · simpa [asT] using q4
    · simpa [asT] using q5
    · simp only [asT, List.length_cons, List.length_nil] at hi; omega
  have key := _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e1 c1 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e2 c2 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e3 c3 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e4 c4 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e5 c5 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e6 c6 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) rfl c7 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) rfl c8 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e9 c9 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) rfl c10 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e11 c11 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e12 c12 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) rfl c13 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e14 c14 <| chain_nil (Q := Qf) hfin
  refine ⟨key.1, key.2.trans ?_⟩
  unfold cw1
  rw [← hZdef]
  have hsc : sc Y Z = 3 * (Y + Z + 1) + cB Z := rfl
  omega

end W1gc

end IBC

end LinearQuerySynthesis

