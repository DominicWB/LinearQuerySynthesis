import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA1
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.CbB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.WTb3

set_option autoImplicit false

/-!
`dimsP B Ad` writes `itS n u` (the `u`-th iterate of the schedule from `2^n`) into cell `u` of array `Ad`
for `u ≤ J n` (the round `bodyS` per cell), from `n` in register `0` and `J n` in register `B + 3`.

* **`dims_spec`**: the cells, every other array, the registers outside `B + 7 … B + 14` and the tape kept, time
 `cdims n Yw` at index width `Yw`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

/-- One cell: `Ad[jr] := x`, one round of the schedule, `jr := jr + 1`. -/
def dimsBody (Ad jr x c t q : ℕ) : Prog :=
  Prog.seqs [.ins (.mov (.idx Ad jr) (.reg x)), bodyS x c t q, .ins (.op .add (.reg jr) (.reg jr) (.imm 1))]

/-- **The table of dimensions.** -/
def dimsP (B Ad : ℕ) : Prog :=
  Prog.seqs [.ins (.mov (.reg (B + 7)) (.imm 1)), dblS (B + 7), .ins (.mov (.reg (B + 8)) (.imm 0)),
    .ins (.mov (.reg (B + 12)) (.imm 0)), .ins (.op .add (.reg (B + 14)) (.reg (B + 3)) (.imm 1)),
    .rep (.reg (B + 14)) (dimsBody Ad (B + 12) (B + 7) (B + 8) (B + 9) (B + 10))]

/-- The time of the table of dimensions. -/
def cdims (n Yw : ℕ) : ℕ :=
  2 * (Yw + (n + 10) + 1) + ((Yw + (n + 10) + 2) + n * (cB (n + 10) + 3 * (Yw + (n + 10) + 1) + cB (n + 10))) +
    2 * (Yw + (n + 10) + 1) + 2 * (Yw + (n + 10) + 1) + (3 * (Yw + (n + 10) + 1) + cB (n + 10)) +
    (2 * Yw + 2 + (Prm.J n + 1) * (cB Yw + (5 * (Yw + (n + 10) + 1) + 5 * (3 * (Yw + (n + 10) + 1) + cB (n + 10)) +
      (3 * (Yw + (n + 10) + 1) + cB (n + 10)))))

theorem dimsBody_step (Ad jr x c t q Yw n k C : ℕ) (b1 : jr ≠ x) (b2 : jr ≠ c) (b3 : jr ≠ t) (b4 : jr ≠ q)
    (c1 : x ≠ c) (c2 : x ≠ t) (c3 : x ≠ q) (d1 : c ≠ t) (d2 : c ≠ q) (e1 : t ≠ q)
    (hAd : Ad < 2 ^ Yw) (hjr : jr < 2 ^ Yw) (hx : x < 2 ^ Yw) (hc : c < 2 ^ Yw) (ht : t < 2 ^ Yw)
    (hq : q < 2 ^ Yw) (hk : k + 1 < 2 ^ Yw) (hkD : k + 1 < 2 ^ (n + 10)) (hC : C ≤ k)
    (u : St) (ux : u.reg x = (itS n k : ℤ)) (uc : u.reg c = (C : ℤ)) (uj : u.reg jr = (k : ℤ)) :
    ((dimsBody Ad jr x c t q).run u).val.reg x = (itS n (k + 1) : ℤ) ∧
      (∃ C' : ℕ, C' ≤ k + 1 ∧ ((dimsBody Ad jr x c t q).run u).val.reg c = (C' : ℤ)) ∧
      ((dimsBody Ad jr x c t q).run u).val.reg jr = ((k + 1 : ℕ) : ℤ) ∧
      ((dimsBody Ad jr x c t q).run u).val.arr Ad = Function.update (u.arr Ad) k (itS n k : ℤ) ∧
      (∀ A, A ≠ Ad → ((dimsBody Ad jr x c t q).run u).val.arr A = u.arr A) ∧
      (∀ r, r ≠ x → r ≠ c → r ≠ t → r ≠ q → r ≠ jr → ((dimsBody Ad jr x c t q).run u).val.reg r = u.reg r) ∧
      ((dimsBody Ad jr x c t q).run u).val.out = u.out ∧
      ((dimsBody Ad jr x c t q).run u).cost ≤
        5 * (Yw + (n + 10) + 1) + 5 * (3 * (Yw + (n + 10) + 1) + cB (n + 10)) +
          (3 * (Yw + (n + 10) + 1) + cB (n + 10)) := by
  have hitD : itS n k < 2 ^ (n + 10) :=
    lt_of_le_of_lt (itS_le n k) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  -- the write
  obtain ⟨w1, wc⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec Ad jr x Yw (n + 10) hAd hjr hx u k uj (by omega)
    (by rw [ux]; exact natAbs_cast_lt hitD)
  set u1 := u.setArr Ad k (u.reg x) with hu1
  -- the round
  obtain ⟨r1, r2, r3, r4, r5, rc⟩ := body_spec x c t q Yw (n + 10) c1 c2 c3 d1 d2 e1 hx hc ht hq u1 (itS n k) C (by rw [hu1, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, ux])
    (by rw [hu1, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, uc]) hitD (by omega) (by
      have : 256 < 2 ^ 9 := by norm_num
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))
  generalize hu2 : ((bodyS x c t q).run u1).val = u2 at r1 r2 r3 r4 r5
  -- the increment
  have u2j : u2.reg jr = (k : ℤ) := by
    rw [r3 jr b1 b2 b3 b4, hu1, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, uj]
  obtain ⟨i1, ic⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .add jr (.reg jr) (.imm 1) u2 (Y := Yw) (D := n + 10) hjr
    ⟨hjr, by rw [u2j]; exact natAbs_cast_lt (by omega)⟩
    (by show (1 : ℤ).natAbs < _; simp)
    (by show (u2.reg jr + 1).natAbs < _; rw [u2j]
        exact (natAbs_cast_lt (m := k + 1) hkD).trans_le' (by push_cast; rfl))
  set u3 := u2.setReg jr (Op.app .add (Arg.val u2 (.reg jr)) (Arg.val u2 (.imm 1))) with hu3
  have key := _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u3) w1 wc <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u3) hu2 rc <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = u3) i1 ic <| chain_nil (Q := fun t => t = u3) rfl
  have hval : ((dimsBody Ad jr x c t q).run u).val = u3 := key.1
  refine ⟨?_, ?_, ?_, ?_, fun A hA => ?_, fun r h1 h2 h3 h4 h5 => ?_, ?_, ?_⟩
  · rw [hval, hu3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (Ne.symm b1), r1]
    show _ = ((scheduleNext^[k + 1] (2 ^ n) : ℕ) : ℤ)
    rw [Function.iterate_succ_apply']
  · obtain ⟨tn, htn, htn1⟩ : ∃ tn : ℕ, tn = (if 256 ≤ itS n k then 1 else 0) ∧ tn ≤ 1 :=
      ⟨_, rfl, by split_ifs <;> omega⟩
    refine ⟨C + tn, by omega, ?_⟩
    rw [hval, hu3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (Ne.symm b2), r2, htn]
  · rw [hval, hu3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show u2.reg jr + 1 = _; rw [u2j]; push_cast; rfl
  · rw [hval, hu3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, r4, hu1]
    show Function.update u.arr Ad (Function.update (u.arr Ad) k (u.reg x)) Ad = _
    rw [Function.update_self, ux]
  · rw [hval, hu3, setReg_arr, r4, hu1, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hA]
  · rw [hval, hu3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h5, r3 r h1 h2 h3 h4, hu1, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr]
  · rw [hval, hu3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, r5, hu1, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr]
  · exact key.2.trans (by omega)

/-- **The table of dimensions meets its specification.** -/
theorem dims_spec (B Ad Yw n : ℕ) (hAdY : Ad < 2 ^ Yw) (hB : B + 16 < 2 ^ Yw)
    (hJY : Prm.J n + 2 < 2 ^ Yw) (hB0 : 1 ≤ B) (s : St) (h0 : s.reg 0 = n) (hJ : s.reg (B + 3) = Prm.J n) :
    (∀ u ≤ Prm.J n, ((dimsP B Ad).run s).val.arr Ad u = (itS n u : ℤ)) ∧
      (∀ A, A ≠ Ad → ((dimsP B Ad).run s).val.arr A = s.arr A) ∧
      (∀ j, (j < B + 7 ∨ B + 15 ≤ j) → ((dimsP B Ad).run s).val.reg j = s.reg j) ∧
      ((dimsP B Ad).run s).val.out = s.out ∧ ((dimsP B Ad).run s).cost ≤ cdims n Yw := by
  obtain ⟨tb1, tb2, tb3⟩ := two_pow_big n
  have hJn := Prm.J_le n
  have hYw1 : 1 ≤ Yw := by
    rcases Nat.eq_zero_or_pos Yw with h | h
    · subst h; simp at hB
    · exact h
  -- the set-up
  obtain ⟨e1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec (B + 7) 1 Yw (n + 10) (by omega) (by simp) s
  set s1 := s.setReg (B + 7) 1 with hs1
  obtain ⟨d1, d2, d3, d4, c2⟩ := dblS_spec n (B + 7) Yw (n + 10) (by omega) (by positivity) tb2
    (lt_of_le_of_lt (by omega) tb1) s1 (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h0])
    (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
  generalize hs2 : ((dblS (B + 7)).run s1).val = s2 at d1 d2 d3 d4
  obtain ⟨e3, c3⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec (B + 8) 0 Yw (n + 10) (by omega) (by simp) s2
  set s3 := s2.setReg (B + 8) 0 with hs3
  obtain ⟨e4, c4⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec (B + 12) 0 Yw (n + 10) (by omega) (by simp) s3
  set s4 := s3.setReg (B + 12) 0 with hs4
  have r4J : s4.reg (B + 3) = Prm.J n := by
    rw [hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), d2 _ (by omega), hs1,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hJ]
  obtain ⟨e5, c5⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .add (B + 14) (.reg (B + 3)) (.imm 1) s4 (Y := Yw) (D := n + 10) (by omega)
    ⟨by omega, by rw [r4J]; exact natAbs_cast_lt (by omega)⟩
    (by show (1 : ℤ).natAbs < _; simp)
    (by show (s4.reg (B + 3) + 1).natAbs < _; rw [r4J]
        exact (natAbs_cast_lt (m := Prm.J n + 1) (by omega)).trans_le' (by push_cast; rfl))
  set s5 := s4.setReg (B + 14) (Op.app .add (Arg.val s4 (.reg (B + 3))) (Arg.val s4 (.imm 1))) with hs5
  have r5c : s5.reg (B + 14) = ((Prm.J n + 1 : ℕ) : ℤ) := by
    rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show s4.reg (B + 3) + 1 = _; rw [r4J]; push_cast; rfl
  -- the loop
  let I : ℕ → St → Prop := fun k u => u.reg (B + 7) = (itS n k : ℤ) ∧
    (∃ C : ℕ, C ≤ k ∧ u.reg (B + 8) = (C : ℤ)) ∧ u.reg (B + 12) = (k : ℤ) ∧
    (∀ v < k, u.arr Ad v = (itS n v : ℤ)) ∧ (∀ A, A ≠ Ad → u.arr A = s.arr A) ∧
    (∀ r, r ≠ B + 7 → r ≠ B + 8 → r ≠ B + 9 → r ≠ B + 10 → r ≠ B + 12 → u.reg r = s5.reg r) ∧ u.out = s.out
  have hI0 : I 0 s5 := by
    refine ⟨?_, ⟨0, le_rfl, ?_⟩, ?_, fun v hv => absurd hv (by omega), fun A hA => ?_, fun r _ _ _ _ _ => rfl, ?_⟩
    · rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        d1]; rfl
    · rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, d3, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
    · rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, d4, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]
  have hbody : ∀ k < Prm.J n + 1, ∀ u, I k u →
      I (k + 1) ((dimsBody Ad (B + 12) (B + 7) (B + 8) (B + 9) (B + 10)).run u).val ∧
      ((dimsBody Ad (B + 12) (B + 7) (B + 8) (B + 9) (B + 10)).run u).cost ≤
        5 * (Yw + (n + 10) + 1) + 5 * (3 * (Yw + (n + 10) + 1) + cB (n + 10)) +
          (3 * (Yw + (n + 10) + 1) + cB (n + 10)) := by
    intro k hk u ⟨ux, ⟨C, hC, uc⟩, uj, ua, ub, ur, uo⟩
    obtain ⟨f1, ⟨C', hC', f2⟩, f3, f4, f5, f6, f7, fc⟩ := dimsBody_step Ad (B + 12) (B + 7) (B + 8) (B + 9) (B + 10)
      Yw n k C (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hAdY (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hC u ux uc uj
    refine ⟨⟨f1, ⟨C', hC', f2⟩, f3, fun v hv => ?_, fun A hA => by rw [f5 A hA, ub A hA],
      fun r a b c d e => by rw [f6 r a b c d e, ur r a b c d e], by rw [f7, uo]⟩, fc⟩
    rw [f4]
    by_cases hvk : v = k
    · subst hvk; rw [Function.update_self]
    · rw [Function.update_of_ne hvk]; exact ua v (by omega)
  obtain ⟨⟨_, _, _, fa, fb, fr, fo⟩, fc⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rep_spec (B + 14) (dimsBody Ad (B + 12) (B + 7) (B + 8) (B + 9) (B + 10))
    (Prm.J n + 1) Yw _ I (by omega) (by omega) hYw1 hbody s5 hI0 r5c
  generalize hs6 : ((Prog.rep (.reg (B + 14)) (dimsBody Ad (B + 12) (B + 7) (B + 8) (B + 9) (B + 10))).run s5).val
    = s6 at fa fb fr fo
  have key := _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s6) e1 c1 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s6) hs2 c2 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s6) e3 c3 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s6) e4 c4 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s6) e5 c5 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s6) hs6 fc <| chain_nil (Q := fun t => t = s6) rfl
  have hval : ((dimsP B Ad).run s).val = s6 := key.1
  refine ⟨fun u hu => by rw [hval]; exact fa u (by omega), fun A hA => by rw [hval]; exact fb A hA,
    fun j hj => ?_, by rw [hval, fo], key.2.trans ?_⟩
  · rw [hval, fr j (by omega) (by omega) (by omega) (by omega) (by omega), hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), d2 j (by omega), hs1,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]
  · unfold cdims; omega

end W1gc

end IBC

end LinearQuerySynthesis

