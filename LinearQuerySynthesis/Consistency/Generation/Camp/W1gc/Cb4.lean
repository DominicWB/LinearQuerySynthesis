import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA1
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TAE
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Cb3

set_option autoImplicit false

/-!
`pass1 B a`: copies `n, p, r, J, Z` into the level block (`B + 20 … B + 23`, `B + 33`), starts the accumulators
(`kL 0 = d₀`, `iB 0` by the evaluator, `ocR 0 = 0`), then runs `p1Body` for the `J n` levels.

* **`pass1_spec`**: the seven level arrays hold `lvA n p i m` for every level `i < J n`, register `B + 15` holds
 `nC = iB (J n)`, the level block holds `n, p, r, J, Z`; every array outside `a + 1 … a + 7`, the registers
 below `B + 12` and the tape kept; explicit time.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

/-- The start of pass 1. -/
def p1Init (B : ℕ) : Prog := Prog.seqs [
  .ins (.mov (.reg (B + 20)) (.reg B)), .ins (.mov (.reg (B + 21)) (.reg (B + 1))),
  .ins (.mov (.reg (B + 22)) (.reg (B + 2))), .ins (.mov (.reg (B + 23)) (.reg (B + 3))),
  .ins (.mov (.reg (B + 33)) (.reg (B + 6))), .ins (.mov (.reg (B + 16)) (.reg (B + 4))),
  evP B 6 (B + 6) (B + 128) (B + 15) (ge c0E 0),
  .ins (.mov (.reg (B + 17)) (.imm 0)), .ins (.mov (.reg (B + 12)) (.imm 0)), .ins (.mov (.reg (B + 14)) (.reg (B + 3)))]

/-- **Pass 1.** -/
def pass1 (B a : ℕ) : Prog := .seq (p1Init B) (.rep (.reg (B + 14)) (p1Body B a))

/-- The time of pass 1. -/
def cpass1 (n p Y Yw : ℕ) : ℕ :=
  9 * (2 * (Yw + ZT n p + 1)) + 8 * ((ge c0E 0).ops + 1) * AE.opC (ZT n p) * cB Y +
    (2 * Yw + 2 + Prm.J n * (cB Yw + cp1 n p Y Yw))

theorem c0_eval (n p : ℕ) : (ge c0E 0).eval (asT n p) = WireC.iB n p (RS.rCh n p) 0 := by
  rw [ge_eval _ _ (by decide), show asT n p = [n, p, RS.rCh n p, Prm.J n, Prm.d₀ n, Prm.s n 1] from rfl, c0E_val]
  rfl

set_option maxHeartbeats 2000000 in
/-- **Pass 1 meets its specification.** -/
theorem pass1_spec (B a Y n p : ℕ) (hY : B + 128 + ScC < 2 ^ Y) (ha : a + 8 < 2 ^ Y) (s : St)
    (hA : AtomsAt s B (asT n p) (B + 6) (ZT n p)) (hAd : ∀ v ≤ Prm.J n, s.arr a v = (itS n v : ℤ)) :
    ((∀ i < Prm.J n, ∀ m, 1 ≤ m → m ≤ 7 → ((pass1 B a).run s).val.arr (a + m) i = lvA n p i m) ∧
      ((pass1 B a).run s).val.reg (B + 15) = (WireC.iB n p (RS.rCh n p) (Prm.J n) : ℤ) ∧
      ((pass1 B a).run s).val.reg (B + 20) = (n : ℤ) ∧ ((pass1 B a).run s).val.reg (B + 21) = (p : ℤ) ∧
      ((pass1 B a).run s).val.reg (B + 22) = (RS.rCh n p : ℤ) ∧
      ((pass1 B a).run s).val.reg (B + 23) = (Prm.J n : ℤ) ∧
      ((pass1 B a).run s).val.reg (B + 33) = (ZT n p : ℤ) ∧
      (∀ A, (A < a + 1 ∨ a + 7 < A) → ((pass1 B a).run s).val.arr A = s.arr A) ∧
      (∀ j < B + 12, ((pass1 B a).run s).val.reg j = s.reg j) ∧ ((pass1 B a).run s).val.out = s.out) ∧
      ((pass1 B a).run s).cost ≤ cpass1 n p Y (Y + ZT n p) := by
  set Z := ZT n p with hZdef
  have hZe : Z = 1048576 * (n + p + 1) + 2 := by rw [hZdef]; unfold ZT; simp only [pow_one]
  set Yw := Y + Z with hYw
  have hYle : ∀ x, x < 2 ^ Y → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hR : ∀ j, j ≤ 128 + ScC → B + j < 2 ^ Yw := fun j hj => hYle _ (by omega)
  have hZpow : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hZle : ∀ x, x < 2 ^ Z → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hJ := Prm.J_le n
  have hn2 : 2 ^ n < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have cast_lt : ∀ {x : ℕ}, x < 2 ^ Z → ((x : ℕ) : ℤ).natAbs < 2 ^ Z := fun h => natAbs_cast_lt h
  have hr := _root_.LinearQuerySynthesis.IBC.W12m.rCh_le n p
  have hd := (Prm.ok n 0).hd0'
  have ha0 : s.reg B = n := by simpa [asT] using hA.1 0 (by simp [asT])
  have ha1 : s.reg (B + 1) = p := by simpa [asT] using hA.1 1 (by simp [asT])
  have ha2 : s.reg (B + 2) = RS.rCh n p := by simpa [asT] using hA.1 2 (by simp [asT])
  have ha3 : s.reg (B + 3) = Prm.J n := by simpa [asT] using hA.1 3 (by simp [asT])
  have ha4 : s.reg (B + 4) = Prm.d₀ n := by simpa [asT] using hA.1 4 (by simp [asT])
  have ha6 : s.reg (B + 6) = Z := hA.2
  -- the start
  obtain ⟨e1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + 20) B Yw Z (hR 20 (by omega)) (hR 0 (by omega)) s
    (by rw [ha0]; exact cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s1 := s.setReg (B + 20) (s.reg B) with hs1
  obtain ⟨e2, c2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + 21) (B + 1) Yw Z (hR 21 (by omega)) (hR 1 (by omega)) s1
    (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ha1]; exact cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s2 := s1.setReg (B + 21) (s1.reg (B + 1)) with hs2
  obtain ⟨e3, c3⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + 22) (B + 2) Yw Z (hR 22 (by omega)) (hR 2 (by omega)) s2
    (by rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ha2]
        exact cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s3 := s2.setReg (B + 22) (s2.reg (B + 2)) with hs3
  obtain ⟨e4, c4⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + 23) (B + 3) Yw Z (hR 23 (by omega)) (hR 3 (by omega)) s3
    (by rw [hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
          ha3]
        exact cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s4 := s3.setReg (B + 23) (s3.reg (B + 3)) with hs4
  have k4 : ∀ j, j < B + 20 → s4.reg j = s.reg j := fun j hj => by
    rw [hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]
  obtain ⟨e5, c5⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + 33) (B + 6) Yw Z (hR 33 (by omega)) (hR 6 (by omega)) s4
    (by rw [k4 _ (by omega), ha6]; exact cast_lt hZpow)
  set s5 := s4.setReg (B + 33) (s4.reg (B + 6)) with hs5
  obtain ⟨e6, c6⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + 16) (B + 4) Yw Z (hR 16 (by omega)) (hR 4 (by omega)) s5
    (by rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k4 _ (by omega), ha4]; exact cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s6 := s5.setReg (B + 16) (s5.reg (B + 4)) with hs6
  have k6 : ∀ j, j < B + 12 → s6.reg j = s.reg j := fun j hj => by
    rw [hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k4 j (by omega)]
  have A6 : AtomsAt s6 B (asT n p) (B + 6) Z :=
    ⟨fun i hi => by rw [k6 _ (by simp [asT] at hi; omega)]; exact hA.1 i hi, by rw [k6 _ (by omega)]; exact hA.2⟩
  have hsc : scr (ge c0E 0) ≤ ScC := by
    have := scr_le_of_mem (ge_mem (es := c0E) (j := 0) (by decide)); unfold ScC; omega
  have hc0L : (ge c0E 0).Lt (asT n p) Z :=
    _root_.LinearQuerySynthesis.IBC.W12m.lt_of_staticL (by omega) (atomsOK_asT n p) (by decide) c0E_wf c0E_mx _ (ge_mem (by decide))
  obtain ⟨⟨f7a, f7b, f7c, f7d⟩, c7⟩ := evP_spec B 6 (B + 6) (B + 128) (B + 15) (ge c0E 0) (asT n p) Z Y rfl (by omega)
    (by omega) (two_le_ZT n p) hc0L (by omega) (by omega) s6 A6
  generalize hs7 : ((evP B 6 (B + 6) (B + 128) (B + 15) (ge c0E 0)).run s6).val = s7 at f7a f7b f7c f7d
  have k7 : ∀ j, j ≠ B + 15 → j < B + 128 → s7.reg j = s6.reg j := fun j h1 h2 => f7b j h1 (Or.inl h2)
  obtain ⟨e8, c8⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec (B + 17) 0 Yw Z (hR 17 (by omega)) (by simp) s7
  set s8 := s7.setReg (B + 17) 0 with hs8
  obtain ⟨e9, c9⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec (B + 12) 0 Yw Z (hR 12 (by omega)) (by simp) s8
  set s9 := s8.setReg (B + 12) 0 with hs9
  have k9 : ∀ j, j ≠ B + 12 → j ≠ B + 17 → j ≠ B + 15 → j < B + 128 → s9.reg j = s6.reg j := fun j a b c d => by
    rw [hs9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ a, hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ b, k7 j c d]
  obtain ⟨e10, c10⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + 14) (B + 3) Yw Z (hR 14 (by omega)) (hR 3 (by omega)) s9
    (by rw [k9 _ (by omega) (by omega) (by omega) (by omega), k6 _ (by omega), ha3]
        exact cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s10 := s9.setReg (B + 14) (s9.reg (B + 3)) with hs10
  have k10 : ∀ j, j ≠ B + 14 → j ≠ B + 12 → j ≠ B + 17 → j ≠ B + 15 → j < B + 128 → s10.reg j = s6.reg j :=
    fun j a b c d e => by rw [hs10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ a, k9 j b c d e]
  have a10 : s10.arr = s.arr := by rw [hs10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, f7c]; rfl
  have o10 : s10.out = s.out := by rw [hs10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, f7d]; rfl
  -- the levels
  let I : ℕ → St → Prop := fun k t => t.reg (B + 12) = (k : ℤ) ∧
    t.reg (B + 15) = (WireC.iB n p (RS.rCh n p) k : ℤ) ∧ t.reg (B + 16) = (AddrC.kL n k : ℤ) ∧
    t.reg (B + 17) = (ocR n p (RS.rCh n p) k : ℤ) ∧
    (∀ i < k, ∀ m, 1 ≤ m → m ≤ 7 → t.arr (a + m) i = lvA n p i m) ∧
    (∀ A, (A < a + 1 ∨ a + 7 < A) → t.arr A = s.arr A) ∧
    (∀ j, j < B + 128 → ¬ Wp1 B j → t.reg j = s10.reg j) ∧ t.out = s.out
  have hs10r : ∀ j, j < B + 128 → ¬ Wp1 B j → j ≠ B + 14 → s10.reg j = s6.reg j := fun j hj hW h14 => by
    simp only [Wp1, not_or] at hW
    exact k10 j h14 hW.1 hW.2.2.2.1 hW.2.1 hj
  have g20 : s10.reg (B + 20) = n := by
    rw [hs10r _ (by omega) (by simp only [Wp1]; omega) (by omega), hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs5,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs2,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, ha0]
  have g21 : s10.reg (B + 21) = p := by
    rw [hs10r _ (by omega) (by simp only [Wp1]; omega) (by omega), hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs5,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs2,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ha1]
  have g22 : s10.reg (B + 22) = RS.rCh n p := by
    rw [hs10r _ (by omega) (by simp only [Wp1]; omega) (by omega), hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs5,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, hs2,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ha2]
  have g23 : s10.reg (B + 23) = Prm.J n := by
    rw [hs10r _ (by omega) (by simp only [Wp1]; omega) (by omega), hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs5,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs2,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ha3]
  have g33 : s10.reg (B + 33) = Z := by
    rw [hs10r _ (by omega) (by simp only [Wp1]; omega) (by omega), hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs5,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, k4 _ (by omega), ha6]
  have hI0 : I 0 s10 := by
    refine ⟨?_, ?_, ?_, ?_, fun i hi => absurd hi (by omega), fun A _ => by rw [a10], fun j _ _ => rfl, o10⟩
    · rw [hs10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hs10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
        f7a, c0_eval]
    · rw [k10 _ (by omega) (by omega) (by omega) (by omega) (by omega), hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, hs5,
        _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), k4 _ (by omega), ha4]; rfl
    · rw [hs10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
  have hbody : ∀ k < Prm.J n, ∀ t, I k t → I (k + 1) ((p1Body B a).run t).val ∧
      ((p1Body B a).run t).cost ≤ cp1 n p Y Yw := by
    intro k hk t ⟨t12, t15, t16, t17, tarr, tout, treg, tou⟩
    have tr : ∀ j, j < B + 128 → ¬ Wp1 B j → t.reg j = s10.reg j := treg
    obtain ⟨⟨b12, b15, b16, b17, barr, bout, breg, bou⟩, bc⟩ := p1Body_spec B a Y n p k hY ha hk t t12 t15 t16 t17
      (by rw [tr _ (by omega) (by simp only [Wp1]; omega), g20])
      (by rw [tr _ (by omega) (by simp only [Wp1]; omega), g21])
      (by rw [tr _ (by omega) (by simp only [Wp1]; omega), g22])
      (by rw [tr _ (by omega) (by simp only [Wp1]; omega), g23])
      (by rw [tr _ (by omega) (by simp only [Wp1]; omega), g33])
      (fun v hv => by rw [tout a (by omega)]; exact hAd v hv)
    refine ⟨⟨b12, b15, b16, b17, fun i hi m hm1 hm7 => ?_, fun A hA => by rw [bout A hA, tout A hA],
      fun j hj hW => by rw [breg j hj hW, tr j hj hW], by rw [bou, tou]⟩, bc⟩
    rw [barr m hm1 hm7]
    by_cases hik : i = k
    · subst hik; rw [Function.update_self]
    · rw [Function.update_of_ne hik]; exact tarr i (by omega) m hm1 hm7
  have hcnt : s10.reg (B + 14) = Prm.J n := by
    rw [hs10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, k9 _ (by omega) (by omega) (by omega) (by omega), k6 _ (by omega), ha3]
  obtain ⟨⟨_, f15, _, _, farr, fout, freg, fou⟩, fc⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rep_spec (B + 14) (p1Body B a) (Prm.J n) Yw _ I
    (hR 14 (by omega)) (hZle _ (lt_of_le_of_lt (by omega) hZpow)) (by omega) hbody s10 hI0 hcnt
  generalize hs11 : ((Prog.rep (.reg (B + 14)) (p1Body B a)).run s10).val = s11 at f15 farr fout freg fou
  have key := _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s10) e1 c1 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s10) e2 c2 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s10) e3 c3 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s10) e4 c4 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s10) e5 c5 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s10) e6 c6 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s10) hs7 c7 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s10) e8 c8 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s10) e9 c9 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := fun t => t = s10) e10 c10 <| chain_nil (Q := fun t => t = s10) rfl
  have hv1 : ((p1Init B).run s).val = s10 := key.1
  have hpe : pass1 B a = Prog.seq (p1Init B) (.rep (.reg (B + 14)) (p1Body B a)) := rfl
  have hval : ((pass1 B a).run s).val = s11 := by rw [hpe, run_seq_val, hv1, hs11]
  have hcost : ((pass1 B a).run s).cost = ((p1Init B).run s).cost +
      ((Prog.rep (.reg (B + 14)) (p1Body B a)).run s10).cost := by rw [hpe, run_seq_cost, hv1]
  rw [hval, hcost]
  refine ⟨⟨farr, f15, ?_, ?_, ?_, ?_, ?_, fout, fun j hj => ?_, fou⟩, ?_⟩
  · rw [freg _ (by omega) (by simp only [Wp1]; omega), g20]
  · rw [freg _ (by omega) (by simp only [Wp1]; omega), g21]
  · rw [freg _ (by omega) (by simp only [Wp1]; omega), g22]
  · rw [freg _ (by omega) (by simp only [Wp1]; omega), g23]
  · rw [freg _ (by omega) (by simp only [Wp1]; omega), g33]
  · rw [freg _ (by omega) (by simp only [Wp1]; omega), hs10r _ (by omega) (by simp only [Wp1]; omega) (by omega),
      k6 j hj]
  · have h1 := key.2
    have h2 : ((p1Init B).run s).cost ≤ 9 * (2 * (Yw + Z + 1)) + 8 * ((ge c0E 0).ops + 1) * AE.opC Z * cB Y := by
      refine h1.trans ?_
      clear * -
      omega
    unfold cpass1
    rw [← hZdef]
    clear * - h2 fc
    omega

end W1gc

end IBC

end LinearQuerySynthesis

