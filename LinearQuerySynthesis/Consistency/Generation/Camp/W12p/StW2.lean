import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.StW

set_option autoImplicit false

/-! # The stage-numbers writer (`stW`) -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

theorem two_DL2 (n p : ℕ) : (2 * Prm.J n + 2) * 2 ^ ZG n p ≤ 2 ^ (DL n p + 2) := by
  obtain ⟨hb1, -, -⟩ := two_pow_big n
  have hJ := Prm.J_le n
  have e : 2 ^ (DL n p + 2) = 2 ^ ZG n p * (4 * 2 ^ (n + 10)) := by
    show 2 ^ (ZG n p + n + 10 + 2) = _
    rw [show ZG n p + n + 10 + 2 = ZG n p + (n + 10) + 2 by ring, pow_add, pow_add]; ring
  rw [e, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

set_option maxHeartbeats 2000000 in
theorem postS_ht (e0 e1 : AE) (hw0 : e0.wf 1 PrmC.caM = true) (hm0 : e0.mx PrmC.caM ≤ 50000)
    (hw1 : e1.wf 1 PrmC.caM = true) (hm1 : e1.mx PrmC.caM ≤ 50000) (fs : List AE) (hwf : wfL 1 caG7 fs = true)
    (hmf : mxL caG7 fs ≤ 50000) (hopf : opsL fs ≤ 4000) (hlf : fs.length = 3)
    (A b Zj n p : ℕ) (s0 : St) (hbZ : b + 20000 < 2 ^ Zj) (hA : A < 2 ^ Zj) :
    W1gc.HT (StInv e0 e1 b n p s0 (Prm.J n)) (postS A b fs)
      (fun s => (∀ i, s.arr A i = if i < 3 then (((stF e0 e1 fs n p).getD i 0 : ℕ) : ℤ) else s0.arr A i) ∧
        (∀ j < b, s.reg j = s0.reg j) ∧ (∀ B, B ≠ A → s.arr B = s0.arr B) ∧ s.out = s0.out)
      (postCost n p Zj fs) := by
  intro s ⟨kr, ka, ko, ⟨rb, rb1, rb2, rb3, rb4, rb5⟩, rS1, rS2, rD⟩
  rw [Nat.sub_self] at rS1 rS2
  obtain ⟨D1, D2, D3, D4, D5, D6⟩ := DL_facts n p
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  have hDD : 2 ^ DL n p ≤ 2 ^ (DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hT2 := two_DL2 n p
  have hG2 : (2 * Prm.J n + 2) * 2 ^ ZG n p = 2 * (Prm.J n * 2 ^ ZG n p) + 2 * 2 ^ ZG n p := by ring
  have L0 := lsum_le hw0 hm0 n p 0
  have L1 := lsum_le hw1 hm1 n p 0
  rw [Nat.sub_zero] at L0 L1
  -- 1. b + 6 := D
  obtain ⟨g1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (b + 6) (b + 142) Zj (DL n p) (by omega) (by omega) s
    (by rw [rD]; simpa using (show itS n (Prm.J n - 1) < 2 ^ DL n p from lt_of_le_of_lt (itS_le n _) D1))
  set s1 := s.setReg (b + 6) (s.reg (b + 142)) with hs1
  have q1 (i : ℕ) (h : i ≠ b + 6) : s1.reg i = s.reg i := _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h
  -- 2. the three expressions
  have hAt : AtomsAt s1 b (aG7 n p) (b + 4) (ZG n p) := by
    refine ⟨fun i hi => ?_, by rw [q1 _ (by omega), rb4]⟩
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    · rw [q1 _ (by omega)]; simpa [aG7] using rb
    · rw [q1 _ (by omega)]; simpa [aG7] using rb1
    · rw [q1 _ (by omega)]; simpa [aG7] using rb2
    · rw [q1 _ (by omega)]; simpa [aG7] using rb3
    · rw [q1 _ (by omega)]; simpa [aG7] using rb4
    · rw [q1 _ (by omega)]; simpa [aG7] using rb5
    · show s1.reg (b + 6) = _
      rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, rD]; rfl
    · exact absurd hi (by simp [aG7])
  have hscr : b + 300 + scrL fs < 2 ^ Zj := by unfold scrL; omega
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := evPL_spec b 7 (b + 4) (b + 300) (aG7 n p) (ZG n p) Zj (by simp [aG7])
    (by omega) (by omega) hZ2 fs (b + 60) (by omega) (by omega) (by omega) (ltG7 hwf hmf n p) hscr s1 hAt
  set s2 := ((evPL b 7 (b + 4) (b + 300) (b + 60) fs).run s1).val with hs2
  have q2 (i : ℕ) (h : i < b + 60 ∨ (b + 63 ≤ i ∧ i < b + 300)) : s2.reg i = s1.reg i := v2 i (by omega) (by omega)
  set F := fs.map (AE.eval (aG7 n p)) with hF
  have fl (i : ℕ) (hi : i < 3) : F.getD i 0 < 2 ^ ZG n p := by
    rw [hF, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
    exact lt_of_Lt hZ2 _ (ltG7 hwf hmf n p _ (List.getElem_mem _))
  have r60 : s2.reg (b + 60) = ((F.getD 0 0 : ℕ) : ℤ) := by have := v1 0 (by omega); simpa using this
  have r61 : s2.reg (b + 61) = ((F.getD 1 0 : ℕ) : ℤ) := by have := v1 1 (by omega); simpa using this
  have r62 : s2.reg (b + 62) = ((F.getD 2 0 : ℕ) : ℤ) := by have := v1 2 (by omega); simpa using this
  have f0 := fl 0 (by omega)
  have f1 := fl 1 (by omega)
  have f2 := fl 2 (by omega)
  have rS1' : s2.reg (b + 140) = ((lsum e0 n p 0 : ℕ) : ℤ) := by rw [q2 _ (by omega), q1 _ (by omega), rS1]
  have rS2' : s2.reg (b + 141) = ((lsum e1 n p 0 : ℕ) : ℤ) := by rw [q2 _ (by omega), q1 _ (by omega), rS2]
  have hm1 : lsum e0 n p 0 + 2 ^ ZG n p ≤ (Prm.J n + 1) * 2 ^ ZG n p := by rw [Nat.succ_mul]; omega
  -- 3. b + 61 += S₁
  obtain ⟨h3, c3⟩ := opReg (o := .add) (d := b + 61) (x := b + 61) (a := .reg (b + 140)) (s := s2) (Zj := Zj)
    (D := DL n p + 2) (vx := F.getD 1 0) (va := lsum e0 n p 0) (r := F.getD 1 0 + lsum e0 n p 0)
    (by omega) (by omega) r61 rS1' ⟨by omega, by rw [rS1']; simpa using (show lsum e0 n p 0 < 2 ^ (DL n p + 2) by
      omega)⟩ (by simp [Op.app]) (by omega) (by omega)
  set s3 := s2.setReg (b + 61) ((F.getD 1 0 + lsum e0 n p 0 : ℕ) : ℤ) with hs3
  have q3 (i : ℕ) (h : i ≠ b + 61) : s3.reg i = s2.reg i := _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h
  -- 4. b + 62 += S₁
  obtain ⟨h4, c4⟩ := opReg (o := .add) (d := b + 62) (x := b + 62) (a := .reg (b + 140)) (s := s3) (Zj := Zj)
    (D := DL n p + 2) (vx := F.getD 2 0) (va := lsum e0 n p 0) (r := F.getD 2 0 + lsum e0 n p 0)
    (by omega) (by omega) (by rw [q3 _ (by omega), r62]) (by show s3.reg (b + 140) = _; rw [q3 _ (by omega), rS1'])
    ⟨by omega, by rw [q3 _ (by omega), rS1']; simpa using (show lsum e0 n p 0 < 2 ^ (DL n p + 2) by omega)⟩
    (by simp [Op.app]) (by omega) (by omega)
  set s4 := s3.setReg (b + 62) ((F.getD 2 0 + lsum e0 n p 0 : ℕ) : ℤ) with hs4
  have q4 (i : ℕ) (h : i ≠ b + 62) : s4.reg i = s3.reg i := _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h
  -- 5. b + 62 += S₂
  obtain ⟨h5, c5⟩ := opReg (o := .add) (d := b + 62) (x := b + 62) (a := .reg (b + 141)) (s := s4) (Zj := Zj)
    (D := DL n p + 2) (vx := F.getD 2 0 + lsum e0 n p 0) (va := lsum e1 n p 0)
    (r := F.getD 2 0 + lsum e0 n p 0 + lsum e1 n p 0)
    (by omega) (by omega) (by rw [hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
    (by show s4.reg (b + 141) = _; rw [q4 _ (by omega), q3 _ (by omega), rS2'])
    ⟨by omega, by rw [q4 _ (by omega), q3 _ (by omega), rS2']; simpa using
      (show lsum e1 n p 0 < 2 ^ (DL n p + 2) by omega)⟩
    (by simp [Op.app]) (by omega) (by omega)
  set s5 := s4.setReg (b + 62) ((F.getD 2 0 + lsum e0 n p 0 + lsum e1 n p 0 : ℕ) : ℤ) with hs5
  have r5 (i : ℕ) (hi : i < 3) : s5.reg (b + 60 + i) = (((stF e0 e1 fs n p).getD i 0 : ℕ) : ℤ) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q4 _ (by omega), q3 _ (by omega), r60]; rfl
    · rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q4 _ (by omega), hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
  have st_lt (i : ℕ) (hi : i < 3) : ((stF e0 e1 fs n p).getD i 0) < 2 ^ (DL n p + 2) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · show F.getD 0 0 < _; omega
    · show F.getD 1 0 + lsum e0 n p 0 < _; omega
    · show F.getD 2 0 + lsum e0 n p 0 + lsum e1 n p 0 < _; omega
  -- 6. the three cells
  obtain ⟨w1, w2, w3, w4, w5, wc⟩ := W1gc.wrRegs_spec A (b + 90) (b + 60) Zj (DL n p + 2) hA (by omega) 3 s5
    (fun i hi => by omega) (by omega) (by
      have : (4 : ℕ) ≤ 2 ^ (DL n p + 2) := by
        calc (4 : ℕ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega) (by omega) (fun i hi => by rw [r5 i hi]; simpa using st_lt i hi)
  have hval : ((postS A b fs).run s).val = ((W1gc.wrRegs A (b + 90) (b + 60) 3).run s5).val := by
    rw [postS, run_seq_val, g1, run_seq_val, ← hs2, run_seq_val, h3, run_seq_val, h4, run_seq_val, h5]
  have hcost : ((postS A b fs).run s).cost = ((Prog.ins (.mov (.reg (b + 6)) (.reg (b + 142)))).run s).cost +
      (((evPL b 7 (b + 4) (b + 300) (b + 60) fs).run s1).cost +
      (((Prog.ins (.op .add (.reg (b + 61)) (.reg (b + 61)) (.reg (b + 140)))).run s2).cost +
      (((Prog.ins (.op .add (.reg (b + 62)) (.reg (b + 62)) (.reg (b + 140)))).run s3).cost +
      (((Prog.ins (.op .add (.reg (b + 62)) (.reg (b + 62)) (.reg (b + 141)))).run s4).cost +
        ((W1gc.wrRegs A (b + 90) (b + 60) 3).run s5).cost)))) := by
    rw [postS, run_seq_cost, g1, run_seq_cost, ← hs2, run_seq_cost, h3, run_seq_cost, h4, run_seq_cost, h5]
  have a5 : s5.arr = s.arr := by
    rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, v3, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
  have o5 : s5.out = s.out := by
    rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, v4, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]
  have k5 (j : ℕ) (hj : j < b) : s5.reg j = s.reg j := by
    rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q4 _ (by omega), q3 _ (by omega), q2 _ (by omega), q1 _ (by omega)]
  rw [hval]
  refine ⟨⟨fun i => ?_, fun j hj => by rw [w4 j (by omega), k5 j hj, kr j hj],
    fun B hB => by rw [w3 B hB, a5, ka], by rw [w5, o5, ko]⟩, ?_⟩
  · by_cases hi : i < 3
    · rw [w1 i hi, r5 i hi, ite_eq_left hi]
    · rw [w2 i (by omega), a5, ka, ite_eq_right hi]
  · rw [hcost]; unfold postCost; omega

end W12p

end IBC

end LinearQuerySynthesis

