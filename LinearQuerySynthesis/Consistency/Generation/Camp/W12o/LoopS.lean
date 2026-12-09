import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.SrcLoop

set_option autoImplicit false

/-!
From `SrcLoop.lean`: the program `lvB r z A5 A7` is unchanged; the invariant
`LvInvS` is `LvInv` without the two array clauses (the tables `bL`, `o_C` written into `A5`, `A7`), and
**`lvB_stepS`** is `lvB_step` with the steps proving those clauses removed. So the loop may write its two
tables into scratch arrays whose initial contents are unknown, and still yields the running suffix sum
`∑_{J-k ≤ j < J} (inCh (j+1) + lvLen j)` in register `r + 13`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12o

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/--  **The registers after `k` levels** (`LvInv` without its two array clauses). -/
def LvInvS (r z n p : ℕ) (P : St → Prop) (k : ℕ) (s : St) : Prop :=
  P s ∧ s.reg r = n ∧ s.reg (r + 1) = p ∧ s.reg (r + 2) = Prm.J n ∧ s.reg (r + 3) = 0 ∧
    s.reg (r + 4) = Prm.d₀ n ∧ s.reg (r + 10) = 0 ∧ s.reg z = ZG n p ∧
    s.reg (r + 5) = ((Prm.J n - 1 - k : ℕ) : ℤ) ∧ s.reg (r + 11) = (itS n k : ℤ) ∧
    s.reg (r + 12) = (itS n (k - 1) : ℤ) ∧ s.reg (r + 14) = (k : ℤ) ∧
    s.reg (r + 13) = ((∑ j ∈ Finset.Ico (Prm.J n - k) (Prm.J n), cv n p j : ℕ) : ℤ)

set_option maxHeartbeats 2000000 in
theorem lvB_stepS (r z A5 A7 Zj n p : ℕ) (P : St → Prop) (hz : z < r) (hrZ : r + 10000 < 2 ^ Zj)
    (hA5 : A5 < 2 ^ Zj) (hA7 : A7 < 2 ^ Zj)
    (hPr : ∀ s j v, r ≤ j → P s → P (s.setReg j v))
    (hPa : ∀ s B i v, (B = A5 ∨ B = A7) → P s → P (s.setArr B i v))
    (hPb : ∀ s s', P s → (∀ j < r, s'.reg j = s.reg j) → s'.arr = s.arr → s'.out = s.out → P s')
    (k : ℕ) (hk : k < Prm.J n) (s : St) (hs : LvInvS r z n p P k s) :
    LvInvS r z n p P (k + 1) ((lvB r z A5 A7).run s).val ∧ ((lvB r z A5 A7).run s).cost ≤ lvStepCost n p Zj := by
  obtain ⟨hP, rn, rp, rJ, r3, rd, r10, rz, ri, rx, rxp, rc, rS⟩ := hs
  obtain ⟨D1, D2, D3, D4, D5, D6⟩ := DL_facts n p
  have hJ := Prm.J_le n
  have hX : itS n k ≤ 2 ^ n := itS_le n k
  have hXp : itS n (k - 1) ≤ 2 ^ n := itS_le n (k - 1)
  have hX1 : itS n (k + 1) ≤ 2 ^ n := itS_le n (k + 1)
  have h256 : 256 ≤ itS n k := (ge256_iff n k).2 hk
  have hDw : 2 ^ DL n p ≤ 2 ^ (Zj + DL n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZw : 2 ^ Zj ≤ 2 ^ (Zj + DL n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnl (m : ℕ) (hm : m < 2 ^ DL n p) : ((m : ℤ)).natAbs < 2 ^ DL n p := by simpa using hm
  set j := Prm.J n - 1 - k with hj
  -- 1. r + 8 := x
  obtain ⟨e1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (r + 8) (r + 11) Zj (DL n p) (by omega) (by omega) s (by rw [rx]; exact hnl _ (by omega))
  set s1 := s.setReg (r + 8) (s.reg (r + 11)) with hs1
  have q1 (i : ℕ) (hi : i ≠ r + 8) : s1.reg i = s.reg i := _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hi
  -- 2. r + 7 := x / 128
  obtain ⟨e2, c2⟩ := opReg (o := .div) (d := r + 7) (x := r + 11) (a := .imm 128) (s := s1) (Zj := Zj) (D := DL n p)
    (vx := itS n k) (va := 128) (r := itS n k / 128) (by omega) (by omega) (by rw [q1 _ (by omega), rx]) rfl
    (hnl 128 (by omega)) (by simp only [Op.app]; omega) (by omega) (by omega)
  set s2 := s1.setReg (r + 7) ((itS n k / 128 : ℕ) : ℤ) with hs2
  have q2 (i : ℕ) (hi : i ≠ r + 7) : s2.reg i = s1.reg i := _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hi
  -- 3. r + 9 := xp / 128
  obtain ⟨e3, c3⟩ := opReg (o := .div) (d := r + 9) (x := r + 12) (a := .imm 128) (s := s2) (Zj := Zj) (D := DL n p)
    (vx := itS n (k - 1)) (va := 128) (r := itS n (k - 1) / 128) (by omega) (by omega)
    (by rw [q2 _ (by omega), q1 _ (by omega), rxp]) rfl (hnl 128 (by omega)) (by simp only [Op.app]; omega)
    (by omega) (by omega)
  set s3 := s2.setReg (r + 9) ((itS n (k - 1) / 128 : ℕ) : ℤ) with hs3
  have q3 (i : ℕ) (hi : i ≠ r + 9) : s3.reg i = s2.reg i := _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hi
  -- 4. r + 12 := x
  have r3x : s3.reg (r + 11) = (itS n k : ℤ) := by rw [q3 _ (by omega), q2 _ (by omega), q1 _ (by omega), rx]
  obtain ⟨e4, c4⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (r + 12) (r + 11) Zj (DL n p) (by omega) (by omega) s3 (by rw [r3x]; exact hnl _ (by omega))
  set s4 := s3.setReg (r + 12) (s3.reg (r + 11)) with hs4
  have q4 (i : ℕ) (hi : i ≠ r + 12) : s4.reg i = s3.reg i := _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hi
  -- 5. x := scheduleNext x
  have r4x : s4.reg (r + 11) = (itS n k : ℤ) := by rw [q4 _ (by omega), r3x]
  have r4c : s4.reg (r + 14) = (k : ℤ) := by
    rw [q4 _ (by omega), q3 _ (by omega), q2 _ (by omega), q1 _ (by omega), rc]
  obtain ⟨b1, b2, b3, b4, b5, bc⟩ := body_spec (r + 11) (r + 14) (r + 15) (r + 16) Zj (DL n p) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) s4 (itS n k) k r4x r4c
    (by omega) (by omega) D3
  set s5 := ((bodyS (r + 11) (r + 14) (r + 15) (r + 16)).run s4).val with hs5
  have q5 (i : ℕ) (h1 : i ≠ r + 11) (h2 : i ≠ r + 14) (h3 : i ≠ r + 15) (h4 : i ≠ r + 16) : s5.reg i = s4.reg i :=
    b3 i h1 h2 h3 h4
  have r5x : s5.reg (r + 11) = (itS n (k + 1) : ℤ) := by
    rw [b1]; show ((scheduleNext (itS n k) : ℕ) : ℤ) = ((scheduleNext^[k + 1] (2 ^ n) : ℕ) : ℤ)
    rw [Function.iterate_succ_apply']
  -- 6. r + 6 := x
  obtain ⟨e6, c6⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (r + 6) (r + 11) Zj (DL n p) (by omega) (by omega) s5 (by rw [r5x]; exact hnl _ (by omega))
  set s6 := s5.setReg (r + 6) (s5.reg (r + 11)) with hs6
  have q6 (i : ℕ) (hi : i ≠ r + 6) : s6.reg i = s5.reg i := _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hi
  -- the registers before the evaluation
  have back (i : ℕ) (h6 : i ≠ r + 6) (h7 : i ≠ r + 7) (h8 : i ≠ r + 8) (h9 : i ≠ r + 9) (h11 : i ≠ r + 11)
      (h12 : i ≠ r + 12) (h14 : i ≠ r + 14) (h15 : i ≠ r + 15) (h16 : i ≠ r + 16) : s6.reg i = s.reg i := by
    rw [q6 _ h6, q5 _ h11 h14 h15 h16, q4 _ h12, q3 _ h9, q2 _ h7, q1 _ h8]
  have hP6 : P s6 := by
    refine hPr _ _ _ (by omega) (hPb s4 s5 ?_ (fun i hi => q5 i (by omega) (by omega) (by omega) (by omega)) b4 b5)
    exact hPr _ _ _ (by omega) (hPr _ _ _ (by omega) (hPr _ _ _ (by omega) (hPr _ _ _ (by omega) hP)))
  -- 7. the level numbers
  have hAt : AtomsAt s6 r (PrmC.aMr n p j) z (ZG n p) := by
    rw [hj, aMr_eq n p k hk]
    refine ⟨fun i hi => ?_, by rw [back z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), rz]⟩
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    · rw [back _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa using rn
    · rw [back _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa using rp
    · rw [back _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa using rJ
    · rw [back _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa using r3
    · rw [back _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa using rd
    · rw [back _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa using ri
    · show s6.reg (r + 6) = _
      rw [hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, r5x]; rfl
    · show s6.reg (r + 7) = _
      rw [q6 _ (by omega), q5 _ (by omega) (by omega) (by omega) (by omega), q4 _ (by omega), q3 _ (by omega), hs2,
        _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · show s6.reg (r + 8) = _
      rw [q6 _ (by omega), q5 _ (by omega) (by omega) (by omega) (by omega), q4 _ (by omega), q3 _ (by omega),
        q2 _ (by omega), hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, rx]; rfl
    · show s6.reg (r + 9) = _
      rw [q6 _ (by omega), q5 _ (by omega) (by omega) (by omega) (by omega), q4 _ (by omega), hs3,
        _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl
    · rw [back _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      simpa using r10
    · exact absurd hi (by simp)
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  have hlt : ∀ e ∈ [eOC, eC], e.Lt (PrmC.aMr n p j) (ZG n p) := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ltLv eOC_wf eOC_mx n p j (by omega)
    · exact ltLv eC_wf eC_mx n p j (by omega)
  have hscr : r + 100 + scrL [eOC, eC] < 2 ^ Zj := by
    have := eOC_ops; have := eC_ops
    have : opsL [eOC, eC] = eOC.ops + eC.ops := by simp [opsL]
    unfold scrL; omega
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := evPL_spec r 11 z (r + 100) (PrmC.aMr n p j) (ZG n p) Zj rfl (by omega) (by omega)
    hZ2 [eOC, eC] (r + 20) (by simp) (by simp) (by omega) hlt hscr s6 hAt
  set s7 := ((evPL r 11 z (r + 100) (r + 20) [eOC, eC]).run s6).val with hs7
  have q7 (i : ℕ) (hi : i < r + 20) : s7.reg i = s6.reg i := v2 i (Or.inl hi) (Or.inl (by omega))
  have r7o : s7.reg (r + 20) = (oCv n j : ℤ) := by
    have := v1 0 (by simp); simpa [eOC_val, oCv] using this
  have r7c : s7.reg (r + 21) = (cv n p j : ℤ) := by
    have := v1 1 (by simp); simpa [eC_val, cv] using this
  have r7i : s7.reg (r + 5) = (j : ℤ) := by
    rw [q7 _ (by omega), back _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), ri]
  have hP7 : P s7 := hPb s6 s7 hP6 (fun i hi => q7 i (by omega)) v3 v4
  -- 8, 9. the two cells
  have hjD : j < 2 ^ DL n p := by omega
  obtain ⟨w8, c8⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec A7 (r + 5) (r + 20) (Zj + DL n p) (DL n p) (by omega) (by omega) (by omega) s7 j
    r7i (by omega) (by rw [r7o]; exact hnl _ (by have := oCv_lt n p j (by omega); omega))
  set s8 := s7.setArr A7 j (s7.reg (r + 20)) with hs8
  have r8i : s8.reg (r + 5) = (j : ℤ) := by rw [hs8, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, r7i]
  have hS := sum_cv_le n p (Prm.J n - k)
  have hSlt : ∑ j' ∈ Finset.Ico (Prm.J n - k) (Prm.J n), cv n p j' < 2 ^ DL n p := by
    have : (Prm.J n - (Prm.J n - k)) * 2 ^ ZG n p ≤ Prm.J n * 2 ^ ZG n p := Nat.mul_le_mul_right _ (by omega)
    omega
  have r7S : s7.reg (r + 13) = ((∑ j' ∈ Finset.Ico (Prm.J n - k) (Prm.J n), cv n p j' : ℕ) : ℤ) := by
    rw [q7 _ (by omega), back _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), rS]
  obtain ⟨w9, c9⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec A5 (r + 5) (r + 13) (Zj + DL n p) (DL n p) (by omega) (by omega) (by omega) s8 j
    r8i (by omega) (by rw [hs8, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, r7S]; exact hnl _ hSlt)
  set s9 := s8.setArr A5 j (s8.reg (r + 13)) with hs9
  -- 10. S := S + c
  have r9S : s9.reg (r + 13) = ((∑ j' ∈ Finset.Ico (Prm.J n - k) (Prm.J n), cv n p j' : ℕ) : ℤ) := by
    rw [hs9, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hs8, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, r7S]
  have r9c : s9.reg (r + 21) = (cv n p j : ℤ) := by rw [hs9, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hs8, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, r7c]
  have hcvl := cv_lt n p j (by omega)
  have hsum1 : ∑ j' ∈ Finset.Ico (Prm.J n - (k + 1)) (Prm.J n), cv n p j' =
      ∑ j' ∈ Finset.Ico (Prm.J n - k) (Prm.J n), cv n p j' + cv n p j := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : Prm.J n - (k + 1) < Prm.J n),
      show Prm.J n - (k + 1) + 1 = Prm.J n - k by omega, show Prm.J n - (k + 1) = j by omega]; ring
  have hS1 : ∑ j' ∈ Finset.Ico (Prm.J n - (k + 1)) (Prm.J n), cv n p j' < 2 ^ DL n p := by
    have h1 := sum_cv_le n p (Prm.J n - (k + 1))
    have : (Prm.J n - (Prm.J n - (k + 1))) * 2 ^ ZG n p ≤ Prm.J n * 2 ^ ZG n p := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨e10, c10⟩ := opReg (o := .add) (d := r + 13) (x := r + 13) (a := .reg (r + 21)) (s := s9) (Zj := Zj)
    (D := DL n p) (vx := ∑ j' ∈ Finset.Ico (Prm.J n - k) (Prm.J n), cv n p j') (va := cv n p j)
    (r := ∑ j' ∈ Finset.Ico (Prm.J n - (k + 1)) (Prm.J n), cv n p j') (by omega) (by omega) r9S r9c
    ⟨by omega, by rw [r9c]; exact hnl _ (by omega)⟩ (by simp only [Op.app]; rw [hsum1]; push_cast; ring) hSlt hS1
  set s10 := s9.setReg (r + 13) ((∑ j' ∈ Finset.Ico (Prm.J n - (k + 1)) (Prm.J n), cv n p j' : ℕ) : ℤ) with hs10
  -- 11. the level down
  have r10i : s10.reg (r + 5) = (j : ℤ) := by
    rw [hs10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs9, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, r8i]
  obtain ⟨e11, c11⟩ := opReg (o := .monus) (d := r + 5) (x := r + 5) (a := .imm 1) (s := s10) (Zj := Zj) (D := DL n p)
    (vx := j) (va := 1) (r := Prm.J n - 1 - (k + 1)) (by omega) (by omega) r10i rfl (hnl 1 (by omega))
    (by simp only [Op.app]; omega) hjD (by omega)
  set s11 := s10.setReg (r + 5) ((Prm.J n - 1 - (k + 1) : ℕ) : ℤ) with hs11
  -- the run
  have hval : ((lvB r z A5 A7).run s).val = s11 := by
    rw [lvB, run_seq_val, e1, run_seq_val, e2, run_seq_val, e3, run_seq_val, e4, run_seq_val, ← hs5, run_seq_val,
      e6, run_seq_val, ← hs7, run_seq_val, w8, run_seq_val, w9, run_seq_val, e10, e11]
  have hcost : ((lvB r z A5 A7).run s).cost =
      ((Prog.ins (.mov (.reg (r + 8)) (.reg (r + 11)))).run s).cost +
      (((Prog.ins (.op .div (.reg (r + 7)) (.reg (r + 11)) (.imm 128))).run s1).cost +
      (((Prog.ins (.op .div (.reg (r + 9)) (.reg (r + 12)) (.imm 128))).run s2).cost +
      (((Prog.ins (.mov (.reg (r + 12)) (.reg (r + 11)))).run s3).cost +
      (((bodyS (r + 11) (r + 14) (r + 15) (r + 16)).run s4).cost +
      (((Prog.ins (.mov (.reg (r + 6)) (.reg (r + 11)))).run s5).cost +
      (((evPL r 11 z (r + 100) (r + 20) [eOC, eC]).run s6).cost +
      (((Prog.ins (.mov (.idx A7 (r + 5)) (.reg (r + 20)))).run s7).cost +
      (((Prog.ins (.mov (.idx A5 (r + 5)) (.reg (r + 13)))).run s8).cost +
      (((Prog.ins (.op .add (.reg (r + 13)) (.reg (r + 13)) (.reg (r + 21)))).run s9).cost +
        ((Prog.ins (.op .monus (.reg (r + 5)) (.reg (r + 5)) (.imm 1))).run s10).cost))))))))) := by
    rw [lvB, run_seq_cost, e1, run_seq_cost, e2, run_seq_cost, e3, run_seq_cost, e4, run_seq_cost, ← hs5,
      run_seq_cost, e6, run_seq_cost, ← hs7, run_seq_cost, w8, run_seq_cost, w9, run_seq_cost, e10]
  -- the registers after the level
  have aft (i : ℕ) (h5 : i ≠ r + 5) (h13 : i ≠ r + 13) (h20 : i < r + 20) : s11.reg i = s6.reg i := by
    rw [hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h5, hs10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h13, hs9, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hs8, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr,
      q7 _ h20]
  have tot (i : ℕ) (h5 : i ≠ r + 5) (h13 : i ≠ r + 13) (h6 : i ≠ r + 6) (h7 : i ≠ r + 7) (h8 : i ≠ r + 8)
      (h9 : i ≠ r + 9) (h11 : i ≠ r + 11) (h12 : i ≠ r + 12) (h14 : i ≠ r + 14) (h15 : i ≠ r + 15)
      (h16 : i ≠ r + 16) (h20 : i < r + 20) : s11.reg i = s.reg i := by
    rw [aft i h5 h13 h20, back i h6 h7 h8 h9 h11 h12 h14 h15 h16]
  refine ⟨?_, ?_⟩
  · rw [hval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hPr _ _ _ (by omega) (hPr _ _ _ (by omega) (hPa _ _ _ _ (Or.inl rfl) (hPa _ _ _ _ (Or.inr rfl) hP7)))
    · rw [tot r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), rn]
    · rw [tot _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), rp]
    · rw [tot _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), rJ]
    · rw [tot _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), r3]
    · rw [tot _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), rd]
    · rw [tot _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), r10]
    · rw [tot _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), rz]
    · rw [hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
    · rw [aft _ (by omega) (by omega) (by omega), q6 _ (by omega), r5x]
    · rw [aft _ (by omega) (by omega) (by omega), q6 _ (by omega), q5 _ (by omega) (by omega) (by omega) (by omega),
        hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, r3x, show k + 1 - 1 = k by omega]
    · rw [aft _ (by omega) (by omega) (by omega), q6 _ (by omega), b2, ite_eq_left h256]
    · rw [hs11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs10, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [hcost]; unfold lvStepCost; omega

end W12o

end IBC

end LinearQuerySynthesis

