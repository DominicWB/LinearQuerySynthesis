import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TAE
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.SrcLoop

set_option autoImplicit false

/-!
# A generic top-down loop over the levels

The level loop (`SrcLoop.lean`, `lvB`) with the work of a level left open. One level of `lvG r z es U`:

1. `atU r`: the atoms `aMr n p j` of level `j = J - 1 - k` into registers `r … r + 10` from the schedule
 iterates kept in `r + 11`, `r + 12` (the steps 1-6, unchanged);
2. The evaluator: the values of the list `es` over those atoms into `r + 20, …`;
3. `U`: any program that keeps the registers below `r + 20`;
4. the level index `r + 5` down by one.

**`lvLoop_ht`**: with an invariant `Q k` that reads only the registers below `r + 5` and in
`[r + 20 + |es|, r + 100)`, the arrays and the tape, `J` levels take `Q 0` to `Q J`.
**`lvInit_ht`**: the start (`setE`) after `atP`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/--  **The atoms of the next level** (`lvB`, steps 1-6). -/
def atU (r : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (r + 8)) (.reg (r + 11))))
  (.seq (.ins (.op .div (.reg (r + 7)) (.reg (r + 11)) (.imm 128)))
  (.seq (.ins (.op .div (.reg (r + 9)) (.reg (r + 12)) (.imm 128)))
  (.seq (.ins (.mov (.reg (r + 12)) (.reg (r + 11))))
  (.seq (bodyS (r + 11) (r + 14) (r + 15) (r + 16))
    (.ins (.mov (.reg (r + 6)) (.reg (r + 11))))))))

/-- The time of `atU`. -/
def atCostU (n p Zj : ℕ) : ℕ :=
  2 * (Zj + DL n p + 1) + ((3 * (Zj + DL n p + 1) + cB (DL n p)) + ((3 * (Zj + DL n p + 1) + cB (DL n p)) +
    (2 * (Zj + DL n p + 1) + (5 * (3 * (Zj + DL n p + 1) + cB (DL n p)) + 2 * (Zj + DL n p + 1)))))

/-- **The level registers before level `J - 1 - k`.** -/
def LI (r z n p k : ℕ) (s : St) : Prop :=
  s.reg r = n ∧ s.reg (r + 1) = p ∧ s.reg (r + 2) = Prm.J n ∧ s.reg (r + 3) = 0 ∧
    s.reg (r + 4) = Prm.d₀ n ∧ s.reg (r + 10) = 0 ∧ s.reg z = ZG n p ∧
    s.reg (r + 5) = ((Prm.J n - 1 - k : ℕ) : ℤ) ∧ s.reg (r + 11) = (itS n k : ℤ) ∧
    s.reg (r + 12) = (itS n (k - 1) : ℤ) ∧ s.reg (r + 14) = (k : ℤ)

set_option maxHeartbeats 2000000 in
/-- **The atoms update.** -/
theorem atU_spec (r z Zj n p : ℕ) (hz : z < r) (hrZ : r + 10000 < 2 ^ Zj) (k : ℕ) (hk : k < Prm.J n)
    (s : St) (hs : LI r z n p k s) :
    AtomsAt ((atU r).run s).val r (PrmC.aMr n p (Prm.J n - 1 - k)) z (ZG n p) ∧
      ((atU r).run s).val.reg (r + 11) = (itS n (k + 1) : ℤ) ∧
      ((atU r).run s).val.reg (r + 12) = (itS n k : ℤ) ∧
      ((atU r).run s).val.reg (r + 14) = ((k + 1 : ℕ) : ℤ) ∧
      (∀ i, i ≠ r + 6 → i ≠ r + 7 → i ≠ r + 8 → i ≠ r + 9 → i ≠ r + 11 → i ≠ r + 12 → i ≠ r + 14 →
        i ≠ r + 15 → i ≠ r + 16 → ((atU r).run s).val.reg i = s.reg i) ∧
      ((atU r).run s).val.arr = s.arr ∧ ((atU r).run s).val.out = s.out ∧
      ((atU r).run s).cost ≤ atCostU n p Zj := by
  obtain ⟨rn, rp, rJ, r3, rd, r10, rz, ri, rx, rxp, rc⟩ := hs
  obtain ⟨D1, D2, D3, D4, D5, D6⟩ := DL_facts n p
  have hJ := Prm.J_le n
  have hX : itS n k ≤ 2 ^ n := itS_le n k
  have hXp : itS n (k - 1) ≤ 2 ^ n := itS_le n (k - 1)
  have hX1 : itS n (k + 1) ≤ 2 ^ n := itS_le n (k + 1)
  have h256 : 256 ≤ itS n k := (ge256_iff n k).2 hk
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
  have back (i : ℕ) (h6 : i ≠ r + 6) (h7 : i ≠ r + 7) (h8 : i ≠ r + 8) (h9 : i ≠ r + 9) (h11 : i ≠ r + 11)
      (h12 : i ≠ r + 12) (h14 : i ≠ r + 14) (h15 : i ≠ r + 15) (h16 : i ≠ r + 16) : s6.reg i = s.reg i := by
    rw [q6 _ h6, q5 _ h11 h14 h15 h16, q4 _ h12, q3 _ h9, q2 _ h7, q1 _ h8]
  have hval : ((atU r).run s).val = s6 := by
    rw [atU, run_seq_val, e1, run_seq_val, e2, run_seq_val, e3, run_seq_val, e4, run_seq_val, ← hs5, e6]
  have hcost : ((atU r).run s).cost =
      ((Prog.ins (.mov (.reg (r + 8)) (.reg (r + 11)))).run s).cost +
      (((Prog.ins (.op .div (.reg (r + 7)) (.reg (r + 11)) (.imm 128))).run s1).cost +
      (((Prog.ins (.op .div (.reg (r + 9)) (.reg (r + 12)) (.imm 128))).run s2).cost +
      (((Prog.ins (.mov (.reg (r + 12)) (.reg (r + 11)))).run s3).cost +
      (((bodyS (r + 11) (r + 14) (r + 15) (r + 16)).run s4).cost +
        ((Prog.ins (.mov (.reg (r + 6)) (.reg (r + 11)))).run s5).cost)))) := by
    rw [atU, run_seq_cost, e1, run_seq_cost, e2, run_seq_cost, e3, run_seq_cost, e4, run_seq_cost, ← hs5]
  have a6 : s6.arr = s.arr := by
    rw [hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, b4, hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs1,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
  have o6 : s6.out = s.out := by
    rw [hs6, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, b5, hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs1,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]
  rw [hval]
  refine ⟨⟨fun i hi => ?_, by rw [back z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), rz]⟩, by rw [q6 _ (by omega), r5x],
    by rw [q6 _ (by omega), q5 _ (by omega) (by omega) (by omega) (by omega), hs4, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, r3x],
    by rw [q6 _ (by omega), b2, ite_eq_left h256],
    back, a6, o6, by rw [hcost]; unfold atCostU; omega⟩
  rw [hj, aMr_eq n p k hk]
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
  · exact absurd hi (by simp [PrmC.aMr])

/-- **One level of the generic loop.** -/
def lvG (r z : ℕ) (es : List AE) (U : Prog) : Prog :=
  .seq (atU r) (.seq (evPL r 11 z (r + 100) (r + 20) es)
    (.seq U (.ins (.op .monus (.reg (r + 5)) (.reg (r + 5)) (.imm 1)))))

/-- The values of the list at level `j`, in registers `r + 20, …`. -/
def ValsAt (r : ℕ) (es : List AE) (as : List ℕ) (s : St) : Prop :=
  ∀ i < es.length, s.reg (r + 20 + i) = (((es.map (AE.eval as)).getD i 0 : ℕ) : ℤ)

/-- The time of one level besides the work `U`. -/
def lvGCost (n p Zj : ℕ) (es : List AE) : ℕ :=
  atCostU n p Zj + 8 * (AE.opsL es + es.length) * AE.opC (ZG n p) * cB Zj + (3 * (Zj + DL n p + 1) + cB (DL n p))

theorem lt_of_checked {es : List AE} (hw : wfL 1 PrmC.caM es = true) (hm : mxL PrmC.caM es ≤ 50000) (n p j : ℕ)
    (hj : j ≤ Prm.J n) : ∀ e ∈ es, e.Lt (PrmC.aMr n p j) (ZG n p) := fun e he =>
  ltLv (List.all_eq_true.1 hw e he) ((_root_.LinearQuerySynthesis.IBC.W12m.mx_le_mxL he).trans hm) n p j hj

set_option maxHeartbeats 2000000 in
/-- **One level.** -/
theorem lvG_step (r z Zj n p : ℕ) (es : List AE) (U : Prog) (cU : ℕ) (Q : ℕ → St → Prop)
    (hz : z < r) (hrZ : r + 10000 < 2 ^ Zj) (hlen : es.length ≤ 60) (hw : wfL 1 PrmC.caM es = true)
    (hm : mxL PrmC.caM es ≤ 50000) (hscr : r + 100 + scrL es < 2 ^ Zj)
    (hQ : ∀ k s s', Q k s → (∀ i, (i < r + 5 ∨ (r + 20 + es.length ≤ i ∧ i < r + 100)) → s'.reg i = s.reg i) →
      s'.arr = s.arr → s'.out = s.out → Q k s')
    (hU : ∀ k < Prm.J n, ∀ s, Q k s → s.reg (r + 5) = ((Prm.J n - 1 - k : ℕ) : ℤ) →
      AtomsAt s r (PrmC.aMr n p (Prm.J n - 1 - k)) z (ZG n p) →
      ValsAt r es (PrmC.aMr n p (Prm.J n - 1 - k)) s →
      Q (k + 1) (U.run s).val ∧ (∀ i < r + 20, (U.run s).val.reg i = s.reg i) ∧ (U.run s).cost ≤ cU)
    (k : ℕ) (hk : k < Prm.J n) (s : St) (hs : LI r z n p k s ∧ Q k s) :
    (LI r z n p (k + 1) ((lvG r z es U).run s).val ∧ Q (k + 1) ((lvG r z es U).run s).val) ∧
      ((lvG r z es U).run s).cost ≤ lvGCost n p Zj es + cU := by
  obtain ⟨hL, hQk⟩ := hs
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, ac⟩ := atU_spec r z Zj n p hz hrZ k hk s hL
  set s1 := ((atU r).run s).val with hs1
  obtain ⟨rn, rp, rJ, r3, rd, r10, rz, ri, rx, rxp, rc⟩ := hL
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := evPL_spec r 11 z (r + 100) (PrmC.aMr n p (Prm.J n - 1 - k)) (ZG n p) Zj
    (by simp [PrmC.aMr]) (by omega) (by omega) hZ2 es (r + 20) (by omega) (by omega) (by omega)
    (lt_of_checked hw hm n p _ (by omega)) hscr s1 a1
  set s2 := ((evPL r 11 z (r + 100) (r + 20) es).run s1).val with hs2
  have k2 (i : ℕ) (hi : i < r + 20 ∨ (r + 20 + es.length ≤ i ∧ i < r + 100)) : s2.reg i = s1.reg i :=
    v2 i (by omega) (by omega)
  -- the level registers before U
  have b2 (i : ℕ) (h : i < r + 20) (h6 : i ≠ r + 6) (h7 : i ≠ r + 7) (h8 : i ≠ r + 8) (h9 : i ≠ r + 9)
      (h11 : i ≠ r + 11) (h12 : i ≠ r + 12) (h14 : i ≠ r + 14) (h15 : i ≠ r + 15) (h16 : i ≠ r + 16) :
      s2.reg i = s.reg i := by rw [k2 i (Or.inl h), a5 i h6 h7 h8 h9 h11 h12 h14 h15 h16]
  have hQ2 : Q k s2 := hQ k s s2 hQk (fun i hi => by
      rcases hi with hi | hi
      · exact b2 i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      · rw [k2 i (Or.inr hi), a5 i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)]) (by rw [v3, a6]) (by rw [v4, a7])
  have hAt2 : AtomsAt s2 r (PrmC.aMr n p (Prm.J n - 1 - k)) z (ZG n p) :=
    ⟨fun i hi => by rw [k2 _ (Or.inl (by simp [PrmC.aMr] at hi; omega))]; exact a1.1 i hi,
      by rw [k2 z (Or.inl (by omega))]; exact a1.2⟩
  have hri2 : s2.reg (r + 5) = ((Prm.J n - 1 - k : ℕ) : ℤ) := by
    rw [b2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), ri]
  obtain ⟨u1, u2, uc⟩ := hU k hk s2 hQ2 hri2 hAt2 (fun i hi => v1 i hi)
  set s3 := (U.run s2).val with hs3
  -- the level down
  have r3i : s3.reg (r + 5) = ((Prm.J n - 1 - k : ℕ) : ℤ) := by rw [u2 _ (by omega), hri2]
  have hJD := (DL_facts n p).2.1
  obtain ⟨e4, c4⟩ := opReg (o := .monus) (d := r + 5) (x := r + 5) (a := .imm 1) (s := s3) (Zj := Zj) (D := DL n p)
    (vx := Prm.J n - 1 - k) (va := 1) (r := Prm.J n - 1 - (k + 1)) (by omega) (by omega) r3i rfl
    (show (1 : ℤ).natAbs < 2 ^ DL n p by rw [Int.natAbs_one]; omega) (by simp only [Op.app]; omega) (by omega) (by omega)
  have hval : ((lvG r z es U).run s).val = s3.setReg (r + 5) ((Prm.J n - 1 - (k + 1) : ℕ) : ℤ) := by
    rw [lvG, run_seq_val, ← hs1, run_seq_val, ← hs2, run_seq_val, ← hs3, e4]
  have hcost : ((lvG r z es U).run s).cost = ((atU r).run s).cost +
      (((evPL r 11 z (r + 100) (r + 20) es).run s1).cost + ((U.run s2).cost +
        ((Prog.ins (.op .monus (.reg (r + 5)) (.reg (r + 5)) (.imm 1))).run s3).cost)) := by
    rw [lvG, run_seq_cost, ← hs1, run_seq_cost, ← hs2, run_seq_cost, ← hs3]
  have fin (i : ℕ) (h : i < r + 20) (h5 : i ≠ r + 5) :
      (s3.setReg (r + 5) ((Prm.J n - 1 - (k + 1) : ℕ) : ℤ)).reg i = s2.reg i := by
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h5, u2 i h]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _, ?_, ?_, ?_⟩
    · rw [fin _ (by omega) (by omega), b2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega), rn]
    · rw [fin _ (by omega) (by omega), b2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega), rp]
    · rw [fin _ (by omega) (by omega), b2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega), rJ]
    · rw [fin _ (by omega) (by omega), b2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega), r3]
    · rw [fin _ (by omega) (by omega), b2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega), rd]
    · rw [fin _ (by omega) (by omega), b2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega), r10]
    · rw [fin _ (by omega) (by omega), b2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega), rz]
    · rw [fin _ (by omega) (by omega), k2 _ (Or.inl (by omega)), a2]
    · rw [fin _ (by omega) (by omega), k2 _ (Or.inl (by omega)), a3, show k + 1 - 1 = k by omega]
    · rw [fin _ (by omega) (by omega), k2 _ (Or.inl (by omega)), a4]
  · rw [hval]
    exact hQ (k + 1) s3 _ u1 (fun i hi => _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)) rfl rfl
  · rw [hcost]; unfold lvGCost; omega

/-- **The loop over the levels.** -/
theorem lvLoop_ht (r z Zj n p : ℕ) (es : List AE) (U : Prog) (cU : ℕ) (Q : ℕ → St → Prop)
    (hz : z < r) (hrZ : r + 10000 < 2 ^ Zj) (hlen : es.length ≤ 60) (hw : wfL 1 PrmC.caM es = true)
    (hm : mxL PrmC.caM es ≤ 50000) (hscr : r + 100 + scrL es < 2 ^ Zj)
    (hQ : ∀ k s s', Q k s → (∀ i, (i < r + 5 ∨ (r + 20 + es.length ≤ i ∧ i < r + 100)) → s'.reg i = s.reg i) →
      s'.arr = s.arr → s'.out = s.out → Q k s')
    (hU : ∀ k < Prm.J n, ∀ s, Q k s → s.reg (r + 5) = ((Prm.J n - 1 - k : ℕ) : ℤ) →
      AtomsAt s r (PrmC.aMr n p (Prm.J n - 1 - k)) z (ZG n p) →
      ValsAt r es (PrmC.aMr n p (Prm.J n - 1 - k)) s →
      Q (k + 1) (U.run s).val ∧ (∀ i < r + 20, (U.run s).val.reg i = s.reg i) ∧ (U.run s).cost ≤ cU) :
    W1gc.HT (fun s => LI r z n p 0 s ∧ Q 0 s) (.rep (.reg (r + 2)) (lvG r z es U)) (Q (Prm.J n))
      (2 * (Zj + DL n p) + 2 + Prm.J n * (cB (Zj + DL n p) + (lvGCost n p Zj es + cU))) := by
  intro s hs
  have hJD := (DL_facts n p).2.1
  have hD10 : 10 ≤ DL n p := by show 10 ≤ ZG n p + n + 10; omega
  have hDw : 2 ^ DL n p ≤ 2 ^ (Zj + DL n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZw : 2 ^ Zj ≤ 2 ^ (Zj + DL n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨g1, g2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rep_spec (r + 2) (lvG r z es U) (Prm.J n) (Zj + DL n p) (lvGCost n p Zj es + cU)
    (fun k t => LI r z n p k t ∧ Q k t) (by omega) (by omega) (by omega)
    (fun k hk t ht => lvG_step r z Zj n p es U cU Q hz hrZ hlen hw hm hscr hQ hU k hk t ht) s hs hs.1.2.2.1
  exact ⟨g1.2, g2⟩

/-! ### The start -/

/--  The level registers before the first level, over the atoms `n, p, J, gS, ZG, d₀` (`setE`). -/
def setE : List AE :=
  [.atom 0, .atom 1, .atom 2, .lit 0, .atom 5, .sub (.atom 2) (.lit 1), .lit 0, .lit 0, .lit 0, .lit 0, .lit 0,
    .pw2 (.atom 0), .pw2 (.atom 0), .lit 0, .lit 0]

/-- The atoms of `setE`. -/
def aS (n p : ℕ) : List ℕ := [n, p, Prm.J n, gS n p, ZG n p, Prm.d₀ n]

theorem setE_lt (n p : ℕ) : ∀ e ∈ setE, e.Lt (aS n p) (ZG n p) := by
  have hZ := le_ZG n p
  have hZE := ZG_eq n p
  have hZ1 : 100000002 ≤ ZG n p := ZG_ge n p
  have hJ : Prm.J n + 1 ≤ Prm.Tb n p := (Prm.Tb_facts n p).2.1
  have hT : Prm.Tb n p ≤ ZG n p := by unfold ZG; omega
  have hd := PrmC.d0_lt n
  have hlt (x : ℕ) (h : x ≤ ZG n p) : x < 2 ^ ZG n p := lt_pow_ZG h
  have hn : n < 2 ^ ZG n p := hlt n (by omega)
  intro e he
  simp only [setE, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hn
  · exact hlt p (by omega)
  · show Prm.J n < 2 ^ ZG n p; exact hlt _ (by omega)
  · exact Nat.two_pow_pos _
  · show Prm.d₀ n < 2 ^ ZG n p; exact hlt _ (by omega)
  · exact ⟨show Prm.J n < 2 ^ ZG n p from hlt _ (by omega), hlt 1 (by omega)⟩
  all_goals first
    | exact Nat.two_pow_pos _
    | exact ⟨hn, show n + 1 < ZG n p by omega⟩

theorem setE_val (n p : ℕ) : setE.map (AE.eval (aS n p)) =
    [n, p, Prm.J n, 0, Prm.d₀ n, Prm.J n - 1, 0, 0, 0, 0, 0, 2 ^ n, 2 ^ n, 0, 0] := rfl

theorem setE_ops : opsL setE ≤ 100 := by decide

/-- The start of the loop: `setE` into `b + 100, …` (after `atP b`). -/
def lvInit (b : ℕ) : Prog := evPL b 6 (b + 4) (b + 200) (b + 100) setE

/-- The time of the start. -/
def initCost (n p Zj : ℕ) : ℕ := 8 * (opsL setE + setE.length) * AE.opC (ZG n p) * cB Zj

/-- **The start**: the atoms of `atP` give the level registers of level `J - 1`; the registers outside
`[b + 100, b + 115)` and `[b + 200, …)`, the arrays and the tape kept. -/
theorem lvInit_ht (b Zj n p : ℕ) (hbZ : b + 20000 < 2 ^ Zj) (s : St)
    (h : s.reg b = n ∧ s.reg (b + 1) = p ∧ s.reg (b + 2) = Prm.J n ∧ s.reg (b + 3) = gS n p ∧
      s.reg (b + 4) = ZG n p ∧ s.reg (b + 5) = Prm.d₀ n) :
    LI (b + 100) (b + 4) n p 0 ((lvInit b).run s).val ∧
      (∀ i, (i < b + 100 ∨ (b + 115 ≤ i ∧ i < b + 200)) → ((lvInit b).run s).val.reg i = s.reg i) ∧
      ((lvInit b).run s).val.arr = s.arr ∧ ((lvInit b).run s).val.out = s.out ∧
      ((lvInit b).run s).cost ≤ initCost n p Zj := by
  obtain ⟨kb, kb1, kb2, kb3, kb4, kb5⟩ := h
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  have hscr : b + 200 + scrL setE < 2 ^ Zj := by have := setE_ops; unfold scrL; omega
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := evPL_spec b 6 (b + 4) (b + 200) (aS n p) (ZG n p) Zj rfl (by omega) (by omega)
    hZ2 setE (b + 100) (by simp [setE]) (by simp [setE]) (by simp [setE]) (setE_lt n p) hscr s
    ⟨fun i hi => by
      rcases i with _ | _ | _ | _ | _ | _ | i
      · simpa [aS] using kb
      · simpa [aS] using kb1
      · simpa [aS] using kb2
      · simpa [aS] using kb3
      · simpa [aS] using kb4
      · simpa [aS] using kb5
      · exact absurd hi (by simp [aS]),
     kb4⟩
  set s3 := ((lvInit b).run s).val with hs3
  have hset (i : ℕ) (hi : i < 15) : s3.reg (b + 100 + i) =
      (([n, p, Prm.J n, 0, Prm.d₀ n, Prm.J n - 1, 0, 0, 0, 0, 0, 2 ^ n, 2 ^ n, 0, 0] : List ℕ).getD i 0 : ℤ) := by
    rw [hs3, lvInit, v1 i (by simpa [setE] using hi), setE_val]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i hi => ?_, v3, v4, vc⟩
  · simpa using hset 0 (by omega)
  · simpa using hset 1 (by omega)
  · simpa using hset 2 (by omega)
  · simpa using hset 3 (by omega)
  · simpa using hset 4 (by omega)
  · simpa using hset 10 (by omega)
  · rw [hs3, lvInit, v2 _ (Or.inl (by omega)) (Or.inl (by omega)), kb4]
  · simpa using hset 5 (by omega)
  · rw [hset 11 (by omega)]; rfl
  · rw [hset 12 (by omega)]; rfl
  · simpa using hset 14 (by omega)
  · rw [hs3, lvInit, v2 i (by simp [setE]; omega) (by omega)]

end W12p

end IBC

end LinearQuerySynthesis

