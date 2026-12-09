import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA1
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.WTb2

set_option autoImplicit false

/-!
**`wt2_spec`**: from the atoms (`wt1_spec`) and the arrays `g, …, g + 12` zero, `wt2 PR g B` leaves the
numbers, the two root integers and the six integer tables of `WTermT.envWTb n p (RS.rCh n p)` in the arrays
`g, g + 1, g + 2, g + 4, g + 6, g + 12` (the tables `3, 4`, of the empty root lists at `bF = 1`, stay zero),
the natural tables `g + 3`, `g + 5` zero again, every other array, the registers below `B` and the tape kept,
within the explicit time `cw2 n p Y KR`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

theorem wtE_ops0 : AE.opsL wtE = 5723 := by decide

/-- The charge of one auxiliary evaluation. -/
def EV (n p Y : ℕ) : ℕ := 8 * (AE.opsL wxE + 1) * AE.opC (ZT n p) * cB Y

theorem wtE_vals_lt (n p i : ℕ) : (wtE.map (AE.eval (asT n p))).getD i 0 < 2 ^ ZT n p := by
  by_cases hi : i < wtE.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
    exact AE.lt_of_Lt (two_le_ZT n p) _ (wtE_lt n p _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega)]; exact Nat.two_pow_pos _

theorem prmsTW_length (n p r : ℕ) : (WTermT.prmsT n p r ++ WTermT.prmsW n p r).length = 70 := by
  have := congrArg List.length (wtE_val n p r)
  rw [List.length_map] at this
  rw [← this]; rfl

/-- **One auxiliary evaluation** into a register `d ≥ B + 7`. -/
theorem evStep (B Y n p d j : ℕ) (hj : j < 11) (hd : B + 7 ≤ d) (hdY : d < 2 ^ Y)
    (hW : B + 128 + ScT < 2 ^ Y) (t : St) (hA : AtomsAt t B (asT n p) (B + 6) (ZT n p)) :
    ((evP B 6 (B + 6) (B + 128) d (wx j)).run t).val.reg d = (((wx j).eval (asT n p) : ℕ) : ℤ) ∧
      (∀ i, i ≠ d → i < B + 128 → ((evP B 6 (B + 6) (B + 128) d (wx j)).run t).val.reg i = t.reg i) ∧
      ((evP B 6 (B + 6) (B + 128) d (wx j)).run t).val.arr = t.arr ∧
      ((evP B 6 (B + 6) (B + 128) d (wx j)).run t).val.out = t.out ∧
      AtomsAt ((evP B 6 (B + 6) (B + 128) d (wx j)).run t).val B (asT n p) (B + 6) (ZT n p) ∧
      ((evP B 6 (B + 6) (B + 128) d (wx j)).run t).cost ≤ EV n p Y := by
  have hs := scr_wx hj
  obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := evP_spec B 6 (B + 6) (B + 128) d (wx j) (asT n p) (ZT n p) Y
    (asT_length n p) (by omega) (by omega) (two_le_ZT n p) (wx_lt n p hj) hdY (by omega) t hA
  have hk : ∀ i, i ≠ d → i < B + 128 → ((evP B 6 (B + 6) (B + 128) d (wx j)).run t).val.reg i = t.reg i :=
    fun i h1 h2 => a2 i h1 (Or.inl h2)
  refine ⟨a1, hk, a3, a4, _root_.LinearQuerySynthesis.IBC.W12m.atoms_keep (asT_length n p) hA (fun i hi => hk i (by omega) (by omega)), a5.trans ?_⟩
  have := _root_.LinearQuerySynthesis.IBC.W12m.ops_le_opsL (wx_mem hj)
  unfold EV
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

section Spec

variable (n p : ℕ)

/-- The length of the first power table. -/
abbrev m0T : ℕ :=
  max (GtC.Ks (WireT.T n p (RS.rCh n p)).qQ (WireT.T n p (RS.rCh n p)).bF) (AngC.nS (WireT.T n p (RS.rCh n p)).bB)

/-- **The time of phases 2–4.** -/
def cw2 (Y KR : ℕ) : ℕ :=
  8 * (AE.opsL wtE + wtE.length) * AE.opC (ZT n p) * cB Y + 70 * (7 * (Y + ZT n p + ZT n p + 1)) +
    8 * EV n p Y +
    KR * ((Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p) + 1) ^ 3 *
      (Nat.log 2 (Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p) + 1) + 1)) * cB Y +
    24 * ((Y + ZT n p) + ZT n p + 1) +
    2 * (2 * ((Y + ZT n p) + (Y + ZT n p) + 1) + 2 * (Y + ZT n p) + 2 +
      (Prm.bB n p - 1) * (cB (Y + ZT n p) + (10 * ((Y + ZT n p) + (Y + ZT n p) + 1) + cB (Y + ZT n p)))) +
    (4 * ((Y + ZT n p) + ZT n p + 1) + 2 * (Y + ZT n p) + 2 +
      m0T n p * (cB (Y + ZT n p) + (12 * ((Y + ZT n p) + ZT n p + 1) + 2 * cB (ZT n p)))) +
    KR * ((Prm.bB n p + (WireT.T n p (RS.rCh n p)).prec + 1) ^ 3 *
      (Nat.log 2 (Prm.bB n p + (WireT.T n p (RS.rCh n p)).prec + 1) + 1)) * cB Y +
    (4 * ((Y + ZT n p) + ZT n p + 1) + 2 * (Y + ZT n p) + 2 +
      (WTermT.bdT n p (RS.rCh n p) + 1) *
        (cB (Y + ZT n p) + (12 * ((Y + ZT n p) + ZT n p + 1) + 2 * cB (ZT n p))))

end Spec

set_option maxHeartbeats 2000000 in
/-- **Phases 2–4 meet their specification.** -/
theorem wt2_spec (PR : ℕ → ℕ → ℕ → Prog) (KR : ℕ) (hPR : RootTabWS PR KR) (g B Y n p : ℕ) (hB : 8 ≤ B)
    (hY : B + 2 * g + 128 + ScT < 2 ^ Y) (s : St) (hA : AtomsAt s B (asT n p) (B + 6) (ZT n p))
    (h0 : ∀ A, g ≤ A → A ≤ g + 12 → ∀ i, s.arr A i = 0) :
    ((∀ i, ((wt2 PR g B).run s).val.arr g i =
        (((WTermT.prmsT n p (RS.rCh n p) ++ WTermT.prmsW n p (RS.rCh n p)).getD i 0 : ℕ) : ℤ)) ∧
      (∀ i, ((wt2 PR g B).run s).val.arr (g + 1) i =
        [WireT.wrR n p (RS.rCh n p), WireT.wiR n p (RS.rCh n p)].getD i 0) ∧
      (∀ i, ((wt2 PR g B).run s).val.arr (g + 2) i = (AsmT.powL (m0T n p)).getD i 0) ∧
      (∀ i, ((wt2 PR g B).run s).val.arr (g + 3) i = 0) ∧
      (∀ i, ((wt2 PR g B).run s).val.arr (g + 4) i =
        (AsmT.rreL (WireT.T n p (RS.rCh n p)).prec (Prm.bB n p)).getD i 0) ∧
      (∀ i, ((wt2 PR g B).run s).val.arr (g + 5) i = 0) ∧
      (∀ i, ((wt2 PR g B).run s).val.arr (g + 6) i =
        (AsmT.rimL (WireT.T n p (RS.rCh n p)).prec (Prm.bB n p)).getD i 0) ∧
      (∀ i, ((wt2 PR g B).run s).val.arr (g + 12) i =
        (AsmT.powL (WTermT.bdT n p (RS.rCh n p) + 1)).getD i 0) ∧
      (∀ A, A ≠ g → A ≠ g + 1 → A ≠ g + 2 → A ≠ g + 3 → A ≠ g + 4 → A ≠ g + 5 → A ≠ g + 6 → A ≠ g + 12 →
        ((wt2 PR g B).run s).val.arr A = s.arr A) ∧
      (∀ j < B, ((wt2 PR g B).run s).val.reg j = s.reg j) ∧ ((wt2 PR g B).run s).val.out = s.out) ∧
      ((wt2 PR g B).run s).cost ≤ cw2 n p Y KR := by
  rw [show wt2 PR g B = Prog.seqs [
      evPL B 6 (B + 6) (B + 128) (B + 48) wtE,
      wrRegs g (B + 12) (B + 48) 70,
      evP B 6 (B + 6) (B + 128) (B + 32) (wx 0),
      evP B 6 (B + 6) (B + 128) (B + 33) (wx 1),
      PR (B + 32) (g + 3) (g + 5),
      evP B 6 (B + 6) (B + 128) (B + 12) (wx 2),
      .ins (.mov (.reg (B + 15)) (.idx (g + 3) (B + 12))),
      .ins (.mov (.reg (B + 16)) (.idx (g + 5) (B + 12))),
      .ins (.mov (.reg (B + 12)) (.imm 0)),
      .ins (.mov (.idx (g + 1) (B + 12)) (.reg (B + 15))),
      .ins (.mov (.reg (B + 12)) (.imm 1)),
      .ins (.mov (.idx (g + 1) (B + 12)) (.reg (B + 16))),
      evP B 6 (B + 6) (B + 128) (B + 14) (wx 3),
      clrW (g + 3) (B + 12) (B + 14),
      clrW (g + 5) (B + 12) (B + 14),
      evP B 6 (B + 6) (B + 128) (B + 14) (wx 4),
      powW (g + 2) (B + 12) (B + 13) (B + 14),
      evP B 6 (B + 6) (B + 128) (B + 32) (wx 5),
      evP B 6 (B + 6) (B + 128) (B + 33) (wx 1),
      PR (B + 32) (g + 4) (g + 6),
      evP B 6 (B + 6) (B + 128) (B + 14) (wx 6),
      powW (g + 12) (B + 12) (B + 13) (B + 14)] from rfl]
  obtain ⟨hbP, hprec, hm0, hbd⟩ := wt_bounds n p
  set Z := ZT n p with hZdef
  have hZ2 : 2 ≤ Z := two_le_ZT n p
  have hZe : Z = 1048576 * (n + p + 1) + 2 := by rw [hZdef]; unfold ZT; simp only [pow_one]
  set Yw := Y + Z with hYw
  have hYle : ∀ x, x < 2 ^ Y → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hZle : ∀ x, x < 2 ^ Z → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hR : ∀ k, k ≤ 2 * g + 128 + ScT → B + k < 2 ^ Y := fun k hk => by omega
  have hRw : ∀ k, k ≤ 2 * g + 128 + ScT → B + k < 2 ^ Yw := fun k hk => hYle _ (hR k hk)
  have hG : ∀ k, k ≤ 12 → g + k < 2 ^ Yw := fun k hk => hYle _ (by omega)
  have hW : B + 128 + ScT < 2 ^ Y := by omega
  have h3 := bB_ge n p
  have hZpow : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hYw1 : 1 ≤ Yw := by omega
  -- step 1: the 70 numbers
  obtain ⟨⟨f1a, f1b, f1c, f1d⟩, c1⟩ := evPL_spec B 6 (B + 6) (B + 128) (asT n p) Z Y (asT_length n p) (by omega)
    (by omega) hZ2 wtE (B + 48) (by rw [wtE_length]; omega) (Or.inr (by omega)) (Or.inl (by omega))
    (wtE_lt n p) (by have := scrL_wtE; omega) s hA
  generalize ht1 : ((evPL B 6 (B + 6) (B + 128) (B + 48) wtE).run s).val = t1 at f1a f1b f1c f1d
  have l1 : ∀ j < B + 7, t1.reg j = s.reg j := fun j hj => f1b j (Or.inl (by omega)) (Or.inl (by omega))
  -- step 2: array g
  obtain ⟨w1, w2, w3, w4, w5, c2⟩ := wrRegs_spec g (B + 12) (B + 48) Yw Z (hG 0 (by omega)) (hRw 12 (by omega))
    70 t1 (fun i _ => by omega) (le_of_lt (hRw 118 (by omega))) (by have : 70 < 2 ^ Z := lt_of_le_of_lt (by omega) hZpow; omega)
    (le_of_lt (lt_of_le_of_lt (show 70 ≤ B + 118 by omega) (hRw 118 (by omega))))
    (fun i hi => by rw [f1a i (by rw [wtE_length]; exact hi)]; exact natAbs_cast_lt (wtE_vals_lt n p i))
  generalize ht2 : ((wrRegs g (B + 12) (B + 48) 70).run t1).val = t2 at w1 w2 w3 w4 w5
  have eg : ∀ i, t2.arr g i = (((WTermT.prmsT n p (RS.rCh n p) ++ WTermT.prmsW n p (RS.rCh n p)).getD i 0 : ℕ) : ℤ) := by
    intro i
    by_cases hi : i < 70
    · rw [w1 i hi, f1a i (by rw [wtE_length]; exact hi), wtE_eval]
    · rw [w2 i (by omega), f1c, h0 g le_rfl (by omega) i,
        List.getD_eq_default _ _ (by rw [prmsTW_length]; omega)]; rfl
  have a2 : ∀ A, A ≠ g → t2.arr A = s.arr A := fun A h => by rw [w3 A h, f1c]
  have l2 : ∀ j < B + 7, t2.reg j = s.reg j := fun j hj => by rw [w4 j (by omega), l1 j hj]
  have o2 : t2.out = s.out := by rw [w5, f1d]
  have A2 : AtomsAt t2 B (asT n p) (B + 6) Z := _root_.LinearQuerySynthesis.IBC.W12m.atoms_keep (asT_length n p) hA l2
  -- steps 3, 4: bP, bB
  obtain ⟨v3a, v3b, v3c, v3d, A3, c3⟩ := evStep B Y n p (B + 32) 0 (by norm_num) (by omega) (hR 32 (by omega)) hW t2 A2
  generalize ht3 : ((evP B 6 (B + 6) (B + 128) (B + 32) (wx 0)).run t2).val = t3 at v3a v3b v3c v3d A3
  obtain ⟨v4a, v4b, v4c, v4d, A4, c4⟩ := evStep B Y n p (B + 33) 1 (by norm_num) (by omega) (hR 33 (by omega)) hW t3 A3
  generalize ht4 : ((evP B 6 (B + 6) (B + 128) (B + 33) (wx 1)).run t3).val = t4 at v4a v4b v4c v4d A4
  -- step 5: the root tables at precision bP
  have r4a : t4.reg (B + 32) = (CfB.bP (RS.rCh n p) (Prm.bB n p) : ℤ) := by
    rw [v4b _ (by omega) (by omega), v3a, wx0]
  have r4b : t4.reg (B + 32 + 1) = (Prm.bB n p : ℤ) := by rw [v4a, wx1]
  have z4 : ∀ A, g ≤ A → A ≤ g + 12 → A ≠ g → ∀ i, t4.arr A i = 0 := fun A h1 h2 h3 i => by
    rw [v4c, v3c, a2 A h3, h0 A h1 h2 i]
  obtain ⟨⟨p5a, p5b, p5c, p5d, p5e⟩, c5⟩ := hPR (B + 32) (g + 3) (g + 5) Y (by omega) (by omega)
    (CfB.bP (RS.rCh n p) (Prm.bB n p)) (Prm.bB n p) t4
    ⟨r4a, r4b, z4 (g + 3) (by omega) (by omega) (by omega), z4 (g + 5) (by omega) (by omega) (by omega)⟩
  generalize ht5 : ((PR (B + 32) (g + 3) (g + 5)).run t4).val = t5 at p5a p5b p5c p5d p5e
  have l5 : ∀ j < B + 7, t5.reg j = t4.reg j := fun j hj => p5c j (Or.inl (by omega))
  have A5 : AtomsAt t5 B (asT n p) (B + 6) Z := _root_.LinearQuerySynthesis.IBC.W12m.atoms_keep (asT_length n p) A4 l5
  -- step 6: the index bB - 3
  obtain ⟨v6a, v6b, v6c, v6d, A6, c6⟩ := evStep B Y n p (B + 12) 2 (by norm_num) (by omega) (hR 12 (by omega)) hW t5 A5
  generalize ht6 : ((evP B 6 (B + 6) (B + 128) (B + 12) (wx 2)).run t5).val = t6 at v6a v6b v6c v6d A6
  have r6 : t6.reg (B + 12) = ((Prm.bB n p - 3 : ℕ) : ℤ) := by rw [v6a, wx2]
  have hidx : Prm.bB n p - 3 < 2 ^ Yw := hZle _ (lt_of_le_of_lt (by omega) hZpow)
  obtain ⟨hwr, hwi⟩ := wrR_lt n p
  -- steps 7, 8: the two root integers
  have g7 : t6.arr (g + 3) (Prm.bB n p - 3) = WireT.wrR n p (RS.rCh n p) := by rw [v6c, p5a, wrR_eq]
  obtain ⟨e7, c7⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rdA_spec (B + 15) (g + 3) (B + 12) Yw Z (hRw 15 (by omega)) (hG 3 (by omega))
    (hRw 12 (by omega)) t6 (Prm.bB n p - 3) r6 hidx (by rw [g7]; exact hwr)
  set t7 := t6.setReg (B + 15) (t6.arr (g + 3) (Prm.bB n p - 3)) with ht7
  have g8 : t7.arr (g + 5) (Prm.bB n p - 3) = WireT.wiR n p (RS.rCh n p) := by
    rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, v6c, p5b, wiR_eq]
  obtain ⟨e8, c8⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rdA_spec (B + 16) (g + 5) (B + 12) Yw Z (hRw 16 (by omega)) (hG 5 (by omega))
    (hRw 12 (by omega)) t7 (Prm.bB n p - 3) (by rw [ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r6]) hidx
    (by rw [g8]; exact hwi)
  set t8 := t7.setReg (B + 16) (t7.arr (g + 5) (Prm.bB n p - 3)) with ht8
  -- steps 9 to 12: array g + 1
  obtain ⟨e9, c9⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec (B + 12) 0 Yw Z (hRw 12 (by omega)) (by simp) t8
  set t9 := t8.setReg (B + 12) 0 with ht9
  have r9 : t9.reg (B + 15) = WireT.wrR n p (RS.rCh n p) := by
    rw [ht9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, g7]
  obtain ⟨e10, c10⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec (g + 1) (B + 12) (B + 15) Yw Z (hG 1 (by omega)) (hRw 12 (by omega))
    (hRw 15 (by omega)) t9 0 (by rw [ht9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl) (by positivity) (by rw [r9]; exact hwr)
  set t10 := t9.setArr (g + 1) 0 (t9.reg (B + 15)) with ht10
  obtain ⟨e11, c11⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec (B + 12) 1 Yw Z (hRw 12 (by omega)) (by simpa using lt_of_le_of_lt (show 1 ≤ Z by omega) hZpow) t10
  set t11 := t10.setReg (B + 12) 1 with ht11
  have r11 : t11.reg (B + 16) = WireT.wiR n p (RS.rCh n p) := by
    rw [ht11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht10, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, ht9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht8,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, g8]
  obtain ⟨e12, c12⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec (g + 1) (B + 12) (B + 16) Yw Z (hG 1 (by omega)) (hRw 12 (by omega))
    (hRw 16 (by omega)) t11 1 (by rw [ht11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; rfl)
    (lt_of_lt_of_le (by norm_num) (Nat.one_lt_two_pow_iff.2 (by omega))) (by rw [r11]; exact hwi)
  set t12 := t11.setArr (g + 1) 1 (t11.reg (B + 16)) with ht12
  have l12 : ∀ j < B + 7, t12.reg j = t6.reg j := fun j hj => by
    rw [ht12, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, ht11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht10, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, ht9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega),
      ht8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]
  have A12 : AtomsAt t12 B (asT n p) (B + 6) Z := _root_.LinearQuerySynthesis.IBC.W12m.atoms_keep (asT_length n p) A6 l12
  have b10 : ∀ i, t10.arr (g + 1) i = if i = 0 then WireT.wrR n p (RS.rCh n p) else 0 := fun i => by
    rw [ht10, _root_.LinearQuerySynthesis.IBC.W12m.setArr_arr_self, r9]
    congr 1
    rw [ht9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, v6c, p5d _ (by omega) (by omega),
      z4 (g + 1) (by omega) (by omega) (by omega)]
  have eg1 : ∀ i, t12.arr (g + 1) i = [WireT.wrR n p (RS.rCh n p), WireT.wiR n p (RS.rCh n p)].getD i 0 := by
    intro i
    rw [ht12, _root_.LinearQuerySynthesis.IBC.W12m.setArr_arr_self, r11, ht11, setReg_arr, b10]
    rcases i with _ | _ | i <;> simp
  have a12 : ∀ A, A ≠ g + 1 → t12.arr A = t6.arr A := fun A h => by
    rw [ht12, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ h, ht11, setReg_arr, ht10, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ h, ht9, setReg_arr, ht8,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
  -- step 13: the count bB - 1; steps 14, 15: clear g + 3, g + 5
  obtain ⟨v13a, v13b, v13c, v13d, A13, c13⟩ := evStep B Y n p (B + 14) 3 (by norm_num) (by omega) (hR 14 (by omega)) hW t12 A12
  generalize ht13 : ((evP B 6 (B + 6) (B + 128) (B + 14) (wx 3)).run t12).val = t13 at v13a v13b v13c v13d A13
  have r13 : t13.reg (B + 14) = ((Prm.bB n p - 1 : ℕ) : ℤ) := by rw [v13a, wx3]
  have hlen1 : Prm.bB n p - 1 + 1 < 2 ^ Yw := hZle _ (lt_of_le_of_lt (by omega) hZpow)
  obtain ⟨k14a, k14b, k14c, k14d, c14⟩ := clrW_spec (g + 3) (B + 12) (B + 14) Yw (Prm.bB n p - 1) (by omega)
    (hG 3 (by omega)) (hRw 12 (by omega)) (hRw 14 (by omega)) hlen1 hYw1 t13 r13
  generalize ht14 : ((clrW (g + 3) (B + 12) (B + 14)).run t13).val = t14 at k14a k14b k14c k14d
  obtain ⟨k15a, k15b, k15c, k15d, c15⟩ := clrW_spec (g + 5) (B + 12) (B + 14) Yw (Prm.bB n p - 1) (by omega)
    (hG 5 (by omega)) (hRw 12 (by omega)) (hRw 14 (by omega)) hlen1 hYw1 t14 (by rw [k14c _ (by omega), r13])
  generalize ht15 : ((clrW (g + 5) (B + 12) (B + 14)).run t14).val = t15 at k15a k15b k15c k15d
  have l15 : ∀ j < B + 7, t15.reg j = t13.reg j := fun j hj => by rw [k15c j (by omega), k14c j (by omega)]
  have A15 : AtomsAt t15 B (asT n p) (B + 6) Z := _root_.LinearQuerySynthesis.IBC.W12m.atoms_keep (asT_length n p) A13 l15
  have eg3 : ∀ i, t15.arr (g + 3) i = 0 := fun i => by
    rw [k15b _ (by omega), k14a]
    by_cases hi : i < Prm.bB n p - 1
    · rw [itT hi]
    · rw [itF hi, v13c, a12 _ (by omega), v6c, p5a, rreL_len_zero _ _ _ (by omega)]
  have eg5 : ∀ i, t15.arr (g + 5) i = 0 := fun i => by
    rw [k15a]
    by_cases hi : i < Prm.bB n p - 1
    · rw [itT hi]
    · rw [itF hi, k14b _ (by omega), v13c, a12 _ (by omega), v6c, p5b, rimL_len_zero _ _ _ (by omega)]
  have a15 : ∀ A, A ≠ g + 1 → A ≠ g + 3 → A ≠ g + 5 → t15.arr A = t4.arr A := fun A h1 h3 h5 => by
    rw [k15b A h5, k14b A h3, v13c, a12 A h1, v6c, p5d A h3 h5]
  -- step 16: the length m₀; step 17: powers into g + 2
  obtain ⟨v16a, v16b, v16c, v16d, A16, c16⟩ := evStep B Y n p (B + 14) 4 (by norm_num) (by omega) (hR 14 (by omega)) hW t15 A15
  generalize ht16 : ((evP B 6 (B + 6) (B + 128) (B + 14) (wx 4)).run t15).val = t16 at v16a v16b v16c v16d A16
  obtain ⟨q17a, q17b, q17c, q17d, c17⟩ := powW_spec (g + 2) (B + 12) (B + 13) (B + 14) Yw Z (m0T n p)
    (by omega) (by omega) (by omega) (hG 2 (by omega)) (hRw 12 (by omega)) (hRw 13 (by omega)) (hRw 14 (by omega))
    (hZle _ (lt_of_lt_of_le hm0 hZpow.le)) hm0 hYw1 t16
    (fun i => by rw [v16c, a15 _ (by omega) (by omega) (by omega), z4 _ (by omega) (by omega) (by omega)])
    (by rw [v16a, wx4])
  generalize ht17 : ((powW (g + 2) (B + 12) (B + 13) (B + 14)).run t16).val = t17 at q17a q17b q17c q17d
  have A17 : AtomsAt t17 B (asT n p) (B + 6) Z :=
    _root_.LinearQuerySynthesis.IBC.W12m.atoms_keep (asT_length n p) A16 (fun j hj => q17c j (by omega) (by omega))
  -- steps 18, 19: prec, bB; step 20: the root tables at precision prec
  obtain ⟨v18a, v18b, v18c, v18d, A18, c18⟩ := evStep B Y n p (B + 32) 5 (by norm_num) (by omega) (hR 32 (by omega)) hW t17 A17
  generalize ht18 : ((evP B 6 (B + 6) (B + 128) (B + 32) (wx 5)).run t17).val = t18 at v18a v18b v18c v18d A18
  obtain ⟨v19a, v19b, v19c, v19d, A19, c19⟩ := evStep B Y n p (B + 33) 1 (by norm_num) (by omega) (hR 33 (by omega)) hW t18 A18
  generalize ht19 : ((evP B 6 (B + 6) (B + 128) (B + 33) (wx 1)).run t18).val = t19 at v19a v19b v19c v19d A19
  have a19 : ∀ A, A ≠ g + 1 → A ≠ g + 2 → A ≠ g + 3 → A ≠ g + 5 → t19.arr A = t4.arr A := fun A h1 h2 h3 h5 => by
    rw [v19c, v18c, q17b A h2, v16c, a15 A h1 h3 h5]
  obtain ⟨⟨p20a, p20b, p20c, p20d, p20e⟩, c20⟩ := hPR (B + 32) (g + 4) (g + 6) Y (by omega) (by omega)
    (WireT.T n p (RS.rCh n p)).prec (Prm.bB n p) t19
    ⟨by rw [v19b _ (by omega) (by omega), v18a, wx5], by rw [v19a, wx1],
      fun i => by rw [a19 _ (by omega) (by omega) (by omega) (by omega), z4 _ (by omega) (by omega) (by omega)],
      fun i => by rw [a19 _ (by omega) (by omega) (by omega) (by omega), z4 _ (by omega) (by omega) (by omega)]⟩
  generalize ht20 : ((PR (B + 32) (g + 4) (g + 6)).run t19).val = t20 at p20a p20b p20c p20d p20e
  have A20 : AtomsAt t20 B (asT n p) (B + 6) Z :=
    _root_.LinearQuerySynthesis.IBC.W12m.atoms_keep (asT_length n p) A19 (fun j hj => p20c j (Or.inl (by omega)))
  -- step 21: the length bdT + 1; step 22: powers into g + 12
  obtain ⟨v21a, v21b, v21c, v21d, A21, c21⟩ := evStep B Y n p (B + 14) 6 (by norm_num) (by omega) (hR 14 (by omega)) hW t20 A20
  generalize ht21 : ((evP B 6 (B + 6) (B + 128) (B + 14) (wx 6)).run t20).val = t21 at v21a v21b v21c v21d A21
  obtain ⟨q22a, q22b, q22c, q22d, c22⟩ := powW_spec (g + 12) (B + 12) (B + 13) (B + 14) Yw Z
    (WTermT.bdT n p (RS.rCh n p) + 1)
    (by omega) (by omega) (by omega) (hG 12 (by omega)) (hRw 12 (by omega)) (hRw 13 (by omega)) (hRw 14 (by omega))
    (hZle _ (lt_of_lt_of_le hbd hZpow.le)) hbd hYw1 t21
    (fun i => by rw [v21c, p20d _ (by omega) (by omega), a19 _ (by omega) (by omega) (by omega) (by omega),
      z4 _ (by omega) (by omega) (by omega)])
    (by rw [v21a, wx6])
  generalize ht22 : ((powW (g + 12) (B + 12) (B + 13) (B + 14)).run t21).val = t22 at q22a q22b q22c q22d
  -- the final arrays
  have fin22 : ∀ A, A ≠ g + 4 → A ≠ g + 6 → A ≠ g + 12 → t22.arr A = t19.arr A := fun A h4 h6 h12 => by
    rw [q22b A h12, v21c, p20d A h4 h6]
  have fin19 : ∀ A, A ≠ g + 2 → t19.arr A = t15.arr A := fun A h2 => by rw [v19c, v18c, q17b A h2, v16c]
  have fin15 : ∀ A, A ≠ g + 1 → A ≠ g + 3 → A ≠ g + 5 → t15.arr A = t2.arr A := fun A h1 h3 h5 => by
    rw [a15 A h1 h3 h5, v4c, v3c]
  -- the final registers and tape
  have lfin : ∀ j < B, t22.reg j = s.reg j := fun j hj => by
    rw [q22c j (by omega) (by omega), v21b j (by omega) (by omega), p20c j (Or.inl (by omega)),
      v19b j (by omega) (by omega), v18b j (by omega) (by omega), q17c j (by omega) (by omega),
      v16b j (by omega) (by omega), l15 j (by omega), v13b j (by omega) (by omega), l12 j (by omega),
      v6b j (by omega) (by omega), l5 j (by omega), v4b j (by omega) (by omega), v3b j (by omega) (by omega),
      l2 j (by omega)]
  have ofin : t22.out = s.out := by
    rw [q22d, v21d, p20e, v19d, v18d, q17d, v16d, k15d, k14d, v13d, ht12, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, ht11, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht10,
      _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, ht9, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht8, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht7, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, v6d, p5e, v4d, v3d, o2]
  let Qf : St → Prop := fun t =>
    (∀ i, t.arr g i = (((WTermT.prmsT n p (RS.rCh n p) ++ WTermT.prmsW n p (RS.rCh n p)).getD i 0 : ℕ) : ℤ)) ∧
      (∀ i, t.arr (g + 1) i = [WireT.wrR n p (RS.rCh n p), WireT.wiR n p (RS.rCh n p)].getD i 0) ∧
      (∀ i, t.arr (g + 2) i = (AsmT.powL (m0T n p)).getD i 0) ∧
      (∀ i, t.arr (g + 3) i = 0) ∧
      (∀ i, t.arr (g + 4) i = (AsmT.rreL (WireT.T n p (RS.rCh n p)).prec (Prm.bB n p)).getD i 0) ∧
      (∀ i, t.arr (g + 5) i = 0) ∧
      (∀ i, t.arr (g + 6) i = (AsmT.rimL (WireT.T n p (RS.rCh n p)).prec (Prm.bB n p)).getD i 0) ∧
      (∀ i, t.arr (g + 12) i = (AsmT.powL (WTermT.bdT n p (RS.rCh n p) + 1)).getD i 0) ∧
      (∀ A, A ≠ g → A ≠ g + 1 → A ≠ g + 2 → A ≠ g + 3 → A ≠ g + 4 → A ≠ g + 5 → A ≠ g + 6 → A ≠ g + 12 →
        t.arr A = s.arr A) ∧
      (∀ j < B, t.reg j = s.reg j) ∧ t.out = s.out
  have hfin : Qf t22 := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, q22a,
      fun A h0' h1 h2 h3 h4 h5 h6 h12 => ?_, lfin, ofin⟩
    · rw [fin22 g (by omega) (by omega) (by omega), fin19 g (by omega), fin15 g (by omega) (by omega) (by omega), eg]
    · rw [fin22 (g + 1) (by omega) (by omega) (by omega), fin19 (g + 1) (by omega), k15b _ (by omega),
        k14b _ (by omega), v13c, eg1]
    · rw [q22b _ (by omega), v21c, p20d _ (by omega) (by omega), v19c, v18c, q17a]
    · rw [fin22 (g + 3) (by omega) (by omega) (by omega), fin19 (g + 3) (by omega), eg3]
    · rw [q22b _ (by omega), v21c, p20a]
    · rw [fin22 (g + 5) (by omega) (by omega) (by omega), fin19 (g + 5) (by omega), eg5]
    · rw [q22b _ (by omega), v21c, p20b]
    · rw [fin22 A h4 h6 h12, fin19 A h2, fin15 A h1 h3 h5, a2 A h0']
  have key := _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht1 c1 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht2 c2 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht3 c3 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht4 c4 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht5 c5 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht6 c6 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e7 c7 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e8 c8 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e9 c9 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e10 c10 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e11 c11 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) e12 c12 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht13 c13 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht14 c14 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht15 c15 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht16 c16 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht17 c17 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht18 c18 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht19 c19 <|
    _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht20 c20 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht21 c21 <| _root_.LinearQuerySynthesis.IBC.W12m.chain (Q := Qf) ht22 c22 <| chain_nil (Q := Qf) hfin
  refine ⟨key.1, key.2.trans ?_⟩
  clear * - hYw hZdef
  unfold cw2
  rw [← hZdef, ← hYw, wtE_ops0, wtE_length]
  generalize EV n p Y = ev at *
  generalize AE.opC Z = oc at *
  omega

end W1gc

end IBC

end LinearQuerySynthesis

