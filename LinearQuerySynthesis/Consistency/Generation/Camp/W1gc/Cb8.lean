import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA1
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Cb7

set_option autoImplicit false

/-! Supporting definitions and lemmas (`KeptB`, `fT_lt`, `bodyT_spec`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

/-- The registers a body keeps. -/
def KeptB (B j : ℕ) : Prop := j < B + 12 ∨ (B + 13 < j ∧ j < B + 24) ∨ (B + 31 < j ∧ j < B + 128)

theorem fT_lt (n p : ℕ) (tk : TK) (htk : TKok tk) (k : ℕ) (hk : k < Prm.J n) :
    (fT n p tk k).natAbs < 2 ^ ZT n p := by
  have hZ2 := two_le_ZT n p
  have hlt : ∀ e, (e ∈ cbE ∨ e ∈ czE) → e.eval (asL n p k) < 2 ^ ZT n p := fun e he => by
    rcases he with he | he
    · exact AE.lt_of_Lt hZ2 _ (cbE_lt n p k hk e he)
    · exact AE.lt_of_Lt hZ2 _ (czE_lt n p k hk e he)
  cases tk with
  | nat e => exact natAbs_cast_lt (hlt e htk)
  | dec e =>
    have h := hlt e htk
    show ((e.eval (asL n p k) : ℤ) - 1).natAbs < _
    have h1 : 1 < 2 ^ ZT n p := Nat.one_lt_two_pow_iff.2 (by omega)
    omega
  | cst m => exact cv_lt n p m htk.1 htk.2

set_option maxHeartbeats 1000000 in
/-- **One body of a level table.** -/
theorem bodyT_spec (B a Y n p k : ℕ) (tk : TK) (htk : TKok tk) (hY : B + 128 + ScC < 2 ^ Y)
    (ha : a + 8 < 2 ^ Y) (hk : k < Prm.J n) (u : St) (hb : LvBase B a n p u) (h12 : u.reg (B + 12) = (k : ℤ)) :
    (LvBase B a n p ((bodyT B a tk).run u).val ∧ ((bodyT B a tk).run u).val.reg (B + 12) = (k : ℤ) ∧
      ((bodyT B a tk).run u).val.reg (B + 13) = fT n p tk k ∧ ((bodyT B a tk).run u).val.arr = u.arr ∧
      (∀ j, KeptB B j → ((bodyT B a tk).run u).val.reg j = u.reg j) ∧ ((bodyT B a tk).run u).val.out = u.out) ∧
      ((bodyT B a tk).run u).cost ≤ cBody n p Y := by
  set Z := ZT n p with hZdef
  have hZe : Z = 1048576 * (n + p + 1) + 2 := by rw [hZdef]; unfold ZT; simp only [pow_one]
  set Yw := Y + Z with hYw
  have hYle : ∀ x, x < 2 ^ Y → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hR : ∀ j, j ≤ 128 + ScC → B + j < 2 ^ Yw := fun j hj => hYle _ (by omega)
  have hZpow : Z < 2 ^ Z := Nat.lt_two_pow_self
  obtain ⟨harr, h20, h21, h22, h23, h32, h33, h73, hcv⟩ := hb
  have hbase : ∀ t : St, t.arr = u.arr → (∀ j, KeptB B j → t.reg j = u.reg j) → LvBase B a n p t := fun t ha' hr => by
    refine ⟨fun i hi m h1 h2 => by rw [ha']; exact harr i hi m h1 h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun m h1 h2 => ?_⟩
    · rw [hr _ (by unfold KeptB; omega), h20]
    · rw [hr _ (by unfold KeptB; omega), h21]
    · rw [hr _ (by unfold KeptB; omega), h22]
    · rw [hr _ (by unfold KeptB; omega), h23]
    · rw [hr _ (by unfold KeptB; omega), h32]
    · rw [hr _ (by unfold KeptB; omega), h33]
    · rw [hr _ (by unfold KeptB; omega), h73]
    · rw [hr _ (by unfold KeptB; omega), hcv m h1 h2]
  have hEV : ∀ e, (e ∈ cbE ∨ e ∈ czE) → 8 * (e.ops + 1) * AE.opC Z * cB Y ≤ EVt n p Y := fun e he => by
    have hops : e.ops ≤ AE.opsL cbE + AE.opsL czE := by
      rcases he with he | he
      · exact (_root_.LinearQuerySynthesis.IBC.W12m.ops_le_opsL he).trans (by omega)
      · exact (_root_.LinearQuerySynthesis.IBC.W12m.ops_le_opsL he).trans (by omega)
    unfold EVt; rw [← hZdef]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have hscr : ∀ e, (e ∈ cbE ∨ e ∈ czE) → scr e ≤ ScC := fun e he => by
    rcases he with he | he
    · have := scr_le_of_mem he; unfold ScC; omega
    · have := scr_le_of_mem he; unfold ScC; omega
  have hLt : ∀ e, (e ∈ cbE ∨ e ∈ czE) → e.Lt (asL n p k) Z := fun e he => by
    rcases he with he | he
    · exact cbE_lt n p k hk e he
    · exact czE_lt n p k hk e he
  -- the evaluation after the load, shared by the two expression kinds
  have evalStep : ∀ e, (e ∈ cbE ∨ e ∈ czE) →
      (let t := ((loadP B a).run u).val
       ((evP (B + 20) 13 (B + 33) (B + 128) (B + 13) e).run t).val.reg (B + 13) = ((e.eval (asL n p k) : ℕ) : ℤ) ∧
        (∀ j, KeptB B j → ((evP (B + 20) 13 (B + 33) (B + 128) (B + 13) e).run t).val.reg j = u.reg j) ∧
        ((evP (B + 20) 13 (B + 33) (B + 128) (B + 13) e).run t).val.reg (B + 12) = (k : ℤ) ∧
        ((evP (B + 20) 13 (B + 33) (B + 128) (B + 13) e).run t).val.arr = u.arr ∧
        ((evP (B + 20) 13 (B + 33) (B + 128) (B + 13) e).run t).val.out = u.out ∧
        ((loadP B a).run u).cost + ((evP (B + 20) 13 (B + 33) (B + 128) (B + 13) e).run t).cost ≤
          2 * (Yw + Z + 1) + 7 * (5 * (Yw + Z + 1)) + (3 * (Yw + Z + 1) + cB Z) + EVt n p Y) := by
    intro e he
    obtain ⟨⟨l1, l2, l3, l4⟩, lc⟩ := loadP_spec B a Y n p k hY ha hk u
      ⟨harr, h20, h21, h22, h23, h32, h33, h73, hcv⟩ h12
    obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := evP_spec (B + 20) 13 (B + 33) (B + 128) (B + 13) e (asL n p k) Z Y rfl
      (by omega) (by omega) (two_le_ZT n p) (hLt e he) (by omega) (by have := hscr e he; omega) _ l1
    refine ⟨v1, fun j hj => ?_, ?_, by rw [v3, l3], by rw [v4, l4], ?_⟩
    · unfold KeptB at hj
      rw [v2 j (by omega) (Or.inl (by omega)), l2 j (by omega)]
    · rw [v2 _ (by omega) (Or.inl (by omega)), l2 _ (by omega), h12]
    · have := hEV e he
      rw [← hZdef, ← hYw] at lc
      omega
  cases tk with
  | nat e =>
    obtain ⟨v1, v2, v3, v4, v5, vc⟩ := evalStep e htk
    have hv : ((bodyT B a (.nat e)).run u).val =
        ((evP (B + 20) 13 (B + 33) (B + 128) (B + 13) e).run ((loadP B a).run u).val).val := run_seq_val _ _ _
    have hc : ((bodyT B a (.nat e)).run u).cost = ((loadP B a).run u).cost +
        ((evP (B + 20) 13 (B + 33) (B + 128) (B + 13) e).run ((loadP B a).run u).val).cost := run_seq_cost _ _ _
    rw [hv, hc]
    refine ⟨⟨hbase _ v4 v2, v3, v1, v4, v2, v5⟩, vc.trans ?_⟩
    unfold cBody; rw [← hZdef, ← hYw]; omega
  | dec e =>
    obtain ⟨v1, v2, v3, v4, v5, vc⟩ := evalStep e htk
    generalize ht : ((evP (B + 20) 13 (B + 33) (B + 128) (B + 13) e).run ((loadP B a).run u).val).val = t
      at v1 v2 v3 v4 v5
    have hev : AE.eval (asL n p k) e < 2 ^ Z := AE.lt_of_Lt (two_le_ZT n p) _ (hLt e htk)
    obtain ⟨s1, sc⟩ := _root_.LinearQuerySynthesis.IBC.W12m.opR_spec .sub (B + 13) (.reg (B + 13)) (.imm 1) t (Y := Yw) (D := Z) (hR 13 (by omega))
      ⟨hR 13 (by omega), by rw [v1]; exact natAbs_cast_lt hev⟩
      (by show (1 : ℤ).natAbs < _; simp; omega)
      (by show (t.reg (B + 13) - 1).natAbs < _; rw [v1]
          have h1 : 1 < 2 ^ Z := Nat.one_lt_two_pow_iff.2 (by omega)
          omega)
    have hv : ((bodyT B a (.dec e)).run u).val = t.setReg (B + 13) (Op.app .sub (Arg.val t (.reg (B + 13)))
        (Arg.val t (.imm 1))) := by
      show ((Prog.seq (evP (B + 20) 13 (B + 33) (B + 128) (B + 13) e)
        (.ins (.op .sub (.reg (B + 13)) (.reg (B + 13)) (.imm 1)))).run ((loadP B a).run u).val).val = _
      rw [run_seq_val, ht, s1]
    have hc : ((bodyT B a (.dec e)).run u).cost = ((loadP B a).run u).cost +
        (((evP (B + 20) 13 (B + 33) (B + 128) (B + 13) e).run ((loadP B a).run u).val).cost +
          ((Prog.ins (.op .sub (.reg (B + 13)) (.reg (B + 13)) (.imm 1))).run t).cost) := by
      show ((loadP B a).run u).cost + ((Prog.seq (evP (B + 20) 13 (B + 33) (B + 128) (B + 13) e)
        (.ins (.op .sub (.reg (B + 13)) (.reg (B + 13)) (.imm 1)))).run ((loadP B a).run u).val).cost = _
      rw [run_seq_cost, ht]
    rw [hv, hc]
    refine ⟨⟨hbase _ (by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, v4]) (fun j hj => ?_), by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), v3], ?_,
      by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, v4], fun j hj => ?_, by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, v5]⟩, ?_⟩
    · unfold KeptB at hj; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), v2 j (by unfold KeptB; omega)]
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; show t.reg (B + 13) - 1 = _; rw [v1]; rfl
    · unfold KeptB at hj; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), v2 j (by unfold KeptB; omega)]
    · unfold cBody; rw [← hZdef, ← hYw]; omega
  | cst m =>
    obtain ⟨hm1, hm2⟩ := htk
    obtain ⟨e1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (B + 13) (B + m) Yw Z (hR 13 (by omega)) (hR m (by omega)) u
      (by rw [hcv m hm1 hm2]; exact cv_lt n p m hm1 hm2)
    have hv : ((bodyT B a (.cst m)).run u).val = u.setReg (B + 13) (u.reg (B + m)) := e1
    rw [hv]
    refine ⟨⟨hbase _ rfl (fun j hj => ?_), by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h12], ?_, rfl, fun j hj => ?_, rfl⟩,
      c1.trans ?_⟩
    · unfold KeptB at hj; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, hcv m hm1 hm2]; rfl
    · unfold KeptB at hj; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]
    · unfold cBody; rw [← hZdef, ← hYw]; omega

end W1gc

end IBC

end LinearQuerySynthesis

