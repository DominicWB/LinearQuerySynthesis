import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.RowA

set_option autoImplicit false

/-! # The rounds of a level (`rdL_ht`) and the work of a level of the row stage (`uR_step`) -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

def rdLCost (n p Zj : ℕ) : ℕ :=
  3 * (2 * (Zj + (DL n p + 2) + 1)) +
    (2 * (Zj + (DL n p + 2)) + 2 + (Prm.L n p + 1) * (cB (Zj + (DL n p + 2)) + rdCost n p Zj (DL n p + 2)))

theorem L_lt_DL (n p : ℕ) : Prm.L n p + 1 < 2 ^ (DL n p + 2) := by
  have h1 := L_le_N n p
  have h2 : Prm.L n p + 1 ≤ ZG n p := by rw [ZG_eq]; omega
  have h3 := ZG_lt n p
  have h4 : 2 ^ ZG n p ≤ 2 ^ (DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by show ZG n p ≤ ZG n p + n + 10 + 2; omega)
  omega

set_option maxHeartbeats 2000000 in
/-- **The rounds of level `i`.** -/
theorem rdL_ht (b Zj n p i S0 : ℕ) (hbZ : b + 20000 < 2 ^ Zj) (t : St)
    (h107 : t.reg (b + 107) = (AddrC.sL n i : ℤ)) (h160 : t.reg (b + 160) = (Prm.L n p : ℤ))
    (h161 : t.reg (b + 161) = (fieldDeg n : ℤ)) (h162 : t.reg (b + 162) = ((Prm.L n p + 1 : ℕ) : ℤ))
    (h163 : t.reg (b + 163) = (Zr n p : ℤ)) (h141 : t.reg (b + 141) = (S0 : ℤ))
    (hS : S0 + rsum n p i (Prm.L n p + 1) < 2 ^ (DL n p + 2)) (hsN : AddrC.sL n i ≤ 2 ^ n) :
    ((rdL b).run t).val.reg (b + 141) = ((S0 + (AddrR.dP n p 0 i).oRd (Prm.L n p + 1) : ℕ) : ℤ) ∧
      (∀ r, r ≠ b + 141 → r ≠ b + 170 → r ≠ b + 171 → r ≠ b + 172 → r ≠ b + 176 → r < b + 300 →
        ((rdL b).run t).val.reg r = t.reg r) ∧
      ((rdL b).run t).val.arr = t.arr ∧ ((rdL b).run t).val.out = t.out ∧ ((rdL b).run t).cost ≤ rdLCost n p Zj := by
  have hL := L_lt_DL n p
  have hDD : 2 ^ DL n p ≤ 2 ^ (DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have D1 := (DL_facts n p).1
  have hm : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega
  have hnD : n + 1 < 2 ^ (DL n p + 2) := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num)
    (by show n + 1 ≤ ZG n p + n + 10 + 2; omega))
  have hZr : b + 300 + scr eRdF < 2 ^ Zj := by have := eRdF_ok.2.2; unfold scr; omega
  obtain ⟨e1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (b + 170) (b + 107) Zj (DL n p + 2) (by omega) (by omega) t
    (by rw [h107]; exact W1gc.natAbs_cast_lt (by omega))
  set t1 := t.setReg (b + 170) (t.reg (b + 107)) with ht1
  obtain ⟨e2, c2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (b + 171) (b + 161) Zj (DL n p + 2) (by omega) (by omega) t1
    (by rw [ht1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h161]; exact W1gc.natAbs_cast_lt (by omega))
  set t2 := t1.setReg (b + 171) (t1.reg (b + 161)) with ht2
  obtain ⟨e3, c3⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (b + 172) (b + 160) Zj (DL n p + 2) (by omega) (by omega) t2
    (by rw [ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h160]
        exact W1gc.natAbs_cast_lt (by omega))
  set t3 := t2.setReg (b + 172) (t2.reg (b + 160)) with ht3
  have q3 (r : ℕ) (h1 : r ≠ b + 170) (h2 : r ≠ b + 171) (h3 : r ≠ b + 172) : t3.reg r = t.reg r := by
    rw [ht3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h3, ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h2, ht1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h1]
  have hZw : 2 ^ Zj ≤ 2 ^ (Zj + (DL n p + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDw : 2 ^ (DL n p + 2) ≤ 2 ^ (Zj + (DL n p + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨g1, g2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rep_spec (b + 162) (rdB b) (Prm.L n p + 1) (Zj + (DL n p + 2)) (rdCost n p Zj (DL n p + 2))
    (RdInv b n p i S0 t3) (by omega) (by omega) (by omega)
    (rdB_step b Zj (DL n p + 2) n p i S0 hbZ t3 hS (by omega) (by omega)
      (by rw [ht3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht1,
        _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, h107])
      (by rw [ht3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, ht1,
        _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h161])
      (by rw [q3 _ (by omega) (by omega) (by omega), h163]) hsN hZr)
    t3 ⟨fun _ _ _ _ _ => rfl, rfl, rfl, by rw [ht3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht1,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h160]; simp, by rw [q3 _ (by omega) (by omega) (by omega), h141]; simp [rsum]⟩
    (by rw [q3 _ (by omega) (by omega) (by omega), h162])
  obtain ⟨l1, l2, l3, -, l5⟩ := g1
  have hval : ((rdL b).run t).val = ((Prog.rep (.reg (b + 162)) (rdB b)).run t3).val := by
    rw [rdL, run_seq_val, e1, run_seq_val, e2, run_seq_val, e3]
  have hcost : ((rdL b).run t).cost = ((Prog.ins (.mov (.reg (b + 170)) (.reg (b + 107)))).run t).cost +
      (((Prog.ins (.mov (.reg (b + 171)) (.reg (b + 161)))).run t1).cost +
      (((Prog.ins (.mov (.reg (b + 172)) (.reg (b + 160)))).run t2).cost +
        ((Prog.rep (.reg (b + 162)) (rdB b)).run t3).cost)) := by
    rw [rdL, run_seq_cost, e1, run_seq_cost, e2, run_seq_cost, e3]
  rw [hval]
  refine ⟨by rw [l5, oRd_eq], fun r h1 h2 h3 h4 h5 h6 => by rw [l1 r h1 h4 h5 h6, q3 r h2 h3 h4],
    by rw [l2, ht3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr],
    by rw [l3, ht3, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out], ?_⟩
  rw [hcost]; unfold rdLCost; omega

end W12p

end IBC

end LinearQuerySynthesis

