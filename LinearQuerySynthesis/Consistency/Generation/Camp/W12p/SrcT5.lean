import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.SrcT4

set_option autoImplicit false

/-!
# Natural table `0` of `envSrcC` (level table `levL`): loop setup and `body_step` (`tab0` in `W12p/SrcT7.lean`)

First pass as for `tab1` (`S = Σ nB = n_C - iB 0`); between: `T := S`; second pass, top down: `T := T - nB j`
(`= iB j - iB 0`), then `nB j` cells from `T` on get the level `j` (an inner counted loop).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

def midL (b : ℕ) : Prog := .ins (.mov (.reg (b + 152)) (.reg (b + 151)))

def bodyL (A b : ℕ) : Prog :=
  .seq (.ins (.mov (.idx A (b + 153)) (.reg (b + 105)))) (.ins (.op .add (.reg (b + 153)) (.reg (b + 153)) (.imm 1)))

def u2L (A b : ℕ) : Prog :=
  .seq (.ins (.op .monus (.reg (b + 152)) (.reg (b + 152)) (.reg (b + 120))))
    (.seq (.ins (.mov (.reg (b + 153)) (.reg (b + 152)))) (.rep (.reg (b + 120)) (bodyL A b)))

def lvP (A b : ℕ) : Prog := lvRun2P b (preE eIB0 b) [eNB] (u1 b) (midL b) [eNB] (u2L A b)

/-- `iB 0`, `n_C`, the level table. -/
abbrev c0 (n p : ℕ) : ℕ := WireC.iB n p (RS.rCh n p) 0
abbrev nCC (n p : ℕ) : ℕ := WireC.nC n p (RS.rCh n p)
abbrev lev (n p : ℕ) : List ℕ := W1kSrcC.levL n p (Prm.J n)

/-- After `k` levels of the second pass. -/
def LVInv (A b n p : ℕ) (s0 : St) (k : ℕ) (s : St) : Prop :=
  (∀ j < b, s.reg j = s0.reg j) ∧ s.out = s0.out ∧ (∀ B, B ≠ A → s.arr B = s0.arr B) ∧
    s.reg (b + 152) = ((WireC.iB n p (RS.rCh n p) (Prm.J n - k) - c0 n p : ℕ) : ℤ) ∧
    ∀ x, s.arr A x = if WireC.iB n p (RS.rCh n p) (Prm.J n - k) - c0 n p ≤ x ∧ x < nCC n p - c0 n p then
      (((lev n p).getD x 0 : ℕ) : ℤ) else 0

/-- The inner loop: after `m` cells. -/
def InI (A b : ℕ) (t0 : St) (T j m : ℕ) (t : St) : Prop :=
  (∀ i, i ≠ b + 153 → t.reg i = t0.reg i) ∧ t.out = t0.out ∧ (∀ B, B ≠ A → t.arr B = t0.arr B) ∧
    t.reg (b + 153) = ((T + m : ℕ) : ℤ) ∧ ∀ y, t.arr A y = if T ≤ y ∧ y < T + m then (j : ℤ) else t0.arr A y

def bodyCost (n p Zj : ℕ) : ℕ :=
  5 * (Zj + DL n p + 2 + (DL n p + 2) + 1) + (3 * (Zj + DL n p + 2 + (DL n p + 2) + 1) + cB (DL n p + 2))

def nBmax (n p : ℕ) : ℕ := 8 * (2 ^ n) ^ 2 + 2 ^ n * (vA2 n p + 9)

def u2LCost (n p Zj : ℕ) : ℕ :=
  midCost n p Zj + 2 * (Zj + (DL n p + 2) + 1) +
    (2 * (Zj + DL n p + 2) + 2 + nBmax n p * (cB (Zj + DL n p + 2) + bodyCost n p Zj))

theorem body_step (A b Zj n p : ℕ) (hbZ : b + 20000 < 2 ^ Zj) (hA : A < 2 ^ Zj) (t0 : St) (T j len : ℕ)
    (hT : T + len < 2 ^ (DL n p + 2)) (hj : j < 2 ^ (DL n p + 2)) (h5 : t0.reg (b + 105) = (j : ℤ)) :
    ∀ m < len, ∀ t, InI A b t0 T j m t → InI A b t0 T j (m + 1) ((bodyL A b).run t).val ∧
      ((bodyL A b).run t).cost ≤ bodyCost n p Zj := by
  intro m hm t ⟨kr, ko, kB, rx, kA⟩
  have hZw : 2 ^ Zj ≤ 2 ^ (Zj + DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDw : 2 ^ (DL n p + 2) ≤ 2 ^ (Zj + DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨f1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec A (b + 153) (b + 105) (Zj + DL n p + 2) (DL n p + 2) (by omega) (by omega)
    (by omega) t (T + m) rx (by omega) (by rw [kr _ (by omega), h5]; exact W1gc.natAbs_cast_lt hj)
  set t1 := t.setArr A (T + m) (t.reg (b + 105)) with ht1
  obtain ⟨f2, c2⟩ := opReg (o := .add) (d := b + 153) (x := b + 153) (a := .imm 1) (s := t1)
    (Zj := Zj + DL n p + 2) (D := DL n p + 2) (vx := T + m) (va := 1) (r := T + m + 1) (by omega) (by omega)
    (by rw [ht1, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, rx]) rfl
    (show (1 : ℤ).natAbs < 2 ^ (DL n p + 2) by rw [Int.natAbs_one]; omega) (by simp [Op.app]) (by omega) (by omega)
  have hval : ((bodyL A b).run t).val = t1.setReg (b + 153) ((T + m + 1 : ℕ) : ℤ) := by
    rw [bodyL, run_seq_val, f1, f2]
  have hcost : ((bodyL A b).run t).cost = ((Prog.ins (.mov (.idx A (b + 153)) (.reg (b + 105)))).run t).cost +
      ((Prog.ins (.op .add (.reg (b + 153)) (.reg (b + 153)) (.imm 1))).run t1).cost := by
    rw [bodyL, run_seq_cost, f1]
  rw [hval]
  refine ⟨⟨fun i hi => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hi, ht1, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, kr i hi],
    by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht1, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, ko],
    fun B hB => by rw [W1gc.setReg_arr, ht1, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hB, kB B hB],
    by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; push_cast; ring, fun y => ?_⟩, by rw [hcost]; unfold bodyCost; omega⟩
  rw [W1gc.setReg_arr, ht1, _root_.LinearQuerySynthesis.IBC.W12m.setArr_arr_self, kA y, kr _ (by omega), h5]
  by_cases hy : y = T + m
  · rw [ite_eq_left hy, ite_eq_left (by omega)]
  · rw [ite_eq_right hy]
    by_cases hin : T ≤ y ∧ y < T + m
    · rw [ite_eq_left hin, ite_eq_left (by omega)]
    · rw [ite_eq_right hin, ite_eq_right (by omega)]

end W12p

end IBC

end LinearQuerySynthesis

