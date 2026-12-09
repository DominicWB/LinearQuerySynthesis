import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.SrcT5

set_option autoImplicit false

/-!
# Natural table `0` of `envSrcC` (level table `levL`): pass step `u2L_step` (`tab0` in `W12p/SrcT7.lean`)
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

theorem c0_le (n p i : ℕ) : c0 n p ≤ WireC.iB n p (RS.rCh n p) i := WireC.iB_mono n p (RS.rCh n p) (Nat.zero_le i)

set_option maxHeartbeats 2000000 in
theorem u2L_step (A b Zj n p : ℕ) (s0 : St) (hbZ : b + 20000 < 2 ^ Zj) (hA : A < 2 ^ Zj) (k : ℕ)
    (hk : k < Prm.J n) (s : St) (hs : LVInv A b n p s0 k s) (h5 : s.reg (b + 105) = ((Prm.J n - 1 - k : ℕ) : ℤ))
    (hv : ValsAt (b + 100) [eNB] (PrmC.aMr n p (Prm.J n - 1 - k)) s) :
    LVInv A b n p s0 (k + 1) ((u2L A b).run s).val ∧ (∀ i < b + 120, ((u2L A b).run s).val.reg i = s.reg i) ∧
      ((u2L A b).run s).cost ≤ u2LCost n p Zj := by
  obtain ⟨kr, ko, kB, rT, kA⟩ := hs
  set j := Prm.J n - 1 - k with hj
  have v0 : s.reg (b + 120) = ((WireC.nB n p j : ℕ) : ℤ) := by
    have := hv 0 (by simp); rw [← eNB_val n p j]; simpa using this
  have hn := nC_lt n p
  have hJk : Prm.J n - k = j + 1 := by omega
  have hsucc := _root_.LinearQuerySynthesis.Refined.GenS.W1kSrcC.iB_succ n p (RS.rCh n p) j
  have hle := iB_le_nC n p (i := j + 1) (by omega)
  have hc0 := c0_le n p j
  have hZw : 2 ^ Zj ≤ 2 ^ (Zj + DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDw : 2 ^ (DL n p + 2) ≤ 2 ^ (Zj + DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have D2 := (DL_facts n p).2.1
  have hDD : 2 ^ DL n p ≤ 2 ^ (DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hNB := nB_le n p (i := j) (by omega)
  have hnCC : nCC n p = WireC.nC n p (RS.rCh n p) := rfl
  have hc0d : c0 n p = WireC.iB n p (RS.rCh n p) 0 := rfl
  rw [hJk] at rT kA
  have hmon : Op.app .monus ((WireC.iB n p (RS.rCh n p) (j + 1) - c0 n p : ℕ) : ℤ) ((WireC.nB n p j : ℕ) : ℤ) =
      ((WireC.iB n p (RS.rCh n p) j - c0 n p : ℕ) : ℤ) := by
    rw [hsucc]
    have hc0' : c0 n p ≤ WireC.iB n p (RS.rCh n p) j := hc0
    generalize WireC.iB n p (RS.rCh n p) j = X at *
    generalize WireC.nB n p j = Y at *
    generalize c0 n p = C at *
    simp only [Op.app]; omega
  -- 1. T := T - nB j
  obtain ⟨f1, c1⟩ := opReg (o := .monus) (d := b + 152) (x := b + 152) (a := .reg (b + 120)) (s := s) (Zj := Zj)
    (D := DL n p + 2) (vx := WireC.iB n p (RS.rCh n p) (j + 1) - c0 n p) (va := WireC.nB n p j)
    (r := WireC.iB n p (RS.rCh n p) j - c0 n p) (by omega) (by omega) rT v0
    ⟨by omega, by rw [v0]; exact W1gc.natAbs_cast_lt (by omega)⟩
    hmon (by omega) (by omega)
  set s1 := s.setReg (b + 152) ((WireC.iB n p (RS.rCh n p) j - c0 n p : ℕ) : ℤ) with hs1
  -- 2. x := T
  obtain ⟨f2, c2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (b + 153) (b + 152) Zj (DL n p + 2) (by omega) (by omega) s1
    (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; exact W1gc.natAbs_cast_lt (by omega))
  set s2 := s1.setReg (b + 153) (s1.reg (b + 152)) with hs2
  have q2 (i : ℕ) (h1 : i ≠ b + 152) (h2 : i ≠ b + 153) : s2.reg i = s.reg i := by
    rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h2, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h1]
  have r2x : s2.reg (b + 153) = ((WireC.iB n p (RS.rCh n p) j - c0 n p : ℕ) : ℤ) := by
    rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  have a2 : s2.arr = s.arr := by rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
  -- 3. the cells of level j
  have hT : WireC.iB n p (RS.rCh n p) j - c0 n p + WireC.nB n p j < 2 ^ (DL n p + 2) := by omega
  obtain ⟨g1, g2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.rep_spec (b + 120) (bodyL A b) (WireC.nB n p j) (Zj + DL n p + 2) (bodyCost n p Zj)
    (fun m t => InI A b s2 (WireC.iB n p (RS.rCh n p) j - c0 n p) j m t) (by omega) (by omega) (by omega)
    (body_step A b Zj n p hbZ hA s2 _ j _ hT (by omega) (by rw [q2 _ (by omega) (by omega), h5]))
    s2 ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, by rw [r2x]; rfl, fun y => by rw [ite_eq_right (by omega)]⟩
    (by rw [q2 _ (by omega) (by omega), v0])
  obtain ⟨l1, l2, l3, l4, l5⟩ := g1
  set s3 := ((Prog.rep (.reg (b + 120)) (bodyL A b)).run s2).val with hs3
  have hval : ((u2L A b).run s).val = s3 := by rw [u2L, run_seq_val, f1, run_seq_val, f2]
  have hcost : ((u2L A b).run s).cost =
      ((Prog.ins (.op .monus (.reg (b + 152)) (.reg (b + 152)) (.reg (b + 120)))).run s).cost +
      (((Prog.ins (.mov (.reg (b + 153)) (.reg (b + 152)))).run s1).cost +
        ((Prog.rep (.reg (b + 120)) (bodyL A b)).run s2).cost) := by
    rw [u2L, run_seq_cost, f1, run_seq_cost, f2]
  have q3 (i : ℕ) (h1 : i ≠ b + 152) (h2 : i ≠ b + 153) : s3.reg i = s.reg i := by rw [l1 i h2, q2 i h1 h2]
  rw [hval]
  refine ⟨⟨fun i hi => by rw [q3 i (by omega) (by omega), kr i hi], by rw [l2, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs1,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ko], fun B hB => by rw [l3 B hB, a2, kB B hB],
    by rw [l1 _ (by omega), hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same,
      show Prm.J n - (k + 1) = j by omega], fun y => ?_⟩, fun i hi => q3 i (by omega) (by omega), ?_⟩
  · rw [l5 y, a2, kA y, show Prm.J n - (k + 1) = j by omega]
    by_cases hy : WireC.iB n p (RS.rCh n p) j - c0 n p ≤ y ∧ y < WireC.iB n p (RS.rCh n p) j - c0 n p + WireC.nB n p j
    · rw [ite_eq_left hy, ite_eq_left ⟨hy.1, by omega⟩]
      have hg := W1kSrcC.levL_getD n p (RS.rCh n p) (i := j) (u := y - (WireC.iB n p (RS.rCh n p) j - c0 n p))
        (by omega) (Prm.J n) (by omega)
      rw [show WireC.iB n p (RS.rCh n p) j + (y - (WireC.iB n p (RS.rCh n p) j - c0 n p)) -
        WireC.iB n p (RS.rCh n p) 0 = y by unfold c0 at *; omega] at hg
      rw [hg]
    · rw [ite_eq_right hy]
      by_cases hz : WireC.iB n p (RS.rCh n p) j + WireC.nB n p j - c0 n p ≤ y ∧ y < nCC n p - c0 n p
      · rw [ite_eq_left (by rw [hsucc]; exact hz), ite_eq_left ⟨by omega, hz.2⟩]
      · rw [ite_eq_right (by rw [hsucc]; exact hz), ite_eq_right (by omega)]
  · rw [hcost]
    have hm : WireC.nB n p j * (cB (Zj + DL n p + 2) + bodyCost n p Zj) ≤
        nBmax n p * (cB (Zj + DL n p + 2) + bodyCost n p Zj) := Nat.mul_le_mul_right _ hNB
    refine (Nat.add_le_add c1 (Nat.add_le_add c2 g2)).trans ?_
    unfold u2LCost midCost; omega

end W12p

end IBC

end LinearQuerySynthesis

