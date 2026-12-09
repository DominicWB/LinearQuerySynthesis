import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.RowB

set_option autoImplicit false

/-!
# The level work of the row stage (`uR_step`) and its start (`preR_ht`)

`nE_R i = eNR0(aMr i) + oRd_i (L + 1)` (`nER_eq`); the loop carries `S₂ = Σ_{J-k ≤ i < J} nE_R i` (`rowS`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

ae_def eNR0 (n p j : ℕ) : (PrmC.aMr n p j) ↦
  (4 + ((AddrR.dP n p 0 j).nW + (AddrR.dP n p 0 j).s + 4 + (AddrR.dP n p 0 j).nW + (AddrR.dP n p 0 j).s) +
    WireR.nRWL n p (RS.rCh n p) j + 1)

theorem eNR0_ok : eNR0.wf 1 PrmC.caM = true ∧ eNR0.mx PrmC.caM ≤ 50000 ∧ eNR0.ops ≤ 500 := by decide

theorem nER_eq (n p i : ℕ) : WireR.nE n p (RS.rCh n p) i =
    eNR0.eval (PrmC.aMr n p i) + (AddrR.dP n p 0 i).oRd (Prm.L n p + 1) := by
  rw [eNR0_val]
  show 4 + ((AddrR.dP n p 0 i).nW + (AddrR.dP n p 0 i).s + (AddrR.dP n p 0 i).oRd ((AddrR.dP n p 0 i).L + 1) + 4 +
    (AddrR.dP n p 0 i).nW + (AddrR.dP n p 0 i).s) + WireR.nRWL n p (RS.rCh n p) i + 1 = _
  have : (AddrR.dP n p 0 i).L = Prm.L n p := rfl
  rw [this]; omega

theorem ocR_sum (n p r : ℕ) :
    ∀ k, WireR.oc n p r k = WireR.nIn n p r + 3 + ∑ i ∈ Finset.range k, WireR.nE n p r i
  | 0 => by simp [WireR.oc]
  | k + 1 => by
    show WireR.oc n p r k + WireR.nE n p r k = _
    rw [ocR_sum n p r k, Finset.sum_range_succ]; ring

/-- The entries of the levels from `a` on. -/
def rowS (n p a : ℕ) : ℕ := ∑ i ∈ Finset.Ico a (Prm.J n), WireR.nE n p (RS.rCh n p) i

theorem rowS_succ (n p k : ℕ) (hk : k < Prm.J n) :
    rowS n p (Prm.J n - (k + 1)) = rowS n p (Prm.J n - k) + WireR.nE n p (RS.rCh n p) (Prm.J n - 1 - k) := by
  unfold rowS
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : Prm.J n - (k + 1) < Prm.J n),
    show Prm.J n - (k + 1) + 1 = Prm.J n - k by omega, show Prm.J n - (k + 1) = Prm.J n - 1 - k by omega]; ring

theorem rowS_le (n p a : ℕ) : rowS n p a ≤ rowS n p 0 := by
  unfold rowS
  exact Finset.sum_le_sum_of_subset (fun x hx => by simp only [Finset.mem_Ico] at hx ⊢; omega)

theorem rowS_zero (n p : ℕ) : WireR.outR n p (RS.rCh n p) = WireR.nIn n p (RS.rCh n p) + 3 + rowS n p 0 := by
  rw [show WireR.outR n p (RS.rCh n p) = WireR.oc n p (RS.rCh n p) (Prm.J n) from rfl, ocR_sum, rowS,
    Finset.range_eq_Ico]

theorem rowS_lt (n p a : ℕ) : rowS n p a ≤ 2 ^ ZG n p := by
  have h1 := rowS_le n p a
  have h2 := rowS_zero n p
  have h3 := W12j.outR_le n p
  have h4 : 4 * W12j.Mb n p = 2 ^ ZG n p := by
    unfold W12j.Mb; rw [ZG_eq, show 100000000 * (n + p + 1) + 2 = 50000 * Prm.Tb n p + 2 by unfold Prm.Tb; ring,
      pow_add]; ring
  omega

/-! ### The level work -/

def uR (b : ℕ) : Prog :=
  .seq (.ins (.op .add (.reg (b + 141)) (.reg (b + 141)) (.reg (b + 120))))
    (.seq (.ins (.mov (.reg (b + 142)) (.reg (b + 108)))) (rdL b))

/-- The state of the row loop after `k` levels. -/
def RowInv (b n p : ℕ) (s0 : St) (k : ℕ) (s : St) : Prop :=
  (∀ j < b, s.reg j = s0.reg j) ∧ s.arr = s0.arr ∧ s.out = s0.out ∧ At6 b n p s ∧ s.reg (b + 140) = 0 ∧
    s.reg (b + 141) = ((rowS n p (Prm.J n - k) : ℕ) : ℤ) ∧ s.reg (b + 142) = (itS n (k - 1) : ℤ) ∧
    s.reg (b + 160) = (Prm.L n p : ℤ) ∧ s.reg (b + 161) = (fieldDeg n : ℤ) ∧
    s.reg (b + 162) = ((Prm.L n p + 1 : ℕ) : ℤ) ∧ s.reg (b + 163) = (Zr n p : ℤ)

def uRCost (n p Zj : ℕ) : ℕ :=
  (3 * (Zj + (DL n p + 2) + 1) + cB (DL n p + 2)) + 2 * (Zj + (DL n p + 2) + 1) + rdLCost n p Zj

set_option maxHeartbeats 2000000 in
theorem uR_step (b Zj n p : ℕ) (s0 : St) (hbZ : b + 20000 < 2 ^ Zj) (k : ℕ) (hk : k < Prm.J n) (s : St)
    (hs : RowInv b n p s0 k s) (hat : AtomsAt s (b + 100) (PrmC.aMr n p (Prm.J n - 1 - k)) (b + 4) (ZG n p))
    (hv : ValsAt (b + 100) [eNR0] (PrmC.aMr n p (Prm.J n - 1 - k)) s) :
    RowInv b n p s0 (k + 1) ((uR b).run s).val ∧ (∀ i < b + 120, ((uR b).run s).val.reg i = s.reg i) ∧
      ((uR b).run s).cost ≤ uRCost n p Zj := by
  obtain ⟨kr, ka, ko, ⟨a0, a1, a2, a3, a4, a5⟩, r140, rS, rD, r160, r161, r162, r163⟩ := hs
  set j := Prm.J n - 1 - k with hj
  have v0 : s.reg (b + 120) = ((eNR0.eval (PrmC.aMr n p j) : ℕ) : ℤ) := by
    have := hv 0 (by simp); simpa using this
  have a8 : s.reg (b + 108) = (itS n k : ℤ) := by
    have := hat.1 8 (by simp [PrmC.aMr]); rw [aMr_eq n p k hk] at this; simpa using this
  have a7 : s.reg (b + 107) = (AddrC.sL n j : ℤ) := by
    have := hat.1 7 (by simp [PrmC.aMr]); simpa [PrmC.aMr] using this
  have hT := rowS_lt n p (Prm.J n - (k + 1))
  have hsucc : rowS n p (Prm.J n - (k + 1)) = rowS n p (Prm.J n - k) + WireR.nE n p (RS.rCh n p) j :=
    rowS_succ n p k hk
  have hnE := nER_eq n p j
  have hZD : 2 ^ ZG n p < 2 ^ (DL n p + 2) := Nat.pow_lt_pow_right (by norm_num) (by show ZG n p < ZG n p + n + 10 + 2; omega)
  have D1 := (DL_facts n p).1
  have hDD : 2 ^ DL n p ≤ 2 ^ (DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hit : itS n k < 2 ^ (DL n p + 2) := lt_of_le_of_lt (itS_le n k) (lt_of_lt_of_le D1 hDD)
  -- 1. S₂ += eNR0
  obtain ⟨f1, c1⟩ := opReg (o := .add) (d := b + 141) (x := b + 141) (a := .reg (b + 120)) (s := s) (Zj := Zj)
    (D := DL n p + 2) (vx := rowS n p (Prm.J n - k)) (va := eNR0.eval (PrmC.aMr n p j))
    (r := rowS n p (Prm.J n - k) + eNR0.eval (PrmC.aMr n p j)) (by omega) (by omega) rS v0
    ⟨by omega, by rw [v0]; exact W1gc.natAbs_cast_lt (by omega)⟩ (by simp [Op.app]) (by omega) (by omega)
  set s1 := s.setReg (b + 141) ((rowS n p (Prm.J n - k) + eNR0.eval (PrmC.aMr n p j) : ℕ) : ℤ) with hs1
  -- 2. D := itS n k
  obtain ⟨f2, c2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (b + 142) (b + 108) Zj (DL n p + 2) (by omega) (by omega) s1
    (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), a8]; exact W1gc.natAbs_cast_lt hit)
  set s2 := s1.setReg (b + 142) (s1.reg (b + 108)) with hs2
  have q2 (i : ℕ) (h1 : i ≠ b + 141) (h2 : i ≠ b + 142) : s2.reg i = s.reg i := by
    rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h2, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h1]
  -- 3. the rounds
  obtain ⟨g1, g2, g3, g4, gc⟩ := rdL_ht b Zj n p j (rowS n p (Prm.J n - k) + eNR0.eval (PrmC.aMr n p j)) hbZ s2
    (by rw [q2 _ (by omega) (by omega), a7]) (by rw [q2 _ (by omega) (by omega), r160])
    (by rw [q2 _ (by omega) (by omega), r161]) (by rw [q2 _ (by omega) (by omega), r162])
    (by rw [q2 _ (by omega) (by omega), r163]) (by rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same])
    (by rw [← oRd_eq, show rowS n p (Prm.J n - k) + eNR0.eval (PrmC.aMr n p j) +
      (AddrR.dP n p 0 j).oRd (Prm.L n p + 1) = rowS n p (Prm.J n - (k + 1)) by rw [hsucc, hnE]; ring]; omega)
    (_root_.LinearQuerySynthesis.Prm.s_le_N n (by omega))
  have hval : ((uR b).run s).val = ((rdL b).run s2).val := by rw [uR, run_seq_val, f1, run_seq_val, f2]
  have hcost : ((uR b).run s).cost = ((Prog.ins (.op .add (.reg (b + 141)) (.reg (b + 141)) (.reg (b + 120)))).run s).cost +
      (((Prog.ins (.mov (.reg (b + 142)) (.reg (b + 108)))).run s1).cost + ((rdL b).run s2).cost) := by
    rw [uR, run_seq_cost, f1, run_seq_cost, f2]
  have fr (i : ℕ) (h1 : i ≠ b + 141) (h2 : i ≠ b + 142) (h3 : i ≠ b + 170) (h4 : i ≠ b + 171) (h5 : i ≠ b + 172)
      (h6 : i ≠ b + 176) (h7 : i < b + 300) : ((rdL b).run s2).val.reg i = s.reg i := by
    rw [g2 i h1 h3 h4 h5 h6 h7, q2 i h1 h2]
  rw [hval]
  refine ⟨⟨fun i hi => by rw [fr i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), kr i hi],
    by rw [g3, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ka],
    by rw [g4, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ko],
    ⟨by rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a0],
      by rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a1],
      by rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a2],
      by rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a3],
      by rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a4],
      by rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a5]⟩,
    by rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r140],
    by rw [g1, hsucc, hnE]; push_cast; ring,
    by rw [g2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, hs1,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), a8, show k + 1 - 1 = k by omega],
    by rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r160],
    by rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r161],
    by rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r162],
    by rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r163]⟩,
    fun i hi => fr i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  rw [hcost]; unfold uRCost; omega

end W12p

end IBC

end LinearQuerySynthesis

