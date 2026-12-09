import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.SrcT2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.GenNums

set_option autoImplicit false

/-!
# The level bases (natural table `1` of `envSrcC`)

First pass: `iB 0` into `b + 150` and `S = Σ_{i<J} nB i` into `b + 151` (`u1`); between: `T:= S + iB 0 = n_C`
(`b + 152`); second pass, top down: `T:= T - nB j = iB j`, cell `j:= T`. **`tab1`**.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

ae_def eIB0 (n p : ℕ) : (aG n p) ↦ (WireC.iB n p (RS.rCh n p) 0)
theorem eIB0_ok : wfL 1 caG [eIB0] = true ∧ mxL caG [eIB0] ≤ 50000 ∧ opsL [eIB0] ≤ 1000 := by decide

/-- `n_C` from the first pass. -/
theorem nC_eq (n p : ℕ) : WireC.iB n p (RS.rCh n p) 0 + lsum eNB n p 0 = WireC.nC n p (RS.rCh n p) := by
  have hs : ∑ j ∈ Finset.range (Prm.J n), eNB.eval (PrmC.aMr n p j) =
      ∑ j ∈ Finset.range (Prm.J n), WireC.nB n p j := Finset.sum_congr rfl fun j _ => eNB_val n p j
  rw [lsum_zero, hs, show WireC.nC n p (RS.rCh n p) = WireC.iB n p (RS.rCh n p) (Prm.J n) from rfl,
    iB_sum n p (RS.rCh n p) (Prm.J n)]

theorem nC_lt (n p : ℕ) : WireC.nC n p (RS.rCh n p) + 1 < 2 ^ (DL n p + 2) := by
  have h1 := lsum_le eNB_wf eNB_mx n p 0
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  have h0 : WireC.iB n p (RS.rCh n p) 0 < 2 ^ ZG n p := by
    have := lt_of_Lt hZ2 eIB0 (ltG eIB0_ok.1 eIB0_ok.2.1 n p eIB0 (by simp)); rwa [eIB0_val] at this
  have hT2 := two_DL2 n p
  have hG2 : (2 * Prm.J n + 2) * 2 ^ ZG n p = 2 * (Prm.J n * 2 ^ ZG n p) + 2 * 2 ^ ZG n p := by ring
  rw [← nC_eq]; rw [Nat.sub_zero] at h1; omega

/-! ### The first pass -/

def u1 (b : ℕ) : Prog := .ins (.op .add (.reg (b + 151)) (.reg (b + 151)) (.reg (b + 120)))

/-- After `k` levels of the first pass. -/
def P1Inv (b n p : ℕ) (s0 : St) (k : ℕ) (s : St) : Prop :=
  At6 b n p s ∧ (∀ j < b, s.reg j = s0.reg j) ∧ s.arr = s0.arr ∧ s.out = s0.out ∧
    s.reg (b + 150) = ((WireC.iB n p (RS.rCh n p) 0 : ℕ) : ℤ) ∧ s.reg (b + 151) = ((lsum eNB n p (Prm.J n - k) : ℕ) : ℤ)

def u1Cost (n p Zj : ℕ) : ℕ := 3 * (Zj + DL n p + 1) + cB (DL n p)

theorem u1_step (b Zj n p : ℕ) (s0 : St) (hbZ : b + 20000 < 2 ^ Zj) (k : ℕ) (hk : k < Prm.J n) (s : St)
    (hs : P1Inv b n p s0 k s) (hv : ValsAt (b + 100) [eNB] (PrmC.aMr n p (Prm.J n - 1 - k)) s) :
    P1Inv b n p s0 (k + 1) ((u1 b).run s).val ∧ (∀ i < b + 120, ((u1 b).run s).val.reg i = s.reg i) ∧
      ((u1 b).run s).cost ≤ u1Cost n p Zj := by
  obtain ⟨⟨a0, a1, a2, a3, a4, a5⟩, kr, ka, ko, r0, rS⟩ := hs
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  have v0 : s.reg (b + 120) = ((eNB.eval (PrmC.aMr n p (Prm.J n - 1 - k)) : ℕ) : ℤ) := by
    have := hv 0 (by simp); simpa using this
  have l0 := lt_of_lt_of_le (lt_of_Lt hZ2 eNB (ltLv eNB_wf eNB_mx n p (Prm.J n - 1 - k) (by omega))) (DL_facts n p).2.2.2.2.1
  have S1 := lsum_lt eNB_wf eNB_mx n p (Prm.J n - (k + 1))
  have S0 := lsum_lt eNB_wf eNB_mx n p (Prm.J n - k)
  obtain ⟨f1, c1⟩ := opReg (o := .add) (d := b + 151) (x := b + 151) (a := .reg (b + 120)) (s := s) (Zj := Zj)
    (D := DL n p) (vx := lsum eNB n p (Prm.J n - k)) (va := eNB.eval (PrmC.aMr n p (Prm.J n - 1 - k)))
    (r := lsum eNB n p (Prm.J n - (k + 1))) (by omega) (by omega) rS v0
    ⟨by omega, by rw [v0]; exact W1gc.natAbs_cast_lt l0⟩
    (by simp only [Op.app]; rw [lsum_succ eNB n p k hk]; push_cast; ring) (by omega) S1
  rw [show (u1 b).run s = (Prog.ins (.op .add (.reg (b + 151)) (.reg (b + 151)) (.reg (b + 120)))).run s from rfl, f1]
  have fr (i : ℕ) (h : i ≠ b + 151) : (s.setReg (b + 151) ((lsum eNB n p (Prm.J n - (k + 1)) : ℕ) : ℤ)).reg i =
      s.reg i := _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h
  refine ⟨⟨⟨by rw [fr _ (by omega), a0], by rw [fr _ (by omega), a1], by rw [fr _ (by omega), a2],
      by rw [fr _ (by omega), a3], by rw [fr _ (by omega), a4], by rw [fr _ (by omega), a5]⟩,
    fun j hj => by rw [fr j (by omega), kr j hj], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ka], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ko],
    by rw [fr _ (by omega), r0], _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _⟩, fun i hi => fr i (by omega), ?_⟩
  rw [show ((Prog.ins (.op .add (.reg (b + 151)) (.reg (b + 151)) (.reg (b + 120)))).run s).cost =
    ((u1 b).run s).cost from rfl] at c1
  exact c1

/-- **The first pass.** -/
theorem pass1_ht (b Zj n p : ℕ) (s0 : St) (hb : 8 ≤ b) (hbZ : b + 20000 < 2 ^ Zj) (h0 : s0.reg 0 = n)
    (h1 : s0.reg 1 = p) :
    W1gc.HT (fun s => s = s0) (lvRunP b (preE eIB0 b) [eNB] (u1 b)) (P1Inv b n p s0 (Prm.J n))
      (atCost n p Zj + (preECost n p Zj eIB0 + (initCost n p Zj + loopCost n p Zj [eNB] (u1Cost n p Zj)))) := by
  have hw : wfL 1 PrmC.caM [eNB] = true := by simp [wfL, eNB_wf]
  have hm : mxL PrmC.caM [eNB] ≤ 50000 := by have := eNB_mx; simp [mxL]; omega
  have ho : opsL [eNB] ≤ 1000 := by have := eNB_ops; simp [AE.opsL]; omega
  refine lvRunP_ht b Zj n p (preE eIB0 b) _ [eNB] (u1 b) _ (PreR b n p s0 (WireC.iB n p (RS.rCh n p) 0))
    (P1Inv b n p s0) s0 (by omega) hbZ (by simp) hw hm ho h0 h1
    (by have := preE_ht eIB0 eIB0_ok b Zj n p s0 hbZ; rwa [eIB0_val] at this) ?_ ?_
    (fun k hk t ht _ _ hv => u1_step b Zj n p s0 hbZ k hk t ht hv)
  · intro t t' ⟨⟨a0, a1, a2, a3, a4, a5⟩, k1, k2, k3, k4, k5⟩ hr ha ho
    exact ⟨⟨by rw [hr _ (Or.inl (by omega)), a0], by rw [hr _ (Or.inl (by omega)), a1],
        by rw [hr _ (Or.inl (by omega)), a2], by rw [hr _ (Or.inl (by omega)), a3],
        by rw [hr _ (Or.inl (by omega)), a4], by rw [hr _ (Or.inl (by omega)), a5]⟩,
      fun j hj => by rw [hr j (Or.inl (by omega)), k1 j hj], by rw [ha, k2], by rw [ho, k3],
      by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k4], by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k5]; simp [lsum]⟩
  · intro k t t' ⟨⟨a0, a1, a2, a3, a4, a5⟩, k1, k2, k3, k4, k5⟩ hr ha ho
    exact ⟨⟨by rw [hr _ (Or.inl (by omega)), a0], by rw [hr _ (Or.inl (by omega)), a1],
        by rw [hr _ (Or.inl (by omega)), a2], by rw [hr _ (Or.inl (by omega)), a3],
        by rw [hr _ (Or.inl (by omega)), a4], by rw [hr _ (Or.inl (by omega)), a5]⟩,
      fun j hj => by rw [hr j (Or.inl (by omega)), k1 j hj], by rw [ha, k2], by rw [ho, k3],
      by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k4], by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k5]⟩

end W12p

end IBC

end LinearQuerySynthesis

