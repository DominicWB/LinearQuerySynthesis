import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.SrcT3

set_option autoImplicit false

/-! # Natural table `1` of `envSrcC` (the level bases `iB`) — **`tab1`** -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/-- The time of a two-pass program. -/
theorem two_le (n p Zi : ℕ) (e : AE) (hops : opsL [e] ≤ 1000) (es₁ es₂ : List AE)
    (h₁ : opsL es₁ + es₁.length ≤ 2000) (h₂ : opsL es₂ + es₂.length ≤ 2000) (c₁ c₂ cm : ℕ)
    (hc₁ : Prm.J n * c₁ ≤ 10 ^ 30 * BdG n p * cB Zi) (hc₂ : Prm.J n * c₂ ≤ 10 ^ 30 * BdG n p * cB Zi)
    (hm : cm ≤ 10 ^ 30 * BdG n p * cB Zi) :
    atCost n p (Zi + 12) + (preECost n p (Zi + 12) e + (initCost n p (Zi + 12) + loopCost n p (Zi + 12) es₁ c₁)) +
      (cm + (initCost n p (Zi + 12) + loopCost n p (Zi + 12) es₂ c₂)) ≤
      (2 * KN + 2 * 10 ^ 45 + 10 ^ 39) * BdG n p * cB Zi := by
  have a1 := prog_le n p Zi e hops es₁ h₁ c₁ hc₁
  have a2 := base_le n p Zi es₂ h₂
  rw [loopCost_eq n p (Zi + 12) es₂ c₂]
  have e1 : (2 * KN + 2 * 10 ^ 45 + 10 ^ 39) * BdG n p * cB Zi = (KN + 10 ^ 45 + 10 ^ 38) * BdG n p * cB Zi +
      (KN + 10 ^ 45) * BdG n p * cB Zi + 9 * 10 ^ 38 * (BdG n p * cB Zi) := by ring
  have e2 : 10 ^ 30 * BdG n p * cB Zi = 10 ^ 30 * (BdG n p * cB Zi) := by ring
  omega


theorem iB_le_nC (n p : ℕ) {i : ℕ} (hi : i ≤ Prm.J n) : WireC.iB n p (RS.rCh n p) i ≤ WireC.nC n p (RS.rCh n p) :=
  WireC.iB_mono n p (RS.rCh n p) hi

def midI (b : ℕ) : Prog := .ins (.op .add (.reg (b + 152)) (.reg (b + 151)) (.reg (b + 150)))

def u2I (A b : ℕ) : Prog :=
  .seq (.ins (.op .monus (.reg (b + 152)) (.reg (b + 152)) (.reg (b + 120))))
    (.ins (.mov (.idx A (b + 105)) (.reg (b + 152))))

def ibP (A b : ℕ) : Prog := lvRun2P b (preE eIB0 b) [eNB] (u1 b) (midI b) [eNB] (u2I A b)

/-- After `k` levels of the second pass. -/
def IBInv (A b n p : ℕ) (s0 : St) (k : ℕ) (s : St) : Prop :=
  (∀ j < b, s.reg j = s0.reg j) ∧ s.out = s0.out ∧ (∀ B, B ≠ A → s.arr B = s0.arr B) ∧
    s.reg (b + 152) = ((WireC.iB n p (RS.rCh n p) (Prm.J n - k) : ℕ) : ℤ) ∧
    ∀ i, s.arr A i = if Prm.J n - k ≤ i ∧ i < Prm.J n then ((WireC.iB n p (RS.rCh n p) i : ℕ) : ℤ) else 0

def midCost (n p Zj : ℕ) : ℕ := 3 * (Zj + (DL n p + 2) + 1) + cB (DL n p + 2)

def u2ICost (n p Zj : ℕ) : ℕ := midCost n p Zj + 5 * (Zj + DL n p + 2 + (DL n p + 2) + 1)

theorem midI_ht (b Zj n p : ℕ) (s0 : St) (hbZ : b + 20000 < 2 ^ Zj) :
    W1gc.HT (P1Inv b n p s0 (Prm.J n)) (midI b) (fun s => At6 b n p s ∧ ((∀ j < b, s.reg j = s0.reg j) ∧
      s.arr = s0.arr ∧ s.out = s0.out ∧ s.reg (b + 152) = ((WireC.nC n p (RS.rCh n p) : ℕ) : ℤ))) (midCost n p Zj) := by
  intro s ⟨⟨a0, a1, a2, a3, a4, a5⟩, kr, ka, ko, r0, rS⟩
  rw [Nat.sub_self] at rS
  have hn := nC_lt n p
  have he := nC_eq n p
  obtain ⟨f1, c1⟩ := opReg (o := .add) (d := b + 152) (x := b + 151) (a := .reg (b + 150)) (s := s) (Zj := Zj)
    (D := DL n p + 2) (vx := lsum eNB n p 0) (va := WireC.iB n p (RS.rCh n p) 0) (r := WireC.nC n p (RS.rCh n p))
    (by omega) (by omega) rS r0 ⟨by omega, by rw [r0]; exact W1gc.natAbs_cast_lt (by omega)⟩
    (by simp only [Op.app]; rw [← he]; push_cast; ring) (by omega) (by omega)
  rw [show (midI b).run s = (Prog.ins (.op .add (.reg (b + 152)) (.reg (b + 151)) (.reg (b + 150)))).run s from rfl,
    f1]
  have fr (i : ℕ) (h : i ≠ b + 152) : (s.setReg (b + 152) ((WireC.nC n p (RS.rCh n p) : ℕ) : ℤ)).reg i = s.reg i :=
    _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h
  exact ⟨⟨⟨by rw [fr _ (by omega), a0], by rw [fr _ (by omega), a1], by rw [fr _ (by omega), a2],
      by rw [fr _ (by omega), a3], by rw [fr _ (by omega), a4], by rw [fr _ (by omega), a5]⟩,
    fun j hj => by rw [fr j (by omega), kr j hj], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ka], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ko],
    _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _⟩, c1⟩

set_option maxHeartbeats 1000000 in
theorem u2I_step (A b Zj n p : ℕ) (s0 : St) (hbZ : b + 20000 < 2 ^ Zj) (hA : A < 2 ^ Zj) (k : ℕ)
    (hk : k < Prm.J n) (s : St) (hs : IBInv A b n p s0 k s) (h5 : s.reg (b + 105) = ((Prm.J n - 1 - k : ℕ) : ℤ))
    (hv : ValsAt (b + 100) [eNB] (PrmC.aMr n p (Prm.J n - 1 - k)) s) :
    IBInv A b n p s0 (k + 1) ((u2I A b).run s).val ∧ (∀ i < b + 120, ((u2I A b).run s).val.reg i = s.reg i) ∧
      ((u2I A b).run s).cost ≤ u2ICost n p Zj := by
  obtain ⟨kr, ko, kB, rT, kA⟩ := hs
  set j := Prm.J n - 1 - k with hj
  have v0 : s.reg (b + 120) = ((WireC.nB n p j : ℕ) : ℤ) := by
    have := hv 0 (by simp); rw [← eNB_val n p j]; simpa using this
  have hn := nC_lt n p
  have hJk : Prm.J n - k = j + 1 := by omega
  have hsucc := _root_.LinearQuerySynthesis.Refined.GenS.W1kSrcC.iB_succ n p (RS.rCh n p) j
  have hle := iB_le_nC n p (i := j + 1) (by omega)
  have hZw : 2 ^ Zj ≤ 2 ^ (Zj + DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDw : 2 ^ (DL n p + 2) ≤ 2 ^ (Zj + DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have D2 := (DL_facts n p).2.1
  have hDD : 2 ^ DL n p ≤ 2 ^ (DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hJk] at rT
  obtain ⟨f1, c1⟩ := opReg (o := .monus) (d := b + 152) (x := b + 152) (a := .reg (b + 120)) (s := s) (Zj := Zj)
    (D := DL n p + 2) (vx := WireC.iB n p (RS.rCh n p) (j + 1)) (va := WireC.nB n p j)
    (r := WireC.iB n p (RS.rCh n p) j) (by omega) (by omega) rT v0
    ⟨by omega, by rw [v0]; exact W1gc.natAbs_cast_lt (by omega)⟩
    (by simp only [Op.app]; rw [hsucc]; push_cast; omega) (by omega) (by omega)
  set s1 := s.setReg (b + 152) ((WireC.iB n p (RS.rCh n p) j : ℕ) : ℤ) with hs1
  obtain ⟨f2, c2⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec A (b + 105) (b + 152) (Zj + DL n p + 2) (DL n p + 2) (by omega) (by omega)
    (by omega) s1 j (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), h5]) (by omega)
    (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; exact W1gc.natAbs_cast_lt (by omega))
  have hval : ((u2I A b).run s).val = s1.setArr A j (s1.reg (b + 152)) := by rw [u2I, run_seq_val, f1, f2]
  have hcost : ((u2I A b).run s).cost =
      ((Prog.ins (.op .monus (.reg (b + 152)) (.reg (b + 152)) (.reg (b + 120)))).run s).cost +
        ((Prog.ins (.mov (.idx A (b + 105)) (.reg (b + 152)))).run s1).cost := by rw [u2I, run_seq_cost, f1]
  rw [hval]
  refine ⟨⟨fun i hi => by rw [_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), kr i hi],
    by rw [_root_.LinearQuerySynthesis.IBC.B1a.out_setArr, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ko],
    fun B hB => by rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hB, hs1, W1gc.setReg_arr, kB B hB],
    by rw [_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, show Prm.J n - (k + 1) = j by omega], fun i => ?_⟩,
    fun i hi => by rw [_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)],
    by rw [hcost]; unfold u2ICost midCost; omega⟩
  rw [_root_.LinearQuerySynthesis.IBC.W12m.setArr_arr_self, hs1, W1gc.setReg_arr, kA i, W1gc.setReg_reg_self]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left (by omega), hij]
  · rw [ite_eq_right hij]
    by_cases hin : Prm.J n - k ≤ i ∧ i < Prm.J n
    · rw [ite_eq_left hin, ite_eq_left (by omega)]
    · rw [ite_eq_right hin, ite_eq_right (by omega)]

set_option maxHeartbeats 1000000 in
/-- **Natural table `1` of `envSrcC`**: the level bases. -/
theorem tab1 : TabW (fun n p i => ((tSC n p 1 i : ℕ) : ℤ)) := by
  refine ⟨fun A b _ => ibP A b, 2 * KN + 2 * 10 ^ 45 + 10 ^ 39, fun A b a Zi hb hA hZ n p s hs => ?_⟩
  obtain ⟨h0, h1, hz⟩ := hs
  have e4 : 2 ^ (Zi + 12) = 2 ^ Zi * 4096 := by rw [pow_add]; norm_num
  have hbZ : b + 20000 < 2 ^ (Zi + 12) := by rw [e4]; omega
  have hA' : A < 2 ^ (Zi + 12) := by rw [e4]; omega
  have hw : wfL 1 PrmC.caM [eNB] = true := by simp [wfL, eNB_wf]
  have hm : mxL PrmC.caM [eNB] ≤ 50000 := by have := eNB_mx; simp [mxL]; omega
  have ho : opsL [eNB] ≤ 1000 := by have := eNB_ops; simp [AE.opsL]; omega
  have H2 := lvTail_ht b (Zi + 12) n p [eNB] (u2I A b) (u2ICost n p (Zi + 12))
    (fun t => (∀ j < b, t.reg j = s.reg j) ∧ t.arr = s.arr ∧ t.out = s.out ∧
      t.reg (b + 152) = ((WireC.nC n p (RS.rCh n p) : ℕ) : ℤ)) (IBInv A b n p s) hbZ (by simp) hw hm ho
    (fun t t' ⟨k1, k2, k3, k4⟩ hr ha ho =>
      ⟨fun j hj => by rw [hr j (Or.inl (by omega)), k1 j hj], by rw [ho, k3], fun B _ => by rw [ha, k2],
        by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k4, Nat.sub_zero],
        fun i => by rw [ha, k2, hz i, ite_eq_right (by omega)]⟩)
    (fun k t t' ⟨k1, k2, k3, k4, k5⟩ hr ha ho =>
      ⟨fun j hj => by rw [hr j (Or.inl (by omega)), k1 j hj], by rw [ho, k2], fun B hB => by rw [ha, k3 B hB],
        by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k4], fun i => by rw [ha, k5 i]⟩)
    (fun k hk t ht h5 _ hv => u2I_step A b (Zi + 12) n p s hbZ hA' k hk t ht h5 hv)
  have H := (pass1_ht b (Zi + 12) n p s hb hbZ h0 h1).seq ((midI_ht b (Zi + 12) n p s hbZ).seq H2)
  obtain ⟨⟨k1, k2, k3, -, k5⟩, hc⟩ := H s rfl
  beta_reduce
  rw [show ibP A b = .seq (lvRunP b (preE eIB0 b) [eNB] (u1 b)) (.seq (midI b) (.seq (lvInit b)
    (.rep (.reg (b + 102)) (lvG (b + 100) (b + 4) [eNB] (u2I A b))))) from rfl]
  refine ⟨⟨fun i => ?_, k1, fun B _ hB => k3 B hB, k2⟩, ?_⟩
  · rw [k5 i, tSC_range n p 1 i (WireC.iB n p (RS.rCh n p)) rfl]
    by_cases hi : i < Prm.J n
    · rw [ite_eq_left ⟨by omega, hi⟩, ite_eq_left hi]
    · rw [ite_eq_right (by omega), ite_eq_right hi]; rfl
  · have hJ := Prm.J_le n
    have b3 := small_le n p Zi
    have hcb : 2 * (DL n p + 2) + 1 ≤ cB (DL n p + 2) := by unfold cB; nlinarith
    have hcm : cB (DL n p) ≤ cB (DL n p + 2) := cB_mono (by omega)
    have lin (c : ℕ) (hc : c ≤ 20 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) :
        Prm.J n * c ≤ 10 ^ 30 * BdG n p * cB Zi := by
      calc Prm.J n * c ≤ (180 * (n + 1)) * (20 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) :=
            Nat.mul_le_mul (by omega) hc
        _ = 3600 * ((n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := by ring
        _ ≤ 3600 * (10 ^ 18 * BdG n p * cB Zi) := Nat.mul_le_mul_left _ b3
        _ ≤ 10 ^ 30 * BdG n p * cB Zi := by
          have : 3600 * (10 ^ 18 * BdG n p * cB Zi) = 3600 * 10 ^ 18 * (BdG n p * cB Zi) := by ring
          have h2 : 10 ^ 30 * BdG n p * cB Zi = 10 ^ 30 * (BdG n p * cB Zi) := by ring
          rw [this, h2]; exact Nat.mul_le_mul_right _ (by norm_num)
    have hmid : midCost n p (Zi + 12) ≤ 10 ^ 30 * BdG n p * cB Zi := by
      have := lin (midCost n p (Zi + 12)) (by unfold midCost; omega)
      have hJ1 : midCost n p (Zi + 12) ≤ (n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) * 20 := by
        have : Zi + 12 + DL n p + 3 + cB (DL n p + 2) ≤ (n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) :=
          Nat.le_mul_of_pos_left _ (by omega)
        unfold midCost; omega
      have e2 : (n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) * 20 =
          20 * ((n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := by ring
      have : 20 * (10 ^ 18 * BdG n p * cB Zi) ≤ 10 ^ 30 * BdG n p * cB Zi := by
        have : 20 * (10 ^ 18 * BdG n p * cB Zi) = 20 * 10 ^ 18 * (BdG n p * cB Zi) := by ring
        have h2 : 10 ^ 30 * BdG n p * cB Zi = 10 ^ 30 * (BdG n p * cB Zi) := by ring
        rw [this, h2]; exact Nat.mul_le_mul_right _ (by norm_num)
      have : 20 * ((n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) ≤ 20 * (10 ^ 18 * BdG n p * cB Zi) :=
        Nat.mul_le_mul_left _ b3
      omega
    refine hc.trans (two_le n p Zi eIB0 eIB0_ok.2.2 [eNB] [eNB] (by have := eNB_ops; simp [AE.opsL]; omega)
      (by have := eNB_ops; simp [AE.opsL]; omega) _ _ _ (lin _ (by unfold u1Cost; omega))
      (lin _ (by unfold u2ICost midCost; omega)) hmid)

end W12p

end IBC

end LinearQuerySynthesis

