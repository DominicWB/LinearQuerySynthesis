import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.Run2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.SrcC

set_option autoImplicit false

/-!
# The per-level tables of `envSrcC` (`SrcC.lean`)

* the tables `nWL`, `dL²`, `phC` (natural tables `3, 4, 5`) by `lvTab`;
* **`sbP`**, **`uB_step`**: the stage-base program and step invariant for `sB i = o_A + bL J (i + 1) + i n_Z + oB`
 (natural table `2`), with `tab3`, `tab4`, `tab5` for tables `3, 4, 5`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/-! ### The per-level expressions of the source map -/

ae_def eNWL (n p j : ℕ) : (PrmC.aMr n p j) ↦ (WireC.nWL n j)
ae_def eDD (n p j : ℕ) : (PrmC.aMr n p j) ↦ (AddrC.dL n j * AddrC.dL n j)
ae_def ePH (n p j : ℕ) : (PrmC.aMr n p j) ↦ (W1kSrcC.phC n p j)
ae_def eSBp (n p j : ℕ) : (PrmC.aMr n p j) ↦
  (j * AddrC.nZL n p + LevelC.oB (AddrC.kL n j) (AddrC.sL n j) (AddrC.nZL n p))
ae_def eOA (n p : ℕ) : (aG n p) ↦ (WireP.oA n p (RS.rCh n p))

theorem eNWL_ok : eNWL.wf 1 PrmC.caM = true ∧ eNWL.mx PrmC.caM ≤ 50000 ∧ eNWL.ops ≤ 500 := by decide
theorem eDD_ok : eDD.wf 1 PrmC.caM = true ∧ eDD.mx PrmC.caM ≤ 50000 ∧ eDD.ops ≤ 500 := by decide
theorem ePH_ok : ePH.wf 1 PrmC.caM = true ∧ ePH.mx PrmC.caM ≤ 50000 ∧ ePH.ops ≤ 500 := by decide
theorem eSBp_ok : eSBp.wf 1 PrmC.caM = true ∧ eSBp.mx PrmC.caM ≤ 50000 ∧ eSBp.ops ≤ 500 := by decide
theorem eC_ok : eC.wf 1 PrmC.caM = true ∧ eC.mx PrmC.caM ≤ 50000 ∧ eC.ops ≤ 500 := by decide
theorem eOA_ok : wfL 1 caG [eOA] = true ∧ mxL caG [eOA] ≤ 50000 ∧ opsL [eOA] ≤ 1000 := by decide

/-- The tables of `envSrcC` at `r = rCh n p`. -/
abbrev tSC (n p t i : ℕ) : ℕ := ((W1kSrcC.tabSrcC n p (RS.rCh n p)).getD t []).getD i 0

theorem tSC_range (n p t i : ℕ) (f : ℕ → ℕ) (hf : ((W1kSrcC.tabSrcC n p (RS.rCh n p)).getD t []) =
    (List.range (Prm.J n)).map f) : tSC n p t i = if i < Prm.J n then f i else 0 := by
  unfold tSC; rw [hf]
  by_cases hi : i < Prm.J n
  · rw [ite_eq_left hi, getD_map_range _ _ hi]
  · rw [ite_eq_right hi, List.getD_eq_default _ _ (by simp; omega)]

/-! ### Natural tables `3, 4, 5` -/

theorem tab3 : TabW (fun n p i => ((tSC n p 3 i : ℕ) : ℤ)) := by
  have h := lvTab eNWL eNWL_ok.1 eNWL_ok.2.1 (by have := eNWL_ok.2.2; omega)
  have e : (fun n p i => if i < Prm.J n then ((eNWL.eval (PrmC.aMr n p i) : ℕ) : ℤ) else 0) =
      (fun n p i => ((tSC n p 3 i : ℕ) : ℤ)) := by
    funext n p i
    rw [tSC_range n p 3 i (WireC.nWL n) rfl]
    by_cases hi : i < Prm.J n
    · rw [ite_eq_left hi, ite_eq_left hi, eNWL_val]
    · rw [ite_eq_right hi, ite_eq_right hi]; rfl
  rwa [e] at h

theorem tab4 : TabW (fun n p i => ((tSC n p 4 i : ℕ) : ℤ)) := by
  have h := lvTab eDD eDD_ok.1 eDD_ok.2.1 (by have := eDD_ok.2.2; omega)
  have e : (fun n p i => if i < Prm.J n then ((eDD.eval (PrmC.aMr n p i) : ℕ) : ℤ) else 0) =
      (fun n p i => ((tSC n p 4 i : ℕ) : ℤ)) := by
    funext n p i
    rw [tSC_range n p 4 i (fun i => AddrC.dL n i * AddrC.dL n i) rfl]
    by_cases hi : i < Prm.J n
    · rw [ite_eq_left hi, ite_eq_left hi, eDD_val]
    · rw [ite_eq_right hi, ite_eq_right hi]; rfl
  rwa [e] at h

theorem tab5 : TabW (fun n p i => ((tSC n p 5 i : ℕ) : ℤ)) := by
  have h := lvTab ePH ePH_ok.1 ePH_ok.2.1 (by have := ePH_ok.2.2; omega)
  have e : (fun n p i => if i < Prm.J n then ((ePH.eval (PrmC.aMr n p i) : ℕ) : ℤ) else 0) =
      (fun n p i => ((tSC n p 5 i : ℕ) : ℤ)) := by
    funext n p i
    rw [tSC_range n p 5 i (W1kSrcC.phC n p) rfl]
    by_cases hi : i < Prm.J n
    · rw [ite_eq_left hi, ite_eq_left hi, ePH_val]
    · rw [ite_eq_right hi, ite_eq_right hi]; rfl
  rwa [e] at h

/-! ### The stage bases (natural table `2`) -/

/-- **`sB` through the suffix sum of the level frames.** -/
theorem sB_eq (n p i : ℕ) (hi : i < Prm.J n) : WireC.sB n p (RS.rCh n p) i =
    WireP.oA n p (RS.rCh n p) + (bLv n p i + eSBp.eval (PrmC.aMr n p i)) := by
  rw [eSBp_val]
  show WireP.oA n p (RS.rCh n p) + (AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
    (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) + i * AddrC.nZL n p) +
    LevelC.oB (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) = _
  have hb : AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
      (PrmB.eS n p) (Prm.J n) (i + 1) = bLv n p i := by
    rw [bL_sum _ _ _ _ _ _ _ _ _ _ (by omega)]
    unfold bLv cv
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PrmC.PL_length]
  rw [hb]; ring

def preB (b : ℕ) : Prog :=
  .seq (evPL b 4 (b + 4) (b + 300) (b + 150) [eOA]) (.ins (.mov (.reg (b + 151)) (.imm 0)))

def uB (A b : ℕ) : Prog :=
  .seq (.ins (.op .add (.reg (b + 152)) (.reg (b + 151)) (.reg (b + 120))))
  (.seq (.ins (.op .add (.reg (b + 152)) (.reg (b + 152)) (.reg (b + 150))))
  (.seq (.ins (.mov (.idx A (b + 105)) (.reg (b + 152))))
    (.ins (.op .add (.reg (b + 151)) (.reg (b + 151)) (.reg (b + 121))))))

def sbP (A b : ℕ) : Prog := lvRunP b (preB b) [eSBp, eC] (uB A b)

/-- The table of stage bases after `k` levels. -/
def SBInv (A b n p : ℕ) (s0 : St) (k : ℕ) (s : St) : Prop :=
  (∀ j < b, s.reg j = s0.reg j) ∧ s.out = s0.out ∧ (∀ B, B ≠ A → s.arr B = s0.arr B) ∧
    (∀ i, s.arr A i = if Prm.J n - k ≤ i ∧ i < Prm.J n then ((WireC.sB n p (RS.rCh n p) i : ℕ) : ℤ) else 0) ∧
    s.reg (b + 150) = ((WireP.oA n p (RS.rCh n p) : ℕ) : ℤ) ∧ s.reg (b + 151) = ((lsum eC n p (Prm.J n - k) : ℕ) : ℤ)

def uBCost (n p Zj : ℕ) : ℕ :=
  3 * (3 * (Zj + (DL n p + 2) + 1) + cB (DL n p + 2)) + 5 * (Zj + DL n p + 2 + (DL n p + 2) + 1)

set_option maxHeartbeats 2000000 in
theorem uB_step (A b Zj n p : ℕ) (s0 : St) (hbZ : b + 20000 < 2 ^ Zj) (hA : A < 2 ^ Zj) (k : ℕ)
    (hk : k < Prm.J n) (s : St) (hs : SBInv A b n p s0 k s) (h5 : s.reg (b + 105) = ((Prm.J n - 1 - k : ℕ) : ℤ))
    (hv : ValsAt (b + 100) [eSBp, eC] (PrmC.aMr n p (Prm.J n - 1 - k)) s) :
    SBInv A b n p s0 (k + 1) ((uB A b).run s).val ∧ (∀ i < b + 120, ((uB A b).run s).val.reg i = s.reg i) ∧
      ((uB A b).run s).cost ≤ uBCost n p Zj := by
  obtain ⟨kr, ko, kB, kA, rO, rS⟩ := hs
  obtain ⟨D1, D2, D3, D4, D5, D6⟩ := DL_facts n p
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  have hT2 := two_DL2 n p
  have hG2 : (2 * Prm.J n + 2) * 2 ^ ZG n p = 2 * (Prm.J n * 2 ^ ZG n p) + 2 * 2 ^ ZG n p := by ring
  have hDD : 2 ^ DL n p ≤ 2 ^ (DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZw : 2 ^ Zj ≤ 2 ^ (Zj + DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDw : 2 ^ (DL n p + 2) ≤ 2 ^ (Zj + DL n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set j := Prm.J n - 1 - k with hj
  have v0 : s.reg (b + 120) = ((eSBp.eval (PrmC.aMr n p j) : ℕ) : ℤ) := by
    have := hv 0 (by simp); simpa using this
  have v1 : s.reg (b + 121) = ((eC.eval (PrmC.aMr n p j) : ℕ) : ℤ) := by
    have := hv 1 (by simp); simpa using this
  have l0 := lt_of_Lt hZ2 eSBp (ltLv eSBp_ok.1 eSBp_ok.2.1 n p j (by omega))
  have l1 := lt_of_Lt hZ2 eC (ltLv eC_ok.1 eC_ok.2.1 n p j (by omega))
  have lO : WireP.oA n p (RS.rCh n p) < 2 ^ ZG n p := by
    have := lt_of_Lt hZ2 eOA (ltG eOA_ok.1 eOA_ok.2.1 n p eOA (by simp)); rwa [eOA_val] at this
  have LS := lsum_le eC_ok.1 eC_ok.2.1 n p (Prm.J n - k)
  have LS' := lsum_le eC_ok.1 eC_ok.2.1 n p (Prm.J n - (k + 1))
  have hJk : (Prm.J n - (Prm.J n - k)) * 2 ^ ZG n p ≤ Prm.J n * 2 ^ ZG n p := Nat.mul_le_mul_right _ (by omega)
  have hJk' : (Prm.J n - (Prm.J n - (k + 1))) * 2 ^ ZG n p ≤ Prm.J n * 2 ^ ZG n p :=
    Nat.mul_le_mul_right _ (by omega)
  have es := lsum_succ eC n p k hk
  -- 1. t := S + v0
  obtain ⟨f1, c1⟩ := opReg (o := .add) (d := b + 152) (x := b + 151) (a := .reg (b + 120)) (s := s) (Zj := Zj)
    (D := DL n p + 2) (vx := lsum eC n p (Prm.J n - k)) (va := eSBp.eval (PrmC.aMr n p j))
    (r := lsum eC n p (Prm.J n - k) + eSBp.eval (PrmC.aMr n p j)) (by omega) (by omega) rS v0
    ⟨by omega, by rw [v0]; simpa using (show eSBp.eval (PrmC.aMr n p j) < 2 ^ (DL n p + 2) by omega)⟩
    (by simp [Op.app]) (by omega) (by omega)
  set s1 := s.setReg (b + 152) ((lsum eC n p (Prm.J n - k) + eSBp.eval (PrmC.aMr n p j) : ℕ) : ℤ) with hs1
  have q1 (i : ℕ) (h : i ≠ b + 152) : s1.reg i = s.reg i := _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h
  -- 2. t := t + o_A
  obtain ⟨f2, c2⟩ := opReg (o := .add) (d := b + 152) (x := b + 152) (a := .reg (b + 150)) (s := s1) (Zj := Zj)
    (D := DL n p + 2) (vx := lsum eC n p (Prm.J n - k) + eSBp.eval (PrmC.aMr n p j))
    (va := WireP.oA n p (RS.rCh n p))
    (r := lsum eC n p (Prm.J n - k) + eSBp.eval (PrmC.aMr n p j) + WireP.oA n p (RS.rCh n p))
    (by omega) (by omega) (by rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]) (by show s1.reg (b + 150) = _; rw [q1 _ (by omega), rO])
    ⟨by omega, by rw [q1 _ (by omega), rO]; exact W1gc.natAbs_cast_lt (by omega)⟩
    (by simp [Op.app]) (by omega) (by omega)
  set s2 := s1.setReg (b + 152)
    ((lsum eC n p (Prm.J n - k) + eSBp.eval (PrmC.aMr n p j) + WireP.oA n p (RS.rCh n p) : ℕ) : ℤ) with hs2
  have hval2 : lsum eC n p (Prm.J n - k) + eSBp.eval (PrmC.aMr n p j) + WireP.oA n p (RS.rCh n p) =
      WireC.sB n p (RS.rCh n p) j := by
    rw [sB_eq n p j (by omega)]
    have : Prm.J n - k = j + 1 := by omega
    have hb : lsum eC n p (j + 1) = bLv n p j := Finset.sum_congr rfl fun j' _ => eC_val n p j'
    rw [this, hb]; ring
  -- 3. A[j] := t
  have r25 : s2.reg (b + 105) = (j : ℤ) := by
    rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q1 _ (by omega), h5]
  obtain ⟨f3, c3⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec A (b + 105) (b + 152) (Zj + DL n p + 2) (DL n p + 2) (by omega) (by omega)
    (by omega) s2 j r25 (by omega) (by rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; exact W1gc.natAbs_cast_lt (by omega))
  set s3 := s2.setArr A j (s2.reg (b + 152)) with hs3
  -- 4. S := S + v1
  obtain ⟨f4, c4⟩ := opReg (o := .add) (d := b + 151) (x := b + 151) (a := .reg (b + 121)) (s := s3) (Zj := Zj)
    (D := DL n p + 2) (vx := lsum eC n p (Prm.J n - k)) (va := eC.eval (PrmC.aMr n p j))
    (r := lsum eC n p (Prm.J n - (k + 1)))
    (by omega) (by omega) (by rw [hs3, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q1 _ (by omega), rS])
    (by show s3.reg (b + 121) = _; rw [hs3, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q1 _ (by omega), v1])
    ⟨by omega, by rw [hs3, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q1 _ (by omega), v1]; simpa using
      (show eC.eval (PrmC.aMr n p j) < 2 ^ (DL n p + 2) by omega)⟩
    (by simp only [Op.app]; rw [es]; push_cast; ring) (by omega) (by omega)
  have hval : ((uB A b).run s).val = s3.setReg (b + 151) ((lsum eC n p (Prm.J n - (k + 1)) : ℕ) : ℤ) := by
    rw [uB, run_seq_val, f1, run_seq_val, f2, run_seq_val, f3, f4]
  have hcost : ((uB A b).run s).cost =
      ((Prog.ins (.op .add (.reg (b + 152)) (.reg (b + 151)) (.reg (b + 120)))).run s).cost +
      (((Prog.ins (.op .add (.reg (b + 152)) (.reg (b + 152)) (.reg (b + 150)))).run s1).cost +
      (((Prog.ins (.mov (.idx A (b + 105)) (.reg (b + 152)))).run s2).cost +
        ((Prog.ins (.op .add (.reg (b + 151)) (.reg (b + 151)) (.reg (b + 121)))).run s3).cost)) := by
    rw [uB, run_seq_cost, f1, run_seq_cost, f2, run_seq_cost, f3]
  have fr (i : ℕ) (h1 : i ≠ b + 151) (h2 : i ≠ b + 152) :
      (s3.setReg (b + 151) ((lsum eC n p (Prm.J n - (k + 1)) : ℕ) : ℤ)).reg i = s.reg i := by
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h1, hs3, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h2, q1 _ h2]
  rw [hval]
  refine ⟨⟨fun i hi => by rw [fr i (by omega) (by omega), kr i hi],
    by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs3, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ko],
    fun B hB => by rw [W1gc.setReg_arr, hs3, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hB, hs2, W1gc.setReg_arr, hs1,
      _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, kB B hB], fun i => ?_, by rw [fr _ (by omega) (by omega), rO],
    by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]⟩, fun i hi => fr i (by omega) (by omega), by rw [hcost]; unfold uBCost; omega⟩
  rw [W1gc.setReg_arr, hs3, _root_.LinearQuerySynthesis.IBC.W12m.setArr_arr_self, hs2, W1gc.setReg_arr, hs1, W1gc.setReg_arr, kA i]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left (by omega), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, hval2, hij]
  · rw [ite_eq_right hij]
    by_cases hin : Prm.J n - k ≤ i ∧ i < Prm.J n
    · rw [ite_eq_left hin, ite_eq_left (by omega)]
    · rw [ite_eq_right hin, ite_eq_right (by omega)]

end W12p

end IBC

end LinearQuerySynthesis

