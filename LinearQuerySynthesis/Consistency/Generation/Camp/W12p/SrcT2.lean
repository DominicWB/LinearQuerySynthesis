import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.SrcT1

set_option autoImplicit false

/-!
# The stage bases and the level bases of `envSrcC` (natural tables `2`, `1`)

* `preE e b`: the value of `e` over `aG` into register `b + 150`, `b + 151:= 0`; **`preE_ht`**;
* **`tab2`**: the stage bases (`sbP`);
* Downstream in `W12p/SrcT4.lean`: `tab1` (the level bases `iB i = n_C - Σ_{i ≤ i' < J} nB i'`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/-- One number over `aG` into `b + 150` and a zero accumulator in `b + 151`. -/
def preE (e : AE) (b : ℕ) : Prog :=
  .seq (evPL b 4 (b + 4) (b + 300) (b + 150) [e]) (.ins (.mov (.reg (b + 151)) (.imm 0)))

def preECost (n p Zj : ℕ) (e : AE) : ℕ := 8 * (AE.opsL [e] + 1) * AE.opC (ZG n p) * cB Zj + 2 * (Zj + DL n p + 1)

/-- The frame and the two registers after `preE`. -/
def PreR (b n p : ℕ) (s0 : St) (v : ℕ) (s : St) : Prop :=
  At6 b n p s ∧ (∀ j < b, s.reg j = s0.reg j) ∧ s.arr = s0.arr ∧ s.out = s0.out ∧
    s.reg (b + 150) = (v : ℤ) ∧ s.reg (b + 151) = 0

theorem preE_ht (e : AE) (he : wfL 1 caG [e] = true ∧ mxL caG [e] ≤ 50000 ∧ opsL [e] ≤ 1000)
    (b Zj n p : ℕ) (s0 : St) (hbZ : b + 20000 < 2 ^ Zj) :
    W1gc.HT (AtOK b n p s0) (preE e b) (fun s => At6 b n p s ∧ PreR b n p s0 (e.eval (aG n p)) s)
      (preECost n p Zj e) := by
  intro s ⟨⟨kr, ka, ko⟩, rb, rb1, rb2, rb3, rb4, rb5⟩
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  have hscr : b + 300 + scrL [e] < 2 ^ Zj := by unfold scrL; omega
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := evPL_spec b 4 (b + 4) (b + 300) (aG n p) (ZG n p) Zj (by simp [aG])
    (by omega) (by omega) hZ2 [e] (b + 150) (by simp) (by simp) (by simp) (ltG he.1 he.2.1 n p) hscr s
    ⟨fun i hi => by
      rcases i with _ | _ | _ | _ | i
      · simpa [aG] using rb
      · simpa [aG] using rb1
      · simpa [aG] using rb2
      · simpa [aG] using rb3
      · exact absurd hi (by simp [aG]), rb4⟩
  set s1 := ((evPL b 4 (b + 4) (b + 300) (b + 150) [e]).run s).val with hs1
  have q1 (i : ℕ) (h : i < b + 150 ∨ (b + 151 ≤ i ∧ i < b + 300)) : s1.reg i = s.reg i :=
    v2 i (by simp; omega) (by omega)
  have hv : (e.eval (aG n p)) < 2 ^ DL n p :=
    lt_of_lt_of_le (lt_of_Lt hZ2 e (ltG he.1 he.2.1 n p e (by simp))) (DL_facts n p).2.2.2.2.1
  obtain ⟨g1, c1⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movI_spec (b + 151) 0 Zj (DL n p) (by omega) (by simp) s1
  have hval : ((preE e b).run s).val = s1.setReg (b + 151) 0 := by rw [preE, run_seq_val, ← hs1, g1]
  have hcost : ((preE e b).run s).cost = ((evPL b 4 (b + 4) (b + 300) (b + 150) [e]).run s).cost +
      ((Prog.ins (.mov (.reg (b + 151)) (.imm 0))).run s1).cost := by rw [preE, run_seq_cost, ← hs1]
  have fr (i : ℕ) (h : i < b + 150) : (s1.setReg (b + 151) 0).reg i = s.reg i := by
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q1 i (Or.inl h)]
  have h6 : At6 b n p (s1.setReg (b + 151) 0) :=
    ⟨by rw [fr _ (by omega), rb], by rw [fr _ (by omega), rb1], by rw [fr _ (by omega), rb2],
      by rw [fr _ (by omega), rb3], by rw [fr _ (by omega), rb4], by rw [fr _ (by omega), rb5]⟩
  rw [hval]
  refine ⟨⟨h6, h6, fun j hj => by rw [fr j (by omega), kr j hj], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, v3, ka],
    by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, v4, ko], ?_, by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]⟩, ?_⟩
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]
    have := v1 0 (by simp); simpa using this
  · rw [hcost]; unfold preECost; simp only [List.length_singleton] at vc; omega

/-- The time of a level program with `preE` and a uniform work charge. -/
theorem prog_le (n p Zi : ℕ) (e : AE) (hops : opsL [e] ≤ 1000) (es : List AE)
    (hes : opsL es + es.length ≤ 2000) (cU : ℕ) (hcU : Prm.J n * cU ≤ 10 ^ 30 * BdG n p * cB Zi) :
    atCost n p (Zi + 12) + (preECost n p (Zi + 12) e + (initCost n p (Zi + 12) + loopCost n p (Zi + 12) es cU)) ≤
      (KN + 10 ^ 45 + 10 ^ 38) * BdG n p * cB Zi := by
  have b1 := base_le n p Zi es hes
  have b2 := ev_le n p Zi [e] (by simp; omega)
  have b3 := small_le n p Zi
  rw [loopCost_eq]
  have e5 : (KN + 10 ^ 45 + 10 ^ 38) * BdG n p * cB Zi =
      (KN + 10 ^ 45) * BdG n p * cB Zi + 10 ^ 38 * (BdG n p * cB Zi) := by ring
  have e6 : 10 ^ 18 * BdG n p * cB Zi = 10 ^ 18 * (BdG n p * cB Zi) := by ring
  have e7 : 10 ^ 36 * BdG n p * cB Zi = 10 ^ 36 * (BdG n p * cB Zi) := by ring
  have e8 : 10 ^ 30 * BdG n p * cB Zi = 10 ^ 30 * (BdG n p * cB Zi) := by ring
  have h9 : 2 * (Zi + 12 + DL n p + 1) ≤ 2 * ((n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := by
    have : Zi + 12 + DL n p + 3 + cB (DL n p + 2) ≤ (n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  unfold preECost
  simp only [List.length_singleton] at b2
  omega

/-! ### The stage bases -/

set_option maxHeartbeats 1000000 in
/-- **Natural table `2` of `envSrcC`**: the stage bases. -/
theorem tab2 : TabW (fun n p i => ((tSC n p 2 i : ℕ) : ℤ)) := by
  refine ⟨fun A b _ => sbP A b, KN + 10 ^ 45 + 10 ^ 38, fun A b a Zi hb hA hZ n p s hs => ?_⟩
  obtain ⟨h0, h1, hz⟩ := hs
  have e4 : 2 ^ (Zi + 12) = 2 ^ Zi * 4096 := by rw [pow_add]; norm_num
  have hbZ : b + 20000 < 2 ^ (Zi + 12) := by rw [e4]; omega
  have hA' : A < 2 ^ (Zi + 12) := by rw [e4]; omega
  have hw2 : wfL 1 PrmC.caM [eSBp, eC] = true := by simp [wfL, eSBp_ok.1, eC_ok.1]
  have hm2 : mxL PrmC.caM [eSBp, eC] ≤ 50000 := by
    have := eSBp_ok.2.1; have := eC_ok.2.1; simp [mxL]; omega
  have hops2 : opsL [eSBp, eC] ≤ 1000 := by have := eSBp_ok.2.2; have := eC_ok.2.2; simp [AE.opsL]; omega
  have H := lvRunP_ht b (Zi + 12) n p (preB b) (preECost n p (Zi + 12) eOA) [eSBp, eC] (uB A b)
    (uBCost n p (Zi + 12)) (PreR b n p s (WireP.oA n p (RS.rCh n p))) (SBInv A b n p s) s (by omega) hbZ
    (by simp) hw2 hm2 hops2 h0 h1
    (by have := preE_ht eOA eOA_ok b (Zi + 12) n p s hbZ; rwa [eOA_val] at this)
    (fun t t' ⟨_, k1, k2, k3, k4, k5⟩ hr ha ho =>
      ⟨fun j hj => by rw [hr j (Or.inl (by omega)), k1 j hj], by rw [ho, k3],
        fun B _ => by rw [ha, k2], fun i => by rw [ha, k2, hz i, ite_eq_right (by omega)],
        by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k4],
        by rw [hr _ (Or.inr ⟨by omega, by omega⟩), k5]; simp [lsum]⟩)
    (fun k t t' ⟨k1, k2, k3, k4, k5, k6⟩ hr ha ho =>
      ⟨fun j hj => by rw [hr j (Or.inl (by omega)), k1 j hj], by rw [ho, k2],
        fun B hB => by rw [ha, k3 B hB], fun i => by rw [ha, k4 i],
        by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k5], by rw [hr _ (Or.inr ⟨by simp, by omega⟩), k6]⟩)
    (fun k hk t ht h5 _ hv => uB_step A b (Zi + 12) n p s hbZ hA' k hk t ht h5 hv)
  obtain ⟨⟨k1, k2, k3, k4, -, -⟩, hc⟩ := H s rfl
  beta_reduce
  rw [show sbP A b = lvRunP b (preB b) [eSBp, eC] (uB A b) from rfl]
  refine ⟨⟨fun i => ?_, k1, fun B _ hB => k3 B hB, k2⟩, ?_⟩
  · rw [k4 i, tSC_range n p 2 i (WireC.sB n p (RS.rCh n p)) rfl]
    by_cases hi : i < Prm.J n
    · rw [ite_eq_left ⟨by omega, hi⟩, ite_eq_left hi]
    · rw [ite_eq_right (by omega), ite_eq_right hi]; rfl
  · refine hc.trans (prog_le n p Zi eOA eOA_ok.2.2 [eSBp, eC] (by
      have := eSBp_ok.2.2; have := eC_ok.2.2; simp [AE.opsL]; omega) _ ?_)
    have hJ := Prm.J_le n
    have b3 := small_le n p Zi
    have hcb : 2 * (DL n p + 2) + 1 ≤ cB (DL n p + 2) := by unfold cB; nlinarith
    have : uBCost n p (Zi + 12) ≤ 20 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) := by
      unfold uBCost; omega
    calc Prm.J n * uBCost n p (Zi + 12) ≤ (180 * (n + 1)) * (20 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) :=
          Nat.mul_le_mul (by omega) this
      _ = 3600 * ((n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := by ring
      _ ≤ 3600 * (10 ^ 18 * BdG n p * cB Zi) := Nat.mul_le_mul_left _ b3
      _ ≤ 10 ^ 30 * BdG n p * cB Zi := by
          have : 3600 * (10 ^ 18 * BdG n p * cB Zi) = 3600 * 10 ^ 18 * (BdG n p * cB Zi) := by ring
          have h2 : 10 ^ 30 * BdG n p * cB Zi = 10 ^ 30 * (BdG n p * cB Zi) := by ring
          rw [this, h2]; exact Nat.mul_le_mul_right _ (by norm_num)

end W12p

end IBC

end LinearQuerySynthesis

