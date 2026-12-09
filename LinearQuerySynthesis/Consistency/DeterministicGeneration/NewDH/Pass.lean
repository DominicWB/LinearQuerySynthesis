import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.PassVD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.ShadowY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.StageYW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.Stage
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.BlocksV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.HintVH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.PassV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Blocks
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.F1bZSide
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Fold
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Pass
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Reloc

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.W11z

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 D11G W12l

def PassStmtVDH (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Dc : CData) (Y : TStageY) (qY : YGen.YP) (e : Bool)
    (gL : ℕ) : Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin → ∀ (Z Zb v : ℕ),
    c₀ ≤ Z → Z ≤ Zb → Zb < 2 ^ Z → v < 2 ^ Z → 64 * (NszD SS Y n p Uin + Lay.aL T + 64) < 2 ^ Z →
    (∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 Z Zb [] st.1) →
    (∀ j < 4, j ≠ 2 → xpLtV ((Ds j).E n p Uin) Z Zb [] (Ds j).q) →
    ycm.LtY ((Ds 2).E n p Uin) Z Zb qY →
    (∀ j < 4, ∀ q < (SS j).nIn n p Uin, (Ds j).tS.Lt ((Ds j).ES n p Uin) [q] Z) →
    ChOff (chCut n p) Z (Prm.J n) (WireP.oA n p (RS.rCh n p)) →
    Triple (fun s => s.reg 42 = Z ∧ s.reg 43 = Zb ∧ s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧ Base T SS Ds n p Uin s ∧
        (∀ i, s.arr 2 i = 0) ∧ ∀ A, gL ≤ A → A < gL + 7 * (2 + 2 * T) → ∀ i, s.arr A i = 0)
      P
      (fun s s' => s'.reg 42 = s.reg 42 ∧ s'.reg 43 = s.reg 43 ∧ s'.out = s.out ++ (tape1 e v n p Uin ++ (tapeJD SS Y e v n p Uin 0 ++
          (tapeJD SS Y e v n p Uin 1 ++ (tapeJD SS Y e v n p Uin 2 ++ tapeJD SS Y e v n p Uin 3)))) ∧
        s'.reg Lay.rB = bseD SS Y n p Uin 4 ∧ (∀ j < 4, s'.reg (Lay.rO j) = oJD SS Y n p Uin j) ∧
        s'.reg (Lay.bF + 5) = tEnd SS n p Uin ∧ (∀ i, tEnd SS n p Uin ≤ i → s'.arr 2 i = 0) ∧
        Base T SS Ds n p Uin s' ∧ Fr T gL s s' ∧
        (Y.outW n p Uin).headD 0 < krJ SS n p Uin 2 + (Y.circ n p Uin).length)
      (fCostV n p Uin (K * (v + cB Z)) Z (K * cB Zb) +
          (gCostV SS Ds n p Uin (K * (v + cB Z)) Z (K * cB Zb) 0 +
          (gCostV SS Ds n p Uin (K * (v + cB Z)) Z (K * cB Zb) 1 +
          (yCostV qY ((Ds 2).E n p Uin) (K * (v + cB Z)) Z (K * cB Zb) +
            gCostV SS Ds n p Uin (K * (v + cB Z)) Z (K * cB Zb) 3))) +
        K * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) + K * (NszD SS Y n p Uin + 1) * (v + cB Z))

theorem pass_holdsVDH {Bd : ℕ → ℕ → ℕ} {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {Dc : CData} {e : Bool}
    {gL : ℕ} {Y : TStageY} {qY : YGen.YP} (hgL : Lay.gB T 15 ≤ gL) (hS : ∀ j < 4, SOKV Bd (SS j) T (Ds j))
    (hF : FirstStmtVW T SS Ds Dc e gL) (hT : ∀ j < 4, TableStmtV T SS Ds j)
    (hG : ∀ j < 4, j ≠ 2 → StageStmtVW T SS Ds e j) (hGY : StageStmtVYW T SS Ds Y qY e 2) :
    PassStmtVDH T SS Ds Dc Y qY e gL := by
  obtain ⟨P2, K2, c2, h2⟩ := hF
  obtain ⟨P30, K30, c30, h30⟩ := hT 0 (by decide)
  obtain ⟨P31, K31, c31, h31⟩ := hT 1 (by decide)
  obtain ⟨P32, K32, c32, h32⟩ := hT 2 (by decide)
  obtain ⟨P33, K33, c33, h33⟩ := hT 3 (by decide)
  obtain ⟨P40, K40, c40, h40⟩ := hG 0 (by decide) (by decide)
  obtain ⟨P41, K41, c41, h41⟩ := hG 1 (by decide) (by decide)
  obtain ⟨P42, K42, c42, h42⟩ := hGY
  obtain ⟨P43, K43, c43, h43⟩ := hG 3 (by decide) (by decide)
  refine ⟨.seq P2 (.seq P30 (.seq P31 (.seq P32 (.seq P33 (.seq P40 (.seq P41 (.seq P42 P43))))))),
    2 * (K2 + K30 + K31 + K32 + K33 + K40 + K41 + K42 + K43) + 1,
    c2 + c30 + c31 + c32 + c33 + c40 + c41 + c42 + c43, ?_⟩
  intro n p Uin hA Z Zb v hZ hZb hZbl hv hN hF1 hQ hQY hSrc hOff
  rintro s ⟨hz42, hz43, h0, h3, hBase, h2z, hgz⟩
  have hc : ∀ c, c ≤ c2 + c30 + c31 + c32 + c33 + c40 + c41 + c42 + c43 → c ≤ Z :=
    fun c h => le_trans h hZ
  -- sizes
  have hwc := wordCirc_le_base2 n p Uin
  have hwA : (WireM.wordCirc n p (RS.rCh n p) Uin).length + Aw n p ≤ WireM.base2 n p (RS.rCh n p) Uin := by
    have : (WireM.gates1 n p (RS.rCh n p) Uin).length = (WireM.wordCirc n p (RS.rCh n p) Uin).length := by
      simp [WireM.gates1]
    show _ ≤ Aw n p + _
    omega
  have hNs : NszD SS Y n p Uin = WireM.base2 n p (RS.rCh n p) Uin + stH₁ n p Uin +
      (((SS 0).circ n p Uin).length + (SS 0).sz n p Uin) + (((SS 1).circ n p Uin).length + (SS 1).sz n p Uin) +
      ((Y.circ n p Uin).length + Y.sz n p Uin + (SS 2).sz n p Uin) +
      (((SS 3).circ n p Uin).length + (SS 3).sz n p Uin) := rfl
  have hk : ∀ j, krJ SS n p Uin j ≤ (SS j).sz n p Uin := fun j => kr_le_stH _ _ _
  have ht : ∀ j, (SS j).nIn n p Uin + ((SS j).prog n p Uin).length ≤ (SS j).sz n p Uin :=
    fun j => _root_.LinearQuerySynthesis.IBC.W1k.stH_ge _ _ _
  have hY2 := TStageY_nIn_prog_le Y n p Uin
  have ht1 : WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length ≤
      stH₁ n p Uin := _root_.LinearQuerySynthesis.IBC.W1k.stH_ge _ _ _
  have hb0 : bseD SS Y n p Uin 0 = WireM.base2 n p (RS.rCh n p) Uin := rfl
  have hb1 : bseD SS Y n p Uin 1 = WireM.base2 n p (RS.rCh n p) Uin + ((SS 0).circ n p Uin).length := rfl
  have hb2 : bseD SS Y n p Uin 2 = bseD SS Y n p Uin 1 + ((SS 1).circ n p Uin).length := rfl
  have hb3 : bseD SS Y n p Uin 3 = bseD SS Y n p Uin 2 + (Y.circ n p Uin).length := rfl
  have hb4 : bseD SS Y n p Uin 4 = bseD SS Y n p Uin 3 + ((SS 3).circ n p Uin).length := rfl
  have htab : ∀ j < 4, ∀ t < krJ SS n p Uin j, tabJ SS n p Uin j t < 2 ^ Z := fun j hj t ht' => by
    have := tabJ_ltV (hS j hj) hA ht'; omega
  have hlay : ∀ j < 4, Lay.aX j < 8 := fun j hj => by unfold Lay.aX; omega
  have hrO : ∀ j < 4, 16 ≤ Lay.rO j ∧ Lay.rO j < 44 ∧ ¬ BReg (Lay.rO j) := fun j hj => by
    unfold Lay.rO BReg; omega
  have hrB : ¬ BReg Lay.rB ∧ 16 ≤ Lay.rB ∧ Lay.rB < 44 := by unfold BReg Lay.rB; omega
  -- 1. the first stage
  obtain ⟨⟨f1enc, f1out, f1rB, f1k⟩, k1⟩ := h2 n p Uin hA Z Zb v (hc c2 (by omega)) hZb hZbl hv (by omega) hF1 hOff s
    ⟨hz42, hz43, h0, h3, hBase, h2z, hgz⟩
  set s1 := (P2.run s).val with hs1
  have fr1 : Fr T gL s s1 := Fr_of_keep f1k (fun r hr h => by unfold BReg at hr; unfold Lay.rB at h; omega)
    (fun A _ h8 hg h => by omega)
  have bs1 := Base_of_Fr hgL hBase fr1
  -- 2. the tables
  obtain ⟨⟨t0A, t0enc, t0out, t0k⟩, k30⟩ := h30 n p Uin hA Z (hc c30 (by omega)) (by omega) (hSrc 0 (by decide)) s1 ⟨f1enc, bs1⟩
  set s2 := (P30.run s1).val with hs2
  have fr2 : Fr T gL s1 s2 := Fr_of_keep t0k (fun _ _ h => h) (fun A _ h8 _ h => by rw [h] at h8; unfold Lay.aX at h8; omega)
  have bs2 := Base_of_Fr hgL bs1 fr2
  obtain ⟨⟨t1A, t1enc, t1out, t1k⟩, k31⟩ := h31 n p Uin hA Z (hc c31 (by omega)) (by omega) (hSrc 1 (by decide)) s2 ⟨t0enc, bs2⟩
  set s3 := (P31.run s2).val with hs3
  have fr3 : Fr T gL s2 s3 := Fr_of_keep t1k (fun _ _ h => h) (fun A _ h8 _ h => by rw [h] at h8; unfold Lay.aX at h8; omega)
  have bs3 := Base_of_Fr hgL bs2 fr3
  obtain ⟨⟨t2A, t2enc, t2out, t2k⟩, k32⟩ := h32 n p Uin hA Z (hc c32 (by omega)) (by omega) (hSrc 2 (by decide)) s3 ⟨t1enc, bs3⟩
  set s4 := (P32.run s3).val with hs4
  have fr4 : Fr T gL s3 s4 := Fr_of_keep t2k (fun _ _ h => h) (fun A _ h8 _ h => by rw [h] at h8; unfold Lay.aX at h8; omega)
  have bs4 := Base_of_Fr hgL bs3 fr4
  obtain ⟨⟨t3A, t3enc, t3out, t3k⟩, k33⟩ := h33 n p Uin hA Z (hc c33 (by omega)) (by omega) (hSrc 3 (by decide)) s4 ⟨t2enc, bs4⟩
  set s5 := (P33.run s4).val with hs5
  have fr5 : Fr T gL s4 s5 := Fr_of_keep t3k (fun _ _ h => h) (fun A _ h8 _ h => by rw [h] at h8; unfold Lay.aX at h8; omega)
  have bs5 := Base_of_Fr hgL bs4 fr5
  -- the tables in place for the stages
  have hX : ∀ j < 4, ∀ t < krJ SS n p Uin j, ∀ st : St, (st = s5) →
      st.arr (Lay.aX j) t = (tabJ SS n p Uin j t : ℤ) := by
    intro j hj t ht' st hst
    subst hst
    have e : tabJ SS n p Uin j t = tabW (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p)) ((SS j).W n p Uin) (fin1 n p (RS.rCh n p) Uin).2.1
        (fin1 n p (RS.rCh n p) Uin).2.2.1 ((SS j).src n p Uin) t := by
      unfold tabJ; rw [srcW_fold]
    rw [e]
    interval_cases j
    · rw [t3k.2 _ (by unfold Lay.aL Lay.gB; unfold Lay.aX; omega) (by unfold Lay.aX; omega),
        t2k.2 _ (by unfold Lay.aL Lay.gB; unfold Lay.aX; omega) (by unfold Lay.aX; omega),
        t1k.2 _ (by unfold Lay.aL Lay.gB; unfold Lay.aX; omega) (by unfold Lay.aX; omega)]
      exact t0A t ht'
    · rw [t3k.2 _ (by unfold Lay.aL Lay.gB; unfold Lay.aX; omega) (by unfold Lay.aX; omega),
        t2k.2 _ (by unfold Lay.aL Lay.gB; unfold Lay.aX; omega) (by unfold Lay.aX; omega)]
      exact t1A t ht'
    · rw [t3k.2 _ (by unfold Lay.aL Lay.gB; unfold Lay.aX; omega) (by unfold Lay.aX; omega)]
      exact t2A t ht'
    · exact t3A t ht'
  -- the first stage's final `t` and array 2
  obtain ⟨-, -, -, -, e5t, -, -, e5a⟩ := t3enc
  obtain ⟨hf1t, -, hf1v⟩ := fin1_eq n p (RS.rCh n p) Uin
  have hz5 : ∀ i, WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length ≤ i →
      s5.arr 2 i = 0 := fun i hi => by
    rw [e5a i, hf1v]
    have : xletsReg (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) i = i :=
      xletsComp_env_out _ id _ _ i (Or.inr hi)
    rw [this]; simp
  have fr15 : Fr T gL s1 s5 := (fr2.trans fr3).trans (fr4.trans fr5)
  have fr05 : Fr T gL s s5 := fr1.trans fr15
  have q5 : s5.reg 42 = Z ∧ s5.reg 43 = Zb := by
    refine ⟨?_, ?_⟩ <;> rw [t3k.1 _ (by omega) id, t2k.1 _ (by omega) id, t1k.1 _ (by omega) id,
      t0k.1 _ (by omega) id, f1k.1 _ (by omega) (by unfold Lay.rB; omega)] <;> assumption
  have rB5 : s5.reg Lay.rB = WireM.base2 n p (RS.rCh n p) Uin := by
    rw [t3k.1 _ (by omega) id, t2k.1 _ (by omega) id, t1k.1 _ (by omega) id, t0k.1 _ (by omega) id]; exact f1rB
  -- 3. the stages
  obtain ⟨⟨g0out, g0rB, g0rO, g0t, g0z, g0k⟩, k40⟩ := h40 n p Uin hA Z Zb v (bseD SS Y n p Uin 0)
    (WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length) (tabJ SS n p Uin 0)
    (hc c40 (by omega)) hZb hZbl hv (by have := hk 0; omega) (htab 0 (by decide)) (hQ 0 (by decide) (by decide)) s5
    ⟨q5.1, q5.2, by rw [fr05.1 0 (Or.inl rfl)]; exact h0, by rw [fr05.1 3 (Or.inr (Or.inl rfl))]; exact h3, bs5, rB5,
      by rw [e5t, hf1t], hz5, fun t ht' => hX 0 (by decide) t ht' s5 rfl⟩
  set s6 := (P40.run s5).val with hs6
  have q6 : s6.reg 42 = Z ∧ s6.reg 43 = Zb :=
    ⟨by rw [g0k.1 42 (by omega) (by unfold Lay.rB Lay.rO; omega)]; exact q5.1,
      by rw [g0k.1 43 (by omega) (by unfold Lay.rB Lay.rO; omega)]; exact q5.2⟩
  have frG : ∀ {j : ℕ} {t t' : St}, Keep T (fun r => r = Lay.rB ∨ r = Lay.rO j) (fun A => A = 0 ∨ A = 1 ∨ A = 2) t t' →
      Fr T gL t t' := fun hk =>
    Fr_of_keep hk (fun r hr h => by unfold BReg at hr; unfold Lay.rB Lay.rO at h; omega) (fun A _ h8 _ h => by omega)
  have fr6 := frG g0k
  have bs6 := Base_of_Fr hgL bs5 fr6
  have fr06 := fr05.trans fr6
  have hXk : ∀ {j j' : ℕ} {t t' : St}, j < 4 →
      Keep T (fun r => r = Lay.rB ∨ r = Lay.rO j') (fun A => A = 0 ∨ A = 1 ∨ A = 2) t t' →
      t'.arr (Lay.aX j) = t.arr (Lay.aX j) := fun hj hk =>
    hk.2 _ (by unfold Lay.aL Lay.gB; unfold Lay.aX; omega) (by unfold Lay.aX; omega)
  have hOk : ∀ {j j' : ℕ} {t t' : St}, j < 4 → j' < 4 → j ≠ j' →
      Keep T (fun r => r = Lay.rB ∨ r = Lay.rO j') (fun A => A = 0 ∨ A = 1 ∨ A = 2) t t' →
      t'.reg (Lay.rO j) = t.reg (Lay.rO j) := fun hj hj' hne hk =>
    hk.1 _ (by unfold Lay.rO; omega) (by unfold Lay.rB Lay.rO; omega)
  obtain ⟨⟨g1out, g1rB, g1rO, g1t, g1z, g1k⟩, k41⟩ := h41 n p Uin hA Z Zb v (bseD SS Y n p Uin 1)
    ((SS 0).nIn n p Uin + ((SS 0).prog n p Uin).length) (tabJ SS n p Uin 1)
    (hc c41 (by omega)) hZb hZbl hv (by have := hk 1; have := ht 0; omega) (htab 1 (by decide))
    (hQ 1 (by decide) (by decide)) s6
    ⟨q6.1, q6.2, by rw [fr06.1 0 (Or.inl rfl)]; exact h0, by rw [fr06.1 3 (Or.inr (Or.inl rfl))]; exact h3, bs6, g0rB,
      g0t, g0z, fun t ht' => by rw [hXk (by decide) g0k]; exact hX 1 (by decide) t ht' s5 rfl⟩
  set s7 := (P41.run s6).val with hs7
  have q7 : s7.reg 42 = Z ∧ s7.reg 43 = Zb :=
    ⟨by rw [g1k.1 42 (by omega) (by unfold Lay.rB Lay.rO; omega)]; exact q6.1,
      by rw [g1k.1 43 (by omega) (by unfold Lay.rB Lay.rO; omega)]; exact q6.2⟩
  have fr7 := frG g1k
  have bs7 := Base_of_Fr hgL bs6 fr7
  have fr07 := fr06.trans fr7
  obtain ⟨⟨g2out, g2rB, g2rO, g2t, g2z, g2hd, g2k⟩, k42⟩ := h42 n p Uin hA Z Zb v (bseD SS Y n p Uin 2)
    ((SS 1).nIn n p Uin + ((SS 1).prog n p Uin).length) (tabJ SS n p Uin 2)
    (hc c42 (by omega)) hZb hZbl hv (by have := ht 1; omega) (htab 2 (by decide)) hQY s7
    ⟨q7.1, q7.2, by rw [fr07.1 0 (Or.inl rfl)]; exact h0, by rw [fr07.1 3 (Or.inr (Or.inl rfl))]; exact h3, bs7, g1rB,
      g1t, g1z, fun t ht' => by
        rw [hXk (by decide) g1k, hXk (by decide) g0k]; exact hX 2 (by decide) t ht' s5 rfl⟩
  set s8 := (P42.run s7).val with hs8
  have q8 : s8.reg 42 = Z ∧ s8.reg 43 = Zb :=
    ⟨by rw [g2k.1 42 (by omega) (by unfold Lay.rB Lay.rO; omega)]; exact q7.1,
      by rw [g2k.1 43 (by omega) (by unfold Lay.rB Lay.rO; omega)]; exact q7.2⟩
  have fr8 := frG g2k
  have bs8 := Base_of_Fr hgL bs7 fr8
  have fr08 := fr07.trans fr8
  obtain ⟨⟨g3out, g3rB, g3rO, g3t, g3z, g3k⟩, k43⟩ := h43 n p Uin hA Z Zb v (bseD SS Y n p Uin 3)
    (Y.nIn n p Uin + (Y.prog n p Uin).length) (tabJ SS n p Uin 3)
    (hc c43 (by omega)) hZb hZbl hv (by have := hk 3; omega) (htab 3 (by decide)) (hQ 3 (by decide) (by decide)) s8
    ⟨q8.1, q8.2, by rw [fr08.1 0 (Or.inl rfl)]; exact h0, by rw [fr08.1 3 (Or.inr (Or.inl rfl))]; exact h3, bs8, g2rB,
      g2t, g2z, fun t ht' => by
        rw [hXk (by decide) g2k, hXk (by decide) g1k, hXk (by decide) g0k]; exact hX 3 (by decide) t ht' s5 rfl⟩
  set s9 := (P43.run s8).val with hs9
  have fr9 := frG g3k
  -- the run
  have hrun : (Prog.seq P2 (.seq P30 (.seq P31 (.seq P32 (.seq P33 (.seq P40 (.seq P41 (.seq P42 P43)))))))).run s =
      ⟨s9, (P2.run s).cost + ((P30.run s1).cost + ((P31.run s2).cost + ((P32.run s3).cost + ((P33.run s4).cost +
        ((P40.run s5).cost + ((P41.run s6).cost + ((P42.run s7).cost + (P43.run s8).cost)))))))⟩ := rfl
  rw [hrun]
  dsimp only
  refine ⟨⟨by rw [g3k.1 42 (by omega) (by unfold Lay.rB Lay.rO; omega)]; exact q8.1.trans hz42.symm,
    by rw [g3k.1 43 (by omega) (by unfold Lay.rB Lay.rO; omega)]; exact q8.2.trans hz43.symm,
    ?_, g3rB, fun j hj => ?_, g3t, g3z, Base_of_Fr hgL bs8 fr9, fr08.trans fr9, g2hd⟩, ?_⟩
  · rw [g3out, g2out, g1out, g0out, t3out, t2out, t1out, t0out, f1out]
    simp only [List.append_assoc]
    rfl
  · interval_cases j
    · rw [hOk (by decide) (by decide) (by decide) g3k, hOk (by decide) (by decide) (by decide) g2k,
        hOk (by decide) (by decide) (by decide) g1k, g0rO]; rfl
    · rw [hOk (by decide) (by decide) (by decide) g3k, hOk (by decide) (by decide) (by decide) g2k, g1rO]; rfl
    · rw [hOk (by decide) (by decide) (by decide) g3k, g2rO]; rfl
    · rw [g3rO]; rfl
  · -- the cost
    set V := v + cB Z with hV
    set N := NszD SS Y n p Uin with hN'
    set Kt := 2 * (K2 + K30 + K31 + K32 + K33 + K40 + K41 + K42 + K43) + 1 with hKt
    have hcb : cB Z ≤ V := by omega
    have m1 : fCostV n p Uin (K2 * V) Z (K2 * cB Zb) ≤ fCostV n p Uin (Kt * V) Z (Kt * cB Zb) :=
      stepsCostMV_mono _ _ _ (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)) _ _
    have mG : ∀ j, ∀ Kj, Kj ≤ K2 + K30 + K31 + K32 + K33 + K40 + K41 + K42 + K43 →
        gCostV SS Ds n p Uin (Kj * V) Z (Kj * cB Zb) j ≤ gCostV SS Ds n p Uin (Kt * V) Z (Kt * cB Zb) j :=
      fun j Kj h => stepsCostMV_mono _ _ _ (Nat.mul_le_mul_right _ (by omega))
        (Nat.mul_le_mul_right _ (by omega)) _ _
    have m0 := mG 0 K40 (by omega)
    have m1' := mG 1 K41 (by omega)
    have m2 : yCostV qY ((Ds 2).E n p Uin) (K42 * V) Z (K42 * cB Zb) ≤
        yCostV qY ((Ds 2).E n p Uin) (Kt * V) Z (Kt * cB Zb) :=
      yCostV_mono _ _ (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
    have m3 := mG 3 K43 (by omega)
    have mL : K2 * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) ≤ Kt * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have a1 : K2 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * V ≤ K2 * (N + 1) * V :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have aT : ∀ (Kj j : ℕ), krJ SS n p Uin j ≤ N → Kj * (krJ SS n p Uin j + 1) * cB Z ≤ Kj * (N + 1) * V :=
      fun Kj j h => Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hcb
    have aT0 := aT K30 0 (by have := hk 0; omega)
    have aT1 := aT K31 1 (by have := hk 1; omega)
    have aT2 := aT K32 2 (by have := hk 2; omega)
    have aT3 := aT K33 3 (by have := hk 3; omega)
    have aG : ∀ (Kj x : ℕ), x ≤ 2 * (N + 1) → Kj * x * V ≤ 2 * (Kj * (N + 1) * V) := fun Kj x h => by
      calc Kj * x * V ≤ Kj * (2 * (N + 1)) * V := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
        _ = 2 * (Kj * (N + 1) * V) := by ring
    have aG0 := aG K40 (WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length +
      ((SS 0).circ n p Uin).length + (SS 0).sz n p Uin + 1) (by omega)
    have aG1 := aG K41 ((SS 0).nIn n p Uin + ((SS 0).prog n p Uin).length + ((SS 1).circ n p Uin).length +
      (SS 1).sz n p Uin + 1) (by have := ht 0; omega)
    have aG2 := aG K42 ((SS 1).nIn n p Uin + ((SS 1).prog n p Uin).length + (Y.circ n p Uin).length +
      Y.sz n p Uin + 1) (by have := ht 1; omega)
    have aG3 := aG K43 (Y.nIn n p Uin + (Y.prog n p Uin).length + ((SS 3).circ n p Uin).length +
      (SS 3).sz n p Uin + 1) (by omega)
    have eK : Kt * (N + 1) * V =
        2 * (K2 * (N + 1) * V) + 2 * (K30 * (N + 1) * V) + 2 * (K31 * (N + 1) * V) + 2 * (K32 * (N + 1) * V) +
          2 * (K33 * (N + 1) * V) + 2 * (K40 * (N + 1) * V) + 2 * (K41 * (N + 1) * V) +
          2 * (K42 * (N + 1) * V) + 2 * (K43 * (N + 1) * V) + (N + 1) * V := by rw [hKt]; ring
    have k1' : (P2.run s).cost ≤ fCostV n p Uin (K2 * V) Z (K2 * cB Zb) + K2 * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) +
        K2 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * V := k1
    have k40' : (P40.run s5).cost ≤ gCostV SS Ds n p Uin (K40 * V) Z (K40 * cB Zb) 0 + K40 * (WireP.nIn n p (RS.rCh n p) +
        (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length + ((SS 0).circ n p Uin).length +
        (SS 0).sz n p Uin + 1) * V := by
      have := k40; unfold gCostV krJ; omega
    have k41' : (P41.run s6).cost ≤ gCostV SS Ds n p Uin (K41 * V) Z (K41 * cB Zb) 1 + K41 * ((SS 0).nIn n p Uin +
        ((SS 0).prog n p Uin).length + ((SS 1).circ n p Uin).length + (SS 1).sz n p Uin + 1) * V := by
      have := k41; unfold gCostV krJ; omega
    have k42' : (P42.run s7).cost ≤ yCostV qY ((Ds 2).E n p Uin) (K42 * V) Z (K42 * cB Zb) + K42 *
        ((SS 1).nIn n p Uin + ((SS 1).prog n p Uin).length + (Y.circ n p Uin).length + Y.sz n p Uin + 1) * V := k42
    have k43' : (P43.run s8).cost ≤ gCostV SS Ds n p Uin (K43 * V) Z (K43 * cB Zb) 3 + K43 * (Y.nIn n p Uin +
        (Y.prog n p Uin).length + ((SS 3).circ n p Uin).length + (SS 3).sz n p Uin + 1) * V := by
      have := k43; unfold gCostV krJ; omega
    have k30' : (P30.run s1).cost ≤ K30 * (krJ SS n p Uin 0 + 1) * cB Z := k30
    have k31' : (P31.run s2).cost ≤ K31 * (krJ SS n p Uin 1 + 1) * cB Z := k31
    have k32' : (P32.run s3).cost ≤ K32 * (krJ SS n p Uin 2 + 1) * cB Z := k32
    have k33' : (P33.run s4).cost ≤ K33 * (krJ SS n p Uin 3 + 1) * cB Z := k33
    rw [eK]
    omega

end LinearQuerySynthesis.IBC.W11z
