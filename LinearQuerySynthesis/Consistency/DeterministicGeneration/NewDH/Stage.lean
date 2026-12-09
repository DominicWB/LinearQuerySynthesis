import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ah.StmtYwH
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.StageVSQ
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.StageYQ
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.StageYW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.Core
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.DefsVH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.HintVH
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvStmtB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1Skel
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Blocks
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Pass

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace W11z

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin Refined.YC F1bW1i W1k D12 D11G

/-- **B4 for a `TStageY` at position `j`** (see the module docstring). -/
def StageStmtVYH (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Y : TStageY) (q : YGen.YP) (e : Bool) (j : ℕ) :
    Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
    ∀ (Z Zb v B tp : ℕ) (tab : ℕ → ℕ), c₀ ≤ Z → Z ≤ Zb → v < 2 ^ Z →
    4 * ((Y.circ n p Uin).length + Y.sz n p Uin + B + tp + Lay.aL T + 64) < 2 ^ Z →
    (∀ t < (SS j).nIn n p Uin * (SS j).W n p Uin, tab t < 2 ^ Z) →
    ycm.LtY ((Ds j).E n p Uin) Z Zb q →
    Triple (fun s => s.reg 4 = Z ∧ s.reg 5 = Zb ∧ s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧ Base T SS Ds n p Uin s ∧
        s.reg Lay.rB = B ∧ s.reg (Lay.bF + 5) = tp ∧ (∀ i, tp ≤ i → s.arr 2 i = 0) ∧
        ∀ t < (SS j).nIn n p Uin * (SS j).W n p Uin, s.arr (Lay.aX j) t = tab t)
      P
      (fun s s' => s'.out = s.out ++ tapeOf e v ((SS j).nIn n p Uin * (SS j).W n p Uin) B tab (Y.circ n p Uin) ∧
        s'.reg Lay.rB = (B + (Y.circ n p Uin).length : ℕ) ∧
        s'.reg (Lay.rO j) =
          (relocS tab ((SS j).nIn n p Uin * (SS j).W n p Uin) B ((Y.outW n p Uin).headD 0) : ℕ) ∧
        s'.reg (Lay.bF + 5) = (Y.nIn n p Uin + (Y.prog n p Uin).length : ℕ) ∧
        (∀ i, Y.nIn n p Uin + (Y.prog n p Uin).length ≤ i → s'.arr 2 i = 0) ∧
        (Y.outW n p Uin).headD 0 < (SS j).nIn n p Uin * (SS j).W n p Uin + (Y.circ n p Uin).length ∧
        Keep T (fun r => r = Lay.rB ∨ r = Lay.rO j) (fun A => A = 0 ∨ A = 1 ∨ A = 2) s s')
      (yCostV q ((Ds j).E n p Uin) (K * (v + cB Z)) Z (K * cB Zb) +
        K * (tp + (Y.circ n p Uin).length + Y.sz n p Uin + 1) * (v + cB Z))

/-- **The Boolean-block stage's B4 from `F1bVYwH`.** -/
theorem stageVYH_holds (hF : F1bVYwH) {T j : ℕ} (hj : j < 4) {SS : ℕ → TStage} {Ds : ℕ → SData} {Y : TStageY}
    {q : YGen.YP}
    (hSj : ∀ n p Uin, (SS j).W n p Uin = Y.W n p Uin ∧ (SS j).nIn n p Uin = Y.nIn n p Uin ∧
      (SS j).uo n p Uin = Y.uo n p Uin)
    (heval : ∀ n p Uin, AddrP.AdmW n p Uin → q.eval ((Ds j).E n p Uin) [] = Y.prog n p Uin)
    (hokE : W1jB.EnvOKA (Ds j).E T)
    (hok : ∀ n p Uin, AddrP.AdmW n p Uin → YLetsOK (Y.prog n p Uin) (Y.nIn n p Uin))
    (huo : ∀ n p Uin, AddrP.AdmW n p Uin → Y.uo n p Uin < Y.nIn n p Uin + (Y.prog n p Uin).length)
    (hW : ∀ n p Uin, AddrP.AdmW n p Uin → 1 ≤ Y.W n p Uin)
    (hbc : ∀ n p Uin, AddrP.AdmW n p Uin → BcW (Y.W n p Uin) (Y.prog n p Uin)) (e : Bool) :
    StageStmtVYH T SS Ds Y q e j := by
  obtain ⟨Pf, Kf, hPf⟩ := hF
  obtain ⟨cE, hcE⟩ := hokE
  refine ⟨W11q.stagePS (Pf (Lay.gB T (Lay.kT j)) T q 64 (Lay.aL T)) j, Kf + 60,
    64 + Lay.aL T + 8 * (ycm.szY q + 1) + 7, ?_⟩
  intro n p Uin hA Z Zb v B tp tab hZ hZb hv hbig htab hLt
  obtain ⟨eW, eN, eU⟩ := hSj n p Uin
  rw [eW, eN] at htab ⊢
  obtain ⟨-, hTab, -⟩ := hcE n p Uin hA
  have hev := heval n p Uin hA
  have hW1 := hW n p Uin hA
  have hZ7 : 7 ≤ Z := by omega
  have hfr : 64 + Lay.aL T + 8 * (ycm.szY q + 1) < 2 ^ Z := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  set E := (Ds j).E n p Uin with hE
  set W := Y.W n p Uin with hWd
  set nI := Y.nIn n p Uin with hnI
  set prog := Y.prog n p Uin with hprog
  -- the stage's compilation from the initial state (`stage_coreVS2H` in `NewDH/Core.lean`)
  obtain ⟨c, hc⟩ : ∃ c, c = stepVY E q W (nI * W) (nI * W + 1) (nI * W + 2) (inWords W) id nI nI := ⟨_, rfl⟩
  have hc2 : c.2 = yletsComp prog id nI nI := by rw [hc]; simp only [stepVY, hev]
  have hc1 : c.1 = ycomp W (nI * W) (nI * W + 1) (nI * W + 2) (inWords W) nI none (yletsProg nI prog) := by
    rw [hc]; simp only [stepVY, hev]; rfl
  have hcirc : ywcirc W nI (yletsProg nI prog) = Gt.const 0 :: Gt.const 1 :: c.1.1 := by rw [hc1]; rfl
  have hlenP : c.2.1.length = (yletsProg nI prog).length := by rw [hc2]; rfl
  have hsz : W11q.szYS W nI prog = (nI + c.2.1.length + prog.length + 1) * (W + 1) := by rw [hlenP]; rfl
  have hS1 : nI * W ≤ W11q.szYS W nI prog := by rw [hsz]; exact Nat.mul_le_mul (by omega) (by omega)
  have hS2 : (nI + c.2.1.length + 1) * (W + 1) ≤ W11q.szYS W nI prog := by
    rw [hsz]; exact Nat.mul_le_mul_right _ (by omega)
  have hS7 : nI + prog.length ≤ W11q.szYS W nI prog := by
    rw [hsz]; exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hbig' : 4 * ((ywcirc W nI (yletsProg nI prog)).length + W11q.szYS W nI prog + B + tp + Lay.aL T + 64) <
      2 ^ Z := hbig
  have hbig2 := hbig'
  rw [hcirc] at hbig2
  simp only [List.length_cons] at hbig2
  have hk : nI * W + 2 + ((stepVY E q W (nI * W) (nI * W + 1) (nI * W + 2) (inWords W) id nI nI).1.1.length +
      (nI + (stepVY E q W (nI * W) (nI * W + 1) (nI * W + 2) (inWords W) id nI nI).2.1.length + 2) * (W + 1)) <
        2 ^ Z := by
    rw [← hc]
    have : (nI + c.2.1.length + 2) * (W + 1) = (nI + c.2.1.length + 1) * (W + 1) + (W + 1) := by ring
    have : W + 1 ≤ W11q.szYS W nI prog := by rw [hsz]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hok' : YLetsOK (q.eval E []) nI := by rw [hev]; exact hok n p Uin hA
  have ht' : nI + (q.eval E []).length < 2 ^ Z := by rw [hev]; omega
  have hbcq : BcW W (q.eval E []) := by rw [hev]; exact hbc n p Uin hA
  have hS := hPf (Lay.gB T (Lay.kT j)) T q 64 (Lay.aL T) le_rfl (W11q.gB_kT_le hj) (by unfold Lay.gB; omega)
    Z Zb v W (nI * W) (nI * W + 1) (nI * W + 2) nI nI E (inWords W) id hW1 hbcq hZb hfr hLt hTab hok'
    W1k.id_lt ht' (by omega) (by omega) W1k.inWords_lt hk e (nI * W) B tab
  have hcore := W11q.stage_coreVS2H (Pq := Pf (Lay.gB T (Lay.kT j)) T q 64 (Lay.aL T)) (Kf := Kf)
    (szq := ycm.szY q) (obq := ycm.obY E q) (bgq := ycm.bgY E Z q) (q := q) (T := T) hj (e := e) (Z := Z)
    (Zb := Zb) (v := v) (B := B) (tp := tp) (W := W) (nI := nI) (uo := Y.uo n p Uin) (prog := prog) (E := E)
    (tab := tab) hZ7 hW1 hev (hok n p Uin hA) (huo n p Uin hA) hv hbig' htab hS
  refine Triple.weaken hcore ?_ (fun _ _ _ h => h) ?_
  · rintro s ⟨h4z, h5z, h0, h3, hBase, hrB, htp, h2z, hX⟩
    obtain ⟨-, -, -, h4, -, -, h7⟩ := hBase
    refine ⟨h4z, h5z, h0, h3, ?_, ?_, ?_, (h7 j hj).1, hrB, htp, h2z, hX⟩
    · rw [(h4 j hj).1, eW]
    · rw [(h4 j hj).2.1, eN]
    · rw [(h4 j hj).2.2, eU]
  · show _ ≤ yCostV q E ((Kf + 60) * (v + cB Z)) Z ((Kf + 60) * cB Zb) + _
    unfold yCostV
    have e1 : Kf * (ycm.szY q * (ycm.obY E q + 1)) * (v + cB Z) ≤
        ycm.szY q * (ycm.obY E q + 1) * ((Kf + 60) * (v + cB Z)) := by
      calc Kf * (ycm.szY q * (ycm.obY E q + 1)) * (v + cB Z) =
            ycm.szY q * (ycm.obY E q + 1) * (Kf * (v + cB Z)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have e2 : Kf * ycm.szY q * ycm.bgY E Z q * cB Zb ≤ ycm.szY q * ycm.bgY E Z q * ((Kf + 60) * cB Zb) := by
      calc Kf * ycm.szY q * ycm.bgY E Z q * cB Zb = ycm.szY q * ycm.bgY E Z q * (Kf * cB Zb) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have e3 : (Kf + 60) * (tp + (ywcirc W nI (yletsProg nI prog)).length + W11q.szYS W nI prog + 1) * (v + cB Z) =
        (Kf + 60) * (tp + (Y.circ n p Uin).length + Y.sz n p Uin + 1) * (v + cB Z) := rfl
    omega

open W12l

def StageStmtVYW (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Y : TStageY) (q : YGen.YP) (e : Bool) (j : ℕ) :
    Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
    ∀ (Z Zb v B tp : ℕ) (tab : ℕ → ℕ), c₀ ≤ Z → Z ≤ Zb → Zb < 2 ^ Z → v < 2 ^ Z →
    4 * ((Y.circ n p Uin).length + Y.sz n p Uin + B + tp + Lay.aL T + 64) < 2 ^ Z →
    (∀ t < (SS j).nIn n p Uin * (SS j).W n p Uin, tab t < 2 ^ Z) →
    ycm.LtY ((Ds j).E n p Uin) Z Zb q →
    Triple (fun s => s.reg 42 = Z ∧ s.reg 43 = Zb ∧ s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧ Base T SS Ds n p Uin s ∧
        s.reg Lay.rB = B ∧ s.reg (Lay.bF + 5) = tp ∧ (∀ i, tp ≤ i → s.arr 2 i = 0) ∧
        ∀ t < (SS j).nIn n p Uin * (SS j).W n p Uin, s.arr (Lay.aX j) t = tab t)
      P
      (fun s s' => s'.out = s.out ++ tapeOf e v ((SS j).nIn n p Uin * (SS j).W n p Uin) B tab (Y.circ n p Uin) ∧
        s'.reg Lay.rB = (B + (Y.circ n p Uin).length : ℕ) ∧
        s'.reg (Lay.rO j) =
          (relocS tab ((SS j).nIn n p Uin * (SS j).W n p Uin) B ((Y.outW n p Uin).headD 0) : ℕ) ∧
        s'.reg (Lay.bF + 5) = (Y.nIn n p Uin + (Y.prog n p Uin).length : ℕ) ∧
        (∀ i, Y.nIn n p Uin + (Y.prog n p Uin).length ≤ i → s'.arr 2 i = 0) ∧
        (Y.outW n p Uin).headD 0 < (SS j).nIn n p Uin * (SS j).W n p Uin + (Y.circ n p Uin).length ∧
        Keep T (fun r => r = Lay.rB ∨ r = Lay.rO j) (fun A => A = 0 ∨ A = 1 ∨ A = 2) s s')
      (yCostV q ((Ds j).E n p Uin) (K * (v + cB Z)) Z (K * cB Zb) +
        K * (tp + (Y.circ n p Uin).length + Y.sz n p Uin + 1) * (v + cB Z))

theorem stageY_wrap {T : ℕ} {SS : ℕ → TStage} {Ds : ℕ → SData} {Y : TStageY} {q : YGen.YP} {e : Bool} {j : ℕ}
    (h : StageStmtVYH T SS Ds Y q e j) : StageStmtVYW T SS Ds Y q e j := by
  obtain ⟨P, K, c₀, hP⟩ := h
  refine ⟨.seq loadH P, K + 4, c₀, ?_⟩
  intro n p Uin hA Z Zb v B tp tab hc hZb hZbl hv hbig htab hLt s ⟨h42, h43, h0, h3, hB, hrB, htp, h2, hX⟩
  obtain ⟨l4, l5, lr, la, lo, lc⟩ := loadH_facts (s := s) hZbl (by omega) h42 h43
  set s1 := (loadH.run s).val with hs1
  obtain ⟨⟨q1, q2, q3, q4, q5, hout, q6⟩, qc⟩ := hP n p Uin hA Z Zb v B tp tab hc hZb hv hbig htab hLt s1
    ⟨l4, l5, by rw [lr 0 (by omega) (by omega)]; exact h0, by rw [lr 3 (by omega) (by omega)]; exact h3,
      Base_congr hB (fun r hr => lr r (by unfold BReg at hr; omega) (by unfold BReg at hr; omega))
        (fun A _ _ => by rw [la]),
      by rw [lr Lay.rB (by unfold Lay.rB; omega) (by unfold Lay.rB; omega)]; exact hrB,
      by rw [lr (Lay.bF + 5) (by unfold Lay.bF; omega) (by unfold Lay.bF; omega)]; exact htp,
      fun i hi => by rw [la]; exact h2 i hi, fun t ht => by rw [la]; exact hX t ht⟩
  rw [run_seq_val, run_seq_cost, ← hs1]
  refine ⟨⟨by rw [q1, lo], q2, q3, q4, q5, hout, fun r hr hn => by rw [q6.1 r hr hn, lr r (by omega) (by omega)],
    fun A hA hn => by rw [q6.2 A hA hn, la]⟩, ?_⟩
  have m1 := yCostV_mono q ((Ds j).E n p Uin) (Zs := Z)
    (Nat.mul_le_mul_right (v + cB Z) (show K ≤ K + 4 by omega))
    (Nat.mul_le_mul_right (cB Zb) (show K ≤ K + 4 by omega))
  have m3 : (K + 4) * (tp + (Y.circ n p Uin).length + Y.sz n p Uin + 1) * (v + cB Z) =
      K * (tp + (Y.circ n p Uin).length + Y.sz n p Uin + 1) * (v + cB Z) +
        4 * ((tp + (Y.circ n p Uin).length + Y.sz n p Uin + 1) * (v + cB Z)) := by ring
  have m4 : cB Z ≤ (tp + (Y.circ n p Uin).length + Y.sz n p Uin + 1) * (v + cB Z) :=
    le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

end W11z

end IBC

end LinearQuerySynthesis
