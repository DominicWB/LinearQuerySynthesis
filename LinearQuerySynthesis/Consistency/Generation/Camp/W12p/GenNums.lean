import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.StW3
import LinearQuerySynthesis.Consistency.Generation.Camp.W12j.GenStmtsJ
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Inter
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1Skel

set_option autoImplicit false

/-!
# `GenNums3` for the terminal, column and permutation stages (A.1 and A.2)

* the column stages: `n_C = iB 0 + Σ_{i<J} nB i` and `o_C = n_C + 2 + Σ_{i<J} nE i` (`iB_sum`, `ocC_sum`,
 `ocCA_sum`), the per-level `nB`, `nE` reflected over the level atoms `aMr`;
* the terminal and permutation stages: closed forms over `aG7` (the terminal word lengths read
 `itS n (J - 1)`), no level sum.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/-! ### The per-level expressions -/

ae_def eNB (n p j : ℕ) : (PrmC.aMr n p j) ↦ (WireC.nB n p j)
ae_def eNEC (n p j : ℕ) : (PrmC.aMr n p j) ↦ (WireC.nE n p (RS.rCh n p) j)
ae_def eNECA (n p j : ℕ) : (PrmC.aMr n p j) ↦ (WireCA.nE n p (RS.rCh n p) j)

theorem eNB_wf : eNB.wf 1 PrmC.caM = true := by decide
theorem eNB_mx : eNB.mx PrmC.caM ≤ 50000 := by decide
theorem eNB_ops : eNB.ops ≤ 500 := by decide
theorem eNEC_wf : eNEC.wf 1 PrmC.caM = true := by decide
theorem eNEC_mx : eNEC.mx PrmC.caM ≤ 50000 := by decide
theorem eNEC_ops : eNEC.ops ≤ 500 := by decide
theorem eNECA_wf : eNECA.wf 1 PrmC.caM = true := by decide
theorem eNECA_mx : eNECA.mx PrmC.caM ≤ 50000 := by decide
theorem eNECA_ops : eNECA.ops ≤ 500 := by decide
theorem lit0_wf : (AE.lit 0).wf 1 PrmC.caM = true := by decide
theorem lit0_mx : (AE.lit 0).mx PrmC.caM ≤ 50000 := by decide
theorem lit0_ops : (AE.lit 0).ops ≤ 500 := by decide

/-! ### The closed forms over `aG7` -/

aeL_def fSC (n p : ℕ) : (aG7r n p) ↦
  [WireC.WW n p (RS.rCh n p), WireC.iB n p (RS.rCh n p) 0, WireC.iB n p (RS.rCh n p) 0 + 2]
aeL_def fSCA (n p : ℕ) : (aG7r n p) ↦
  [WireCA.WWA n p (RS.rCh n p), WireC.iB n p (RS.rCh n p) 0, WireC.iB n p (RS.rCh n p) 0 + 2]
aeL_def fST (n p : ℕ) : (aG7r n p) ↦
  [WireT.WT n p (RS.rCh n p), WireT.nT n p (RS.rCh n p), WireT.outT n p (RS.rCh n p)]
aeL_def fSTA (n p : ℕ) : (aG7r n p) ↦
  [WireTA.WTA n p (RS.rCh n p), WireT.nT n p (RS.rCh n p), WireTA.outTA n p (RS.rCh n p)]
aeL_def fSQ (n p : ℕ) : (aG7r n p) ↦ [WireQ.Wq n p, WireQ.nInq n p, WireQ.outq n p]

theorem fSC_ok : wfL 1 caG7 fSC = true ∧ mxL caG7 fSC ≤ 50000 ∧ opsL fSC ≤ 4000 ∧ fSC.length = 3 := by decide
theorem fSCA_ok : wfL 1 caG7 fSCA = true ∧ mxL caG7 fSCA ≤ 50000 ∧ opsL fSCA ≤ 4000 ∧ fSCA.length = 3 := by
  decide
theorem fST_ok : wfL 1 caG7 fST = true ∧ mxL caG7 fST ≤ 50000 ∧ opsL fST ≤ 4000 ∧ fST.length = 3 := by decide
theorem fSTA_ok : wfL 1 caG7 fSTA = true ∧ mxL caG7 fSTA ≤ 50000 ∧ opsL fSTA ≤ 4000 ∧ fSTA.length = 3 := by
  decide
theorem fSQ_ok : wfL 1 caG7 fSQ = true ∧ mxL caG7 fSQ ≤ 50000 ∧ opsL fSQ ≤ 4000 ∧ fSQ.length = 3 := by decide

/-! ### The level sums -/

theorem iB_sum (n p r : ℕ) : ∀ k, WireC.iB n p r k = WireC.iB n p r 0 + ∑ i ∈ Finset.range k, WireC.nB n p i
  | 0 => by simp
  | k + 1 => by
    show WireC.iB n p r k + WireC.nB n p k = _
    rw [iB_sum n p r k, Finset.sum_range_succ]; ring

theorem ocC_sum (n p r : ℕ) : ∀ k, WireC.oc n p r k = WireC.nC n p r + 2 + ∑ i ∈ Finset.range k, WireC.nE n p r i
  | 0 => by simp [WireC.oc]
  | k + 1 => by
    show WireC.oc n p r k + WireC.nE n p r k = _
    rw [ocC_sum n p r k, Finset.sum_range_succ]; ring

theorem ocCA_sum (n p r : ℕ) :
    ∀ k, WireCA.oc n p r k = WireC.nC n p r + 2 + ∑ i ∈ Finset.range k, WireCA.nE n p r i
  | 0 => by simp [WireCA.oc]
  | k + 1 => by
    show WireCA.oc n p r k + WireCA.nE n p r k = _
    rw [ocCA_sum n p r k, Finset.sum_range_succ]; ring

theorem lsum_zero (e : AE) (n p : ℕ) : lsum e n p 0 = ∑ j ∈ Finset.range (Prm.J n), e.eval (PrmC.aMr n p j) := by
  unfold lsum; rw [Finset.range_eq_Ico]

theorem lsum_lit0 (n p : ℕ) : lsum (AE.lit 0) n p 0 = 0 := by unfold lsum; simp [AE.eval]

/-! ### The numbers of the stages -/

theorem stF_SC (n p : ℕ) : stF eNB eNEC fSC n p =
    [WireC.WW n p (RS.rCh n p), WireC.nC n p (RS.rCh n p), WireC.outC n p (RS.rCh n p)] := by
  have s1 : lsum eNB n p 0 = ∑ i ∈ Finset.range (Prm.J n), WireC.nB n p i := by
    rw [lsum_zero]; exact Finset.sum_congr rfl fun j _ => eNB_val n p j
  have s2 : lsum eNEC n p 0 = ∑ i ∈ Finset.range (Prm.J n), WireC.nE n p (RS.rCh n p) i := by
    rw [lsum_zero]; exact Finset.sum_congr rfl fun j _ => eNEC_val n p j
  have h1 := iB_sum n p (RS.rCh n p) (Prm.J n)
  have h2 := ocC_sum n p (RS.rCh n p) (Prm.J n)
  have hC : WireC.nC n p (RS.rCh n p) = WireC.iB n p (RS.rCh n p) (Prm.J n) := rfl
  have hO : WireC.outC n p (RS.rCh n p) = WireC.oc n p (RS.rCh n p) (Prm.J n) := rfl
  unfold stF
  rw [show aG7 n p = aG7r n p from rfl, fSC_val, s1, s2, hO, h2, hC, h1]
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true, true_and]
  omega

theorem stF_SCA (n p : ℕ) : stF eNB eNECA fSCA n p =
    [WireCA.WWA n p (RS.rCh n p), WireC.nC n p (RS.rCh n p), WireCA.outCA n p (RS.rCh n p)] := by
  have s1 : lsum eNB n p 0 = ∑ i ∈ Finset.range (Prm.J n), WireC.nB n p i := by
    rw [lsum_zero]; exact Finset.sum_congr rfl fun j _ => eNB_val n p j
  have s2 : lsum eNECA n p 0 = ∑ i ∈ Finset.range (Prm.J n), WireCA.nE n p (RS.rCh n p) i := by
    rw [lsum_zero]; exact Finset.sum_congr rfl fun j _ => eNECA_val n p j
  have h1 := iB_sum n p (RS.rCh n p) (Prm.J n)
  have h2 := ocCA_sum n p (RS.rCh n p) (Prm.J n)
  have hC : WireC.nC n p (RS.rCh n p) = WireC.iB n p (RS.rCh n p) (Prm.J n) := rfl
  have hO : WireCA.outCA n p (RS.rCh n p) = WireCA.oc n p (RS.rCh n p) (Prm.J n) := rfl
  unfold stF
  rw [show aG7 n p = aG7r n p from rfl, fSCA_val, s1, s2, hO, h2, hC, h1]
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true, true_and]
  omega

theorem stF_ST (n p : ℕ) : stF (AE.lit 0) (AE.lit 0) fST n p =
    [WireT.WT n p (RS.rCh n p), WireT.nT n p (RS.rCh n p), WireT.outT n p (RS.rCh n p)] := by
  unfold stF
  rw [show aG7 n p = aG7r n p from rfl, fST_val, lsum_lit0]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]

theorem stF_STA (n p : ℕ) : stF (AE.lit 0) (AE.lit 0) fSTA n p =
    [WireTA.WTA n p (RS.rCh n p), WireT.nT n p (RS.rCh n p), WireTA.outTA n p (RS.rCh n p)] := by
  unfold stF
  rw [show aG7 n p = aG7r n p from rfl, fSTA_val, lsum_lit0]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]

theorem stF_SQ (n p : ℕ) : stF (AE.lit 0) (AE.lit 0) fSQ n p = [WireQ.Wq n p, WireQ.nInq n p, WireQ.outq n p] := by
  unfold stF
  rw [show aG7 n p = aG7r n p from rfl, fSQ_val, lsum_lit0]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]

/-! ### `GenNums3` at `BdG` -/

theorem tab_SC : TabW (fun n p i => (((stF eNB eNEC fSC n p).getD i 0 : ℕ) : ℤ)) :=
  stW eNB eNEC eNB_wf eNB_mx eNB_ops eNEC_wf eNEC_mx eNEC_ops fSC fSC_ok.1 fSC_ok.2.1 fSC_ok.2.2.1 fSC_ok.2.2.2
theorem tab_SCA : TabW (fun n p i => (((stF eNB eNECA fSCA n p).getD i 0 : ℕ) : ℤ)) :=
  stW eNB eNECA eNB_wf eNB_mx eNB_ops eNECA_wf eNECA_mx eNECA_ops fSCA fSCA_ok.1 fSCA_ok.2.1 fSCA_ok.2.2.1
    fSCA_ok.2.2.2
theorem tab_ST : TabW (fun n p i => (((stF (AE.lit 0) (AE.lit 0) fST n p).getD i 0 : ℕ) : ℤ)) :=
  stW _ _ lit0_wf lit0_mx lit0_ops lit0_wf lit0_mx lit0_ops fST fST_ok.1 fST_ok.2.1 fST_ok.2.2.1 fST_ok.2.2.2
theorem tab_STA : TabW (fun n p i => (((stF (AE.lit 0) (AE.lit 0) fSTA n p).getD i 0 : ℕ) : ℤ)) :=
  stW _ _ lit0_wf lit0_mx lit0_ops lit0_wf lit0_mx lit0_ops fSTA fSTA_ok.1 fSTA_ok.2.1 fSTA_ok.2.2.1 fSTA_ok.2.2.2
theorem tab_SQ : TabW (fun n p i => (((stF (AE.lit 0) (AE.lit 0) fSQ n p).getD i 0 : ℕ) : ℤ)) :=
  stW _ _ lit0_wf lit0_mx lit0_ops lit0_wf lit0_mx lit0_ops fSQ fSQ_ok.1 fSQ_ok.2.1 fSQ_ok.2.2.1 fSQ_ok.2.2.2

/--  **`GenNums3 BdG` of the column stage `SC`** (Theorem A.1). -/
theorem genNums3_SC : W12jG.GenNums3 BdG W1k.SC := by
  intro T g _
  have h := genN_of_tab _ tab_SC T g
  have hE : W12jG.envN3 W1k.SC = fun n p _ => envG (stF eNB eNEC fSC n p) [] [] [] := by
    funext n p Uin; rw [stF_SC]; rfl
  rw [hE]; exact h

/--  **`GenNums3 BdG` of the column stage `SCA`** (Theorem A.2). -/
theorem genNums3_SCA : W12jG.GenNums3 BdG W1m.SCA := by
  intro T g _
  have h := genN_of_tab _ tab_SCA T g
  have hE : W12jG.envN3 W1m.SCA = fun n p _ => envG (stF eNB eNECA fSCA n p) [] [] [] := by
    funext n p Uin; rw [stF_SCA]; rfl
  rw [hE]; exact h

/--  **`GenNums3 BdG` of the terminal stage `ST`** (Theorem A.1). -/
theorem genNums3_ST : W12jG.GenNums3 BdG W1k.ST := by
  intro T g _
  have h := genN_of_tab _ tab_ST T g
  have hE : W12jG.envN3 W1k.ST = fun n p _ => envG (stF (AE.lit 0) (AE.lit 0) fST n p) [] [] [] := by
    funext n p Uin; rw [stF_ST]; rfl
  rw [hE]; exact h

/--  **`GenNums3 BdG` of the terminal stage `STA`** (Theorem A.2). -/
theorem genNums3_STA : W12jG.GenNums3 BdG W1m.STA := by
  intro T g _
  have h := genN_of_tab _ tab_STA T g
  have hE : W12jG.envN3 W1m.STA = fun n p _ => envG (stF (AE.lit 0) (AE.lit 0) fSTA n p) [] [] [] := by
    funext n p Uin; rw [stF_STA]; rfl
  rw [hE]; exact h

/--  **`GenNums3 BdG` of the permutation stage `SQ`** (Theorem A.1). -/
theorem genNums3_SQ1 : W12jG.GenNums3 BdG W1k.SQ := by
  intro T g _
  have h := genN_of_tab _ tab_SQ T g
  have hE : W12jG.envN3 W1k.SQ = fun n p _ => envG (stF (AE.lit 0) (AE.lit 0) fSQ n p) [] [] [] := by
    funext n p Uin; rw [stF_SQ]; rfl
  rw [hE]; exact h

/--  **`GenNums3 BdG` of the permutation stage `SQ`** (Theorem A.2). -/
theorem genNums3_SQ : W12jG.GenNums3 BdG W1m.SQ := by
  intro T g _
  have h := genN_of_tab _ tab_SQ T g
  have hE : W12jG.envN3 W1m.SQ = fun n p _ => envG (stF (AE.lit 0) (AE.lit 0) fSQ n p) [] [] [] := by
    funext n p Uin; rw [stF_SQ]; rfl
  rw [hE]; exact h

end W12p

end IBC

end LinearQuerySynthesis

