import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMMat2
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFilterStep
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen RandomSubcubic

variable {Y : GLay} {G : GPar}

private theorem wm_call_start {Y : GLay} {n d Lr Q z : ℕ}
    (h : (z = Y.S d 8 ∨ Y.BB ≤ z) ∨ WM Y n d Lr Q z) : WM Y n d Lr Q z := by
  rcases h with (r | b) | w
  · unfold WM; tauto
  · unfold WM; tauto
  · exact w

private theorem wm_counter {Y : GLay} {n d Lr Q z : ℕ} (h : z = Y.ns n) :
    WM Y n d Lr Q z := by unfold WM; tauto

set_option maxHeartbeats 8500000 in
theorem matP_fmap (H : GHyp Y G) (n j d A Lr Q : ℕ) (m : NE) (c : GlB) (e : GlE) :
    MatOk Y G n j d A Lr Q (.fmap m c e) := by
  intro c₀ ns ls s q acc hn hj hnD hjD hdD hc0 hLr hQ hA hc hok hsz hvb hq hqZ hLs hacc hfit
  simp only [GlW.sz] at hsz
  have hev : (GlW.fmap m c e).eval G.E c₀ ns ls = flist G.E c₀ ns ls c e (m.eval G.E ns) := rfl
  rw [hev] at hfit ⊢
  have hfit2 := H.fit
  simp only [GLay.OL, GLay.LL, GLay.S, GLay.OA, GLay.XA, GLay.YA, GLay.LA, GLay.AA, GLay.BB] at hLr hQ hA hfit2
  have hnc : Y.ns 0 + n ≤ Y.BB := by simp only [GLay.ns, GLay.BB]; omega
  obtain ⟨a1, a2, a3, a4⟩ := callN_spec H hn hnc hok.1 hc.env hc.nsC (S_lt_BB hdD (by omega) : Y.S d 8 < Y.BB)
  generalize hs1 : ((Y.callN n m (Y.ns 0) (Y.S d 8)).run s).val = s1 at a1 a3
  set M := m.eval G.E ns with hM
  set fl := flist G.E c₀ ns ls c e with hfl
  let I : ℕ → St → Prop := fun u t => Only (WM Y n d Lr Q) (· = A) s1 t ∧
    LStore t A 0 (acc ++ (fl u).take q) ∧ t.reg Lr = (acc.length + min q (fl u).length : ℕ) ∧
    t.reg Q = (q - min q (fl u).length : ℕ)
  have hq1 : s1.reg Q = q := by rw [a3.1 _ (by simp only [GLay.S, GLay.BB]; omega)]; exact hq
  have hL1 : s1.reg Lr = acc.length := by rw [a3.1 _ (by simp only [GLay.S, GLay.BB]; omega)]; exact hLs
  have hacc1 : LStore s1 A 0 acc := fun i hi => by rw [a3.2.1 A (fun h => h)]; exact hacc i hi
  have hfl0 : fl 0 = [] := by simp [hfl, flist]
  have h0 : I 0 (s1.setReg (Y.ns n) 0) := ⟨(Only.setReg s1 _ _).mono (fun _ => wm_counter)
      (fun _ h => h.elim),
    by rw [hfl0]; intro i hi; simp only [List.take_nil, List.append_nil, sR_arr] at hi ⊢; exact hacc1 i hi,
    by rw [sR_ne _ _ (by simp only [GLay.ns]; omega), hL1, hfl0]; simp,
    by rw [sR_ne _ _ (by simp only [GLay.ns]; omega), hq1, hfl0]; simp⟩
  have hc1 : GCtx Y G c₀ ns ls s1 := hc.of_only a3 H.ga hc0
    (fun z hz h => by simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hz h; omega)
    (fun _ _ h => h)
  have hstep := fmap_step H m c e hn hj hnD hjD hdD hc0 hLr hQ hA hc1 hok hsz hvb hqZ a2 hfit
  obtain ⟨r1, r2, r3⟩ := forM_spec (Z := G.Z) (rc := Y.S d 8) (ru := Y.ns n)
    (body := .seq (Y.codeB (n + 1) d c (Y.S d 4)) (.ite (.reg (Y.S d 4))
        (.ite (.reg Q) (.seq (Y.codeE (n + 1) j d e (Y.S d 9)) (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))) .skip)
        .skip)) I (fun _ => bmc G c + emc G e + 16 * cB G.Z) (s := s1) (m := M)
    (lt_Z_of_BB H (S_lt_BB hdD (by omega)).le) (lt_Z_of_BB H (ns_lt_BB (by omega)).le)
    (by simp only [GLay.S, GLay.ns]; omega) a1 a2 h0 hstep
  have hrun : ((Y.matP n j d A Lr Q (.fmap m c e)).run s).val = ((forM (Y.S d 8) (Y.ns n)
      (.seq (Y.codeB (n + 1) d c (Y.S d 4)) (.ite (.reg (Y.S d 4))
        (.ite (.reg Q) (.seq (Y.codeE (n + 1) j d e (Y.S d 9)) (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))) .skip)
        .skip))).run s1).val := by rw [← hs1]; rfl
  have hcost : ((Y.matP n j d A Lr Q (.fmap m c e)).run s).cost = ((Y.callN n m (Y.ns 0) (Y.S d 8)).run s).cost +
      ((forM (Y.S d 8) (Y.ns n)
      (.seq (Y.codeB (n + 1) d c (Y.S d 4)) (.ite (.reg (Y.S d 4))
        (.ite (.reg Q) (.seq (Y.codeE (n + 1) j d e (Y.S d 9)) (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))) .skip)
        .skip))).run s1).cost := by rw [← hs1]; rfl
  rw [hrun, hcost]
  obtain ⟨f1, f2, f3, f4⟩ := r1
  refine ⟨f2, f3, f4, (a3.trans f1).mono (fun _ => wm_call_start)
    (fun _ h => by revert h; simp), ?_⟩
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at r3
  simp only [wmcP]
  change _ ≤ G.cN m + 16*cB G.Z + M*(bmc G c + emc G e + 32*cB G.Z)
  have : M * (bmc G c + emc G e + 16 * cB G.Z + 5 * cB G.Z) ≤ M * (bmc G c + emc G e + 32 * cB G.Z) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end GLM

end D11G

end IBC

end LinearQuerySynthesis
