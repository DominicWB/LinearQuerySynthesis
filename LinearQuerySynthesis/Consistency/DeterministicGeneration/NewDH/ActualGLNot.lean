import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ab.BldNF
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFrame
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMaterialize
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLNotLoop
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLNotStep
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLPure
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

set_option maxHeartbeats 1200000 in
theorem spec_notL {Y : GLay} {G : GPar} (H : GHyp Y G) (w : GlW) (n j d : ℕ) :
    GSpec Y G (.notL w) n j d := by
  intro hnd hjd hdd c₀ ns ls k gs s hc hn hj ok vb hk iv
  simp only [Gl.sz] at hnd hjd hdd
  let xs := w.eval G.E c₀ ns ls
  let base := k+gs.length
  let P := Y.fullP n j d w (Y.XA d) (Y.S d 11)
  let s₁ := (P.run s).val
  let s₂ := s₁.setReg (Y.OL d) 0
  let loop := forM (Y.S d 11) (Y.S d 15) (negBody Y d)
  let t := (loop.run s₂).val
  have den : (Gl.den G.E c₀ ns ls (.notL w)).run base = (xs.map Gt.not,List.range' base xs.length) := by
    change (notW base xs,_) = _
    rw [YC.notW_eq_map]
  change k+gs.length + ((Gl.den G.E c₀ ns ls (.notL w)).run base).1.length < 2^G.Z at hk
  rw [den,List.length_map] at hk
  obtain ⟨i₁,f₁,x₁,l₁,c₁⟩ := fullP_ginv H (d:=d) (A:=Y.XA d) (Lr:=Y.S d 11) iv hn hj hc (by omega) (by omega) (by omega)
    (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) ok.1 (by omega) vb ok.2 (matP_spec H _ _ _ _ _ _ w)
  change GInv Y G c₀ ns ls k gs s₁ at i₁
  change GFr Y n j d s s₁ at f₁
  change LStore s₁ (Y.XA d) 0 xs at x₁
  change s₁.reg (Y.S d 11)=xs.length at l₁
  have sc : Only (negScratch Y d) (·=Y.OA d) s₁ s₂ :=
    (Only.setReg _ _ _).mono (fun r h=>Or.inr (Or.inr (Or.inr h))) (fun _ h=>h.elim)
  have i₂ := neg_scratch H i₁ hc hn hj (by omega) (by omega) (by omega) sc
  have f₂ : GFr Y n j d s₁ s₂ := sc.gfr (fun _ h s=>neg_keptR (by omega) (by omega) (by omega) h (Or.inr s))
    (fun _ h s=>neg_keptA (by omega) (by omega) h (Or.inl s))
  have xs₂ : LStore s₂ (Y.XA d) 0 xs := fun i hi=>x₁ i hi
  have len₂ : s₂.reg (Y.S d 11)=xs.length := by
    change (s₁.setReg _ _).reg _ = _
    rw [sR_ne _ _ (by simp only [GLay.S,GLay.OL]; omega),l₁]
  obtain ⟨it,os,ol,ft,ct⟩ := neg_loop H (d:=d) i₂ hc hn hj (by omega) (by omega) (by omega) xs₂ len₂
    (sR_self ..) (value_bounded H iv.env (by simp only [GLay.BB]; omega) vb w ok.1) hk
  change (loop.run s₂).cost ≤ _ at ct
  change (P.run s).cost ≤ _ at c₁
  have one := mvi_cost_le (Z:=G.Z) (s:=s₁) (d:=Y.OL d) (k:=0) (lt_Z_of_BB H (OL_lt_BB (by omega)).le) (by simp)
  have run : ((code Y (.notL w) n j d).run s).val = t := rfl
  change _ at den
  rw [show (Gl.den G.E c₀ ns ls (.notL w)).run (k+gs.length)=_ from den,run]
  refine ⟨it,⟨by simpa using ol,os⟩,⟨by simp; omega,?_⟩,f₁.trans (f₂.trans ft),?_⟩
  · intro x hx
    have bound := (List.mem_range'_1.mp hx).2
    dsimp only [base] at bound
    omega
  · change (P.run s).cost + (((mvi (Y.OL d) 0).run s₁).cost + (loop.run s₂).cost) ≤
      wmcF G c₀ ns ls w + 48*cB G.Z*(xs.length+1)
    have mul := Nat.mul_le_mul_left xs.length (show 37*cB G.Z≤48*cB G.Z by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (48*cB G.Z)]
    omega

end LinearQuerySynthesis.IBC.D11G.GLM
