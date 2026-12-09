import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMNodeA
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapChild
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapFrame
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapLoop
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapRun
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

set_option maxHeartbeats 1200000 in
theorem spec_mapM {Y : GLay} {G : GPar} (H : GHyp Y G) (m : NE) (p : Gl .w) (n j d : ℕ)
    (hp : GSpec Y G p (n+1) j (d+1)) : GSpec Y G (.mapM m p) n j d := by
  intro hnd hjd hdd c₀ ns ls k gs s hc hn hj ok vb hk iv
  simp only [Gl.sz] at hnd hjd hdd
  let M := m.eval G.E ns
  let b := fun u=>Gl.den G.E c₀ (ns++[u]) ls p
  let C := fun u=>glmc G c₀ (ns++[u]) ls p
  let B := code Y p (n+1) j (d+1)
  let N := Y.callN n m (Y.ns 0) (Y.S d 8)
  let T := mvi (Y.OL d) 0
  let L := forM (Y.S d 8) (Y.ns n) (.seq B (Y.appendP d))
  let s₁ := (N.run s).val
  let s₂ := s₁.setReg (Y.OL d) 0
  change G.okN m ns ∧ glIterOk b (fun u=>glOk G c₀ (ns++[u]) ls p) (List.range M) (k+gs.length) at ok
  change k+gs.length+(mapPrefix b (k+gs.length) M).1.length < 2^G.Z at hk
  obtain ⟨iv₁,mv,mz,fr₁,c₁⟩ := map_count_call H (d:=d) iv hc hn hj (by omega) (by omega) (by omega) m ok.1
  have zfr : Only (mapR Y n d) (·=Y.OA d) s₁ s₂ :=
    (Only.setReg ..).mono (fun _ h=>Or.inr (Or.inr (Or.inl h))) (fun _ h=>h.elim)
  have iv₂ := map_inv H iv₁ hc hn hj (by omega) (by omega) (by omega) zfr
  have vm : s₂.reg (Y.S d 8)=M := (sR_ne _ _ (by simp only [GLay.OL,GLay.S]; omega)).trans mv
  obtain ⟨iv₃,res,rb,fr₃,c₃⟩ := map_loop H iv₂ hc hn hj (by omega) (by omega) (by omega)
    b C (fun _ _=>True) trivial B vm mz (sR_self ..) (by
      intro u hu t prev cell t' it cnt _
      have ok' := iterOk_at b _ _ hu ok.2
      have kb := map_call_fit b (k+gs.length) M G.Z u hu hk
      have ka : k+(gs++prev.1).length=k+gs.length+(mapPrefix b (k+gs.length) u).1.length := by simp [prev,Nat.add_assoc]
      rw [←ka] at ok' kb
      have i' := it.push_ns' H hc (x:=u) (by omega) (by omega) (Only.refl _ _ t) (by rw [hn]; exact cnt)
      obtain ⟨i'',wr,z,fr,tc⟩ := hp (by omega) (by omega) (by omega) c₀ (ns++[u]) ls k (gs++prev.1) t
        hc (by simp [hn]) hj ok' (vb.push_ns (hu.trans mz)) kb i'
      obtain ⟨a,l,cn,_,frame⟩ := map_child_frame fr (Nat.lt_succ_self n)
      exact ⟨i''.pop_ns,wr,z,a,l,cn.trans cnt,trivial,frame,tc⟩)
  have f₂ := map_gfr (j:=j) (by omega) (by omega) (by omega) zfr
  have c₂ : (T.run s₁).cost ≤ 4*cB G.Z := mvi_cost_le (lt_Z_of_BB H (OL_lt_BB (by omega)).le) (by simp)
  change (N.run s).cost≤_ at c₁
  change (L.run s₂).cost≤_ at c₃
  refine ⟨iv₃,res,rb,fr₁.trans (f₂.trans fr₃),?_⟩
  change (N.run s).cost+((T.run s₁).cost+(L.run s₂).cost) ≤ G.cN m+16*cB G.Z +
    glIterOps b (fun u k=>C u k+16*cB G.Z) (List.range M) (k+gs.length)
  rw [iterOps_range]
  have sums : (∑ u ∈ Finset.range M, (C u (k+gs.length+(mapPrefix b (k+gs.length) u).1.length)+13*cB G.Z)) ≤
      ∑ u ∈ Finset.range M, (C u (k+gs.length+(mapPrefix b (k+gs.length) u).1.length)+16*cB G.Z+1) :=
    Finset.sum_le_sum (fun _ _=>by omega)
  omega

end LinearQuerySynthesis.IBC.D11G.GLM
