import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMNodeA
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFoldCopy
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFoldLoop
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFoldOps
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFrame
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapChild
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMaterialize
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLPure
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

set_option maxHeartbeats 1400000 in
theorem spec_foldM {Y : GLay} {G : GPar} (H : GHyp Y G) (m : NE) (w : GlW) (p : Gl .l) (n j d : ℕ)
    (hp : GSpec Y G p (n+1) (j+1) d) : GSpec Y G (.foldM m w p) n j d := by
  intro hnd hjd hdd c₀ ns ls k gs s hc hn hj ok vb hk iv
  simp only [Gl.sz] at hnd hjd hdd
  let M := m.eval G.E ns
  let v := w.eval G.E c₀ ns ls
  let b := fun acc u=>Gl.den G.E c₀ (ns++[u]) (ls++[acc]) p
  let C := fun acc u=>glmc G c₀ (ns++[u]) (ls++[acc]) p
  let B := code Y p (n+1) (j+1) d
  let F := Y.fullP n j d w (Y.LA j) (Y.LL j)
  let N := Y.callN n m (Y.ns 0) (Y.S d 8)
  let inner := GLay.copyP (Y.ns (n+1)) (Y.S d 9) (Y.OA d) (Y.OL d) (Y.LA j) (Y.LL j)
  let L := forM (Y.S d 8) (Y.ns n) (.seq B inner)
  let O := GLay.copyP (Y.ns n) (Y.S d 9) (Y.LA j) (Y.LL j) (Y.OA d) (Y.OL d)
  let s₁ := (F.run s).val
  let s₂ := (N.run s₁).val
  let s₃ := (L.run s₂).val
  let out := foldAt b v (k+gs.length) M
  change G.okN m ns ∧ wOk G c₀ ns w ∧ v.length<2^G.Z ∧ glFoldOk b (fun acc u=>glOk G c₀ (ns++[u]) (ls++[acc]) p)
    (List.range M) v (k+gs.length) at ok
  change k+gs.length+out.1.length<2^G.Z at hk
  obtain ⟨iv₁,fr₁,st₁,ln₁,c₁⟩ := fullP_ginv H (d:=d) (A:=Y.LA j) (Lr:=Y.LL j) iv hn hj hc
    (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) ok.2.1
    (by omega) vb ok.2.2.1 (matP_spec H _ _ _ _ _ _ w)
  have iv₁' := iv₁.with_list (by simpa only [hj] using ln₁) (by simpa only [hj] using st₁)
  obtain ⟨iv₂,mv,mz,fr₂,c₂⟩ := map_count_call H (d:=d) (j:=j+1) iv₁' hc hn (by simp [hj])
    (by omega) (by omega) (by omega) m ok.1
  have vZ : RB G.Z .l v := ⟨ok.2.2.1,value_bounded H iv.env (by simp only [GLay.BB]; omega) vb w ok.2.1⟩
  obtain ⟨iv₃,rb,fr₃,c₃⟩ := fold_loop H (d:=d) (acc:=v) (M:=M) iv₂ hc hn hj (by omega) (by omega) (by omega) b C B mv mz vZ (by
    intro u hu t prev cell t' it cnt az
    have ka : k+(gs++prev.1).length=k+gs.length+(foldAt b v (k+gs.length) u).1.length := by simp [prev,Nat.add_assoc]
    have ok' := foldOk_range b _ v _ hu ok.2.2.2
    have kb := foldAt_fit b v (k+gs.length) M G.Z u hu hk
    dsimp only at ok' kb
    rw [←ka] at ok' kb
    have ie := it.push_ns' H hc (x:=u) (by omega) (by simp [hj]; omega) (Only.refl _ _ t) (by rw [hn]; exact cnt)
    have vb' := (vb.push_ns (hu.trans mz)).push_ls az.1 az.2
    obtain ⟨i',res,z',f',tc⟩ := hp (by omega) (by omega) (by omega) c₀ (ns++[u]) (ls++[prev.2]) k (gs++prev.1) t
      hc (by simp [hn]) (by simp [hj]) ok' vb' kb ie
    exact ⟨i'.pop_ns.pop_ls,res,z',(f'.1 _ (Or.inr (Or.inl (by simp only [GLay.ns]; omega)))).trans cnt,
      f'.mono (by omega) (by omega) le_rfl,tc⟩)
  have h₃ := iv₃.last_list
  rw [hj] at h₃
  obtain ⟨i₄,st,ln,_,fr₄,c₄⟩ := fold_transfer H (i:=n) (d:=d) iv₃.pop_ls hc hn hj (by omega) (by omega) (by omega)
    ⟨le_rfl,by omega⟩ (Or.inr ⟨rfl,rfl,rfl,rfl⟩) h₃.1 h₃.2 rb
  refine ⟨i₄,⟨ln,st⟩,rb,((fr₁.trans (fr₂.mono le_rfl (by omega) le_rfl)).trans fr₃).trans fr₄,?_⟩
  change (F.run s).cost+((N.run s₁).cost+((L.run s₂).cost+(O.run s₃).cost)) ≤ wmcF G c₀ ns ls w+G.cN m+16*cB G.Z+
    glFoldOps b (fun acc u k'=>C acc u k'+24*cB G.Z*(((b acc u).run k').2.length+1)+8*cB G.Z) (List.range M) v (k+gs.length) +
    24*cB G.Z*(out.2.length+1)
  change (F.run s).cost≤_ at c₁
  change (N.run s₁).cost≤_ at c₂
  change (L.run s₂).cost≤_ at c₃
  change (O.run s₃).cost≤24*cB G.Z*(out.2.length+1) at c₄
  rw [foldOps_range]
  let base := fun u=> let a:=foldAt b v (k+gs.length) u; let K:=k+gs.length+a.1.length
                       C a.2 u K+24*cB G.Z*(((b a.2 u).run K).2.length+1)
  change (L.run s₂).cost≤6*cB G.Z+∑ u ∈ Finset.range M, (base u+5*cB G.Z) at c₃
  have sums : (∑ u ∈ Finset.range M, (base u+5*cB G.Z)) ≤ ∑ u ∈ Finset.range M, (base u+8*cB G.Z+1) :=
    Finset.sum_le_sum (fun _ _=>by omega)
  change _≤wmcF G c₀ ns ls w+G.cN m+16*cB G.Z+(∑ u ∈ Finset.range M, (base u+8*cB G.Z+1))+24*cB G.Z*(out.2.length+1)
  omega

end LinearQuerySynthesis.IBC.D11G.GLM
