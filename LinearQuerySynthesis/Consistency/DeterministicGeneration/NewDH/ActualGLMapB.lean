import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMExpr
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMNodeA
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLBits
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLGroup
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapChild
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapFrame
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapLoop
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapRun
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

set_option maxHeartbeats 1600000 in
theorem spec_mapB {Y : GLay} {G : GPar} (H : GHyp Y G) (m x : NE) (p : Gl .w) (n j d : ℕ)
    (hp : GSpec Y G p (n+2) j (d+1)) : GSpec Y G (.mapB m x p) n j d := by
  intro hnd hjd hdd c₀ ns ls k gs s hc hn hj ok vb hk iv
  simp only [Gl.sz] at hnd hjd hdd
  have pos : 1≤F1bW1i.szNE m := by cases m <;> simp [F1bW1i.szNE]
  let M := m.eval G.E ns
  let X := x.eval G.E ns
  let b := fun u=>Gl.den G.E c₀ (ns++[u,glBit X u]) ls p
  let C := fun u=>glmc G c₀ (ns++[u,glBit X u]) ls p
  let B := code Y p (n+2) j (d+1)
  let P := Prog.seq (mapBits Y n d) B
  let N := Y.callN n m (Y.ns 0) (Y.S d 8)
  let V := Y.callN n x (Y.ns 0) (Y.S d 9)
  let T := mvi (Y.OL d) 0
  let L := forM (Y.S d 8) (Y.ns n) (.seq P (Y.appendP d))
  let s₁ := (N.run s).val
  let s₂ := (V.run s₁).val
  let s₃ := s₂.setReg (Y.OL d) 0
  change G.okN m ns ∧ G.okN x ns ∧ glIterOk b (fun u=>glOk G c₀ (ns++[u,glBit X u]) ls p) (List.range M) (k+gs.length) at ok
  change k+gs.length+(mapPrefix b (k+gs.length) M).1.length < 2^G.Z at hk
  obtain ⟨iv₁,mv,mz,fr₁,c₁⟩ := map_count_call H (d:=d) iv hc hn hj (by omega) (by omega) (by omega) m ok.1
  obtain ⟨xv,xz,xf,xc⟩ := callN_spec H (s:=s₁) (r:=Y.S d 9) hn (by simp only [GLay.ns,GLay.BB]; omega)
    ok.2.1 iv₁.env iv₁.nsC (S_lt_BB (by omega) (by decide))
  have frx := xf.mono (R':=mapR Y n d) (A':=fun a=>a=Y.OA d) (fun _ h=> h.elim
    (fun e=>Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))) (fun e=>Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))))
    (fun _ h=>h.elim)
  have iv₂ := map_inv H iv₁ hc hn hj (by omega) (by omega) (by omega) frx
  have zfr : Only (mapR Y n d) (·=Y.OA d) s₂ s₃ :=
    (Only.setReg ..).mono (fun _ h=>Or.inr (Or.inr (Or.inl h))) (fun _ h=>h.elim)
  have iv₃ := map_inv H iv₂ hc hn hj (by omega) (by omega) (by omega) zfr
  have vm : s₃.reg (Y.S d 8)=M := (sR_ne _ _ (by simp only [GLay.OL,GLay.S]; omega)).trans
    ((xf.1 _ (by simp only [GLay.S,GLay.BB]; omega)).trans mv)
  let E := fun u (z : ℤ)=>z=((X/2^u:ℕ):ℤ)
  have init : E 0 (s₃.reg (Y.S d 9)) := by
    dsimp only [E]; rw [pow_zero,Nat.div_one,sR_ne _ _ (by simp only [GLay.S,GLay.OL]; omega)]; exact xv
  obtain ⟨iv₄,res,rb,fr₄,c₄⟩ := map_loop H iv₃ hc hn hj (by omega) (by omega) (by omega)
    b (fun u k=>C u k+8*cB G.Z) E init P vm mz (sR_self ..) (by
      intro u hu t prev cell t' it cnt extra
      have ok' := iterOk_at b _ _ hu ok.2.2
      have kb := map_call_fit b (k+gs.length) M G.Z u hu hk
      have ka : k+(gs++prev.1).length=k+gs.length+(mapPrefix b (k+gs.length) u).1.length := by simp [prev,Nat.add_assoc]
      rw [←ka] at ok' kb
      obtain ⟨i',rem,cnt',ol,oa,f',cb⟩ := map_bits H (d:=d) (x:=X) it hc hn hj (by omega) (by omega) (by omega) cnt extra xz
      have glZ : glBit X u < 2^G.Z := by have := one_le_two_pow_Z H; unfold glBit; split <;> omega
      have vb' := (vb.push_ns (hu.trans mz)).push_ns glZ
      have vb'' : VB G.Z (ns++[u,glBit X u]) ls := by simpa only [List.append_assoc,List.cons_append,List.nil_append] using vb'
      obtain ⟨i'',wr,z,fr,tc⟩ := hp (by omega) (by omega) (by omega) c₀ (ns++[u,glBit X u]) ls k (gs++prev.1)
        (((mapBits Y n d).run t).val) hc (by simp [hn]) hj ok' vb'' kb i'
      obtain ⟨a,l,cn,re,frame⟩ := map_child_frame fr (show n<n+2 by omega)
      have bind : GInv Y G c₀ ((ns++[u])++[glBit X u]) ls k ((gs++prev.1)++cell.1) t' := by
        rw [show (ns++[u])++[glBit X u]=ns++[u,glBit X u] by simp]
        exact i''
      have pop := bind.pop_ns.pop_ns
      exact ⟨pop,wr,z,a.trans oa,l.trans ol,cn.trans cnt',re.trans rem,f'.trans frame,
        (Nat.add_le_add cb tc).trans (by change 8*cB G.Z+C u _≤C u _+8*cB G.Z; omega)⟩)
  have zf := map_gfr (j:=j) (by omega) (by omega) (by omega) zfr
  have xF := map_gfr (j:=j) (by omega) (by omega) (by omega) frx
  have c₃ : (T.run s₂).cost ≤ 4*cB G.Z := mvi_cost_le (lt_Z_of_BB H (OL_lt_BB (by omega)).le) (by simp)
  change (N.run s).cost≤_ at c₁
  change (V.run s₁).cost≤_ at xc
  change (L.run s₃).cost≤_ at c₄
  have group := mapB_group (Y.S d 8) (Y.ns n) (opi .mod (Y.ns (n+1)) (Y.S d 9) 2) (opi .div (Y.S d 9) (Y.S d 9) 2) B (Y.appendP d)
  let K := forM (Y.S d 8) (Y.ns n) (.seq (opi .mod (Y.ns (n+1)) (Y.S d 9) 2)
    (.seq (opi .div (Y.S d 9) (Y.S d 9) 2) (.seq B (Y.appendP d))))
  change K.run=L.run at group
  have run : ((code Y (.mapB m x p) n j d).run s).val = (L.run s₃).val := by change (K.run s₃).val=_; rw [group]
  rw [run]; refine ⟨iv₄,res,rb,fr₁.trans (xF.trans (zf.trans fr₄)),?_⟩
  change (N.run s).cost+((V.run s₁).cost+((T.run s₂).cost+(K.run s₃).cost)) ≤ G.cN m+G.cN x+24*cB G.Z +
    glIterOps b (fun u k=>C u k+24*cB G.Z) (List.range M) (k+gs.length)
  rw [group,iterOps_range]
  have sums : (∑ u ∈ Finset.range M, (C u (k+gs.length+(mapPrefix b (k+gs.length) u).1.length)+8*cB G.Z+13*cB G.Z)) ≤
      ∑ u ∈ Finset.range M, (C u (k+gs.length+(mapPrefix b (k+gs.length) u).1.length)+24*cB G.Z+1) :=
    Finset.sum_le_sum (fun _ _=>by omega)
  omega

end LinearQuerySynthesis.IBC.D11G.GLM
