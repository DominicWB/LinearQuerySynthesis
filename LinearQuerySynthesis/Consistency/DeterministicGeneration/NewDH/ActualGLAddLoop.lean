import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ab.BldNF
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddFrame
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddRow
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFoldRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLGroup
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

theorem addP_groups (Y : GLay) (d : ℕ) : (Y.addP d).run=(Prog.seq (mvi (Y.OL d) 0)
    (forM (Y.S d 11) (Y.S d 15) (addRow Y d))).run := by
  have pref (x a b : Prog) (h : a.run=b.run) : (x.seq a).run=(x.seq b).run := by funext s; simp only [Prog.run,h]
  unfold GLay.addP
  apply pref; apply forM_same; funext s
  simp only [addRow,addRead,addGates,addEnd,Prog.run,Nat.add_assoc]

set_option maxHeartbeats 1800000 in
theorem add_loop {Y : GLay} {G : GPar} (H : GHyp Y G) {ctx ns : List ℕ} {ls : List (List ℕ)}
    {n j d k c : ℕ} {gs : List Gt} {l : List (ℕ×ℕ)} {s : St} (iv : GInv Y G ctx ns ls k gs s)
    (hc : ctx.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) (hnd : n+1≤Y.D) (hjd : j≤Y.D) (hdd : d≤Y.D)
    (xs : ∀ u (h : u<l.length), s.arr (Y.XA d) u=l[u].1 ∧ l[u].1<2^G.Z)
    (ys : ∀ u (h : u<l.length), s.arr (Y.YA d) u=l[u].2 ∧ l[u].2<2^G.Z)
    (m : s.reg (Y.S d 11)=l.length) (carry : s.reg (Y.S d 13)=c) (zc : c<2^G.Z) (fit : l.length<2^G.Z)
    (hk : k+gs.length+((l.foldlM YC.addStep ([],c)).run (k+gs.length)).1.length<2^G.Z) :
    let out := (l.foldlM YC.addStep ([],c)).run (k+gs.length)
    let t := ((Y.addP d).run s).val
    GInv Y G ctx ns ls k (gs++out.1) t ∧ GRes Y d .l out.2.1 t ∧ RB G.Z .l out.2.1 ∧
      GFr Y n j d s t ∧ ((Y.addP d).run s).cost≤10*cB G.Z+l.length*(125*cB G.Z) := by
  let pre := foldPrefix YC.addStep ([],c) l (k+gs.length)
  let s₀ := s.setReg (Y.OL d) 0
  let loop := forM (Y.S d 11) (Y.S d 15) (addRow Y d)
  let I : ℕ→St→Prop := fun u t=>GInv Y G ctx ns ls k (gs++(pre u).1) t ∧ LStore t (Y.OA d) 0 (pre u).2.1 ∧
    t.reg (Y.OL d)=(pre u).2.1.length ∧ (pre u).2.1.length=u ∧ (∀ x∈(pre u).2.1,x<2^G.Z) ∧
    t.reg (Y.S d 13)=(pre u).2.2 ∧ (pre u).2.2<2^G.Z ∧ t.arr (Y.XA d)=s.arr (Y.XA d) ∧
    t.arr (Y.YA d)=s.arr (Y.YA d) ∧ GFr Y n j d s t
  have f₀ : Only (addRegs Y n d) (addArrays Y d) s s₀ := (Only.setReg ..).mono
    (fun _ e=>Or.inr (Or.inl e)) (fun _ h=>h.elim)
  have vm : s₀.reg (Y.S d 11)=l.length := (sR_ne _ _ (by simp only [GLay.S,GLay.OL]; omega)).trans m
  have vf := (Only.setReg s (Y.OL d) 0).trans (Only.setReg s₀ (Y.S d 15) 0)
  have h₀ : I 0 (s₀.setReg (Y.S d 15) 0) := by
    dsimp only [I,pre]; rw [foldPrefix_zero,List.append_nil]; dsimp only
    have f := data_trans f₀ (add_set Y n d 15 (by decide) s₀ 0)
    exact ⟨add_inv H iv hc hn hj hnd hjd hdd f, (fun i hi=>by simp at hi),
      (sR_ne _ _ (by simp only [GLay.OL,GLay.S]; omega)).trans (sR_self ..),rfl,by simp,
      (vf.1 _ (by simp only [GLay.S,GLay.OL]; omega)).trans carry,zc,rfl,rfl,add_gfr hnd hjd hdd f⟩
  have step : ∀ u<l.length, ∀ t, I u t→t.reg (Y.S d 15)=u →
      I (u+1) (((addRow Y d).run t).val.setReg (Y.S d 15) ((u+1:ℕ):ℤ)) ∧
      ((addRow Y d).run t).val.reg (Y.S d 15)=u ∧ ((addRow Y d).run t).cost≤120*cB G.Z := by
    intro u hu t ⟨inv,store,len,sz,osZ,cv,cZ,ax,ay,fr⟩ cnt
    let cur := pre u
    let K := k+(gs++cur.1).length
    let a := l[u].1
    let b := l[u].2
    let next := (fullAdd K a b cur.2.2,(cur.2.1++[K+1],K+4))
    have suc : pre (u+1)=(cur.1++next.1,next.2) := by
      change foldPrefix _ _ _ _ _=_
      rw [foldPrefix_succ _ _ _ _ _ hu]
      simp only [YC.run_addStep]; dsimp only [next,cur,pre,K,a,b]; simp only [List.length_append,Nat.add_assoc]
    have bd := foldPrefix_le YC.addStep ([],c) l (k+gs.length) (u+1)
    change (pre (u+1)).1.length≤_ at bd
    rw [suc,List.length_append] at bd
    change cur.1.length+(fullAdd K a b cur.2.2).length≤_ at bd
    rw [fullAdd_length] at bd
    have fits : K+5<2^G.Z := by dsimp only [K]; rw [List.length_append]; omega
    obtain ⟨iv₂,cn,ol,st,ct,ax₂,ay₂,f₂,tc⟩ := add_row H inv hc hn hj hnd hjd hdd cnt
      (by rw [ax]; exact (xs u hu).1) (by rw [ay]; exact (ys u hu).1) cv len store
      (by omega) (xs u hu).2 (ys u hu).2 cZ (by rw [sz]; omega) fits
    let t₂ := ((addRow Y d).run t).val
    have sx := add_set Y n d 15 (by decide) t₂ ((u+1:ℕ):ℤ)
    have iv₃ := add_inv H iv₂ hc hn hj hnd hjd hdd sx
    change GInv Y G ctx ns ls k ((gs++cur.1)++next.1) (t₂.setReg (Y.S d 15) ((u+1:ℕ):ℤ)) at iv₃
    refine ⟨?_,ct,tc⟩
    · dsimp only [I]; rw [suc]; dsimp only
      refine ⟨by simpa only [List.append_assoc] using iv₃,(fun i hi=>st i hi),?_,?_,?_,?_,?_,ax₂.trans ax,ay₂.trans ay,
        (fr.trans f₂).trans (add_gfr hnd hjd hdd sx)⟩
      · rw [sR_ne _ _ (by simp only [GLay.OL,GLay.S]; omega)]; simpa only [next,List.length_append,List.length_singleton] using ol
      · dsimp only [next,cur]; simp [sz]
      · intro x hx; rcases List.mem_append.mp hx with h|h
        · exact osZ x h
        · have e : x=K+1 := List.mem_singleton.mp h; omega
      · rw [sR_ne _ _ (by simp only [GLay.S]; omega)]; exact cn
      · change K+4<2^G.Z; omega
  obtain ⟨res,_,cc⟩ := forM_spec (Z:=G.Z) (rc:=Y.S d 11) (ru:=Y.S d 15) (body:=addRow Y d)
    I (fun _=>120*cB G.Z) (lt_Z_of_BB H (S_lt_BB hdd (by decide)).le) (lt_Z_of_BB H (S_lt_BB hdd (by decide)).le)
    (by simp [GLay.S]) vm fit h₀ step
  obtain ⟨i,st,ol,sz,os,_,_,_,_,fr⟩:=res
  dsimp only [pre] at i st ol sz os
  rw [foldPrefix_end] at i st ol sz os
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at cc
  have fee := mvi_cost_le (Z:=G.Z) (s:=s) (d:=Y.OL d) (k:=0) (lt_Z_of_BB H (OL_lt_BB hdd).le) (by simp)
  dsimp only; rw [addP_groups]; refine ⟨i,⟨ol,st⟩,⟨sz ▸ fit,os⟩,fr,?_⟩
  · change ((mvi (Y.OL d) 0).run s).cost+(loop.run s₀).cost ≤ _
    change (loop.run s₀).cost≤_ at cc
    rw [show 120*cB G.Z+5*cB G.Z=125*cB G.Z by omega] at cc; omega

end LinearQuerySynthesis.IBC.D11G.GLM
