import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFoldCopy
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFoldOps
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapFrame
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

theorem GInv.last_list {Y : GLay} {G : GPar} {c₀ ns : List ℕ} {ls : List (List ℕ)} {k : ℕ}
    {gs : List Gt} {s : St} {l : List ℕ} (iv : GInv Y G c₀ ns (ls++[l]) k gs s) :
    s.reg (Y.LL ls.length)=l.length ∧ LStore s (Y.LA ls.length) 0 l := by
  have h := iv.lsC ls.length (by simp)
  rwa [show (ls++[l]).getD ls.length []=l by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _)]; simp] at h

set_option maxHeartbeats 1300000 in
theorem fold_loop {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns acc : List ℕ} {ls : List (List ℕ)}
    {n j d k M : ℕ} {gs : List Gt} {s : St} (iv : GInv Y G c₀ ns (ls++[acc]) k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) (hnd : n+1≤Y.D) (hjd : j+1≤Y.D) (hdd : d≤Y.D)
    (b : List ℕ→ℕ→YC.Bld (List ℕ)) (C : List ℕ→ℕ→ℕ→ℕ) (p : Prog) (m : s.reg (Y.S d 8)=M) (z : M<2^G.Z)
    (accZ : RB G.Z .l acc)
    (body : ∀ u<M, ∀ t, let pre := foldAt b acc (k+gs.length) u
      let cell := (b pre.2 u).run (k+(gs++pre.1).length)
      let t' := (p.run t).val
      GInv Y G c₀ ns (ls++[pre.2]) k (gs++pre.1) t → t.reg (Y.ns n)=u → RB G.Z .l pre.2 →
      GInv Y G c₀ ns ls k ((gs++pre.1)++cell.1) t' ∧ GRes Y d .l cell.2 t' ∧ RB G.Z .l cell.2 ∧
        t'.reg (Y.ns n)=u ∧ GFr Y n j d t t' ∧ (p.run t).cost≤C pre.2 u (k+(gs++pre.1).length)) :
    let copy := GLay.copyP (Y.ns (n+1)) (Y.S d 9) (Y.OA d) (Y.OL d) (Y.LA j) (Y.LL j)
    let P := forM (Y.S d 8) (Y.ns n) (.seq p copy)
    let t := (P.run s).val
    let out := foldAt b acc (k+gs.length) M
    GInv Y G c₀ ns (ls++[out.2]) k (gs++out.1) t ∧ RB G.Z .l out.2 ∧ GFr Y n j d s t ∧
    (P.run s).cost ≤ 6*cB G.Z+ ∑ u ∈ Finset.range M, (let pre := foldAt b acc (k+gs.length) u
      let K := k+gs.length+pre.1.length
      C pre.2 u K + 24*cB G.Z*(((b pre.2 u).run K).2.length+1)+5*cB G.Z) := by
  let pre := foldAt b acc (k+gs.length)
  let I : ℕ→St→Prop := fun u t=>GInv Y G c₀ ns (ls++[(pre u).2]) k (gs++(pre u).1) t ∧
    RB G.Z .l (pre u).2 ∧ GFr Y n j d s t
  have h₀ : I 0 (s.setReg (Y.ns n) 0) := by
    dsimp only [I,pre]; rw [foldAt_zero,List.append_nil]; dsimp only
    have f:=map_counter Y n d s 0
    exact ⟨map_inv H iv hc hn (by simp [hj]) hnd hjd hdd f,accZ,map_gfr hnd (by omega) hdd f⟩
  let copy := GLay.copyP (Y.ns (n+1)) (Y.S d 9) (Y.OA d) (Y.OL d) (Y.LA j) (Y.LL j)
  let D := fun u=>let a:=pre u; let K:=k+gs.length+a.1.length;
    C a.2 u K+24*cB G.Z*(((b a.2 u).run K).2.length+1)
  have step : ∀ u<M, ∀ t, I u t → t.reg (Y.ns n)=u →
      I (u+1) (((Prog.seq p copy).run t).val.setReg (Y.ns n) ((u+1:ℕ):ℤ)) ∧
      ((Prog.seq p copy).run t).val.reg (Y.ns n)=u ∧ ((Prog.seq p copy).run t).cost≤D u := by
    intro u hu t ⟨inv,rb,fr⟩ cnt
    let t' := (p.run t).val
    let t'' := (copy.run t').val
    let cell := (b (pre u).2 u).run (k+gs.length+(pre u).1.length)
    have stepK : k+(gs++(pre u).1).length=k+gs.length+(pre u).1.length := by simp [Nat.add_assoc]
    obtain ⟨iv',r',z',cnt',f',tc⟩ := body u hu t inv cnt rb
    rw [stepK] at iv' r' z' tc
    change GRes Y d .l cell.2 t' at r'
    change GInv Y G c₀ ns ls k ((gs++(pre u).1)++cell.1) t' at iv'
    obtain ⟨iv₂,st,ln,cn,fc,cc⟩ := fold_transfer H (i:=n+1) iv' hc hn hj hnd (by omega) hdd ⟨by omega,le_rfl⟩
      (Or.inl ⟨rfl,rfl,rfl,rfl⟩) r'.1 r'.2 z'
    have i₂ := iv₂.with_list (by simpa only [hj] using ln) (by simpa only [hj] using st)
    have fx := map_counter Y n d t'' ((u+1:ℕ):ℤ)
    have i₃ := map_inv H i₂ hc hn (by simp [hj]) hnd hjd hdd fx
    have suc : pre (u+1) = ((pre u).1++cell.1,cell.2) := foldAt_succ b acc _ u
    refine ⟨?_,(cn (by omega)).trans cnt',?_⟩
    · change I (u+1) (t''.setReg (Y.ns n) ((u+1:ℕ):ℤ))
      dsimp only [I]; rw [suc]; dsimp only
      exact ⟨by simpa only [List.append_assoc] using i₃,z',((fr.trans f').trans fc).trans (map_gfr hnd (by omega) hdd fx)⟩
    · change (p.run t).cost+(copy.run t').cost≤_
      exact Nat.add_le_add tc cc
  obtain ⟨res,_,tc⟩ := forM_spec (Z:=G.Z) (rc:=Y.S d 8) (ru:=Y.ns n) (body:=.seq p copy)
    I D (lt_Z_of_BB H (S_lt_BB hdd (by decide)).le) (lt_Z_of_BB H (ns_lt_BB (by omega)).le)
    (by simp only [GLay.S,GLay.ns]; omega) m z h₀ step
  exact ⟨res.1,res.2.1,res.2.2,tc⟩

end LinearQuerySynthesis.IBC.D11G.GLM
