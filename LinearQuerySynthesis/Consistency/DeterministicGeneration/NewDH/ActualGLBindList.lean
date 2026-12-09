import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMList
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMNodeA
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

variable {Y : GLay} {G : GPar}

theorem spec_bl (H : GHyp Y G) {τ : GlTy} (p : Gl .l) (q : Gl τ) (n j d : ℕ) (hp : GSpec Y G p n j d)
    (hq : GSpec Y G q n (j + 1) d) : GSpec Y G (.bl p q) n j d := by
  intro hnD hjD hdD c₀ ns ls k0 gs s hc0 hn hj hok hvb hk hi
  simp only [Gl.sz] at hnD hjD hdD
  have hden : (Gl.den G.E c₀ ns ls (.bl p q)).run (k0 + gs.length) =
      (((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).1 ++
        ((Gl.den G.E c₀ ns (ls ++ [((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).2]) q).run
          (k0 + gs.length + ((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).1.length)).1,
        ((Gl.den G.E c₀ ns (ls ++ [((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).2]) q).run
          (k0 + gs.length + ((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).1.length)).2) := rfl
  have hmc : glmc G c₀ ns ls (.bl p q) (k0 + gs.length) = glmc G c₀ ns ls p (k0 + gs.length) +
      glmc G c₀ ns (ls ++ [((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).2]) q
        (k0 + gs.length + ((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).1.length) + 24*cB G.Z*(((Gl.den G.E c₀ ns ls p).run (k0+gs.length)).2.length+1) := rfl
  have hok' : glOk G c₀ ns ls p (k0 + gs.length) ∧
      glOk G c₀ ns (ls ++ [((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).2]) q
        (k0 + gs.length + ((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).1.length) := hok
  have hcode : code Y (.bl p q) n j d = .seq (code Y p n j d) (.seq (GLay.copyP (Y.ns n) (Y.S d 9) (Y.OA d) (Y.OL d) (Y.LA j) (Y.LL j)) (code Y q n (j + 1) d)) :=
    rfl
  rw [hden] at hk ⊢
  rw [hmc, hcode]
  simp only [List.length_append] at hk
  obtain ⟨a1, a2, a3, a4, a5⟩ := hp (by omega) (by omega) (by omega) c₀ ns ls k0 gs s hc0 hn hj hok'.1 hvb
    (by omega) hi
  generalize hR1 : (Gl.den G.E c₀ ns ls p).run (k0 + gs.length) = R1 at a1 a2 a3 a5 hok' hk ⊢
  generalize hs1 : ((code Y p n j d).run s).val = s1 at a1 a2 a4
  let t := ((GLay.copyP (Y.ns n) (Y.S d 9) (Y.OA d) (Y.OL d) (Y.LA j) (Y.LL j)).run s1).val
  obtain ⟨st,ln,fr,c2⟩ := copyP_spec (Y:=Y) H (r:=Y.ns n) (t:=Y.S d 9) (A:=Y.OA d) (Ar:=Y.OL d) (B:=Y.LA j) (Br:=Y.LL j)
    (ns_lt_BB (by omega)).le (S_lt_BB (by omega) (by decide)).le (OL_lt_BB (by omega)).le (LL_lt_BB (by omega)).le
    (by simp only [GLay.OA,GLay.AA]; omega) (by simp only [GLay.LA,GLay.AA]; omega)
    (by simp only [GLay.OA,GLay.LA]; omega) (by simp only [GLay.ns,GLay.S]; omega)
    (by simp only [GLay.ns,GLay.OL]; omega) (by simp only [GLay.ns,GLay.LL]; omega)
    (by simp only [GLay.S,GLay.LL]; omega) (by simp only [GLay.OL,GLay.LL]; omega) a2.1 a2.2 a3.1 a3.2
  have f : GFr Y n j d s1 t := fr.gfr (fun r hr h => by
    simp only [KeptR,GLay.ns,GLay.S,GLay.LL,GLay.OL,GLay.WR,GLay.tb] at hr h; omega) (fun A ha e => by
    simp only [KeptA,GLay.LA,GLay.OA,GLay.XA,GLay.YA] at ha e; omega)
  have f0 := f.mono (n':=ns.length) (j':=ls.length) (d':=0) hn.le hj.le (by omega)
  have ctx := a1.ctx.of_only f0.only H.ga hc0 (fun _ h f => f h) (fun _ h f => f h)
  have gstore := a1.store.of_eq (fun i _ => by rw [fr.2.1 _ (by simp only [GLay.GA,GLay.LA]; omega),
    fr.2.1 _ (by simp only [GLay.GA,GLay.LA]; omega),fr.2.1 _ (by simp only [GLay.GA,GLay.LA]; omega)]; simp)
  have rk := fr.1 Y.RK (by simp only [GLay.RK,GLay.ns,GLay.S,GLay.LL]; omega)
  have hi2 : GInv Y G c₀ ns (ls ++ [R1.2]) k0 (gs ++ R1.1) t := by
    refine ⟨ctx.env,ctx.c0,ctx.nsC,?_,gstore,rk.trans a1.rk⟩
    intro x hx
    by_cases h : x < ls.length
    · rw [List.getD_append _ _ _ _ h]; exact ctx.lsC _ h
    · have he : x = ls.length := by simp only [List.length_append,List.length_singleton] at hx; omega
      subst x
      have eq : (ls++[R1.2]).getD ls.length [] = R1.2 := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _)]
        simp
      rw [eq,hj]
      exact ⟨ln,st⟩
  have hkk := len_app_k k0 gs R1.1
  obtain ⟨b1, b2, b3, b4, b5⟩ := hq (by omega) (by omega) (by omega) c₀ ns (ls ++ [R1.2]) k0 (gs ++ R1.1)
    t hc0 hn (by simp [hj]) (by rw [hkk]; exact hok'.2) (hvb.push_ls a3.1 a3.2)
    (by rw [hkk]; omega) hi2
  rw [hkk] at b1 b2 b3 b5
  have hrun : ((Prog.seq (code Y p n j d) (.seq (GLay.copyP (Y.ns n) (Y.S d 9) (Y.OA d) (Y.OL d) (Y.LA j) (Y.LL j)) (code Y q n (j + 1) d))).run s).val =
      ((code Y q n (j + 1) d).run t).val := by
    dsimp only [t]; rw [← hs1]; rfl
  have hcost : ((Prog.seq (code Y p n j d) (.seq (GLay.copyP (Y.ns n) (Y.S d 9) (Y.OA d) (Y.OL d) (Y.LA j) (Y.LL j)) (code Y q n (j + 1) d))).run s).cost =
      ((code Y p n j d).run s).cost + (((GLay.copyP (Y.ns n) (Y.S d 9) (Y.OA d) (Y.OL d) (Y.LA j) (Y.LL j)).run s1).cost +
        ((code Y q n (j + 1) d).run t).cost) := by
    dsimp only [t]; rw [← hs1]; rfl
  rw [hrun, hcost]
  refine ⟨by rw [← List.append_assoc]; exact b1.pop_ls, b2, b3, ?_, by omega⟩
  exact (a4.trans f).trans (b4.mono le_rfl (by omega) le_rfl)

end LinearQuerySynthesis.IBC.D11G.GLM
