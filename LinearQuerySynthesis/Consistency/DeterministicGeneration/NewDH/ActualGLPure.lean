import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMExpr
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMMat2
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMNodeA
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFull
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

private theorem bound_num {Y : GLay} {G : GPar} {s : St} (H : GHyp Y G) (env : EnvAt s Y.g Y.T G.E)
    {vs : List ℕ} {e : NE} (len : vs.length ≤ Y.BB) (ok : G.okN e vs) : e.eval G.E vs < 2^G.Z := by
  let t : St := {s with reg := fun i => (vs.getD i 0 : ℤ)}
  have hc : CtxAt t 0 vs := by intro i hi; simp [t]
  exact (H.callN vs.length 0 e vs t rfl (by omega) ok env hc).2.1

private theorem bound_expr {Y : GLay} {G : GPar} {s : St} (H : GHyp Y G) (env : EnvAt s Y.g Y.T G.E)
    {ns : List ℕ} {ls : List (List ℕ)} (hl : ns.length ≤ Y.BB) (vb : VB G.Z ns ls) (e : GlE)
    (ok : eOk G ns e) : e.eval G.E ns ls < 2^G.Z := by
  cases e with
  | num e => exact bound_num H env hl ok
  | get j i =>
    change (ls.getD j []).getD (i.eval G.E ns) 0 < _
    by_cases hj : j < ls.length
    · by_cases hi : i.eval G.E ns < (ls.getD j []).length
      · rw [List.getD_eq_getElem _ _ hi]
        exact (vb.2 _ (getD_mem hj)).2 _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; positivity
    · have hnil : ls.getD j [] = [] := List.getD_eq_default ls [] (by omega)
      rw [hnil]; simp

theorem value_bounded {Y : GLay} {G : GPar} {s : St} (H : GHyp Y G) (env : EnvAt s Y.g Y.T G.E)
    {c₀ ns : List ℕ} {ls : List (List ℕ)} (hl : ns.length + 1 ≤ Y.BB) (vb : VB G.Z ns ls) :
    ∀ w : GlW, wOk G c₀ ns w → ∀ x ∈ w.eval G.E c₀ ns ls, x < 2^G.Z
  | .var j, _, x, hx => by
    change x ∈ ls.getD j [] at hx
    by_cases hj : j < ls.length
    · exact (vb.2 _ (getD_mem hj)).2 _ hx
    · rw [List.getD_eq_default _ _ (by omega)] at hx; simp at hx
  | .rng m, ok, x, hx => (List.mem_range.mp hx).trans (bound_num H env (by omega) ok)
  | .rng' a m, ok, x, hx => by
    change x ∈ List.range' _ _ at hx
    rw [List.mem_range'_1] at hx
    have hk := ok.2.2
    omega
  | .rep m e, ok, x, hx => by
    have he := (List.mem_replicate.mp hx).2
    subst x
    exact bound_expr H env (by omega) vb e ok.2
  | .app a b, ok, x, hx => by
    rcases List.mem_append.mp hx with ha|hb
    · exact value_bounded H env hl vb a ok.1 x ha
    · exact value_bounded H env hl vb b ok.2 x hb
  | .fmap m c e, ok, x, hx => by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have hum := List.mem_range.mp (List.mem_filter.mp hu).1
    exact bound_expr H env (by simpa using hl) (vb.push_ns (hum.trans (bound_num H env (by omega) ok.1))) e
      (ok.2 u hum).2

theorem spec_pl_of_mat {Y : GLay} {G : GPar} (H : GHyp Y G) (w : GlW) (n j d : ℕ)
    (hmat : MatOk Y G n j d (Y.OA d) (Y.OL d) (Y.S d 13) w) : GSpec Y G (.pl w) n j d := by
  intro hnD hjD hdD c₀ ns ls k0 gs s hc0 hn hj hok hvb hk hi
  simp only [Gl.sz] at hnD hjD hdD
  obtain ⟨store,len,frame,cost⟩ := fullP_of_mat H hmat hn hj (by omega) (by omega) (by omega)
    hc0 (Or.inl rfl) (Or.inl rfl) hi.ctx hok.1 (by omega) hvb hok.2
  have hR : ∀ r, KeptR Y n j d r → ¬WM Y n d (Y.OL d) (Y.S d 13) r := by
    intro r hr h
    simp only [KeptR, WM, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h
    omega
  have hA : ∀ A, KeptA Y j d A → A ≠ Y.OA d := by
    intro A ha h
    simp only [KeptA, GLay.LA, GLay.OA, GLay.XA, GLay.YA] at ha h
    omega
  have hr := frame.gfr hR hA
  have hsmall := hr.mono (n':=ns.length) (j':=ls.length) (d':=0) hn.le hj.le (by omega)
  have ctx := hi.ctx.of_only (hsmall.only) H.ga hc0 (fun r hr' h => h hr') (fun A ha h => h ha)
  have gstore := hi.store.of_eq (fun i _ => by
    rw [frame.2.1 _ (by simp only [GLay.OA,GLay.GA]; omega), frame.2.1 _ (by simp only [GLay.OA,GLay.GA]; omega),
        frame.2.1 _ (by simp only [GLay.OA,GLay.GA]; omega)]; simp)
  have rkv := frame.1 Y.RK (by simp only [WM,GLay.RK,GLay.S,GLay.ns,GLay.OL,GLay.tb,GLay.BB]; omega)
  have hg : GInv Y G c₀ ns ls k0 gs _ := GInv.mk' ctx gstore (rkv.trans hi.rk)
  have hden : (Gl.den G.E c₀ ns ls (.pl w)).run (k0+gs.length) = ([], w.eval G.E c₀ ns ls) := rfl
  rw [hden,List.append_nil]
  exact ⟨hg,⟨len,store⟩,⟨hok.2,value_bounded H hi.env (by simp only [GLay.BB]; omega) hvb w hok.1⟩,hr,cost⟩

end LinearQuerySynthesis.IBC.D11G.GLM
