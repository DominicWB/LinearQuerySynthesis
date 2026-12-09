import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMLen
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMNodeA
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

set_option maxHeartbeats 700000 in
theorem cntP_spec {Y : GLay} {G : GPar} (H : GHyp Y G) {n j d k0 : ℕ} {c₀ ns : List ℕ}
    {ls : List (List ℕ)} {gs : List Gt} {s : St} (m : NE) (c : GlB) (hn : ns.length=n) (hj : ls.length=j)
    (hnD : n+1≤Y.D) (hjD : j≤Y.D) (hdD : d≤Y.D) (h0 : c₀.length=Y.L0) (hsz : c.sz≤Y.D)
    (ok : G.okN m ns) (hb : ∀ u < m.eval G.E ns, bOk G c₀ (ns++[u]) c) (hi : GInv Y G c₀ ns ls k0 gs s) :
    let M := m.eval G.E ns
    let K := c.cnt G.E c₀ ns M
    let t := ((Y.cntP n d m c).run s).val
    GInv Y G c₀ (ns++[K]) ls k0 gs t ∧ K < 2^G.Z ∧ GFr Y n j d s t ∧
      ((Y.cntP n d m c).run s).cost ≤ G.cN m + 24*cB G.Z + M*(bmc G c + 16*cB G.Z) := by
  let M := m.eval G.E ns
  let K := c.cnt G.E c₀ ns M
  let P := Y.callN n m (Y.ns 0) (Y.S d 8)
  let loop := forM (Y.S d 8) (Y.ns n) (.seq (Y.codeB (n+1) d c (Y.S d 4)) (opr .add (Y.S d 10) (Y.S d 10) (Y.S d 4)))
  let s₁ := (P.run s).val
  let s₂ := s₁.setReg (Y.S d 10) 0
  let s₃ := (loop.run s₂).val
  have h8 := S_lt_BB (Y:=Y) (i:=8) hdD (by decide)
  have h10 := S_lt_BB (Y:=Y) (i:=10) hdD (by decide)
  obtain ⟨mval,mz,fr₁,tc₁⟩ := callN_spec H (r:=Y.S d 8) hn (by simp only [GLay.ns,GLay.BB]; omega)
    ok hi.env hi.nsC h8
  let R := fun r => WB Y n d (Y.S d 10) r ∨ r=Y.S d 8
  have hR : ∀ r, KeptR Y n j d r → ¬R r := by
    intro r hr h
    simp only [R,WB,KeptR,GLay.S,GLay.ns,GLay.tb,GLay.LL,GLay.OL,GLay.WR,GLay.BB] at hr h
    omega
  have preserves {t} (fr : Only R (fun _ => False) s t) : GInv Y G c₀ ns ls k0 gs t := by
    have hfr := (fr.gfr (Y:=Y) hR (fun _ _ h => h)).mono (n':=ns.length) (j':=ls.length) (d':=0) hn.le hj.le (by omega)
    apply GInv.mk' (hi.ctx.of_only hfr.only H.ga h0 (fun _ z f => f z) (fun _ z f => f z))
    · exact hi.store.of_eq (fun i _ => by rw [fr.2.1 _ id, fr.2.1 _ id, fr.2.1 _ id]; simp)
    · rw [fr.1 _ (by simp only [R,WB,GLay.RK,GLay.S,GLay.ns,GLay.tb,GLay.BB]; omega)]; exact hi.rk
  have before : Only R (fun _ => False) s s₂ := (fr₁.trans (Only.setReg s₁ (Y.S d 10) 0)).mono
    (fun r h => by unfold R WB; tauto) (fun _ f => f.elim id id)
  have hM : s₂.reg (Y.S d 8) = (M:ℤ) := by
    change (s₁.setReg _ _).reg _ = _
    rw [sR_ne _ _ (by simp only [GLay.S]; omega)]; exact mval
  have hK : K < 2^G.Z := by
    have h := List.length_filter_le (fun u => c.eval G.E c₀ (ns++[u])) (List.range M)
    simp only [List.length_range] at h
    exact h.trans_lt mz
  obtain ⟨v,_,fl,tl⟩ := cntLoop H (r:=Y.S d 10) (m:=M) (a:=0) hn hnD (by omega) hdD h0 hsz
    ⟨10,by decide,by decide,rfl⟩ (preserves before).ctx hM mz (by simpa using hK) (sR_self ..) hb
  have v' : s₃.reg (Y.S d 10) = (K:ℤ) := by simpa [s₃,loop,K] using v
  have ran : Only R (fun _ => False) s s₃ := (before.trans fl).mono (fun _ h => h.elim id Or.inl)
    (fun _ h => h.elim id id)
  have hfin : ((Y.cntP n d m c).run s).val = s₃.setReg (Y.ns n) (K:ℤ) := by change ((mv _ _).run s₃).val = _; rw [mv_run,v']
  have hmvc := mv_cost_le (Z:=G.Z) (s:=s₃) (d:=Y.ns n) (x:=Y.S d 10)
    (lt_Z_of_BB H (ns_lt_BB (by omega)).le) (lt_Z_of_BB H h10.le) (by rw [v']; simpa using hK)
  have hzero := mvi_cost_le (Z:=G.Z) (s:=s₁) (d:=Y.S d 10) (k:=0) (lt_Z_of_BB H h10.le) (by simp)
  rw [hfin]
  refine ⟨?_, hK, ?_, ?_⟩
  · have f := (preserves ran).push_ns H h0 K (by omega)
    simpa only [hn] using f
  · apply ((ran.trans (Only.setReg s₃ (Y.ns n) (K:ℤ))).mono (R':=R) (A':=fun _ => False)
      (fun r h => h.elim id (fun e => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))))
      (fun _ f => f.elim id id)).gfr hR (fun _ _ h => h)
  · change (P.run s).cost + (((mvi (Y.S d 10) 0).run s₁).cost + ((loop.run s₂).cost + ((mv (Y.ns n) (Y.S d 10)).run s₃).cost)) ≤ _
    change (P.run s).cost ≤ _ at tc₁
    change (loop.run s₂).cost ≤ 6*cB G.Z + M*(bmc G c + 9*cB G.Z) at tl
    have mult := Nat.mul_le_mul_left M (show bmc G c + 9*cB G.Z ≤ bmc G c + 16*cB G.Z by omega)
    change _ ≤ G.cN m + 24*cB G.Z + M*(bmc G c + 16*cB G.Z)
    omega

theorem spec_cnt {Y : GLay} {G : GPar} (H : GHyp Y G) {τ : GlTy} (m : NE) (c : GlB) (q : Gl τ) (n j d : ℕ)
    (hq : GSpec Y G q (n+1) j d) : GSpec Y G (.cnt m c q) n j d := by
  intro hnD hjD hdD c₀ ns ls k0 gs s h0 hn hj hok hvb hk hi
  simp only [Gl.sz] at hnD hjD hdD
  let K := c.cnt G.E c₀ ns (m.eval G.E ns)
  let t := ((Y.cntP n d m c).run s).val
  obtain ⟨hi',hK,fr,tc⟩ := cntP_spec (d:=d) H m c hn hj (by omega) (by omega) (by omega) h0 (by omega) hok.1 hok.2.1 hi
  obtain ⟨i,r,b,f,cost⟩ := hq (by omega) (by omega) (by omega) c₀ (ns++[K]) ls k0 gs t h0
    (by simp [hn]) hj hok.2.2 (hvb.push_ns hK) hk hi'
  exact ⟨i.pop_ns,r,b,fr.trans (f.mono (by omega) le_rfl le_rfl),Nat.add_le_add tc cost⟩

end LinearQuerySynthesis.IBC.D11G.GLM
