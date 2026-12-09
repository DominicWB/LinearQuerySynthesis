import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMGate
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMExpr
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTest
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

/-!
# The nodes without loops or lists: `gate`, `pw`, `bw`, `imp`, `ite`

Each node's specification `GSpec` from the specifications of its subprograms (the induction of
`IBC.D11G.GLM.code_spec`). Helpers: pushing a number (`GInv.push_ns`), forgetting the last number or list
(`GInv.pop_ns`, `GInv.pop_ls`), `VB` of a longer context.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen RandomSubcubic

variable {Y : GLay} {G : GPar}

/-! ## Contexts -/

theorem ctxAt_prefix {s : St} {c : ℕ} {a b : List ℕ} (h : CtxAt s c (a ++ b)) : CtxAt s c a := by
  intro i hi
  have := h i (by rw [List.length_append]; omega)
  rwa [List.getD_append _ _ _ _ hi] at this

theorem GInv.pop_ns {c₀ ns : List ℕ} {x : ℕ} {ls : List (List ℕ)} {k0 : ℕ} {gs : List Gt} {s : St}
    (h : GInv Y G c₀ (ns ++ [x]) ls k0 gs s) : GInv Y G c₀ ns ls k0 gs s :=
  ⟨h.env, h.c0, ctxAt_prefix h.nsC, h.lsC, h.store, h.rk⟩

theorem GInv.pop_ls {c₀ ns : List ℕ} {l : List ℕ} {ls : List (List ℕ)} {k0 : ℕ} {gs : List Gt} {s : St}
    (h : GInv Y G c₀ ns (ls ++ [l]) k0 gs s) : GInv Y G c₀ ns ls k0 gs s := by
  refine ⟨h.env, h.c0, h.nsC, fun jj hjj => ?_, h.store, h.rk⟩
  have := h.lsC jj (by rw [List.length_append]; omega)
  rwa [List.getD_append _ _ _ _ hjj] at this

theorem VB.push_ns {Z : ℕ} {ns : List ℕ} {ls : List (List ℕ)} {x : ℕ} (h : VB Z ns ls) (hx : x < 2 ^ Z) :
    VB Z (ns ++ [x]) ls :=
  ⟨fun y hy => by
    rcases List.mem_append.mp hy with h' | h'
    · exact h.1 y h'
    · rw [List.mem_singleton.mp h']; exact hx, h.2⟩

theorem VB.push_ls {Z : ℕ} {ns : List ℕ} {ls : List (List ℕ)} {l : List ℕ} (h : VB Z ns ls)
    (hl : l.length < 2 ^ Z) (hx : ∀ x ∈ l, x < 2 ^ Z) : VB Z ns (ls ++ [l]) :=
  ⟨h.1, fun l' hl' => by
    rcases List.mem_append.mp hl' with h' | h'
    · exact h.2 l' h'
    · rw [List.mem_singleton.mp h']; exact ⟨hl, hx⟩⟩

/-- **Push a number**: after `ns n := x`, the run's context holds `ns ++ [x]`. -/
theorem GInv.push_ns (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)} {k0 : ℕ} {gs : List Gt} {s : St}
    (h : GInv Y G c₀ ns ls k0 gs s) (hc0 : c₀.length = Y.L0) (x : ℕ) (hnD : ns.length < Y.D) :
    GInv Y G c₀ (ns ++ [x]) ls k0 gs (s.setReg (Y.ns ns.length) x) := by
  have hc := h.ctx.of_only (Only.setReg s (Y.ns ns.length) (x : ℤ)) H.ga hc0
    (fun r hr h' => by subst h'; simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S] at hr; omega)
    (fun _ _ h' => h')
  refine ⟨hc.env, hc.c0, ctxAt_append hc.nsC (fun i hi => ?_), hc.lsC, h.store,
    by rw [sR_ne _ _ (by simp only [GLay.RK, GLay.ns]; omega)]; exact h.rk⟩
  simp only [List.length_singleton] at hi
  have : i = 0 := by omega
  subst this
  simp [GLay.ns]

/-! ## The nodes -/

/-- **`gate g`.** -/
theorem spec_gate (H : GHyp Y G) (g : GlG) (n j d : ℕ) : GSpec Y G (.gate g) n j d := by
  intro hnD hjD hdD c₀ ns ls k0 gs s hc0 hn hj hok hvb hk hi
  have hr : (Gl.den G.E c₀ ns ls (.gate g)).run (k0 + gs.length) = ([g.eval G.E ns ls], k0 + gs.length) := rfl
  rw [hr] at hk ⊢
  simp only [List.length_singleton] at hk
  simp only [Gl.sz] at hnD hjD hdD
  obtain ⟨a1, a2, a3, a4⟩ := codeG_spec H n j d g c₀ ns ls k0 gs s hi hc0 hn hj (by omega) (by omega)
    (by omega) hok hvb hk
  exact ⟨a1, a2, show k0 + gs.length < 2 ^ G.Z by omega,
    fr_of_only a3 (fun r hr h => by
      simp only [KeptR, GLay.RK, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h; omega), a4⟩

/-- **`pw e`.** -/
theorem spec_pw (H : GHyp Y G) (e : GlE) (n j d : ℕ) : GSpec Y G (.pw e) n j d := by
  intro hnD hjD hdD c₀ ns ls k0 gs s hc0 hn hj hok hvb hk hi
  have hr : (Gl.den G.E c₀ ns ls (.pw e)).run (k0 + gs.length) = ([], e.eval G.E ns ls) := rfl
  rw [hr]
  simp only [Gl.sz] at hnD hjD hdD
  obtain ⟨a1, a2, a3, a4⟩ := codeE_spec H (d := d) (r := Y.WR d) e hi.ctx hn hj (by omega) (by omega) (by omega) hok hvb
    (WR_lt_BB (by omega))
  have hi' : GInv Y G c₀ ns ls k0 gs ((Y.codeE n j d e (Y.WR d)).run s).val := GInv.mk' (hi.ctx.of_only a3 H.ga hc0
      (fun r hr h => by
        simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h; omega)
      (fun _ _ h => h))
    (hi.store.of_eq fun i _ => by rw [a3.2.1 _ (fun h => h), a3.2.1 _ (fun h => h), a3.2.1 _ (fun h => h)]; simp)
    (by rw [a3.1 _ (by simp only [GLay.RK, GLay.WR, GLay.S, GLay.BB]; omega)]; exact hi.rk)
  refine ⟨by rw [List.append_nil]; exact hi', a1, a2, a3.gfr (fun r hr h => ?_) (fun _ _ h => h), a4⟩
  simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h; omega

theorem len_app_k (k0 : ℕ) (gs xs : List Gt) : k0 + (gs ++ xs).length = k0 + gs.length + xs.length := by
  rw [List.length_append, Nat.add_assoc]

/-- **`bw p q`**: `p`, its wire pushed onto `ns`, `q`. -/
theorem spec_bw (H : GHyp Y G) {τ : GlTy} (p : Gl .w) (q : Gl τ) (n j d : ℕ) (hp : GSpec Y G p n j d)
    (hq : GSpec Y G q (n + 1) j d) : GSpec Y G (.bw p q) n j d := by
  intro hnD hjD hdD c₀ ns ls k0 gs s hc0 hn hj hok hvb hk hi
  simp only [Gl.sz] at hnD hjD hdD
  have hden : (Gl.den G.E c₀ ns ls (.bw p q)).run (k0 + gs.length) =
      (((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).1 ++
        ((Gl.den G.E c₀ (ns ++ [((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).2]) ls q).run
          (k0 + gs.length + ((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).1.length)).1,
        ((Gl.den G.E c₀ (ns ++ [((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).2]) ls q).run
          (k0 + gs.length + ((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).1.length)).2) := rfl
  have hmc : glmc G c₀ ns ls (.bw p q) (k0 + gs.length) = glmc G c₀ ns ls p (k0 + gs.length) +
      glmc G c₀ (ns ++ [((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).2]) ls q
        (k0 + gs.length + ((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).1.length) + 4 * cB G.Z := rfl
  have hok' : glOk G c₀ ns ls p (k0 + gs.length) ∧
      glOk G c₀ (ns ++ [((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).2]) ls q
        (k0 + gs.length + ((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).1.length) := hok
  have hcode : code Y (.bw p q) n j d = .seq (code Y p n j d) (.seq (mv (Y.ns n) (Y.WR d)) (code Y q (n + 1) j d)) :=
    rfl
  rw [hden] at hk ⊢
  rw [hmc, hcode]
  simp only [List.length_append] at hk
  obtain ⟨a1, a2, a3, a4, a5⟩ := hp (by omega) (by omega) (by omega) c₀ ns ls k0 gs s hc0 hn hj hok'.1 hvb
    (by omega) hi
  generalize hR1 : (Gl.den G.E c₀ ns ls p).run (k0 + gs.length) = R1 at a1 a2 a3 a5 hok' hk ⊢
  generalize hs1 : ((code Y p n j d).run s).val = s1 at a1 a2 a4
  have e2 : ((mv (Y.ns n) (Y.WR d)).run s1).val = s1.setReg (Y.ns n) (R1.2 : ℤ) := by rw [mv_run, a2]
  have c2 : ((mv (Y.ns n) (Y.WR d)).run s1).cost ≤ 4 * cB G.Z :=
    mv_cost_le (lt_Z_of_BB H (ns_lt_BB (by omega)).le) (lt_Z_of_BB H (WR_lt_BB (by omega)).le)
      (by rw [a2]; have : R1.2 < 2 ^ G.Z := a3; simpa using this)
  have hi2 : GInv Y G c₀ (ns ++ [R1.2]) ls k0 (gs ++ R1.1) (s1.setReg (Y.ns n) (R1.2 : ℤ)) := by
    have := a1.push_ns H hc0 R1.2 (by omega); rwa [hn] at this
  have hkk := len_app_k k0 gs R1.1
  obtain ⟨b1, b2, b3, b4, b5⟩ := hq (by omega) (by omega) (by omega) c₀ (ns ++ [R1.2]) ls k0 (gs ++ R1.1)
    (s1.setReg (Y.ns n) (R1.2 : ℤ)) hc0 (by simp [hn]) hj (by rw [hkk]; exact hok'.2) (hvb.push_ns (show R1.2 < 2 ^ G.Z from a3))
    (by rw [hkk]; omega) hi2
  rw [hkk] at b1 b2 b3 b5
  have hrun : ((Prog.seq (code Y p n j d) (.seq (mv (Y.ns n) (Y.WR d)) (code Y q (n + 1) j d))).run s).val =
      ((code Y q (n + 1) j d).run (s1.setReg (Y.ns n) (R1.2 : ℤ))).val := by
    rw [← e2, ← hs1]; rfl
  have hcost : ((Prog.seq (code Y p n j d) (.seq (mv (Y.ns n) (Y.WR d)) (code Y q (n + 1) j d))).run s).cost =
      ((code Y p n j d).run s).cost + (((mv (Y.ns n) (Y.WR d)).run s1).cost +
        ((code Y q (n + 1) j d).run (s1.setReg (Y.ns n) (R1.2 : ℤ))).cost) := by
    rw [← e2, ← hs1]; rfl
  rw [hrun, hcost]
  refine ⟨by rw [← List.append_assoc]; exact b1.pop_ns, b2, b3, ?_, by omega⟩
  refine (a4.trans ((Only.setReg s1 (Y.ns n) (R1.2 : ℤ)).gfr (fun r hr h => ?_) (fun _ _ h => h))).trans
    (b4.mono (by omega) le_rfl le_rfl)
  subst h; simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S] at hr; omega

/-- **Push a number** written by a step that changes only `ns n` and the call area. -/
theorem GInv.push_ns' (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)} {k0 : ℕ} {gs : List Gt} {s s' : St}
    (h : GInv Y G c₀ ns ls k0 gs s) (hc0 : c₀.length = Y.L0) {x : ℕ} (hnD : ns.length < Y.D)
    (hjD : ls.length ≤ Y.D) (ho : Only (fun r => r = Y.ns ns.length ∨ Y.BB ≤ r) (fun _ => False) s s')
    (hx : s'.reg (Y.ns ns.length) = (x : ℤ)) : GInv Y G c₀ (ns ++ [x]) ls k0 gs s' := by
  have hc := h.ctx.of_only ho H.ga hc0
    (fun r hr h' => by
      simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h'; omega)
    (fun _ _ h' => h')
  refine ⟨hc.env, hc.c0, ctxAt_append hc.nsC (fun i hi => ?_), hc.lsC,
    h.store.of_eq (fun i _ => by rw [ho.2.1 _ (fun h => h), ho.2.1 _ (fun h => h), ho.2.1 _ (fun h => h)]; simp),
    by rw [ho.1 _ (by simp only [GLay.RK, GLay.ns, GLay.BB]; omega)]; exact h.rk⟩
  simp only [List.length_singleton] at hi
  have : i = 0 := by omega
  subst this
  have e : Y.ns 0 + ns.length + 0 = Y.ns ns.length := by simp only [GLay.ns]; omega
  rw [e, hx]; rfl

/-- **`imp e q`**: `e` at the template context pushed onto `ns`, then `q`. -/
theorem spec_imp (H : GHyp Y G) {τ : GlTy} (e : NE) (q : Gl τ) (n j d : ℕ) (hq : GSpec Y G q (n + 1) j d) :
    GSpec Y G (.imp e q) n j d := by
  intro hnD hjD hdD c₀ ns ls k0 gs s hc0 hn hj hok hvb hk hi
  simp only [Gl.sz] at hnD hjD hdD
  have hok' : G.okN e c₀ ∧ glOk G c₀ (ns ++ [e.eval G.E c₀]) ls q (k0 + gs.length) := hok
  have hden : (Gl.den G.E c₀ ns ls (.imp e q)) = Gl.den G.E c₀ (ns ++ [e.eval G.E c₀]) ls q := rfl
  have hmc : glmc G c₀ ns ls (.imp e q) (k0 + gs.length) =
      G.cN e + 4 * cB G.Z + glmc G c₀ (ns ++ [e.eval G.E c₀]) ls q (k0 + gs.length) := rfl
  rw [hden] at hk ⊢
  rw [hmc]
  have hns : Y.ns n < Y.BB := ns_lt_BB (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := callN_spec H (L := Y.L0) (c := Y.tb 0) (r := Y.ns n) hc0
    (by simp only [GLay.tb, GLay.BB]; omega) hok'.1 hi.env hi.c0 hns
  generalize hs1 : ((Y.callN Y.L0 e (Y.tb 0) (Y.ns n)).run s).val = s1 at a1 a3
  have hi1 : GInv Y G c₀ (ns ++ [e.eval G.E c₀]) ls k0 gs s1 :=
    hi.push_ns' H hc0 (by omega) (by omega) (by rw [hn]; exact a3) (by rw [hn]; exact a1)
  obtain ⟨b1, b2, b3, b4, b5⟩ := hq (by omega) (by omega) (by omega) c₀ (ns ++ [e.eval G.E c₀]) ls k0 gs s1 hc0
    (by simp [hn]) hj hok'.2 (hvb.push_ns a2) hk hi1
  have hrun : ((code Y (.imp e q) n j d).run s).val = ((code Y q (n + 1) j d).run s1).val := by rw [← hs1]; rfl
  have hcost : ((code Y (.imp e q) n j d).run s).cost =
      ((Y.callN Y.L0 e (Y.tb 0) (Y.ns n)).run s).cost + ((code Y q (n + 1) j d).run s1).cost := by rw [← hs1]; rfl
  rw [hrun, hcost]
  refine ⟨b1.pop_ns, b2, b3, (a3.gfr (fun r hr h => ?_) (fun _ _ h => h)).trans (b4.mono (by omega) le_rfl le_rfl),
    by omega⟩
  simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h; omega

/-- **`ite c p q`**: the test into `S d 4`, then the branch. -/
theorem spec_ite (H : GHyp Y G) {τ : GlTy} (c : GlB) (p q : Gl τ) (n j d : ℕ) (hp : GSpec Y G p n j d)
    (hq : GSpec Y G q n j d) : GSpec Y G (.ite c p q) n j d := by
  intro hnD hjD hdD c₀ ns ls k0 gs s hc0 hn hj hok hvb hk hi
  simp only [Gl.sz] at hnD hjD hdD
  have hok' : bOk G c₀ ns c ∧ (if c.eval G.E c₀ ns then glOk G c₀ ns ls p (k0 + gs.length)
      else glOk G c₀ ns ls q (k0 + gs.length)) := hok
  obtain ⟨a1, a2, a3⟩ := codeB_spec H (d := d) hn (by omega) (by omega) (by omega) hc0 c s hi.ctx (by omega) hok'.1
  have hi1 : GInv Y G c₀ ns ls k0 gs ((Y.codeB n d c (Y.S d 4)).run s).val := GInv.mk' (hi.ctx.of_only a2 H.ga hc0
      (fun r hr h => by
        simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h; omega)
      (fun _ _ h => h))
    (hi.store.of_eq fun i _ => by rw [a2.2.1 _ (fun h => h), a2.2.1 _ (fun h => h), a2.2.1 _ (fun h => h)]; simp)
    (by rw [a2.1 _ (by simp only [GLay.RK, GLay.S, GLay.BB, GLay.tb]; omega)]; exact hi.rk)
  generalize hs1 : ((Y.codeB n d c (Y.S d 4)).run s).val = s1 at a1 a2 hi1
  have hS4 : Y.S d 4 < Y.BB := S_lt_BB (by omega) (by omega)
  obtain ⟨t1, t2⟩ := ite_reg (Z := G.Z) (P := code Y p n j d) (Q := code Y q n j d) (s := s1)
    (lt_Z_of_BB H hS4.le) (by rw [a1]; have := one_le_two_pow_Z H; split <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega)
  have hrun : ((code Y (.ite c p q) n j d).run s).val =
      ((Prog.ite (.reg (Y.S d 4)) (code Y p n j d) (code Y q n j d)).run s1).val := by rw [← hs1]; rfl
  have hcost : ((code Y (.ite c p q) n j d).run s).cost = ((Y.codeB n d c (Y.S d 4)).run s).cost +
      ((Prog.ite (.reg (Y.S d 4)) (code Y p n j d) (code Y q n j d)).run s1).cost := by rw [← hs1]; rfl
  have hfr : GFr Y n j d s s1 := a2.gfr (fun r hr h => by
    simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h; omega) (fun _ _ h => h)
  rw [hrun, hcost]
  by_cases hc : c.eval G.E c₀ ns = true
  · have hne : s1.reg (Y.S d 4) ≠ 0 := by rw [a1, hc]; simp
    rw [ite_t hne] at t1 t2
    have hden : Gl.den G.E c₀ ns ls (.ite c p q) = Gl.den G.E c₀ ns ls p := by simp [Gl.den, hc]
    have hmc : glmc G c₀ ns ls (.ite c p q) (k0 + gs.length) =
        bmc G c + 2 * cB G.Z + glmc G c₀ ns ls p (k0 + gs.length) := by simp [glmc, hc]
    rw [hden] at hk ⊢
    rw [hmc, t1]
    simp only [hc, ↓reduceIte] at hok'
    obtain ⟨b1, b2, b3, b4, b5⟩ := hp (by omega) (by omega) (by omega) c₀ ns ls k0 gs s1 hc0 hn hj hok'.2 hvb hk hi1
    exact ⟨b1, b2, b3, hfr.trans b4, by have := one_le_cB G.Z; omega⟩
  · have hne : ¬ s1.reg (Y.S d 4) ≠ 0 := by rw [a1]; simp [hc]
    rw [ite_f hne] at t1 t2
    have hden : Gl.den G.E c₀ ns ls (.ite c p q) = Gl.den G.E c₀ ns ls q := by simp [Gl.den, hc]
    have hmc : glmc G c₀ ns ls (.ite c p q) (k0 + gs.length) =
        bmc G c + 2 * cB G.Z + glmc G c₀ ns ls q (k0 + gs.length) := by simp [glmc, hc]
    rw [hden] at hk ⊢
    rw [hmc, t1]
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hok'
    obtain ⟨b1, b2, b3, b4, b5⟩ := hq (by omega) (by omega) (by omega) c₀ ns ls k0 gs s1 hc0 hn hj hok'.2 hvb hk hi1
    exact ⟨b1, b2, b3, hfr.trans b4, by have := one_le_cB G.Z; omega⟩

end GLM

end D11G

end IBC

end LinearQuerySynthesis
