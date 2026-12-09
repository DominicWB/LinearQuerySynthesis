import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMExpr
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

/-!
# Tests and gates

* `argsP_spec`, `codeB_spec`: the tests (comparison, table test at `c₀ ++ args`, `and` short-circuit);
* `gm_spec`: the gate macro on the store in the form of the run invariant `GInv`;
* `codeG_spec`: one gate template.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen RandomSubcubic

variable {Y : GLay} {G : GPar}

theorem ctxAt_append {s : St} {c : ℕ} {a b : List ℕ} (ha : CtxAt s c a) (hb : CtxAt s (c + a.length) b) :
    CtxAt s c (a ++ b) := by
  intro i hi
  rw [List.length_append] at hi
  rcases Nat.lt_or_ge i a.length with h | h
  · rw [List.getD_append _ _ _ _ h]; exact ha i h
  · have := hb (i - a.length) (by omega)
    rw [show c + a.length + (i - a.length) = c + i by omega] at this
    rw [this, List.getD_append_right _ _ _ _ h]

/-- **The arguments of a table test**: `es.map eval` from `tb (L0 + i)`. -/
theorem argsP_spec (H : GHyp Y G) {n : ℕ} {c₀ ns : List ℕ} {ls : List (List ℕ)} (hn : ns.length = n)
    (hnD : n ≤ Y.D) (hjD : ls.length ≤ Y.D) (hc0 : c₀.length = Y.L0) :
    ∀ (es : List NE) (i : ℕ) (s : St), GCtx Y G c₀ ns ls s → (∀ e ∈ es, G.okN e ns) → i + es.length ≤ Y.D →
      CtxAt ((Y.argsP n es i).run s).val (Y.tb (Y.L0 + i)) (es.map fun e => e.eval G.E ns) ∧
      Only (fun x => (Y.tb (Y.L0 + i) ≤ x ∧ x < Y.tb (Y.L0 + i + es.length)) ∨ Y.BB ≤ x) (fun _ => False) s
        ((Y.argsP n es i).run s).val ∧
      ((Y.argsP n es i).run s).cost ≤ (es.map fun e => G.cN e + 4 * cB G.Z).sum
  | [], i, s, _, _, _ => ⟨fun t ht => by simp at ht, Only.refl _ _ s, by simp [GLay.argsP]⟩
  | e :: es, i, s, hc, hok, hD => by
    have hnc : Y.ns 0 + n ≤ Y.BB := by simp only [GLay.ns, GLay.BB]; omega
    have htb : Y.tb (Y.L0 + i) < Y.BB := tb_lt_BB (by simp at hD; omega)
    obtain ⟨a1, a2, a3, a4⟩ := callN_spec H hn hnc (hok e (by simp)) hc.env hc.nsC htb
    set s1 := ((Y.callN n e (Y.ns 0) (Y.tb (Y.L0 + i))).run s).val with hs1
    have hc1 : GCtx Y G c₀ ns ls s1 := hc.of_only a3 H.ga hc0
      (fun r hr h => by
        simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h
        simp at hD; omega)
      (fun _ _ h => h)
    obtain ⟨b1, b2, b3⟩ := argsP_spec H hn hnD hjD hc0 es (i + 1) s1 hc1 (fun e' he' => hok e' (by simp [he']))
      (by simp at hD; omega)
    have hrun : ((Y.argsP n (e :: es) i).run s).val = ((Y.argsP n es (i + 1)).run s1).val := by
      rfl
    have hcost : ((Y.argsP n (e :: es) i).run s).cost =
        ((Y.callN n e (Y.ns 0) (Y.tb (Y.L0 + i))).run s).cost + ((Y.argsP n es (i + 1)).run s1).cost := by
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hrun]
      intro t ht
      simp only [List.map_cons, List.length_cons] at ht
      rcases t with _ | t
      · rw [b2.1 _ (by simp only [GLay.tb] at *; omega), Nat.add_zero, a1]; rfl
      · have := b1 t (by simpa using ht)
        rw [show Y.tb (Y.L0 + i) + (t + 1) = Y.tb (Y.L0 + (i + 1)) + t by simp only [GLay.tb]; omega, this]
        simp
    · rw [hrun]
      refine (a3.trans b2).mono (fun x hx => ?_) (fun _ h => by tauto)
      simp only [GLay.tb, List.length_cons] at hx ⊢
      omega
    · rw [hcost]; simp only [List.map_cons, List.sum_cons]; omega

/-- **A test** into `S d 4` (`1` if it holds, `0` otherwise). -/
theorem codeB_spec (H : GHyp Y G) {n d : ℕ} {c₀ ns : List ℕ} {ls : List (List ℕ)} (hn : ns.length = n)
    (hnD : n ≤ Y.D) (hjD : ls.length ≤ Y.D) (hdD : d ≤ Y.D) (hc0 : c₀.length = Y.L0) :
    ∀ (c : GlB) (s : St), GCtx Y G c₀ ns ls s → c.sz ≤ Y.D → bOk G c₀ ns c →
      ((Y.codeB n d c (Y.S d 4)).run s).val.reg (Y.S d 4) = (if c.eval G.E c₀ ns then 1 else 0) ∧
      Only (fun x => x = Y.S d 2 ∨ x = Y.S d 3 ∨ x = Y.S d 4 ∨ (Y.tb Y.L0 ≤ x ∧ x < Y.tb (Y.L0 + Y.D)) ∨
        Y.BB ≤ x) (fun _ => False) s ((Y.codeB n d c (Y.S d 4)).run s).val ∧
      ((Y.codeB n d c (Y.S d 4)).run s).cost ≤ bmc G c
  | .cmp o x y, s, hc, _, hok => by
    have hnc : Y.ns 0 + n ≤ Y.BB := by simp only [GLay.ns, GLay.BB]; omega
    have hS2 : Y.S d 2 < Y.BB := S_lt_BB hdD (by omega)
    have hS3 : Y.S d 3 < Y.BB := S_lt_BB hdD (by omega)
    have hS4 : Y.S d 4 < Y.BB := S_lt_BB hdD (by omega)
    obtain ⟨a1, a2, a3, a4⟩ := callN_spec H hn hnc hok.1 hc.env hc.nsC hS2
    set s1 := ((Y.callN n x (Y.ns 0) (Y.S d 2)).run s).val with hs1
    have hc1 : GCtx Y G c₀ ns ls s1 := hc.of_only a3 H.ga hc0
      (fun r hr h => by
        simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h; omega)
      (fun _ _ h => h)
    obtain ⟨b1, b2, b3, b4⟩ := callN_spec H hn hnc hok.2 hc1.env hc1.nsC hS3
    set s2 := ((Y.callN n y (Y.ns 0) (Y.S d 3)).run s1).val with hs2
    have b1' : s2.reg (Y.S d 2) = (x.eval G.E ns : ℤ) := by
      rw [b3.1 _ (by simp only [GLay.S, GLay.BB]; omega)]; exact a1
    have hv : Op.app (cmpOp o) (x.eval G.E ns : ℤ) (y.eval G.E ns : ℤ) =
        if (GlB.cmp o x y).eval G.E c₀ ns then 1 else 0 := by
      cases o <;> simp [Op.app, cmpOp, GlB.eval, Cmp.test]
    have hrun : ((Y.codeB n d (.cmp o x y) (Y.S d 4)).run s).val =
        s2.setReg (Y.S d 4) (Op.app (cmpOp o) (x.eval G.E ns : ℤ) (y.eval G.E ns : ℤ)) := by
      simp only [GLay.codeB, run_seq_val, opr_run]; rw [← hs1, ← hs2, b1', b1]
    have hcost : ((Y.codeB n d (.cmp o x y) (Y.S d 4)).run s).cost =
        ((Y.callN n x (Y.ns 0) (Y.S d 2)).run s).cost + (((Y.callN n y (Y.ns 0) (Y.S d 3)).run s1).cost +
          ((opr (cmpOp o) (Y.S d 4) (Y.S d 2) (Y.S d 3)).run s2).cost) := by
      rfl
    have c3 : ((opr (cmpOp o) (Y.S d 4) (Y.S d 2) (Y.S d 3)).run s2).cost ≤ 4 * cB G.Z :=
      opr_cost_le (lt_Z_of_BB H hS4.le) (lt_Z_of_BB H hS2.le) (lt_Z_of_BB H hS3.le)
        (by rw [b1']; simpa using a2) (by rw [b1]; simpa using b2)
        (by rw [b1', b1, hv]; have := one_le_two_pow_Z H; split <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega)
    refine ⟨by rw [hrun, sR_self, hv], ?_, ?_⟩
    · rw [hrun]
      refine ((a3.trans b3).trans (Only.setReg s2 _ _)).mono (fun r hr => ?_) (fun _ h => by tauto)
      rcases hr with ((h | h) | (h | h)) | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inl h))
    · rw [hcost]; simp only [bmc]; omega
  | .tab z es, s, hc, hsz, hok => by
    have hes : es.length ≤ Y.D := by simp only [GlB.sz] at hsz; omega
    obtain ⟨a1, a2, a3⟩ := argsP_spec H hn hnD hjD hc0 es 0 s hc hok.1 (by omega)
    set s1 := ((Y.argsP n es 0).run s).val with hs1
    have hc1 : GCtx Y G c₀ ns ls s1 := hc.of_only a2 H.ga hc0
      (fun r hr h => by
        simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h; omega)
      (fun _ _ h => h)
    have hctx : CtxAt s1 (Y.tb 0) (c₀ ++ es.map fun e => e.eval G.E ns) := by
      refine ctxAt_append hc1.c0 ?_
      rw [hc0, show Y.tb 0 + Y.L0 = Y.tb (Y.L0 + 0) by simp only [GLay.tb]; omega]
      exact a1
    have hS4 : Y.S d 4 < Y.BB := S_lt_BB hdD (by omega)
    obtain ⟨b1, b2, b3⟩ := callT_spec H (L := Y.L0 + es.length) (by simp [hc0])
      (by simp only [GLay.tb, GLay.BB]; omega) hok.2 hc1.env hctx hS4
    have hrun : ((Y.codeB n d (.tab z es) (Y.S d 4)).run s).val =
        ((Y.callT (Y.L0 + es.length) z (Y.tb 0) (Y.S d 4)).run s1).val := by
      rfl
    have hcost : ((Y.codeB n d (.tab z es) (Y.S d 4)).run s).cost =
        ((Y.argsP n es 0).run s).cost + ((Y.callT (Y.L0 + es.length) z (Y.tb 0) (Y.S d 4)).run s1).cost := by
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hrun, b1]; simp only [GlB.eval]
      split <;> simp_all
    · rw [hrun]
      refine (a2.trans b2).mono (fun r hr => ?_) (fun _ h => by tauto)
      simp only [GLay.tb, GLay.S, GLay.BB] at hr ⊢
      omega
    · rw [hcost]; simp only [bmc]; omega
  | .and a c, s, hc, hsz, hok => by
    have hs1 : a.sz ≤ Y.D := by simp only [GlB.sz] at hsz; omega
    have hs2 : c.sz ≤ Y.D := by simp only [GlB.sz] at hsz; omega
    obtain ⟨a1, a2, a3⟩ := codeB_spec H hn hnD hjD hdD hc0 a s hc hs1 hok.1
    set s1 := ((Y.codeB n d a (Y.S d 4)).run s).val with hs1d
    have hc1 : GCtx Y G c₀ ns ls s1 := hc.of_only a2 H.ga hc0
      (fun r hr h => by
        simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hr h; omega)
      (fun _ _ h => h)
    have hS4 : Y.S d 4 < Y.BB := S_lt_BB hdD (by omega)
    obtain ⟨t1, t2⟩ := ite_reg (Z := G.Z) (P := Y.codeB n d c (Y.S d 4)) (Q := .skip) (s := s1)
      (lt_Z_of_BB H hS4.le) (by rw [a1]; have := one_le_two_pow_Z H; split <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega)
    have hrun : ((Y.codeB n d (.and a c) (Y.S d 4)).run s).val =
        ((Prog.ite (.reg (Y.S d 4)) (Y.codeB n d c (Y.S d 4)) .skip).run s1).val := by
      rfl
    have hcost : ((Y.codeB n d (.and a c) (Y.S d 4)).run s).cost =
        ((Y.codeB n d a (Y.S d 4)).run s).cost + ((Prog.ite (.reg (Y.S d 4)) (Y.codeB n d c (Y.S d 4)) .skip).run s1).cost := by
      rfl
    by_cases ha : a.eval G.E c₀ ns = true
    · have hne : s1.reg (Y.S d 4) ≠ 0 := by rw [a1, ha]; simp
      rw [ite_t hne] at t1 t2
      obtain ⟨b1, b2, b3⟩ := codeB_spec H hn hnD hjD hdD hc0 c s1 hc1 hs2 hok.2
      refine ⟨by rw [hrun, t1, b1]; simp [GlB.eval, ha], ?_, ?_⟩
      · rw [hrun, t1]; exact (a2.trans b2).mono (fun r hr => by tauto) (fun _ h => by tauto)
      · rw [hcost]; simp only [bmc]; have := one_le_cB G.Z; omega
    · have hne : ¬ s1.reg (Y.S d 4) ≠ 0 := by rw [a1]; simp [ha]
      rw [ite_f hne] at t1 t2
      refine ⟨by rw [hrun, t1]; simp only [run_skip, val_pure]; rw [a1]; simp [GlB.eval, ha], ?_, ?_⟩
      · rw [hrun, t1]; simp only [run_skip, val_pure]; exact a2
      · rw [hcost]; simp only [run_skip, cost_pure] at t2; simp only [bmc]; have := one_le_cB G.Z; omega

end GLM

end D11G

end IBC

end LinearQuerySynthesis
