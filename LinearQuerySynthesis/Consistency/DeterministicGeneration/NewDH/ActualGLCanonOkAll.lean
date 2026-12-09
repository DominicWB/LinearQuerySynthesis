import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonOkG1
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonOkGC
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen IBC.F1bW1i YC

/-- **The one-output gadget programs are valid at the index width.** -/
theorem G1.gl_ok (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) :
    ∀ g : G1, g1LtV E Z c₀ g → szG1 g < 2 ^ Z → k + 16 * (g.pv E c₀ + 2) ^ 2 < 2 ^ Z →
      glOk (gparF E Z) c₀ [] [] (G1.gl g) k
  | .k0, _, _, hr => (gl_ok_small E Z c₀ k (by simp only [G1.pv] at hr; omega)).1
  | .k1, _, _, hr => (gl_ok_small E Z c₀ k (by simp only [G1.pv] at hr; omega)).2.1
  | .nt0, _, _, hr => (gl_ok_small E Z c₀ k (by simp only [G1.pv] at hr; omega)).2.2.1
  | .an01, _, _, hr => (gl_ok_small E Z c₀ k (by simp only [G1.pv] at hr; omega)).2.2.2.1
  | .anNt, _, _, hr => (gl_ok_small E Z c₀ k (by simp only [G1.pv] at hr; omega)).2.2.2.2.1
  | .mx012, _, _, hr => (gl_ok_small E Z c₀ k (by simp only [G1.pv] at hr; omega)).2.2.2.2.2.1
  | .mxNw, _, _, hr => (gl_ok_small E Z c₀ k (by simp only [G1.pv] at hr; omega)).2.2.2.2.2.2
  | .eqC B x, hg, hs, hr => by
    simp only [g1LtV] at hg; simp only [szG1] at hs; simp only [G1.pv] at hr
    have := sq_ge (B.eval E c₀ + x.eval E c₀)
    exact gl_ok_eqC E Z c₀ k B x hg.1 hg.2 (by omega) (by omega)
  | .xorR m, hg, hs, hr => by
    simp only [g1LtV] at hg; simp only [szG1] at hs; simp only [G1.pv] at hr
    exact (gl_ok_red E Z c₀ k m hg (by omega) hr).1
  | .cand m, hg, hs, hr => by
    simp only [g1LtV] at hg; simp only [szG1] at hs; simp only [G1.pv] at hr
    exact (gl_ok_red E Z c₀ k m hg (by omega) hr).2.2.2.2.1
  | .selS m, hg, hs, hr => by
    simp only [g1LtV] at hg; simp only [szG1] at hs; simp only [G1.pv] at hr
    exact (gl_ok_red E Z c₀ k m hg (by omega) hr).2.2.2.2.2
  | .fsq m rt h, hg, hs, hr => by
    simp only [g1LtV] at hg; simp only [szG1] at hs; simp only [G1.pv] at hr
    have := sq_ge (m.eval E c₀ + h.eval E c₀)
    exact gl_ok_fsq E Z c₀ k m h rt hg.1 hg.2.1 hg.2.2 (by omega) (by omega)
  | .subsF B idx m c, hg, hs, hr => by
    simp only [g1LtV] at hg; simp only [szG1] at hs; simp only [G1.pv] at hr
    exact gl_ok_subsF E Z c₀ k B idx m c hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 (by omega) hr
  | .lin c K cond, hg, hs, hr => by
    simp only [g1LtV] at hg; simp only [szG1] at hs; simp only [G1.pv] at hr
    exact gl_ok_lin E Z c₀ k c K cond hg.1 hg.2.1 hg.2.2 (by omega) hr
  | .norR m, hg, hs, hr => by
    simp only [g1LtV] at hg; simp only [szG1] at hs; simp only [G1.pv] at hr
    exact (gl_ok_red E Z c₀ k m hg (by omega) hr).2.2.2.1
  | .addsF e m c, hg, hs, hr => by
    simp only [g1LtV] at hg; simp only [szG1] at hs; simp only [G1.pv] at hr
    exact gl_ok_addsF E Z c₀ k e m c hg.1 hg.2.1 hg.2.2 (by omega) hr
  | .leC B x, hg, hs, hr => by
    simp only [g1LtV] at hg; simp only [szG1] at hs; simp only [G1.pv] at hr
    exact gl_ok_leC E Z c₀ k B x hg.1 hg.2 (by omega) hr
  | .addNor e, hg, hs, hr => by
    simp only [g1LtV] at hg; simp only [szG1] at hs; simp only [G1.pv] at hr
    exact gl_ok_addNor E Z c₀ k e hg (by omega) hr
  | .andR m, hg, hs, hr => by
    simp only [g1LtV] at hg; simp only [szG1] at hs; simp only [G1.pv] at hr
    exact (gl_ok_red E Z c₀ k m hg (by omega) hr).2.1
  | .orR m, hg, hs, hr => by
    simp only [g1LtV] at hg; simp only [szG1] at hs; simp only [G1.pv] at hr
    exact (gl_ok_red E Z c₀ k m hg (by omega) hr).2.2.1

/-- **The word gadget programs are valid at the index width.** -/
theorem GC.gl_ok (E : Env) (Z : ℕ) (c₀ : List ℕ) (k : ℕ) :
    ∀ g : GC, gcLtV E Z c₀ g → szGC g < 2 ^ Z → k + 16 * (g.pv E c₀ + 2) ^ 2 < 2 ^ Z →
      glOk (gparF E Z) c₀ [] [] (GC.gl g) k
  | .nil, _, _, hr => gl_ok_nil E Z c₀ k (by simp only [GC.pv] at hr; omega)
  | .fmul m rd, hg, hs, hr => by
    simp only [gcLtV] at hg; simp only [szGC] at hs; simp only [GC.pv] at hr
    exact gl_ok_fmul E Z c₀ k m rd hg.1 hg.2 (by omega) hr
  | .faddMul m rd, hg, hs, hr => by
    simp only [gcLtV] at hg; simp only [szGC] at hs; simp only [GC.pv] at hr
    exact gl_ok_faddMul E Z c₀ k m rd hg.1 hg.2 (by omega) hr
  | .incR B, hg, hs, hr => by
    simp only [gcLtV] at hg; simp only [szGC] at hs; simp only [GC.pv] at hr
    exact (gl_ok_incR_negR E Z c₀ k B hg (by omega) hr).1
  | .negR e, hg, hs, hr => by
    simp only [gcLtV] at hg; simp only [szGC] at hs; simp only [GC.pv] at hr
    exact (gl_ok_incR_negR E Z c₀ k e hg (by omega) hr).2
  | .sumExt B s l, hg, hs, hr => by
    simp only [gcLtV] at hg; simp only [szGC] at hs; simp only [GC.pv] at hr
    exact gl_ok_sumExt E Z c₀ k B s l hg.1 hg.2.1 hg.2.2 (by omega) hr

/-- **A one-output block of a template in `ycm`**: its gadget program is valid from the block's first free
virtual wire `|args|`, at the index width `Zs`, for every wide width `Zb`. -/
theorem YT.gl_ok_bc1 (E : Env) (Zs Zb : ℕ) (c₀ : List ℕ) (a : AT) (g : G1) (h : ytLtV E Zs Zb c₀ (.bc1 a g))
    (hs : szYT (.bc1 a g) < 2 ^ Zs) :
    glOk (gparF E Zs) c₀ [] [] (G1.gl g) (a.eval E c₀).length := by
  simp only [ytLtV] at h
  simp only [szYT] at hs
  exact G1.gl_ok E Zs c₀ _ g h.2.1 (by omega) h.2.2

/-- **A word block of a template in `ycm`.** -/
theorem YT.gl_ok_bcE (E : Env) (Zs Zb : ℕ) (c₀ : List ℕ) (a : AT) (g : GC) (h : ytLtV E Zs Zb c₀ (.bcE a g))
    (hs : szYT (.bcE a g) < 2 ^ Zs) :
    glOk (gparF E Zs) c₀ [] [] (GC.gl g) (a.eval E c₀).length := by
  simp only [ytLtV] at h
  simp only [szYT] at hs
  exact GC.gl_ok E Zs c₀ _ g h.2.1 (by omega) h.2.2

/-- **One output of a word block of a template in `ycm`.** -/
theorem YT.gl_ok_bcH (E : Env) (Zs Zb : ℕ) (c₀ : List ℕ) (a : AT) (g : GC) (i : NE)
    (h : ytLtV E Zs Zb c₀ (.bcH a g i)) (hs : szYT (.bcH a g i) < 2 ^ Zs) :
    glOk (gparF E Zs) c₀ [] [] (GC.gl g) (a.eval E c₀).length := by
  simp only [ytLtV] at h
  simp only [szYT] at hs
  exact GC.gl_ok E Zs c₀ _ g h.2.1 (by omega) h.2.2.2

end GLM

end D11G

end IBC

end LinearQuerySynthesis
