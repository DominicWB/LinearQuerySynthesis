import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ab.GLEqA
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs

/-!
# The GL mirrors of the remaining gadgets, and all 26

For `Gl` (`CampW11w.GLDefs`): `Gl.den E c₀ [] [] (G1.gl g) = G1.eval E c₀ g` for `fsq, subsF, lin,
addsF` and `Gl.den E c₀ [] [] (GC.gl g) = GC.eval E c₀ g` for `fmul, faddMul, sumExt`; with
`CampW11ab.GLEqA`, **`G1.den_gl`** (all 20 constructors of `G1`) and **`GC.den_gl`** (all 6 of `GC`).
The schoolbook product is proved once for `glFmul` with any operand templates (`den_glFmul`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis
namespace Refined
namespace YGen

open SLC Gen YC

variable (E : Env) (c₀ : List ℕ)

theorem den_gl_fsq (m : NE) (rt : ZE) (h : NE) :
    Gl.den E c₀ [] [] (G1.gl (.fsq m rt h)) = G1.eval E c₀ (.fsq m rt h) := by
  simp only [G1.gl, Gl.den, G1.eval, fsqL, GlW.eval, GlE.eval, GlB.eval, GlR.den, NE.eval, List.map_cons,
    List.map_nil, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, List.map_id',
    List.map_id]

theorem den_gl_subsF (B idx k : NE) (c : ZE) :
    Gl.den E c₀ [] [] (G1.gl (.subsF B idx k c)) = G1.eval E c₀ (.subsF B idx k c) := by
  simp only [G1.gl, Gl.den, G1.eval, subsL, List.foldlM_map, glSubL, subL, cntF, GlB.cnt, GlB.eval,
    GlW.eval, GlE.eval, GlG.eval, NE.eval, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    List.getD_cons_zero, List.getD_cons_succ, cst1]

theorem den_gl_lin (c : ZE) (K : NE) (cond : ZE) :
    Gl.den E c₀ [] [] (G1.gl (.lin c K cond)) = G1.eval E c₀ (.lin c K cond) := by
  simp only [G1.gl, Gl.den, G1.eval, linL, GlW.eval, GlE.eval, GlB.eval, GlG.eval, GlR.den, NE.eval,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.getD_cons_zero,
    List.getD_cons_succ, List.map_id', List.append_nil, decide_eq_true_eq, notG]

theorem den_gl_addsF (e k : NE) (c : ZE) :
    Gl.den E c₀ [] [] (G1.gl (.addsF e k c)) = G1.eval E c₀ (.addsF e k c) := by
  simp only [G1.gl, Gl.den, G1.eval, addsL, List.foldlM_map, glAddL, addL, glNorL, norL, cntF, GlB.cnt,
    GlB.eval, GlW.eval, GlE.eval, GlG.eval, GlR.den, NE.eval, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.getD_cons_zero, List.getD_cons_succ, cst0, notG]

/--
 **the schoolbook product program denotes `fmulL`**, for any operand templates `oa`, `ob` that read
`a (w / m)`, `b (w % m)` at the context `[m, w]`.
-/
theorem den_glFmul (m : ℕ) (oa ob : NE → NE) (rd : ZE) (a b : ℕ → ℕ)
    (ha : ∀ w, (oa (.div (.lv 1) (.lv 0))).eval E [m, w] = a (w / m))
    (hb : ∀ w, (ob (.mod (.lv 1) (.lv 0))).eval E [m, w] = b (w % m)) :
    Gl.den E c₀ [m] [] (glFmul oa ob rd) = fmulL m (fun d h => rd.eval E (c₀ ++ [d, h])) a b := by
  simp only [glFmul, Gl.den, fmulL, GlW.eval, GlE.eval, GlG.eval, GlB.eval, GlR.den, NE.eval, Cmp.test,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.getD_cons_zero,
    List.getD_cons_succ, ha, hb, YC.andG, Bool.decide_and]

theorem den_gl_fmul (m : NE) (rd : ZE) :
    Gl.den E c₀ [] [] (GC.gl (.fmul m rd)) = GC.eval E c₀ (.fmul m rd) := by
  simp only [GC.gl, Gl.den, GC.eval, List.nil_append]
  exact den_glFmul E c₀ _ _ _ rd _ _ (fun w => rfl) (fun w => rfl)

theorem den_gl_faddMul (m : NE) (rd : ZE) :
    Gl.den E c₀ [] [] (GC.gl (.faddMul m rd)) = GC.eval E c₀ (.faddMul m rd) := by
  simp only [GC.gl, Gl.den, GC.eval, faddMulL, List.nil_append]
  rw [den_glFmul E c₀ _ _ _ rd (m.eval E c₀ + ·) (2 * m.eval E c₀ + ·) (fun w => rfl) (fun w => rfl)]
  simp only [GlE.eval, GlG.eval, NE.eval, List.nil_append, List.cons_append, List.getD_cons_zero,
    List.getD_cons_succ, YC.xorG, id]

theorem den_gl_sumExt (B s l : NE) :
    Gl.den E c₀ [] [] (GC.gl (.sumExt B s l)) = GC.eval E c₀ (.sumExt B s l) := by
  simp only [GC.gl, Gl.den, GC.eval, sumExtL, List.foldlM_map, List.length_range', GlW.eval, GlE.eval,
    GlG.eval, NE.eval, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, cst0]

/-- **Gadget denotation (`G1.den_gl`)**: every one-output gadget call's `Gl` program denotes `G1.eval`. -/
theorem G1.den_gl : ∀ g : G1, Gl.den E c₀ [] [] (G1.gl g) = G1.eval E c₀ g
  | .k0 => den_gl_k0 E c₀
  | .k1 => den_gl_k1 E c₀
  | .nt0 => den_gl_nt0 E c₀
  | .an01 => den_gl_an01 E c₀
  | .anNt => den_gl_anNt E c₀
  | .mx012 => den_gl_mx012 E c₀
  | .mxNw => den_gl_mxNw E c₀
  | .eqC B x => den_gl_eqC E c₀ B x
  | .xorR k => den_gl_xorR E c₀ k
  | .cand m => den_gl_cand E c₀ m
  | .selS t => den_gl_selS E c₀ t
  | .fsq m rt h => den_gl_fsq E c₀ m rt h
  | .subsF B idx k c => den_gl_subsF E c₀ B idx k c
  | .lin c K cond => den_gl_lin E c₀ c K cond
  | .norR m => den_gl_norR E c₀ m
  | .addsF e k c => den_gl_addsF E c₀ e k c
  | .leC B x => den_gl_leC E c₀ B x
  | .addNor e => den_gl_addNor E c₀ e
  | .andR k => den_gl_andR E c₀ k
  | .orR k => den_gl_orR E c₀ k

/--  **every word gadget call's GL program denotes the gadget.** -/
theorem GC.den_gl : ∀ g : GC, Gl.den E c₀ [] [] (GC.gl g) = GC.eval E c₀ g
  | .nil => den_gl_nil E c₀
  | .fmul m rd => den_gl_fmul E c₀ m rd
  | .faddMul m rd => den_gl_faddMul E c₀ m rd
  | .incR B => den_gl_incR E c₀ B
  | .negR e => den_gl_negR E c₀ e
  | .sumExt B s l => den_gl_sumExt E c₀ B s l

end YGen
end Refined
end LinearQuerySynthesis
