import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ab.BldNF
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11b.GadRun

/-! # The GL mirrors of the small gadgets denote the gadgets -/

set_option autoImplicit false

namespace LinearQuerySynthesis
namespace Refined
namespace YGen

open SLC Gen YC

/-- The bit pushed by `Gl.mapB`, tested against `1`, is `x.testBit q`. -/
theorem glBit_test (x q : ℕ) : Cmp.eq.test (glBit x q) 1 = x.testBit q := by
  unfold glBit Cmp.test
  cases x.testBit q <;> simp

/-- The bit pushed by `Gl.mapB` as a constant gate bit. -/
theorem glBit_cast (x q : ℕ) : ((glBit x q : ℕ) : ZMod 2) = if x.testBit q then 1 else 0 := by
  unfold glBit
  cases x.testBit q <;> simp

variable (E : Env) (c₀ : List ℕ)

theorem den_gl_k0 : Gl.den E c₀ [] [] (G1.gl .k0) = G1.eval E c₀ .k0 := rfl
theorem den_gl_k1 : Gl.den E c₀ [] [] (G1.gl .k1) = G1.eval E c₀ .k1 := rfl
theorem den_gl_nt0 : Gl.den E c₀ [] [] (G1.gl .nt0) = G1.eval E c₀ .nt0 := rfl
theorem den_gl_an01 : Gl.den E c₀ [] [] (G1.gl .an01) = G1.eval E c₀ .an01 := rfl
theorem den_gl_anNt : Gl.den E c₀ [] [] (G1.gl .anNt) = G1.eval E c₀ .anNt := rfl
theorem den_gl_mx012 : Gl.den E c₀ [] [] (G1.gl .mx012) = G1.eval E c₀ .mx012 := rfl
theorem den_gl_mxNw : Gl.den E c₀ [] [] (G1.gl .mxNw) = G1.eval E c₀ .mxNw := rfl

theorem den_gl_eqC (B x : NE) : Gl.den E c₀ [] [] (G1.gl (.eqC B x)) = G1.eval E c₀ (.eqC B x) := by
  simp only [G1.gl, Gl.den, G1.eval, eqConstL, GlW.eval, GlE.eval, GlB.eval, GlG.eval, GlR.den, NE.eval,
    List.length_range, pure_bind, List.nil_append, List.cons_append, List.getD_cons_zero,
    List.getD_cons_succ, glBit_test, notG]

theorem den_gl_xorR (k : NE) : Gl.den E c₀ [] [] (G1.gl (.xorR k)) = G1.eval E c₀ (.xorR k) := rfl
theorem den_gl_cand (m : NE) : Gl.den E c₀ [] [] (G1.gl (.cand m)) = G1.eval E c₀ (.cand m) := rfl

theorem den_gl_selS (t : NE) : Gl.den E c₀ [] [] (G1.gl (.selS t)) = G1.eval E c₀ (.selS t) := by
  simp only [G1.gl, Gl.den, G1.eval, selSum, GlW.eval, GlE.eval, GlG.eval, GlR.den, NE.eval,
    zip_range_range', List.mapM_map, Function.comp_def, List.nil_append, List.cons_append,
    List.getD_cons_zero, List.getD_cons_succ, YC.andG]

theorem den_gl_norR (m : NE) : Gl.den E c₀ [] [] (G1.gl (.norR m)) = G1.eval E c₀ (.norR m) := rfl
theorem den_gl_andR (k : NE) : Gl.den E c₀ [] [] (G1.gl (.andR k)) = G1.eval E c₀ (.andR k) := rfl
theorem den_gl_orR (k : NE) : Gl.den E c₀ [] [] (G1.gl (.orR k)) = G1.eval E c₀ (.orR k) := rfl

theorem den_gl_leC (B x : NE) : Gl.den E c₀ [] [] (G1.gl (.leC B x)) = G1.eval E c₀ (.leC B x) := by
  simp only [G1.gl, Gl.den, G1.eval, leConstL, constL, glSubL, subL, GlW.eval, GlE.eval, GlG.eval, NE.eval,
    List.length_range, pure_bind, List.nil_append, List.cons_append, List.getD_cons_zero,
    List.getD_cons_succ, glBit_cast, notG, cst0, cst1, List.replicate_one]

theorem den_gl_addNor (e : NE) : Gl.den E c₀ [] [] (G1.gl (.addNor e)) = G1.eval E c₀ (.addNor e) := rfl

theorem den_gl_nil : Gl.den E c₀ [] [] (GC.gl .nil) = GC.eval E c₀ .nil := rfl

theorem den_gl_incR (B : NE) : Gl.den E c₀ [] [] (GC.gl (.incR B)) = GC.eval E c₀ (.incR B) := by
  simp only [GC.gl, Gl.den, GC.eval, incL, zerosL, glZeros, GlW.eval, GlE.eval, GlG.eval, NE.eval,
    List.length_range, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, cst0]

theorem den_gl_negR (e : NE) : Gl.den E c₀ [] [] (GC.gl (.negR e)) = GC.eval E c₀ (.negR e) := by
  simp only [GC.gl, Gl.den, GC.eval, negL, zerosL, glZeros, glSubL, subL, GlW.eval, GlE.eval, GlG.eval,
    NE.eval, List.length_range, List.nil_append, List.cons_append, List.getD_cons_zero,
    List.getD_cons_succ, cst0, cst1]

end YGen
end Refined
end LinearQuerySynthesis
