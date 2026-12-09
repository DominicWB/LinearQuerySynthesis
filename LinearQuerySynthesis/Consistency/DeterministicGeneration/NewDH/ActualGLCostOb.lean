import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCost
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen IBC.F1bW1i

variable {G : GPar} (hN : ∀ e, G.cN e ≤ 25 * szNE e * cB G.Z) (hT : ∀ z, G.cT z ≤ 29 * szZE z * cB G.Z)

include hN hT in
/-- **A one-output gadget's generation** within `124928 · szG1 g · (G1.ob + 1) · cB Z`. -/
theorem G1.glmc_le_ob (hTab : G.E.TabOK) {c₀ b : List ℕ} (hB : Bnd c₀ b) (g : G1) (k : ℕ) :
    glmc G c₀ [] [] (G1.gl g) k ≤ 124928 * szG1 g * (G1.ob G.E b g + 1) * cB G.Z := by
  have h1 := glmc_le hN hT c₀ (G1.gl g) [] [] k
  have h2 := G1.gl_opc hTab hB k g
  have h3 := G1.gl_sz_le g
  refine h1.trans (Nat.mul_le_mul_right _ ?_)
  calc 256 * (G1.gl g).sz * Gl.opc G.E c₀ [] [] (G1.gl g) k ≤ 256 * (61 * szG1 g) * (8 * (G1.ob G.E b g + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h2
    _ = 124928 * szG1 g * (G1.ob G.E b g + 1) := by ring

include hN hT in
/-- **A word gadget's generation** within `329728 · szGC g · (GC.ob + 1) · cB Z`. -/
theorem GC.glmc_le_ob (hTab : G.E.TabOK) {c₀ b : List ℕ} (hB : Bnd c₀ b) (g : GC) (k : ℕ) :
    glmc G c₀ [] [] (GC.gl g) k ≤ 329728 * szGC g * (GC.ob G.E b g + 1) * cB G.Z := by
  have h1 := glmc_le hN hT c₀ (GC.gl g) [] [] k
  have h2 := GC.gl_opc hTab hB k g
  have h3 := GC.gl_sz_le g
  refine h1.trans (Nat.mul_le_mul_right _ ?_)
  calc 256 * (GC.gl g).sz * Gl.opc G.E c₀ [] [] (GC.gl g) k ≤ 256 * (161 * szGC g) * (8 * (GC.ob G.E b g + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h2
    _ = 329728 * szGC g * (GC.ob G.E b g + 1) := by ring

include hN hT in
/-- **The block `bc1 a g` of a template**: its generation within `329728 · szYT · (YT.ob + 1) · cB Z`. -/
theorem YT.glmc_le_bc1 (hTab : G.E.TabOK) {c₀ b : List ℕ} (hB : Bnd c₀ b) (a : AT) (g : G1) (k : ℕ) :
    glmc G c₀ [] [] (G1.gl g) k ≤ 329728 * szYT (.bc1 a g) * (YT.ob G.E b (.bc1 a g) + 1) * cB G.Z := by
  refine (G1.glmc_le_ob hN hT hTab hB g k).trans (Nat.mul_le_mul_right _ ?_)
  simp only [szYT, YT.ob]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (by omega)) (by omega)

include hN hT in
theorem YT.glmc_le_bcE (hTab : G.E.TabOK) {c₀ b : List ℕ} (hB : Bnd c₀ b) (a : AT) (g : GC) (k : ℕ) :
    glmc G c₀ [] [] (GC.gl g) k ≤ 329728 * szYT (.bcE a g) * (YT.ob G.E b (.bcE a g) + 1) * cB G.Z := by
  refine (GC.glmc_le_ob hN hT hTab hB g k).trans (Nat.mul_le_mul_right _ ?_)
  simp only [szYT, YT.ob]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)

include hN hT in
theorem YT.glmc_le_bcH (hTab : G.E.TabOK) {c₀ b : List ℕ} (hB : Bnd c₀ b) (a : AT) (g : GC) (h : NE) (k : ℕ) :
    glmc G c₀ [] [] (GC.gl g) k ≤ 329728 * szYT (.bcH a g h) * (YT.ob G.E b (.bcH a g h) + 1) * cB G.Z := by
  refine (GC.glmc_le_ob hN hT hTab hB g k).trans (Nat.mul_le_mul_right _ ?_)
  simp only [szYT, YT.ob]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)

end GLM

end D11G

end IBC

end LinearQuerySynthesis
