import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ab.GLEqB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.YMono
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11b.GadRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonOkAll
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic F1bW1i

def oneWord (g : G1) : Gl .l := .bw (G1.gl g) (.pl (.rep (.lit 1) (.num (.lv 0))))
def pickWord (g : GC) (h : NE) : Gl .l := .bl (GC.gl g) (.imp h (.pl (.rep (.lit 1) (.get 0 (.lv 0)))))

theorem one_den (E : Env) (ctx : List ℕ) (g : G1) (k : ℕ) :
    (Gl.den E ctx [] [] (oneWord g)).run k=(((g.eval E ctx).run k).1,[((g.eval E ctx).run k).2]) := by
  simp [oneWord,Gl.den,YGen.G1.den_gl,GlW.eval,GlE.eval,NE.eval]
theorem pick_den (E : Env) (ctx : List ℕ) (g : GC) (h : NE) (k : ℕ) :
    (Gl.den E ctx [] [] (pickWord g h)).run k=(((g.eval E ctx).run k).1,[((g.eval E ctx).run k).2.getD (h.eval E ctx) 0]) := by
  simp [pickWord,Gl.den,YGen.GC.den_gl,GlW.eval,GlE.eval,NE.eval]

theorem one_size (a : AT) (g : G1) : (oneWord g).sz≤161*szYT (.bc1 a g) := by
  have bound:=G1.gl_sz_le g
  simp [oneWord,Gl.sz,GlW.sz,GlE.sz,szNE,szYT];omega
theorem pick_size (a : AT) (g : GC) (h : NE) : (pickWord g h).sz≤161*szYT (.bcH a g h) := by
  have bound:=GC.gl_sz_le g
  simp [pickWord,Gl.sz,GlW.sz,GlE.sz,szNE,szYT];omega

theorem bumped_unit (Z : ℕ) : cB (Z+16)≤1089*cB Z := by
  unfold cB; nlinarith [Nat.zero_le (Z*Z)]

theorem one_ok {E : Env} {Z Zb : ℕ} {ctx : List ℕ} (a : AT) (g : G1)
    (hlt : ytLtV E Z Zb ctx (.bc1 a g)) (sz : szYT (.bc1 a g)<2^Z)
    (val : ((g.eval E ctx).run (a.eval E ctx).length).2<2^Z) :
    glOk (gparF E (Z+16)) ctx [] [] (oneWord g) (a.eval E ctx).length := by
  let k := (a.eval E ctx).length
  have up : 2^Z≤2^(Z+16) := Nat.pow_le_pow_right (by decide) (by omega)
  have bits : 4<2^(Z+16) := (show 4<2^16 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have gok:=YT.gl_ok_bc1 E (Z+16) Zb ctx a g (W11ag.ytLtV_mono (by omega) le_rfl ctx _ hlt) (sz.trans_le up)
  refine ⟨gok,?_⟩
  simp [glOk,wOk,eOk,gparF,YGen.G1.den_gl,NE.Lt,GlW.eval,GlE.eval,NE.eval,szNE];omega

theorem pick_ok {E : Env} {Z Zb : ℕ} {ctx : List ℕ} (a : AT) (g : GC) (h : NE)
    (hlt : ytLtV E Z Zb ctx (.bcH a g h)) (sz : szYT (.bcH a g h)<2^Z) :
    glOk (gparF E (Z+16)) ctx [] [] (pickWord g h) (a.eval E ctx).length := by
  have up : 2^Z≤2^(Z+16) := Nat.pow_le_pow_right (by decide) (by omega)
  have bits : 4<2^(Z+16) := (show 4<2^16 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h' := W11ag.ytLtV_mono (show Z≤Z+16 by omega) le_rfl ctx _ hlt
  have gok:=YT.gl_ok_bcH E (Z+16) Zb ctx a g h h' (sz.trans_le up)
  have sel : h.Lt E ctx (Z+16) := h'.2.2.1
  have val := NE.lt_root sel
  have hs : szNE h<2^(Z+16) := by simp only [szYT] at sz;omega
  refine ⟨gok,⟨sel,hs⟩,?_⟩
  simp [glOk,wOk,eOk,gparF,NE.Lt,GlW.eval,GlE.eval,NE.eval,szNE];omega

end LinearQuerySynthesis.IBC.D11G.GLM
