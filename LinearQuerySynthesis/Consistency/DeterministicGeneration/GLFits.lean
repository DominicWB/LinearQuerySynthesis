import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Relocate
import LinearQuerySynthesis.Consistency.DeterministicGeneration.TemplateFits
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Windows
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.RegReloc
open Exec Gen SLC Refined Refined.YGen D11G.GLM

private structure LayoutFits (f : ℕ → ℕ) (Y : GLay) : Prop where
  reg : ∀ r, Y.b ≤ r → (f r).size ≤ r.size
  pn : ∀ L e c, Y.b ≤ c → fits f (Y.PN L e c)
  pt : ∀ L z c, Y.b ≤ c → fits f (Y.PT L z c)

local macro "gl_regs" h:term : tactic => `(tactic|
  repeat' first
    | assumption
    | apply And.intro
    | apply ($h).pn
    | apply ($h).pt
    | apply ($h).reg
    | apply_assumption
    | (simp only [GLay.ns,GLay.RK,GLay.S,GLay.OL,GLay.LL,GLay.WR,GLay.BB,GLay.tb] at *; omega))

variable {f : ℕ → ℕ} {Y : GLay} (h : LayoutFits f Y)
include h

private theorem expr (n j d : ℕ) (e : GlE) (r : ℕ) (hr : Y.b ≤ r) :
    fits f (Y.codeE n j d e r) := by
  cases e <;> simp only [GLay.codeE] <;> (try split) <;> gl_regs h

private theorem args (n : ℕ) (es : List NE) (i : ℕ) : fits f (Y.argsP n es i) := by
  induction es generalizing i <;> simp only [GLay.argsP] <;> gl_regs h

private theorem test (n d : ℕ) (c : GlB) (r : ℕ) (hr : Y.b ≤ r) :
    fits f (Y.codeB n d c r) := by
  induction c <;> simp only [GLay.codeB] <;>
    repeat' first | apply args h | apply And.intro | (solve | gl_regs h)

private theorem gate (n j d : ℕ) (g : GlG) : fits f (Y.codeG n j d g) := by
  cases g <;> simp only [GLay.codeG] <;>
    repeat' first | apply expr h | apply And.intro | (solve | gl_regs h)

private theorem leng (n j d : ℕ) (w : GlW) (r : ℕ) (hr : Y.b ≤ r) :
    fits f (Y.lenW n j d w r) := by
  induction w <;> simp only [GLay.lenW] <;> (try split) <;>
    repeat' first | apply test h | apply And.intro | (solve | gl_regs h)

private theorem mat (n j d A Lr Q : ℕ) (w : GlW) (hl : Y.b ≤ Lr) (hq : Y.b ≤ Q) :
    fits f (Y.matP n j d A Lr Q w) := by
  induction w <;> simp only [GLay.matP,GLay.takeP] <;> (try split) <;>
    repeat' first | apply expr h | apply test h | apply And.intro | (solve | gl_regs h)

private theorem full (n j d : ℕ) (w : GlW) (A r : ℕ) (hr : Y.b ≤ r) :
    fits f (Y.fullP n j d w A r) := by
  unfold GLay.fullP
  repeat' first | apply leng h | apply mat h | apply And.intro | (solve | gl_regs h)

private theorem red (d : ℕ) (r : GlR) : fits f (Y.redP d r) := by
  cases r <;> unfold GLay.redP <;> simp only [GLay.redStep] <;> gl_regs h

private theorem add (n j d : ℕ) (a b : GlW) (c : GlE) : fits f (Y.addCP n j d a b c) := by
  unfold GLay.addCP GLay.addP
  repeat' first | apply leng h | apply mat h | apply expr h | apply And.intro | (solve | gl_regs h)

set_option maxHeartbeats 1600000 in
private theorem program {τ : GlTy} (p : Gl τ) (n j d : ℕ) : fits f (code Y p n j d) := by
  induction p generalizing n j d <;> simp only [code,GLay.copyP,GLay.cntP,GLay.appendP,GLay.notP] <;>
    repeat' first
      | apply gate h | apply expr h | apply full h | apply test h | apply red h | apply add h
      | apply And.intro | (solve | gl_regs h)

omit h in
/-- Every register touched by the interpreter is at or above its original base.
    Moving its context into a lower caller window preserves the indexed cost bound. -/
theorem code_fit (g T b a D L lo : ℕ) (sep : lo+L ≤ b) {τ : GlTy} (p : Gl τ) (n j d : ℕ) :
    let Y := fLay g T b a D L
    fits (swapWindows lo (Y.tb 0) L) (code Y p n j d) := by
  let Y := fLay g T b a D L
  have bounds (r : ℕ) (hr : b ≤ r) : (swapWindows lo (Y.tb 0) L r).size ≤ r.size :=
    size_swap _ _ _ r (by change lo+L ≤ b+5+4*D+0; omega) (by omega)
  have pp := params_fit bounds g T b a D L le_rfl
  exact program ⟨bounds,pp.1,pp.2⟩ p n j d

end LinearQuerySynthesis.IBC.RegReloc
