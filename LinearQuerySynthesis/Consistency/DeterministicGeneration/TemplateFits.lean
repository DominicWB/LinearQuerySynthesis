import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ad.ParamD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Relocate
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Windows
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1aD.Code

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.RegReloc
open F1aD F1aD.TmplM Exec Gen SLC Refined Refined.YGen D11G.GLM

section
variable {f : ℕ → ℕ} {floor : ℕ}
variable (H : ∀ r, floor ≤ r → (f r).size ≤ r.size)
include H

private theorem ne_fits (g T L c : ℕ) (hc : floor ≤ c) (e : NE) (d : ℕ) (hd : floor ≤ d) :
    fits f (neP g T L c e d) := by
  induction e generalizing d <;>
    simp only [neP, bin, rd, minP, iteP, ldI] <;>
    (try split) <;> simp only [fits, insFits, argFits, dstFits, and_true, true_and] <;>
    repeat' first | apply And.intro | apply_assumption | omega

private theorem ze_fits (g T L c : ℕ) (hc : floor ≤ c) (e : ZE) (d : ℕ) (hd : floor ≤ d) :
    fits f (zeP g T L c e d) := by
  induction e generalizing d <;>
    simp only [zeP, bin, rd, iteP, ldI] <;>
    (try split) <;> (try simp only [fits, insFits, argFits, dstFits, and_true]) <;>
    repeat' first | apply And.intro | apply ne_fits H | apply_assumption | omega

theorem params_fit (g T b a D L0 : ℕ) (hb : floor ≤ b) :
    (∀ L e c, floor ≤ c → fits f ((fLay g T b a D L0).PN L e c)) ∧
    (∀ L z c, floor ≤ c → fits f ((fLay g T b a D L0).PT L z c)) := by
  constructor
  · intro L e c hc
    exact ne_fits H g T L c hc e _ (by omega)
  · intro L z c hc
    change fits f (testP g T L c z (b+22+21*D+L0))
    simp only [testP, fits, insFits, dstFits, argFits, and_true]
    exact ⟨ze_fits H _ _ _ _ hc _ _ (by omega), H _ (by omega), H _ (by omega)⟩
end
end LinearQuerySynthesis.IBC.RegReloc
