import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATSpec
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.ToolV
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false

/-!
# Argument-code compiler-relation bridges

Provides the four helper lemmas connecting the two-width compile relation and `Good` invariant to the
argument-code specification in `CampW11ag/Cp/ATSpec.lean`:

* `AtIn.of_relV`: extracts `AtIn` from the two-width compile relation `RelV`;
* `CsOK.of_good`: extracts `CsOK` from `Good` and `Fit`;
* `vars_of_good`: bounds the compiled variable indices from `Good` and `∀ pr ∈ args, pr.1 < cs.t`;
* `not_ch`: non-aliasing helper for argument-code registers.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace F1bW1l

namespace ATY

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i Refined.YGen

variable {Y : Lay} {F : Fx}

/-! ## Hypotheses and inputs -/


theorem AtIn.of_relV {cs : CS} {s : St} (h : TwoW.RelV Y F cs s) : AtIn Y F cs s :=
  ⟨h.env, h.rW, h.rz0, h.rows, h.vm⟩

theorem CsOK.of_good {cs : CS} (hg : Good F cs) (hf : Fit F cs) : CsOK F cs := by
  obtain ⟨hf1, -⟩ := hf
  have h1 : (cs.nv + 1) * (F.W + 1) ≤ (cs.nv + 2) * (F.W + 1) := Nat.mul_le_mul_right _ (by omega)
  exact ⟨by have := hg.z0; omega, fun l hl w hw => by have := hg.below l hl w hw; omega, by omega⟩

/-- Every argument variable is compiled (`Good`): its register is below `nv`. -/
theorem vars_of_good {cs : CS} (hg : Good F cs) {args : List (ℕ × ℕ)} (h : ∀ pr ∈ args, pr.1 < cs.t) :
    ∀ pr ∈ args, cs.vm pr.1 < cs.nv :=
  fun pr hpr => hg.vm _ (h pr hpr)

/-! ## The compile relation survives the node -/

theorem not_ch {rp L d j : ℕ} (h : ¬ (j = rp ∨ ¬ (j < Y.CB + L ∨ (Y.SB ≤ j ∧ j < Y.SB + 4 * d)))) :
    j ≠ rp ∧ (j < Y.CB + L ∨ (Y.SB ≤ j ∧ j < Y.SB + 4 * d)) :=
  ⟨fun e => h (Or.inl e), Classical.byContradiction fun hp => h (Or.inr hp)⟩


end ATY

end F1bW1l

end IBC

end LinearQuerySynthesis
