/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.FqT

/-!
# Counted generation: the cost of the Fourier-label decoder

* `FqT.decC`, `decC_val`, `decC_cost_le`: the counted decoder of the row records, `FqC.QPar.Dec pz o`, at a cost of
  at most `fqOps R · cB Z` when the parameters are at most `M` and `13 M³ < 2^Z`; `fqOps R` is
  `1752 + 839 L + 85 L² + 584 L n_R + 85 L² n_R + 17 L s n_R + 102 L s + 635 s + 17 s²` (`n_R` the words of a round).
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC FqC

attribute [local irreducible] Exec.cN

namespace FqT

variable (R : QPar) (pz o : ℕ) (tabs : ℕ → ℕ → ℤ)

theorem decT_cdA : decT.cdA [] = (13, 3) := by decide

/-- The operations of the decoder. -/
def fqOps : ℕ :=
  1752 + 839 * R.L + 85 * R.L ^ 2 + 584 * R.L * R.nR + 85 * R.L ^ 2 * R.nR + 17 * R.L * R.nR * R.s +
    102 * R.L * R.s + 635 * R.s + 17 * R.s ^ 2

theorem decT_ob : decT.ob (env R pz o tabs) [] = fqOps R := by
  simp only [decT, qET, segET, rndET, finET, candET, diffET, newtET, eqWT, modPT, modMT, rbT, sbT,
    eWT, pWT, negPowZ, hPT, cdT, nfWT, sgnET, SelT.divT, FPT.geZG, PE.ob, TE.ob, NE.ob, NE.vb, ZE.ob,
    en2, en1, en16, List.getD_cons_zero, List.nil_append]
  rw [min_eq_right (by qomega)]
  unfold fqOps
  ring

theorem tabOK : (env R pz o tabs).TabOK := fun _ _ => le_rfl

/-- **The counted decoder.** -/
def decC : Cnt (List WExp) := decT.evalC (env R pz o tabs) 0 []

theorem decC_val (hT : Tabs R tabs) : (decC R pz o tabs).val = R.Dec pz o := by
  rw [decC, PE.evalC_val_zero, decT_eval R pz o tabs hT]

/-- **The cost of the counted decoder**, when its parameters are at most `M` and `13 M³ < 2^Z`. -/
theorem decC_cost_le {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB (env R pz o tabs) M) (hZ : 1 ≤ Z)
    (h : 13 * M ^ 3 < 2 ^ Z) : (decC R pz o tabs).cost ≤ fqOps R * cB Z := by
  have h1 := PE.cost_le_of_cdA (E := env R pz o tabs) (b := 0) decT hM hE (tabOK R pz o tabs) hZ
    (by positivity) (by rw [decT_cdA]; exact h)
  rwa [decT_ob] at h1

end FqT

end Gen

end LinearQuerySynthesis
