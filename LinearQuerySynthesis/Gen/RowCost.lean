/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.RowT

/-!
# Counted generation: the cost of the row-word block

* `RowT.rowC`, `rowC_val`, `rowC_cost_le`: the counted row-word block, `RwC.RPar.Row pq pm pu pok o`, at a cost of at
  most `rowOps R · cB Z` when the parameters are at most `M` and `63 M < 2^Z`; `rowOps R` is a quadratic polynomial in
  the dimensions `k, s, L` and the widths `q_Q, b_F` (linear in `K₁, K₂, K_h`).
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC RwC HelpT

attribute [local irreducible] Exec.cN

namespace RowT

variable (R : RPar) (pq pm pu pok o : ℕ) (tabs : ℕ → ℕ → ℤ)

theorem rowT_cdA : rowT.cdA [] = (63, 1) := by decide

/-- The operations of the row-word block. -/
def rowOps : ℕ :=
  13930 + 2474 * R.L + 481 * R.L * R.k + 496 * R.L * R.s + 295 * R.L ^ 2 + 2026 * R.k + 404 * R.k * R.s +
    196 * R.k ^ 2 + 2104 * R.s + 208 * R.s ^ 2 + 284 * R.qQ + 12 * R.qQ ^ 2 + 3136 * R.bF + 96 * R.bF ^ 2 +
    12 * R.K₁ + 32 * R.K₂ + 24 * R.Kh

theorem rowT_ob : rowT.ob (env R pq pm pu pok o tabs) [] = rowOps R := by
  simp only [rowT, preP, gate1P, gate2P, parP, preET, aET, bET, cET, dET, parET, selET, FgET, FbET, dvT, pCcT,
    pFlT, pEsT, pDsT, eqWT, TermT.bitDotT, TermT.bitET, gateT, g1ET, sqT, sqET, pwKT, prevT, angT, angET, o3T,
    angStepT, SelT.divT, FPT.geZG, PE.ob, TE.ob, NE.ob, NE.vb, ZE.ob, en2, en3, en4, en9, en15, en20, en8, en6,
    en7]
  unfold rowOps
  ring

/-- **The counted row-word block.** -/
def rowC : Cnt (List WExp) := rowT.evalC (env R pq pm pu pok o tabs) 0 []

theorem rowC_val (hT : Tabs R tabs) : (rowC R pq pm pu pok o tabs).val = R.Row pq pm pu pok o := by
  rw [rowC, PE.evalC_val_zero, rowT_eval R pq pm pu pok o tabs hT]

/-- **The cost of the counted row-word block**, when its parameters are at most `M` and `63 M < 2^Z`. -/
theorem rowC_cost_le {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB (env R pq pm pu pok o tabs) M) (hZ : 1 ≤ Z)
    (h : 63 * M < 2 ^ Z) : (rowC R pq pm pu pok o tabs).cost ≤ rowOps R * cB Z := by
  have h1 := PE.cost_le_of_cdA (E := env R pq pm pu pok o tabs) (b := 0) rowT hM hE
    (tabOK R pq pm pu pok o tabs) hZ (by positivity) (by rw [rowT_cdA]; simpa [bd] using h)
  rwa [rowT_ob] at h1

end RowT

end Gen

end LinearQuerySynthesis
