/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.ColT

/-!
# Counted generation: the cost of the column-word block

* `ColT.colC`, `colC_val`, `colC_cost_le`: the counted column-word block, `ClC.CPar.Col pq pρ pκ pW pB o`, at a cost
  of at most `colOps C · cB Z` when the parameters are at most `M` and `63 M² < 2^Z`; `colOps C` is a polynomial of
  degree four in the dimensions `k, s, L` and the grid exponent `K` (quadratic in the widths `q_Q, b_B, b_F`, linear in
  `K₁, K₂, K_h`).
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC ClC HelpT

attribute [local irreducible] Exec.cN

namespace ColT

variable (C : CPar) (pq pρ pκ pW pB o : ℕ) (tabs : ℕ → ℕ → ℤ)

set_option maxRecDepth 100000 in
theorem colT_cdA : colT.cdA [] = (63, 2) := by decide

/-- The operations of the column-word block. -/
def colOps : ℕ :=
  33309 + 5748 * C.k + 2720 * C.k * C.s + 228 * C.k * C.s * C.K + 624 * C.k * C.s * C.K * C.L +
    1592 * C.k * C.s * C.L + 208 * C.k * C.s * C.L ^ 2 + 496 * C.k * C.s ^ 2 + 416 * C.k * C.s ^ 2 * C.L +
    8317 * C.k * C.L + 228 * C.k ^ 2 + 76 * C.k ^ 2 * C.s + 208 * C.k ^ 2 * C.s * C.L + 890 * C.k ^ 2 * C.L +
    728 * C.k ^ 2 * C.L ^ 2 + 7005 * C.s + 4722 * C.s * C.K + 1574 * C.s * C.L + 3664 * C.s ^ 2 +
    1032 * C.s ^ 2 * C.K + 344 * C.s ^ 2 * C.L + 688 * C.s ^ 3 + 1220 * C.bB + 48 * C.bB ^ 2 + 292 * C.qQ +
    12 * C.qQ ^ 2 + 3136 * C.bF + 96 * C.bF ^ 2 + 20 * C.K₁ + 28 * C.K₂ + 24 * C.Kh

theorem colT_ob : colT.ob (env C pq pρ pκ pW pB o tabs) [] = colOps C := by
  simp only [colT, preP, ang1P, ang2P, recP, gate1P, gate2P, outP, preET, aET, dsET, csET, zStepT, zET, xET,
    shUT, shGT, uET, gET, mET, pET, shET, fET, fRT, eET, e2ET, codeNT, wST, sET, recET, rET, tET, mixET, eqWT,
    wPT, bPT, dsPT, csPT, zbPT, vZT, sZT, xPT, uPT, gPT, mPT, pPT, fPT, ePT, e2PT, sPT,
    SelT.cmulT, TermT.bitDotT, TermT.bitET, gateT, g1ET, sqT, sqET, pwKT, prevT, angT, angET, o3T, angStepT,
    FPT.geZG, PE.ob, TE.ob, NE.ob, NE.vb, ZE.ob, en2, en8, en9, en14, en35, en46, en45, en11, en12, en13]
  unfold colOps
  ring

/-- **The counted column-word block.** -/
def colC : Cnt (List WExp) := colT.evalC (env C pq pρ pκ pW pB o tabs) 0 []

theorem colC_val (hT : Tabs C tabs) : (colC C pq pρ pκ pW pB o tabs).val = C.Col pq pρ pκ pW pB o := by
  rw [colC, PE.evalC_val_zero, colT_eval C pq pρ pκ pW pB o tabs hT]

/-- **The cost of the counted column-word block**, when its parameters are at most `M` and `63 M² < 2^Z`. -/
theorem colC_cost_le {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB (env C pq pρ pκ pW pB o tabs) M) (hZ : 1 ≤ Z)
    (h : 63 * M ^ 2 < 2 ^ Z) : (colC C pq pρ pκ pW pB o tabs).cost ≤ colOps C * cB Z := by
  have h1 := PE.cost_le_of_cdA (E := env C pq pρ pκ pW pB o tabs) (b := 0) colT hM hE
    (tabOK C pq pρ pκ pW pB o tabs) hZ (by positivity) (by rw [colT_cdA]; exact h)
  rwa [colT_ob] at h1

end ColT

end Gen

end LinearQuerySynthesis
