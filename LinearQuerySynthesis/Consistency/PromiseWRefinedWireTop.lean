import LinearQuerySynthesis.Consistency.PromiseBaseC
import LinearQuerySynthesis.Refined.WireTop

/-! # Input promise: `Refined.WireTop` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireA

open Matrix Bin

variable (n p r : ℕ)

variable {n p r}

variable (n p r)

/--
 **The circuit of Appendix H.4 at the top, on the words of the wire oracle.** For all `n`, `p`
and `r` there is one word circuit `c` (unitary, `26 J + 106` lookups) on a register `R` that splits
as `(Fin (2^n) ⊕ Fin L) × RW` with clean workspace state `rw₀`, a history `hist y` and local fields
`loc t y` read from the register (the index, degree and output index below `2^{K₁}`), such that for
every unitary `U` and every input `U_in` satisfying `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p` (`DyC (Prm.inExp n p)`: fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`), with the words
read from `OW.oracleBitWire n p r U_in` at the addresses `addrAt` (`wordsOf`), the block of `c` on
the data register is within `2^{-(p+1)}/8 + (32 L_{26} + 4096 J) 2^{-r}` of `U`.
-/
theorem refined_wire_logical_w :
    ∃ (R RW : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Fintype RW) (_ : DecidableEq RW)
      (idxEq : R ≃ (Fin (2 ^ n) ⊕ Fin (Prm.L n p)) × RW) (rw₀ : RW)
      (c : WCirc (Fin (Prm.J n + 1) × Fin 8) (OW.KM n p r) R)
      (hist : R → ℕ → BGrid (Prm.L n p) (fieldDeg n))
      (loc : Fin (Prm.J n + 1) × Fin 8 → R → LocX (Prm.K₁ n p) (Prm.Q n p)),
      c.IsUnitary ∧ c.queries = 26 * Prm.J n + 106 ∧
      (∀ t y, (loc t y).1 < 2 ^ Prm.K₁ n p ∧ (loc t y).2.1 < 2 ^ Prm.K₁ n p ∧
        (loc t y).2.2.1 < 2 ^ Prm.K₁ n p) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        ‖(Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc)
            (idxEq.symm (Sum.inl a, rw₀)) (idxEq.symm (Sum.inl a', rw₀))) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) := by
  obtain ⟨R, RW, iR, jR, iW, jW, idxEq, rw₀, c, wd, hist, loc, h1, -, h3, h0, h4, h5⟩ :=
    levelSpecX_top n p r
  have hl : ∀ (t : Fin (Prm.J n + 1) × Fin 8) (y : R), (loc t y).1 < 2 ^ Prm.K₁ n p ∧
      (loc t y).2.1 < 2 ^ Prm.K₁ n p ∧ (loc t y).2.2.1 < 2 ^ Prm.K₁ n p :=
    fun t y => h0 t y (Nat.lt_succ_iff.1 t.1.2)
  let e := Prm.topEquiv n
  refine ⟨R, RW, iR, jR, iW, jW,
    idxEq.trans (Equiv.prodCongr (Equiv.sumCongr e (Equiv.refl _)) (Equiv.refl _)), rw₀, c, hist,
    loc, h1, h3, hl, fun U Uin hU' => ?_⟩
  have hg := PrmB.qEval_goodTop_w n p U (Prm.inQC n p Uin) hU'
  have hw : wordsOf n p r Uin hist loc = wd (PrmB.qEval n p (Prm.inQC n p Uin)) := by
    funext t y
    rw [wordsOf_eq Uin hist loc t y (hl t y), h4 _ t y (Nat.lt_succ_iff.1 t.1.2)]
  rw [hw]
  have hU : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈
      unitaryGroup (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))) ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 e
  have hb := h5 _ hU _ hg
  refine le_trans (le_trans (le_of_eq ?_) ((norm_submatrix_le _ e.symm.injective
    e.symm.injective).trans hb)) (top_err_le n p r)
  congr 1

end WireA

end Refined

end LinearQuerySynthesis
