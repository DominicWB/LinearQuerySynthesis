/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireAddr
import LinearQuerySynthesis.Refined.BinMain

/-!
# The circuit of Appendix H.4 at the top, on the words of the wire oracle

`levelSpecX_top` gives the circuit of Appendix H.4 at the top level, with the words `OW.wordW` of
the evaluator's tree at the history and local fields read from its register. This file reads those
words from the wire oracle itself.

* `addrAt`: the address of the lookup `t` at the register state `y` with mask `m`: the depth and
  kind of `t`, the local field `loc t y` and the history `hist y` (`addrW`).
* `wordsOf`: the words read from the oracle, bit `j` of the word at `(t, y)` being the oracle bit
  at the address with mask `e_j`.
* **`oracleBitWire_addrAt`**: at every address `addrAt … t y m` the oracle is the parity of `m`
  with the word `wordsOf … t y`.
* **`refined_wire_logical`**: one word circuit, unitary, with `26 J + 106` lookups, whose block on
  the data register `Fin (2^n)` is within `2^{-(p+1)}/8 + (32 L_{26} + 4096 J) 2^{-r}` of `U` for
  every unitary `U` and every dyadic input `U_in` within `2^{-800(n+p+1)}` entrywise of that target `U`, when its words are those read from
  `OW.oracleBitWire n p r U_in` at the addresses `addrAt`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireA

open Matrix Bin

variable (n p r : ℕ)

/-- **The address of a lookup**: depth and kind of the lookup `t`, the local field `loc t y` and
the history `hist y` of the register state `y`, and the mask `m`. -/
noncomputable def addrAt {R : Type} (hist : R → ℕ → BGrid (Prm.L n p) (fieldDeg n))
    (loc : Fin (Prm.J n + 1) × Fin 8 → R → LocX (Prm.K₁ n p) (Prm.Q n p))
    (t : Fin (Prm.J n + 1) × Fin 8) (y : R) (m : Fin (OW.KM n p r) → ZMod 2) :
    Fin (OW.width n p r) → ZMod 2 :=
  addrW n p r m t.1 t.2 (loc t y).1 (loc t y).2.1 (loc t y).2.2.1 (loc t y).2.2.2.1
    (loc t y).2.2.2.2 (hist y)

/-- **The words read from the wire oracle**: bit `j` of the word of the lookup `t` at the register
state `y` is the oracle bit at the address with mask `e_j`. -/
noncomputable def wordsOf (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    {R : Type} (hist : R → ℕ → BGrid (Prm.L n p) (fieldDeg n))
    (loc : Fin (Prm.J n + 1) × Fin 8 → R → LocX (Prm.K₁ n p) (Prm.Q n p)) :
    Fin (Prm.J n + 1) × Fin 8 → R → Fin (OW.KM n p r) → ZMod 2 :=
  fun t y j => OW.oracleBitWire n p r Uin (addrAt n p r hist loc t y (Pi.single j 1))

theorem dot_single {k : ℕ} (w : Fin k → ZMod 2) (j : Fin k) : dot w (Pi.single j 1) = w j := by
  unfold dot
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · simp

variable {n p r}

/-- The words read from the oracle are the words `OW.wordW` at the fields written. -/
theorem wordsOf_eq (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) {R : Type}
    (hist : R → ℕ → BGrid (Prm.L n p) (fieldDeg n))
    (loc : Fin (Prm.J n + 1) × Fin 8 → R → LocX (Prm.K₁ n p) (Prm.Q n p))
    (t : Fin (Prm.J n + 1) × Fin 8) (y : R)
    (hl : (loc t y).1 < 2 ^ Prm.K₁ n p ∧ (loc t y).2.1 < 2 ^ Prm.K₁ n p ∧
      (loc t y).2.2.1 < 2 ^ Prm.K₁ n p) :
    wordsOf n p r Uin hist loc t y =
      OW.wordW (OW.famW n p r) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.d₀ n)
        (Prm.ok n p).hd0 (Prm.s n) (PrmB.RR n p) (hist y) (loc t y).1 (loc t y).2.1
        (loc t y).2.2.1 (loc t y).2.2.2.1 (loc t y).2.2.2.2 t.2 t.1 (Prm.J n)
        (PrmB.qEval n p (Prm.inQC n p Uin)) := by
  funext j
  rw [wordsOf, addrAt, oracleBitWire_addrW (Uin := Uin) (hj := Nat.lt_succ_iff.1 t.1.2) (hx := hl.1)
      (hm := hl.2.1) (ha := hl.2.2),
    dot_single]

/-- **What the oracle returns at the address of a lookup**: the parity of the mask with the word
read from the oracle. -/
theorem oracleBitWire_addrAt (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    {R : Type} (hist : R → ℕ → BGrid (Prm.L n p) (fieldDeg n))
    (loc : Fin (Prm.J n + 1) × Fin 8 → R → LocX (Prm.K₁ n p) (Prm.Q n p))
    (t : Fin (Prm.J n + 1) × Fin 8) (y : R)
    (hl : (loc t y).1 < 2 ^ Prm.K₁ n p ∧ (loc t y).2.1 < 2 ^ Prm.K₁ n p ∧
      (loc t y).2.2.1 < 2 ^ Prm.K₁ n p) (m : Fin (OW.KM n p r) → ZMod 2) :
    OW.oracleBitWire n p r Uin (addrAt n p r hist loc t y m) =
      dot (wordsOf n p r Uin hist loc t y) m := by
  rw [wordsOf_eq Uin hist loc t y hl, addrAt,
    oracleBitWire_addrW (Uin := Uin) (hj := Nat.lt_succ_iff.1 t.1.2) (hx := hl.1)
      (hm := hl.2.1) (ha := hl.2.2)]

variable (n p r)

/-- The error of the circuit at the top: the accuracy of the tolerances and the coefficient
rotations. -/
theorem top_err_le :
    ampLip 26 * (Prm.ν n p + 32 * (1 / 2 ^ r)) +
        Prm.J n * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) + (Prm.η n p + 8 * (32 * (1 / 2 ^ r))))) ≤
      (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) := by
  have h := (Prm.ok n p).hacc
  have e : ampLip 26 * (Prm.ν n p + 32 * (1 / 2 ^ r)) +
        Prm.J n * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) + (Prm.η n p + 8 * (32 * (1 / 2 ^ r))))) =
      (ampLip 26 * Prm.ν n p + Prm.J n * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) + Prm.η n p))) +
        (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) := by ring
  rw [e]
  linarith

/-- **The circuit of Appendix H.4 at the top, on the words of the wire oracle.** For all `n`, `p`
and `r` there is one word circuit `c` (unitary, `26 J + 106` lookups) on a register `R` that splits
as `(Fin (2^n) ⊕ Fin L) × RW` with clean workspace state `rw₀`, a history `hist y` and local fields
`loc t y` read from the register (the index, degree and output index below `2^{K₁}`), such that for
every unitary `U` and every input `U_in` within `2^{-800(n+p+1)}` of `U` entrywise, with the words
read from `OW.oracleBitWire n p r U_in` at the addresses `addrAt` (`wordsOf`), the block of `c` on
the data register is within `2^{-(p+1)}/8 + (32 L_{26} + 4096 J) 2^{-r}` of `U`. -/
theorem refined_wire_logical :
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
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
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
  have hg := PrmB.qEval_goodTop n p U (Prm.inQC n p Uin) hU'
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
