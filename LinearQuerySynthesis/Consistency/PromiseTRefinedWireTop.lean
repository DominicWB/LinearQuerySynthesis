import LinearQuerySynthesis.Consistency.PromiseWRefinedWireTop

/-!
# Manuscript input-promise endpoints (`Refined.WireTop`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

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

/-- `Refined.WireA.refined_wire_logical` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_wire_logical_w`. -/
theorem refined_wire_logical_tau :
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
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        ‖(Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc)
            (idxEq.symm (Sum.inl a, rw₀)) (idxEq.symm (Sum.inl a', rw₀))) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩ := (refined_wire_logical_w (n := n) (p := p) (r := r)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, (fun U Uin x16 => x15 U Uin (Prm.tolW_of_tauMs n p x16))⟩)

/-- `Refined.WireA.refined_wire_logical` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_wire_logical_w`. -/
theorem refined_wire_logical_coord_tau :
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
        (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
        ‖(Matrix.of fun a a' => c.evalW (wordsOf n p r Uin hist loc)
            (idxEq.symm (Sum.inl a, rw₀)) (idxEq.symm (Sum.inl a', rw₀))) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩ := (refined_wire_logical_w (n := n) (p := p) (r := r)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, (fun U Uin x16 => x15 U Uin (Prm.tolW_of_coord n p _ Uin x16))⟩)

/-- `Refined.WireA.refined_wire_logical` (the package's statement), as a corollary: from `refined_wire_logical_w`. -/
theorem refined_wire_logical_of_w :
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
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩ := (refined_wire_logical_w (n := n) (p := p) (r := r)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, (fun U Uin x16 => x15 U Uin (Prm.tolW_of_entry n p _ Uin x16))⟩)

end WireA

end Refined

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Refined.WireA.refined_wire_logical := @LinearQuerySynthesis.Refined.WireA.refined_wire_logical_of_w
