import LinearQuerySynthesis.Consistency.PromiseWRefinedBinMain

/-!
# Manuscript input-promise endpoints (`Refined.BinMain`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix Exec

namespace PrmB

variable (n p : ℕ)

end PrmB

/-- `Refined.Bin.refined_synthesis_dyadic` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_synthesis_dyadic_w`. -/
theorem refined_synthesis_dyadic_tau (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : PrmB.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (Prm.K₁ n p + Prm.KW n p + Nat.clog 2 (8 * (Prm.J n + 1) + 1) + (n + PrmB.w n p) + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
        (‖Exec.cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F (PrmB.qEval n p Uq))).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14⟩ := (refined_synthesis_dyadic_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, (fun U => (fun Uq x15 => (x14 U) Uq (Prm.tolW_of_tauMs n p x15)))⟩)

/-- `Refined.Bin.refined_synthesis_dyadic` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_synthesis_dyadic_w`. -/
theorem refined_synthesis_dyadic_coord_tau (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : PrmB.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (Prm.K₁ n p + Prm.KW n p + Nat.clog 2 (8 * (Prm.J n + 1) + 1) + (n + PrmB.w n p) + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
        (∀ i j, |(QC.toC (Uq i j) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |(QC.toC (Uq i j) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F (PrmB.qEval n p Uq))).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14⟩ := (refined_synthesis_dyadic_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, (fun U => (fun Uq x15 => (x14 U) Uq (Prm.tolW_of_coordQ n p _ Uq x15)))⟩)

/-- `Refined.Bin.refined_synthesis_dyadic` (the package's statement), as a corollary: from `refined_synthesis_dyadic_w`. -/
theorem refined_synthesis_dyadic_of_w (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : PrmB.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (Prm.K₁ n p + Prm.KW n p + Nat.clog 2 (8 * (Prm.J n + 1) + 1) + (n + PrmB.w n p) + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
        (∀ i j, ‖QC.toC (Uq i j) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F (PrmB.qEval n p Uq))).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14⟩ := (refined_synthesis_dyadic_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, (fun U => (fun Uq x15 => (x14 U) Uq (Prm.tolW_of_entryQ n p _ Uq x15)))⟩)

end Bin

end Refined

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Refined.Bin.refined_synthesis_dyadic := @LinearQuerySynthesis.Refined.Bin.refined_synthesis_dyadic_of_w
