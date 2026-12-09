import LinearQuerySynthesis.Consistency.PromiseWEvalDyadic

/-!
# Manuscript input-promise endpoints (`EvalDyadic`)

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

open Matrix Exec

section Budget

end Budget


namespace Prm

variable (n p : ℕ)

end Prm


section Main

/-- `oracle_synthesis_dyadic` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `oracle_synthesis_dyadic_w`. -/
theorem oracle_synthesis_dyadic_tau (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Prm.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
        (‖Exec.cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F (Prm.qEval n p Uq))).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14⟩ := (oracle_synthesis_dyadic_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, (fun U => (fun Uq x15 => (x14 U) Uq (Prm.tolW_of_tauMs n p x15)))⟩)

/-- `oracle_synthesis_dyadic` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `oracle_synthesis_dyadic_w`. -/
theorem oracle_synthesis_dyadic_coord_tau (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Prm.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
        (∀ i j, |(QC.toC (Uq i j) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |(QC.toC (Uq i j) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F (Prm.qEval n p Uq))).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14⟩ := (oracle_synthesis_dyadic_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, (fun U => (fun Uq x15 => (x14 U) Uq (Prm.tolW_of_coordQ n p _ Uq x15)))⟩)

/-- `oracle_synthesis_dyadic` (the package's statement), as a corollary: from `oracle_synthesis_dyadic_w`. -/
theorem oracle_synthesis_dyadic_of_w (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Prm.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
        (∀ i j, ‖QC.toC (Uq i j) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F (Prm.qEval n p Uq))).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14⟩ := (oracle_synthesis_dyadic_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, (fun U => (fun Uq x15 => (x14 U) Uq (Prm.tolW_of_entryQ n p _ Uq x15)))⟩)

/-- `oracle_synthesis_evaluators` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `oracle_synthesis_evaluators_w`. -/
theorem oracle_synthesis_evaluators_tau (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Prm.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
        (∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
          (‖U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
          Channels.HasDiscardedWorkspaceError
            ((C.eval (F (Prm.exEval n p U'))).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p)) ∧
        (∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
          (‖Exec.cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
          Channels.HasDiscardedWorkspaceError
            ((C.eval (F (Prm.qEval n p Uq))).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p)) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14⟩ := (oracle_synthesis_evaluators_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, (fun U => (by obtain ⟨x15, x16⟩ := (x14 U); exact ⟨(fun U' x17 => x15 U' (Prm.tolW_of_tauMs n p x17)), (fun Uq x18 => x16 Uq (Prm.tolW_of_tauMs n p x18))⟩))⟩)

/-- `oracle_synthesis_evaluators` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `oracle_synthesis_evaluators_w`. -/
theorem oracle_synthesis_evaluators_coord_tau (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Prm.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
        (∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
          (∀ i j, |(U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |(U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
          Channels.HasDiscardedWorkspaceError
            ((C.eval (F (Prm.exEval n p U'))).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p)) ∧
        (∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
          (∀ i j, |(QC.toC (Uq i j) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |(QC.toC (Uq i j) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
          Channels.HasDiscardedWorkspaceError
            ((C.eval (F (Prm.qEval n p Uq))).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p)) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14⟩ := (oracle_synthesis_evaluators_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, (fun U => (by obtain ⟨x15, x16⟩ := (x14 U); exact ⟨(fun U' x17 => x15 U' (Prm.tolW_of_coordC n p _ U' x17)), (fun Uq x18 => x16 Uq (Prm.tolW_of_coordQ n p _ Uq x18))⟩))⟩)

/-- `oracle_synthesis_evaluators` (the package's statement), as a corollary: from `oracle_synthesis_evaluators_w`. -/
theorem oracle_synthesis_evaluators_of_w (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Prm.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
        (∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
          (∀ i j, ‖U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
            (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
          Channels.HasDiscardedWorkspaceError
            ((C.eval (F (Prm.exEval n p U'))).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p)) ∧
        (∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
          (∀ i j, ‖QC.toC (Uq i j) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
            (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
          Channels.HasDiscardedWorkspaceError
            ((C.eval (F (Prm.qEval n p Uq))).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p)) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14⟩ := (oracle_synthesis_evaluators_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, (fun U => (by obtain ⟨x15, x16⟩ := (x14 U); exact ⟨(fun U' x17 => x15 U' (Prm.tolW_of_entryC n p _ U' x17)), (fun Uq x18 => x16 Uq (Prm.tolW_of_entryQ n p _ Uq x18))⟩))⟩)

end Main

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.oracle_synthesis_dyadic := @LinearQuerySynthesis.oracle_synthesis_dyadic_of_w
example : type_of% @LinearQuerySynthesis.oracle_synthesis_evaluators := @LinearQuerySynthesis.oracle_synthesis_evaluators_of_w
