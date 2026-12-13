import LinearQuerySynthesis.Consistency.PromiseBaseC
import LinearQuerySynthesis.EvalDyadic
import LinearQuerySynthesis.Consistency.PromiseWEvalMain

/-! # Input promise: `EvalDyadic` re-threaded at the operator tolerance `tolW` (`_w`) -/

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

/--
 **Equal-register synthesis with the executable dyadic evaluator**. The oracle circuit `C`
and the map `F` of `oracle_synthesis_good` (at most `4680 n + 106` Boolean queries, register in
`464500 (n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)` bits), fed with the output of the executable evaluator
`Prm.qEval n p Uq` on a Gaussian-rational matrix `Uq` satisfying the whole-matrix operator-norm bound `‖Exec.cm Uq - U‖ ≤ Prm.tolW n p` (no dyadic grid restriction on Gaussian-rational `Uq`), implement `ρ ↦ U ρ U†` to diamond-norm error `2^{-p}`.
-/
theorem oracle_synthesis_dyadic_w (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Prm.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
        (‖Exec.cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F (Prm.qEval n p Uq))).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ := oracle_synthesis_good n p
  exact ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, fun U Uq hU' =>
    hC U _ (qEval_goodTop_w n p U Uq hU')⟩

/--
 **One circuit for both evaluators**: the same circuit `C` and map `F` serve the exact
evaluator `exEval` on a complex matrix and the executable evaluator `qEval` on a
Gaussian-rational matrix, with whole-matrix operator-norm bounds `‖U' - U‖ ≤ Prm.tolW n p` (for complex `U'`) and `‖Exec.cm Uq - U‖ ≤ Prm.tolW n p` (for Gaussian-rational `Uq`).
-/
theorem oracle_synthesis_evaluators_w (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Prm.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
        (∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
          (‖U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
          Channels.HasDiscardedWorkspaceError
            ((C.eval (F (Prm.exEval n p U'))).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p)) ∧
        (∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
          (‖Exec.cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
          Channels.HasDiscardedWorkspaceError
            ((C.eval (F (Prm.qEval n p Uq))).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p)) := by
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ := oracle_synthesis_goodW n p
  exact ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, fun U =>
    ⟨fun U' hU' => hC U _ (exEval_goodTopW n p U U' hU'),
      fun Uq hU' => hC U _ (Prm.GoodTop.goodTopW (qEval_goodTop_w n p U Uq hU'))⟩⟩

end Main

end LinearQuerySynthesis
