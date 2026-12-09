import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Refined.BinMain

/-! # Input promise: `Refined.BinMain` re-threaded at the operator tolerance `tolW` (`_w`) -/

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

/--
 **The refined construction with its mathematical evaluator specification**. The oracle circuit `C` and
the map `F` of `refined_synthesis_good`, fed with the output of the `noncomputable` evaluator
specification `PrmB.qEval n p Uq` (paired separately with the computable Boolean oracle circuit
`WireM.oracleCircW` / `WireD.oracleCircD`) on a Gaussian-rational matrix `Uq` satisfying the whole-matrix operator-norm bound `‖Exec.cm Uq - U‖ ≤ Prm.tolW n p` (no dyadic grid restriction on Gaussian-rational `Uq`), implement `ρ ↦ U ρ U†` to diamond-norm error
`2^{-p}`.
-/
theorem refined_synthesis_dyadic_w (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : PrmB.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (Prm.K₁ n p + Prm.KW n p + Nat.clog 2 (8 * (Prm.J n + 1) + 1) + (n + PrmB.w n p) + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
        (‖Exec.cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F (PrmB.qEval n p Uq))).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ := refined_synthesis_good n p
  exact ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, fun U Uq hU' =>
    hC U _ (PrmB.qEval_goodTop_w n p U Uq hU')⟩

end Bin

end Refined

end LinearQuerySynthesis
