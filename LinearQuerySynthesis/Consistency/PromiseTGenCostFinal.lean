import LinearQuerySynthesis.Consistency.PromiseWGenCostFinal

/-!
# Manuscript input-promise endpoints (`Gen.CostFinal`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC Prm AsmT

section Final

variable (n p : ℕ)

/-- `Gen.bitCircC_cost_final` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `bitCircC_cost_final_w`. -/
theorem bitCircC_cost_final_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) :
    (bitCircC n p Uin).cost ≤ 2 ^ 60 * ((2 ^ n) ^ 4 * Tb n p ^ 23) := by
  exact bitCircC_cost_final_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU)

/-- `Gen.bitCircC_cost_final` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `bitCircC_cost_final_w`. -/
theorem bitCircC_cost_final_coord_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) :
    (bitCircC n p Uin).cost ≤ 2 ^ 60 * ((2 ^ n) ^ 4 * Tb n p ^ 23) := by
  exact bitCircC_cost_final_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU)

/-- `Gen.bitCircC_cost_final` (the package's statement), as a corollary: from `bitCircC_cost_final_w`. -/
theorem bitCircC_cost_final_of_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤ (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    (bitCircC n p Uin).cost ≤ 2 ^ 60 * ((2 ^ n) ^ 4 * Tb n p ^ 23) := by
  exact bitCircC_cost_final_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU)

end Final

end Gen

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Gen.bitCircC_cost_final := @LinearQuerySynthesis.Gen.bitCircC_cost_final_of_w
