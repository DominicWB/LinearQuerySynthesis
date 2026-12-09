import LinearQuerySynthesis.Consistency.PromiseWBitEvaluationCost

/-!
# Manuscript input-promise endpoints (`Consistency.BitEvaluationCost`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis


open Matrix SLC


namespace Prm

open SLC Gen Exec Refined RandomSubcubic

variable (n p : ℕ)

/-- `Prm.bitEval_spec` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `bitEval_spec_w`. -/
theorem bitEval_spec_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p)
    (a : Fin (widthX n p) → ZMod 2) :
    (bitEval n p Uin a).val = oracleBitX n p Uin a ∧
      (bitEval n p Uin a).cost ≤
        widthX n p * wJ4 n p * (2 * evalV n p Uin + 2) +
          ((bitCirc n p Uin).length + 1) * (6 * evalV n p Uin + 8) := by
  exact bitEval_spec_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU) (a := a)

/-- `Prm.bitEval_spec` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `bitEval_spec_w`. -/
theorem bitEval_spec_coord_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n))
    (a : Fin (widthX n p) → ZMod 2) :
    (bitEval n p Uin a).val = oracleBitX n p Uin a ∧
      (bitEval n p Uin a).cost ≤
        widthX n p * wJ4 n p * (2 * evalV n p Uin + 2) +
          ((bitCirc n p Uin).length + 1) * (6 * evalV n p Uin + 8) := by
  exact bitEval_spec_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU) (a := a)

/-- `Prm.bitEval_spec` (the package's statement), as a corollary: from `bitEval_spec_w`. -/
theorem bitEval_spec_of_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) :
    (bitEval n p Uin a).val = oracleBitX n p Uin a ∧
      (bitEval n p Uin a).cost ≤
        widthX n p * wJ4 n p * (2 * evalV n p Uin + 2) +
          ((bitCirc n p Uin).length + 1) * (6 * evalV n p Uin + 8) := by
  exact bitEval_spec_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU) (a := a)

/-- `Prm.bitEval_cost_le` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `bitEval_cost_le_w`. -/
theorem bitEval_cost_le_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p)
    (a : Fin (widthX n p) → ZMod 2) :
    (bitEval n p Uin a).cost ≤ 2 ^ 43 * (2 ^ n) ^ 4 * Tb n p ^ 14 := by
  exact bitEval_cost_le_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU) (a := a)

/-- `Prm.bitEval_cost_le` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `bitEval_cost_le_w`. -/
theorem bitEval_cost_le_coord_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n))
    (a : Fin (widthX n p) → ZMod 2) :
    (bitEval n p Uin a).cost ≤ 2 ^ 43 * (2 ^ n) ^ 4 * Tb n p ^ 14 := by
  exact bitEval_cost_le_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU) (a := a)

/-- `Prm.bitEval_cost_le` (the package's statement), as a corollary: from `bitEval_cost_le_w`. -/
theorem bitEval_cost_le_of_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) :
    (bitEval n p Uin a).cost ≤ 2 ^ 43 * (2 ^ n) ^ 4 * Tb n p ^ 14 := by
  exact bitEval_cost_le_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU) (a := a)

end Prm

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Prm.bitEval_spec := @LinearQuerySynthesis.Prm.bitEval_spec_of_w
example : type_of% @LinearQuerySynthesis.Prm.bitEval_cost_le := @LinearQuerySynthesis.Prm.bitEval_cost_le_of_w
