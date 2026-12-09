import LinearQuerySynthesis.Consistency.PromiseWGenCompileAll

/-!
# Manuscript input-promise endpoints (`Gen.CompileAll`)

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

open Exec SLC SLC.WExp FbC Prm

variable (n p : ℕ)

/-- `Gen.compileC_cost_le` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `compileC_cost_le_w`. -/
theorem compileC_cost_le_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) :
    (compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Tb n p ^ 23) := by
  exact compileC_cost_le_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU)

/-- `Gen.compileC_cost_le` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `compileC_cost_le_w`. -/
theorem compileC_cost_le_coord_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) :
    (compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Tb n p ^ 23) := by
  exact compileC_cost_le_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU)

/-- `Gen.compileC_cost_le` (the package's statement), as a corollary: from `compileC_cost_le_w`. -/
theorem compileC_cost_le_of_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤ (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    (compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Tb n p ^ 23) := by
  exact compileC_cost_le_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU)

/-- `Gen.compileC_spec` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `compileC_spec_w`. -/
theorem compileC_spec_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) :
    (compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Tb n p ^ 23) ∧
      WF (widthX n p * wJ4 n p) (compileC n p Uin).val.1 ∧
      (compileC n p Uin).val.1.length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Tb n p ^ 13 ∧
      ∀ a : Fin (widthX n p) → ZMod 2,
        run (bitIn n p a) (widthX n p * wJ4 n p) (compileC n p Uin).val.1 (compileC n p Uin).val.2 =
          oracleBitX n p Uin a := by
  exact compileC_spec_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU)

/-- `Gen.compileC_spec` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `compileC_spec_w`. -/
theorem compileC_spec_coord_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) :
    (compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Tb n p ^ 23) ∧
      WF (widthX n p * wJ4 n p) (compileC n p Uin).val.1 ∧
      (compileC n p Uin).val.1.length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Tb n p ^ 13 ∧
      ∀ a : Fin (widthX n p) → ZMod 2,
        run (bitIn n p a) (widthX n p * wJ4 n p) (compileC n p Uin).val.1 (compileC n p Uin).val.2 =
          oracleBitX n p Uin a := by
  exact compileC_spec_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU)

/-- `Gen.compileC_spec` (the package's statement), as a corollary: from `compileC_spec_w`. -/
theorem compileC_spec_of_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤ (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    (compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Tb n p ^ 23) ∧
      WF (widthX n p * wJ4 n p) (compileC n p Uin).val.1 ∧
      (compileC n p Uin).val.1.length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Tb n p ^ 13 ∧
      ∀ a : Fin (widthX n p) → ZMod 2,
        run (bitIn n p a) (widthX n p * wJ4 n p) (compileC n p Uin).val.1 (compileC n p Uin).val.2 =
          oracleBitX n p Uin a := by
  exact compileC_spec_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU)

end Gen

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Gen.compileC_cost_le := @LinearQuerySynthesis.Gen.compileC_cost_le_of_w
example : type_of% @LinearQuerySynthesis.Gen.compileC_spec := @LinearQuerySynthesis.Gen.compileC_spec_of_w
