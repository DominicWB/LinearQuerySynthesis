import LinearQuerySynthesis.Consistency.PromiseWBitCircBasics

/-!
# Manuscript input-promise endpoints (`Consistency.BitCircBasics`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix SLC

namespace SLC

end SLC

namespace Prm

variable (n p : ℕ)

/-- `Prm.bitOut_lt` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `bitOut_lt_w`. -/
theorem bitOut_lt_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) :
    bitOut n p Uin < widthX n p * wJ4 n p + (bitCirc n p Uin).length := by
  exact bitOut_lt_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU)

/-- `Prm.bitOut_lt` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `bitOut_lt_w`. -/
theorem bitOut_lt_coord_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) :
    bitOut n p Uin < widthX n p * wJ4 n p + (bitCirc n p Uin).length := by
  exact bitOut_lt_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU)

/-- `Prm.bitOut_lt` (the package's statement), as a corollary: from `bitOut_lt_w`. -/
theorem bitOut_lt_of_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    bitOut n p Uin < widthX n p * wJ4 n p + (bitCirc n p Uin).length := by
  exact bitOut_lt_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU)

end Prm

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Prm.bitOut_lt := @LinearQuerySynthesis.Prm.bitOut_lt_of_w
