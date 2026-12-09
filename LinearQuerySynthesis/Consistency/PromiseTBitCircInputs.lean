import LinearQuerySynthesis.Consistency.PromiseWBitCircInputs

/-!
# Manuscript input-promise endpoints (`Consistency.BitCircInputs`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix

namespace SLC

end SLC

namespace Prm

open SLC Elem

variable (n p : ℕ)

/-- `Prm.bitCircA_spec` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `bitCircA_spec_w`. -/
theorem bitCircA_spec_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) :
    WF (widthX n p) (bitCircA n p Uin) ∧
      (bitCircA n p Uin).length = 1 + widthX n p * wJ4 n p + (bitCirc n p Uin).length ∧
      (bitCircA n p Uin).length ≤ 2 ^ 36 * (2 ^ n) ^ 4 * Tb n p ^ 13 ∧
      ∀ a : Fin (widthX n p) → ZMod 2,
        run (qMask a) (widthX n p) (bitCircA n p Uin) (bitOutA n p Uin) =
          oracleBitX n p Uin a := by
  exact bitCircA_spec_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU)

/-- `Prm.bitCircA_spec` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `bitCircA_spec_w`. -/
theorem bitCircA_spec_coord_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) :
    WF (widthX n p) (bitCircA n p Uin) ∧
      (bitCircA n p Uin).length = 1 + widthX n p * wJ4 n p + (bitCirc n p Uin).length ∧
      (bitCircA n p Uin).length ≤ 2 ^ 36 * (2 ^ n) ^ 4 * Tb n p ^ 13 ∧
      ∀ a : Fin (widthX n p) → ZMod 2,
        run (qMask a) (widthX n p) (bitCircA n p Uin) (bitOutA n p Uin) =
          oracleBitX n p Uin a := by
  exact bitCircA_spec_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU)

/-- `Prm.bitCircA_spec` (the package's statement), as a corollary: from `bitCircA_spec_w`. -/
theorem bitCircA_spec_of_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    WF (widthX n p) (bitCircA n p Uin) ∧
      (bitCircA n p Uin).length = 1 + widthX n p * wJ4 n p + (bitCirc n p Uin).length ∧
      (bitCircA n p Uin).length ≤ 2 ^ 36 * (2 ^ n) ^ 4 * Tb n p ^ 13 ∧
      ∀ a : Fin (widthX n p) → ZMod 2,
        run (qMask a) (widthX n p) (bitCircA n p Uin) (bitOutA n p Uin) =
          oracleBitX n p Uin a := by
  exact bitCircA_spec_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU)

end Prm

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Prm.bitCircA_spec := @LinearQuerySynthesis.Prm.bitCircA_spec_of_w
