import LinearQuerySynthesis.Consistency.PromiseWFbCircTermBit

/-!
# Manuscript input-promise endpoints (`FbCirc.TermBit`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace TmC.TPar.TIn

open SLC SLC.WExp Exec FbC

variable {T : TPar} {pr p1 p2 : ℕ} {msrc : ℕ → WExp} {o : ℕ} {G : ℕ → ℤ} {r : ℕ}
  {Xn Yn : ℕ → ℕ → ℤ} (S : T.TIn pr p1 p2 msrc o G r Xn Yn)
include S

end TmC.TPar.TIn

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-- `Prm.oracle_bit_circuit2` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `oracle_bit_circuit2_w`. -/
theorem oracle_bit_circuit2_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) :
    let P := oprog2 n p (wJ2 n p) (eJ2 n p) Uin
    let C := wcirc (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ2 n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ2 n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
            tauA n p a < 8 →
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos2 n p (wJ2 n p) (eJ2 n p))))
            (wJ2 n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 + 6 * wJ2 n p ^ 2 * letsSize P := by
  exact oracle_bit_circuit2_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU)

/-- `Prm.oracle_bit_circuit2` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `oracle_bit_circuit2_w`. -/
theorem oracle_bit_circuit2_coord_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) :
    let P := oprog2 n p (wJ2 n p) (eJ2 n p) Uin
    let C := wcirc (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ2 n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ2 n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
            tauA n p a < 8 →
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos2 n p (wJ2 n p) (eJ2 n p))))
            (wJ2 n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 + 6 * wJ2 n p ^ 2 * letsSize P := by
  exact oracle_bit_circuit2_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU)

/-- `Prm.oracle_bit_circuit2` (the package's statement), as a corollary: from `oracle_bit_circuit2_w`. -/
theorem oracle_bit_circuit2_of_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    let P := oprog2 n p (wJ2 n p) (eJ2 n p) Uin
    let C := wcirc (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ2 n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ2 n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
            tauA n p a < 8 →
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos2 n p (wJ2 n p) (eJ2 n p))))
            (wJ2 n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 + 6 * wJ2 n p ^ 2 * letsSize P := by
  exact oracle_bit_circuit2_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU)

/-- `Prm.oracle_bit_circuit_term` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `oracle_bit_circuit_term_w`. -/
theorem oracle_bit_circuit_term_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) :
    let P := oprog2 n p (wJ2 n p) (eJ2 n p) Uin
    let C := wcirc (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ2 n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ2 n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
            tauA n p a < 8 →
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos2 n p (wJ2 n p) (eJ2 n p))))
            (wJ2 n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 ^ 38 * (2 ^ n) ^ 4 * Tb n p ^ 11 := by
  exact oracle_bit_circuit_term_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU)

/-- `Prm.oracle_bit_circuit_term` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `oracle_bit_circuit_term_w`. -/
theorem oracle_bit_circuit_term_coord_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) :
    let P := oprog2 n p (wJ2 n p) (eJ2 n p) Uin
    let C := wcirc (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ2 n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ2 n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
            tauA n p a < 8 →
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos2 n p (wJ2 n p) (eJ2 n p))))
            (wJ2 n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 ^ 38 * (2 ^ n) ^ 4 * Tb n p ^ 11 := by
  exact oracle_bit_circuit_term_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU)

/-- `Prm.oracle_bit_circuit_term` (the package's statement), as a corollary: from `oracle_bit_circuit_term_w`. -/
theorem oracle_bit_circuit_term_of_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    let P := oprog2 n p (wJ2 n p) (eJ2 n p) Uin
    let C := wcirc (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ2 n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ2 n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
            tauA n p a < 8 →
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos2 n p (wJ2 n p) (eJ2 n p))))
            (wJ2 n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 ^ 38 * (2 ^ n) ^ 4 * Tb n p ^ 11 := by
  exact oracle_bit_circuit_term_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU)

end Prm

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Prm.oracle_bit_circuit2 := @LinearQuerySynthesis.Prm.oracle_bit_circuit2_of_w
example : type_of% @LinearQuerySynthesis.Prm.oracle_bit_circuit_term := @LinearQuerySynthesis.Prm.oracle_bit_circuit_term_of_w
