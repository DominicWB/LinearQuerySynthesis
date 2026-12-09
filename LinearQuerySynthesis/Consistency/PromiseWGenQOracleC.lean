import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Gen.QOracleC
import LinearQuerySynthesis.Consistency.PromiseWGenCompileAll

/-! # Input promise: `Gen.QOracleC` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
namespace LinearQuerySynthesis

namespace SLC

section Comp

variable (Kq nIn Wd : ℕ) (adC : List Gt) (adO : List ℕ) (X W : ℕ) (bc : List Gt)

end Comp

end SLC

namespace Elem

open SLC

end Elem

namespace Gen

open Exec SLC SLC.WExp Elem

/--
 **The counted generator of the queried function is correct and polynomial.** For the address
adapter of coefficients `cf` (in the order `eIn`, below `2^{W_d - 1}`) and every input `U_in`
in `Matrix _ _ (DyC (Prm.inExp n p))` (fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`) satisfying `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p` for a unitary `U`: on the mask bits and the register words of every query `q`,
the generated circuit computes `qOracle q` exactly on its output wire, and the generator costs at
most `2^101 N⁴ T²³` bit operations (the compiler `compileC`) plus
`(100 (n_In + 1)(W_d + 1)² + 2 convG + 2 · 2^35 N⁴ T^13 + X W (W_d + X W + 7) + 11)` operations on
numbers of `qZb` bits (`X = widthX`, `W = W₄`).
-/
theorem qOracleC_spec_w (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
    (∀ q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr),
      run (qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))))
          (Kq n p + nIn * Wd) (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1
          (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.2 =
        qOracle n p Wd eIn (convGs Wd eIn cf 0) (fun j => (convOut Wd eIn cf 0).getD j 0) Uin q) ∧
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).cost ≤
      2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) +
        (100 * (nIn + 1) * (Wd + 1) ^ 2 + 2 * convG nIn Wd +
          2 * (2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13) +
          Prm.widthX n p * Prm.wJ4 n p * (Wd + Prm.widthX n p * Prm.wJ4 n p + 7) + 11) *
          cB (qZb n p Uin Wd nIn) := by
  obtain ⟨hwf, hlen, _, _⟩ := Prm.bitCirc_spec_w n p Uin U hU
  exact qOracleC_spec_of_bounds n p Wd eIn cf hWd hcf Uin hwf hlen (compileC_cost_le_w n p Uin U hU)

end Gen

end LinearQuerySynthesis
