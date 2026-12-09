import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Gen.CompileAll
import LinearQuerySynthesis.Consistency.PromiseWGenCostFinal

/-! # Input promise: `Gen.CompileAll` re-threaded at the operator tolerance `tolW` (`_w`) -/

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

/--
 **The cost of the compiler is `O(N⁴ T²³)`**: for an input in `Matrix _ _ (DyC (Prm.inExp n p))` (fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`) satisfying `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p` for a unitary `U`, at most
`2^101 N⁴ T²³` bit operations.
-/
theorem compileC_cost_le_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
    (compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Tb n p ^ 23) := by
  rw [compileC_cost]
  have h1 := PrmC.pdC_cost_le n p
  have h2 := bitCircC_cost_final_w n p Uin U hU
  have hT : 1 ≤ Tb n p := by have := Tb_ge n p; omega
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h3 : (2 ^ n) ^ 2 * Tb n p ^ 15 ≤ (2 ^ n) ^ 4 * Tb n p ^ 23 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hN (by norm_num)) (Nat.pow_le_pow_right hT (by norm_num))
  have h4 : 2 ^ 100 * ((2 ^ n) ^ 2 * Tb n p ^ 15) ≤ 2 ^ 100 * ((2 ^ n) ^ 4 * Tb n p ^ 23) :=
    Nat.mul_le_mul_left _ h3
  have h5 : 2 ^ 60 * ((2 ^ n) ^ 4 * Tb n p ^ 23) ≤ 2 ^ 100 * ((2 ^ n) ^ 4 * Tb n p ^ 23) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have e : 2 ^ 101 * ((2 ^ n) ^ 4 * Tb n p ^ 23) =
      2 ^ 100 * ((2 ^ n) ^ 4 * Tb n p ^ 23) + 2 ^ 100 * ((2 ^ n) ^ 4 * Tb n p ^ 23) := by ring
  omega

/--
 **The counted compiler of the oracle circuit.** For every supplied matrix `U_in` in `Matrix _ _ (DyC (Prm.inExp n p))` (fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`) satisfying `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p` for a unitary `U`, the counted compiler `compileC n p U_in`, from `n`, `p` and `U_in` alone,

* costs at most `2^101 N⁴ T²³` bit operations (`N = 2^n`, `T = 2000 (n + p + 1)`), every number and table of the
  program computed and charged;
* returns a well-formed Boolean circuit on `widthX · W₄` input wires with at most `2^35 N⁴ T^13` gates, and a
  wire;
* on every address `a`, running the circuit on the input `bitIn a` leaves the oracle bit `oracleBitX U_in a` on
  that wire.
-/
theorem compileC_spec_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
    (compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Tb n p ^ 23) ∧
      WF (widthX n p * wJ4 n p) (compileC n p Uin).val.1 ∧
      (compileC n p Uin).val.1.length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Tb n p ^ 13 ∧
      ∀ a : Fin (widthX n p) → ZMod 2,
        run (bitIn n p a) (widthX n p * wJ4 n p) (compileC n p Uin).val.1 (compileC n p Uin).val.2 =
          oracleBitX n p Uin a := by
  obtain ⟨h1, h2, -, h4⟩ := bitCirc_spec_w n p Uin U hU
  rw [compileC_val]
  exact ⟨compileC_cost_le_w n p Uin U hU, h1, h2, h4⟩

end Gen

end LinearQuerySynthesis
