import LinearQuerySynthesis.Consistency.PromiseBaseC
import LinearQuerySynthesis.FbCirc.OracleSize
import LinearQuerySynthesis.Consistency.PromiseWFbCircOracleCirc

/-! # Input promise: `FbCirc.OracleSize` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/--
 **One oracle bit from a raw address, at every depth: the acceptance statement for the
permutation tags.** For every input matrix `U_in` in `Matrix _ _ (DyC (Prm.inExp n p))` (fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`) satisfying `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p` for a unitary `U` there is one generated Boolean circuit (`wcirc` of `oprog`, its input wires carrying
the address bits, `inBits_inOf`) which is well formed, holds every word on every address, outputs
`oracleBitX U_in a` on every address whose tag number is out of range (padding) or whose tag has
field `6` or `7` (at any level), and has at most `2^{31} N⁴ T^{11}` gates, `N = 2^n`,
`T = 2000 (n + p + 1)`.
-/
theorem oracle_bit_circuit_perm_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
    let P := oprog n p (wJ n p) (eJ n p) Uin
    let C := wcirc (wJ n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ n p) (widthX n p) (inOf n p a)) (widthX n p * wJ n p) C)
            (wout (wJ n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 →
          Holds (run (inBits (wJ n p) (widthX n p) (inOf n p a)) (widthX n p * wJ n p) C)
            (wout (wJ n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos n p (wJ n p) (eJ n p))))
            (wJ n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 ^ 31 * (2 ^ n) ^ 4 * Tb n p ^ 11 := by
  intro P C
  obtain ⟨h1, h2, h3⟩ := oracle_bit_circuit_w n p Uin U hU
  exact ⟨h1, h2, h3.trans (oracle_bit_gates n p Uin)⟩

end Prm

end LinearQuerySynthesis
