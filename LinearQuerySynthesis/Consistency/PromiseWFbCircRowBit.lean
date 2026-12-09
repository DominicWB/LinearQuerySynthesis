import LinearQuerySynthesis.Consistency.PromiseBaseC
import LinearQuerySynthesis.FbCirc.RowBit

/-! # Input promise: `FbCirc.RowBit` re-threaded at the operator tolerance `tolW` (`_w`) -/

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
 **One oracle bit with the terminal and row records as one Boolean circuit.** For every
supplied matrix in `Matrix _ _ (DyC (Prm.inExp n p))` (fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`) satisfying `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p` for a unitary `U`, the circuit generated from
`oprog3` is well formed, holds every word on every address, outputs the oracle bit on every address
whose tag number is out of range, whose tag has field `6` or `7`, whose tag is of level `0`, or
whose tag is a row tag (field `2` or `3`) of any level, and has at most `2 + 6 W² size(program)`
gates.
-/
theorem oracle_bit_circuit3_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
    let P := oprog3 n p (wJ3 n p) (eJ3 n p) Uin
    let C := wcirc (wJ3 n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ3 n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ3 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ3 n p) C)
            (wout (wJ3 n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ3 n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
            tauA n p a < 8 ∨ tauA n p a % 8 = 2 ∨ tauA n p a % 8 = 3 →
          Holds (run (inBits (wJ3 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ3 n p) C)
            (wout (wJ3 n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos3 n p (wJ3 n p) (eJ3 n p))))
            (wJ3 n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 + 6 * wJ3 n p ^ 2 * letsSize P := by
  intro P C
  have hok := oprog3_ok n p (wJ3 n p) (eJ3 n p) Uin
  have hW1 : 1 ≤ wJ3 n p := by unfold wJ3; omega
  have hlets : ∀ a : Fin (widthX n p) → ZMod 2, LetsIn (wJ3 n p) P (inOf n p a) (widthX n p) :=
    fun a => oprog3_lets_w n p (wJ3_ranges n p) (wJ3_dec n p) (fun i hi => wJ3_QB n p hi)
      (wJ3_big n p) (wJ3_term n p) (wJ3_row n p).1 (wJ3_row n p).2 Uin U hU a
  have hspec := fun a => letCirc_spec hW1 hok (inOf n p a) (fun i hi => inOf_range3 n p a hi)
    (hlets a)
  obtain ⟨hwf, -, hlen⟩ := hspec fun _ => 0
  refine ⟨hwf, fun a => ⟨(hspec a).2.1, fun ha => ?_⟩, hlen⟩
  have hlt : outPos3 n p (wJ3 n p) (eJ3 n p) <
      widthX n p + (oprog3 n p (wJ3 n p) (eJ3 n p) Uin).length := by
    rw [outPos3_eq n p (wJ3 n p) (eJ3 n p) Uin]
    have : 0 < (oprog3 n p (wJ3 n p) (eJ3 n p) Uin).length := by rw [oprog3_length]; omega
    omega
  have h := (hspec a).2.1 _ hlt
  rwa [oprog3_val_w n p (wJ3_ranges n p) (wJ3_dec n p) (wJ3_term n p) (wJ3_row n p).1 Uin U hU a ha]
    at h

/--
 **One oracle bit from a raw address, at every depth: the acceptance statement for the
padding, the permutation tags, the tags of level `0` (the terminal records) and the row tags of
every level.** For every input matrix `U_in` in `Matrix _ _ (DyC (Prm.inExp n p))` (fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`) satisfying `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p` for a unitary `U`
there is one generated Boolean circuit (`wcirc` of `oprog3`, its input wires carrying the address
bits, `inBits_inOf_W`) which is well formed, holds every word on every address, outputs
`oracleBitX U_in a` on every address whose tag number is out of range (padding), whose tag has
field `6` or `7` (at any level), whose tag is of level `0`, or whose tag has field `2` or `3`
(the row records, at any level), and has at most `2^{35} N⁴ T^{13}` gates, `N = 2^n`,
`T = 2000 (n + p + 1)`.
-/
theorem oracle_bit_circuit_row_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
    let P := oprog3 n p (wJ3 n p) (eJ3 n p) Uin
    let C := wcirc (wJ3 n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ3 n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ3 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ3 n p) C)
            (wout (wJ3 n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ3 n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
            tauA n p a < 8 ∨ tauA n p a % 8 = 2 ∨ tauA n p a % 8 = 3 →
          Holds (run (inBits (wJ3 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ3 n p) C)
            (wout (wJ3 n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos3 n p (wJ3 n p) (eJ3 n p))))
            (wJ3 n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Tb n p ^ 13 := by
  intro P C
  obtain ⟨h1, h2, h3⟩ := oracle_bit_circuit3_w n p Uin U hU
  exact ⟨h1, h2, h3.trans (oracle_bit_gates3 n p Uin)⟩

end Prm

end LinearQuerySynthesis
