import LinearQuerySynthesis.Consistency.PromiseBaseC
import LinearQuerySynthesis.FbCirc.TermBit

/-! # Input promise: `FbCirc.TermBit` re-threaded at the operator tolerance `tolW` (`_w`) -/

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

/--
 **One oracle bit with the terminal records as one Boolean circuit.** For every supplied
matrix in `Matrix _ _ (DyC (Prm.inExp n p))` (fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`) satisfying `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p` for a unitary `U`, the circuit generated from `oprog2` is well
formed, holds every word on every address, outputs the oracle bit on every address whose tag number
is out of range, whose tag has field `6` or `7`, or whose tag is of level `0`, and has at most
`2 + 6 W² size(program)` gates.
-/
theorem oracle_bit_circuit2_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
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
  intro P C
  have hok := oprog2_ok n p (wJ2 n p) (eJ2 n p) Uin
  have hW1 : 1 ≤ wJ2 n p := by unfold wJ2; omega
  have hlets : ∀ a : Fin (widthX n p) → ZMod 2, LetsIn (wJ2 n p) P (inOf n p a) (widthX n p) :=
    fun a => oprog2_lets_w n p (wJ2_ranges n p) (wJ2_dec n p) (fun i hi => wJ2_QB n p hi)
      (wJ2_big n p) (wJ2_term n p) Uin U hU a
  have hspec := fun a => letCirc_spec hW1 hok (inOf n p a) (fun i hi => inOf_range2 n p a hi)
    (hlets a)
  obtain ⟨hwf, -, hlen⟩ := hspec fun _ => 0
  refine ⟨hwf, fun a => ⟨(hspec a).2.1, fun ha => ?_⟩, hlen⟩
  have hlen2 : 0 < (oprog2 n p (wJ2 n p) (eJ2 n p) Uin).length := by rw [oprog2_length]; omega
  have hlt : outPos2 n p (wJ2 n p) (eJ2 n p) <
      widthX n p + (oprog2 n p (wJ2 n p) (eJ2 n p) Uin).length := by
    rw [outPos2_eq n p (wJ2 n p) (eJ2 n p) Uin]; omega
  have h := (hspec a).2.1 _ hlt
  rwa [oprog2_val_w (wJ2_ranges n p) (wJ2_dec n p) (wJ2_term n p) Uin U hU a ha] at h


/--
 **One oracle bit from a raw address, at every depth: the acceptance statement for the
padding, the permutation tags and the tags of level `0` (the terminal records).** For every input
matrix `U_in` in `Matrix _ _ (DyC (Prm.inExp n p))` (fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`) satisfying `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p` for a unitary `U` there is one generated Boolean
circuit (`wcirc` of `oprog2`, its input wires carrying the address bits, `inBits_inOf_W`) which is
well formed, holds every word on every address, outputs `oracleBitX U_in a` on every address whose
tag number is out of range (padding), whose tag has field `6` or `7` (at any level), or whose tag
is of level `0`, and has at most `2^{38} N⁴ T^{11}` gates, `N = 2^n`, `T = 2000 (n + p + 1)`.
-/
theorem oracle_bit_circuit_term_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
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
  intro P C
  obtain ⟨h1, h2, h3⟩ := oracle_bit_circuit2_w n p Uin U hU
  exact ⟨h1, h2, h3.trans (oracle_bit_gates2 n p Uin)⟩

end Prm

end LinearQuerySynthesis
