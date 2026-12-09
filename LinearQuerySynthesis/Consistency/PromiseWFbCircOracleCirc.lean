import LinearQuerySynthesis.Consistency.PromiseBaseC
import LinearQuerySynthesis.FbCirc.OracleCirc

/-! # Input promise: `FbCirc.OracleCirc` re-threaded at the operator tolerance `tolW` (`_w`) -/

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
 **One oracle bit from a raw address as one Boolean circuit, at every depth.** For every
supplied matrix in `Matrix _ _ (DyC (Prm.inExp n p))` (fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`) satisfying `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p` for a unitary `U`, the circuit generated from
`oprog` is well formed, holds every word on every address, outputs the oracle bit on every
address whose tag number is out of range or whose tag has field `6` or `7`, and has at most
`2 + 6 W² size(program)` gates.
-/
theorem oracle_bit_circuit_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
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
      C.length ≤ 2 + 6 * wJ n p ^ 2 * letsSize P := by
  intro P C
  have hok := oprog_ok n p (wJ n p) (eJ n p) Uin
  have hW1 : 1 ≤ wJ n p := by unfold wJ; omega
  have hlets : ∀ a : Fin (widthX n p) → ZMod 2, LetsIn (wJ n p) P (inOf n p a) (widthX n p) := by
    intro a
    obtain ⟨-, -, D, hch, hfB, O⟩ := oprog_setup_w n p (wJ_ranges n p) (wJ_dec n p) Uin U hU a
    apply LetsIn_of_fix _ _ _ _ hok
    intro j hj
    have hmem := List.getElem_mem hj
    simp only [oprog, List.mem_append] at hmem
    rcases hmem with (h | h) | h
    · exact Dec_allIn n p D _ h
    · exact blocks_allIn (zsrcD n p) (fun i hi => wJ_QB n p hi) (fun i u => ⟨_, rfl⟩) (J n)
        le_rfl _ _ _ hch hfB (fun u => Or.inr ⟨_, rfl⟩) _ h
    · exact O.out_allIn (wJ_big n p) _ h
  have hspec := fun a => letCirc_spec hW1 hok (inOf n p a) (fun i hi => inOf_range n p a hi)
    (hlets a)
  obtain ⟨hwf, -, hlen⟩ := hspec fun _ => 0
  refine ⟨hwf, fun a => ⟨(hspec a).2.1, fun ha => ?_⟩, hlen⟩
  have h := (hspec a).2.1 _ (outPos_lt n p _ _ Uin)
  rwa [oprog_val_w n p (wJ_ranges n p) (wJ_dec n p) Uin U hU a ha] at h

end Prm

end LinearQuerySynthesis
