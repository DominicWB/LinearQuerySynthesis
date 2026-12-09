import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Consistency.BitCircInputs

/-!
# The padded Boolean oracle under the operator input promise

The unpadded circuit specification at `Prm.tolW` supplies the hypotheses of
`Prm.bitCircA_spec_of_run`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix

namespace Prm

open SLC Elem

variable (n p : ℕ)

/-- **The Boolean circuit of one oracle bit on exactly `widthX` input wires**: well formed, at most
`2^{36} N⁴ T^{13}` gates, and on the address bits `a` (wire `u` carries `a_u`) its output wire is
the oracle bit `oracleBitX U_in a`, for every address. -/
theorem bitCircA_spec_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
    WF (widthX n p) (bitCircA n p Uin) ∧
      (bitCircA n p Uin).length = 1 + widthX n p * wJ4 n p + (bitCirc n p Uin).length ∧
      (bitCircA n p Uin).length ≤ 2 ^ 36 * (2 ^ n) ^ 4 * Tb n p ^ 13 ∧
      ∀ a : Fin (widthX n p) → ZMod 2,
        run (qMask a) (widthX n p) (bitCircA n p Uin) (bitOutA n p Uin) =
          oracleBitX n p Uin a := by
  obtain ⟨hwf, hlen, _, hrun⟩ := bitCirc_spec_w n p Uin U hU
  exact bitCircA_spec_of_run n p Uin hwf hlen hrun

end Prm

end LinearQuerySynthesis
