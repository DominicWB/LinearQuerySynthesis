import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Consistency.BitCircBasics

/-! # Input promise: `Consistency.BitCircBasics` re-threaded at the operator tolerance `tolW` (`_w`) -/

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

/--  **The output wire of the oracle circuit is one of its wires.** -/
theorem bitOut_lt_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
    bitOut n p Uin < widthX n p * wJ4 n p + (bitCirc n p Uin).length := by
  have hok := oprog4_ok n p (wJ4 n p) (eJ4 n p) Uin
  have hW1 : 1 ≤ wJ4 n p := by unfold wJ4; omega
  have hlets : LetsIn (wJ4 n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin) (inOf n p fun _ => 0)
      (widthX n p) :=
    oprog4_lets_w n p (wJ4_ranges n p) (wJ4_dec n p) (fun i hi => wJ4_QB n p hi)
      (wJ4_big n p) (wJ4_term n p) (wJ4_row n p).1 (wJ4_row n p).2 (wJ4_col n p) Uin U hU _
  have hlt : outPos4 n p (wJ4 n p) (eJ4 n p) <
      widthX n p + (oprog4 n p (wJ4 n p) (eJ4 n p) Uin).length := by
    rw [outPos4_eq n p (wJ4 n p) (eJ4 n p) Uin]
    have : 0 < (oprog4 n p (wJ4 n p) (eJ4 n p) Uin).length := by rw [oprog4_length]; omega
    omega
  have hb := letCirc_below hW1 hok (inOf n p fun _ => 0)
    (fun i hi => inOf_range4 n p _ hi) hlets _ hlt
  have hpos : 0 < widthX n p * wJ4 n p + (bitCirc n p Uin).length := by
    have : 0 < (bitCirc n p Uin).length := by
      unfold bitCirc wcirc; simp
    omega
  unfold bitOut
  cases hws : wout (wJ4 n p) (widthX n p)
      (letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin))
      (letsReg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin)
        (outPos4 n p (wJ4 n p) (eJ4 n p))) with
  | nil => simpa using hpos
  | cons w ws =>
    rw [hws] at hb
    exact hb w (List.mem_cons_self ..)

end Prm

end LinearQuerySynthesis
