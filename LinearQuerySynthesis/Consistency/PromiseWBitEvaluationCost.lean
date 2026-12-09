import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Consistency.BitEvaluationCost
import LinearQuerySynthesis.Consistency.PromiseWBitCircBasics

/-! # Input promise: `Consistency.BitEvaluationCost` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis


open Matrix SLC


namespace Prm

open SLC Gen Exec Refined RandomSubcubic

variable (n p : ℕ)

omit n p in
private theorem reads_mono {g : Gt} {x y : ℕ} (h : g.Reads x) (hxy : x ≤ y) : g.Reads y := by
  cases g with
  | const b => trivial
  | not i => exact lt_of_lt_of_le h hxy
  | and i j => exact ⟨lt_of_lt_of_le h.1 hxy, lt_of_lt_of_le h.2 hxy⟩
  | xor i j => exact ⟨lt_of_lt_of_le h.1 hxy, lt_of_lt_of_le h.2 hxy⟩

/--
 **Evaluating the written oracle circuit with charged memory access**: the evaluator returns
the oracle bit `oracleBitX U_in a` at every address, at a cost of at most
`A (2 v + 2) + (G + 1) (6 v + 8)` indexed bit operations (`A = X W₄` input wires, `G` gates,
`v = 3 + ⌈log₂(A + G + 2)⌉` the field width).
-/
theorem bitEval_spec_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) :
    (bitEval n p Uin a).val = oracleBitX n p Uin a ∧
      (bitEval n p Uin a).cost ≤
        widthX n p * wJ4 n p * (2 * evalV n p Uin + 2) +
          ((bitCirc n p Uin).length + 1) * (6 * evalV n p Uin + 8) := by
  obtain ⟨hwf, _, _, hrun⟩ := bitCirc_spec_w n p Uin U hU
  exact bitEval_spec_of_run n p Uin a hwf (bitOut_lt_w n p Uin U hU) hrun

/--
 **Evaluating one bit of the written oracle circuit costs `N⁴ poly(n+p)` with memory access
charged**: at most `2^43 N⁴ T^14` indexed bit operations (`N = 2^n`, `T = 2000 (n + p + 1)`).
-/
theorem bitEval_cost_le_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p)
    (a : Fin (widthX n p) → ZMod 2) :
    (bitEval n p Uin a).cost ≤ 2 ^ 43 * (2 ^ n) ^ 4 * Tb n p ^ 14 := by
  obtain ⟨-, hcost⟩ := bitEval_spec_w n p Uin U hU a
  obtain ⟨-, hlenB, -, -⟩ := bitCirc_spec_w n p Uin U hU
  have hn : n ≤ Tb n p := by
    have : Tb n p = 2000 * (n + p + 1) := rfl
    omega
  have hvdef : evalV n p Uin =
      3 + Nat.clog 2 (widthX n p * wJ4 n p + ((bitCirc n p Uin).length + 1) + 1) := by
    unfold evalV EvaluateBit.width bitCircL
    simp
  exact hcost.trans (eval_arith n _ _ _ _ _ (Tb_ge n p) hn (widthX_le n p) (wJ4_le n p) hlenB hvdef)

end Prm

end LinearQuerySynthesis
