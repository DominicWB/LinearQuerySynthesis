import LinearQuerySynthesis.CircuitSynthesis
import LinearQuerySynthesis.Elem.Addr

/-!
# The output wire of the equal-register oracle circuit is one of its wires

* `SLC.letCirc_below`: the words of a let-circuit lie among its wires.
* `Prm.bitOut_lt`: the output wire `Prm.bitOut U_in` of the Boolean circuit `Prm.bitCirc U_in` of
  the equal-register construction is below `widthX · W₄ + |bitCirc|`. Shared support for the cost statements of
  `Consistency/BitEvaluationCost.lean`, `ElementaryQueryCost.lean` and `ElementaryQueryEval.lean`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix SLC

namespace SLC

/-- **The words of a let-circuit lie among its wires.** -/
theorem letCirc_below {W nIn : ℕ} (hW : 1 ≤ W) {es : List WExp} (hok : LetsOK es nIn)
    (x : ℕ → ℤ) (hin : ∀ i < nIn, InRange W (x i)) (hlets : LetsIn W es x nIn) :
    ∀ u < nIn + es.length,
      Below (nIn * W + (wcirc W nIn (letsProg nIn es)).length)
        (wout W nIn (letsProg nIn es) (letsReg nIn es u)) := by
  have henv : WExp.EnvOK id nIn nIn x x := fun u hu => ⟨hu, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := letsComp_spec es id nIn nIn x x hok henv
  have hrange : ∀ m < nIn + (letsProg nIn es).length,
      InRange W (wexec x nIn (letsProg nIn es) m) := by
    intro m hm
    by_cases hmn : m < nIn
    · rw [wexec_lt _ _ _ hmn]; exact hin m hmn
    · exact h4 W hlets m (by omega) hm
  intro u hu
  exact Elem.wcirc_below hW h1 x hrange _ (h3 u hu).1

end SLC

namespace Prm

variable (n p : ℕ)

/-- **The output wire of the oracle circuit is one of its wires.** -/
theorem bitOut_lt (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    bitOut n p Uin < widthX n p * wJ4 n p + (bitCirc n p Uin).length := by
  have hok := oprog4_ok n p (wJ4 n p) (eJ4 n p) Uin
  have hW1 : 1 ≤ wJ4 n p := by unfold wJ4; omega
  have hlets : LetsIn (wJ4 n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin) (inOf n p fun _ => 0)
      (widthX n p) :=
    oprog4_lets n p (wJ4_ranges n p) (wJ4_dec n p) (fun i hi => wJ4_QB n p hi)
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
