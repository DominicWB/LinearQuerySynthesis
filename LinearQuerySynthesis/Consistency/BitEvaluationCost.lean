import LinearQuerySynthesis.Combined.BitEvaluation
import LinearQuerySynthesis.CircuitSynthesis
import LinearQuerySynthesis.Elem.Addr
import LinearQuerySynthesis.Consistency.BitCircBasics

/-!
# Theorem A.1: evaluating one bit of the written oracle circuit with memory access charged

* `Prm.bitEval_spec`, `Prm.bitEval_cost_le`: the clause of Theorem A.1 on the cost of evaluating one bit
  of the compiled circuit, in the bit-cost model of Section E.6.6 that charges indexing, reads and
  writes: for any unitary `U` and dyadic input `U_in` with `‖(U_in i j).toC - U i j‖ ≤ 2^{-800(n+p+1)}`
  entrywise, the indexed evaluator `BitEval.evalBits` run on the serialised gate list of `Prm.bitCircL U_in`
  (which appends `Gt.and bitOut bitOut` to `Prm.bitCirc U_in` to copy the designated output to the final wire)
  and the padded input `Prm.bitIn a` returns `Prm.oracleBitX U_in a` at every address at a cost of at most `2^43 N⁴ T^14`.
-/

/-!
The A.1 analogue of `Refined.BitEval.refined_val` / `refined_cost`: under the entrywise input promise
`‖(U_in i j).toC - U i j‖ ≤ 2^{-800(n+p+1)}` to a unitary `U`, the generic indexed evaluator
`BitEval.evalBits` (tape bits, indexed reads and writes and cursor steps all charged) run on the
serialised gate list of `Prm.bitCircL U_in` (appending `Gt.and bitOut bitOut` to `Prm.bitCirc U_in`)
and the padded address input `Prm.bitIn a` returns `Prm.oracleBitX U_in a` at every address,
at a cost of at most `2^43 N⁴ T^14` indexed bit operations.

`SLC.letCirc_below` and `Prm.bitOut_lt` are in `Consistency/BitCircBasics.lean`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis


open Matrix SLC


namespace Prm

open SLC Gen Exec Refined RandomSubcubic

variable (n p : ℕ)

/-- The oracle circuit followed by a copy of its output wire, so that the output is the last
wire. -/
def bitCircL (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : List Gt :=
  bitCirc n p Uin ++ [Gt.and (bitOut n p Uin) (bitOut n p Uin)]

/-- The field width of the serialisation of `bitCircL`: `3 + ⌈log₂(A + G + 1)⌉`, `A = X W₄` the
input wires and `G` the gates. -/
def evalV (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : ℕ :=
  EvaluateBit.width (widthX n p * wJ4 n p) (bitCircL n p Uin).length

/-- **The written oracle circuit, evaluated in the indexed bit-cost model** at the address `a`:
the evaluator `BitEval.evalBits` (every tape bit, indexed read, indexed write and cursor step is
charged) on the serialised gate list of `bitCircL` and the input wires `bitIn a`. -/
def bitEval (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (widthX n p) → ZMod 2) : Cnt (ZMod 2) :=
  BitEval.evalBits (evalV n p Uin) (bitCircL n p Uin).length
    (List.ofFn fun t : Fin (widthX n p * wJ4 n p) => bitIn n p a t)
    (ProductSerial.emit (evalV n p Uin) (bitCircL n p Uin)).val

omit n p in
private theorem reads_mono {g : Gt} {x y : ℕ} (h : g.Reads x) (hxy : x ≤ y) : g.Reads y := by
  cases g with
  | const b => trivial
  | not i => exact lt_of_lt_of_le h hxy
  | and i j => exact ⟨lt_of_lt_of_le h.1 hxy, lt_of_lt_of_le h.2 hxy⟩
  | xor i j => exact ⟨lt_of_lt_of_le h.1 hxy, lt_of_lt_of_le h.2 hxy⟩

theorem bitEval_spec_of_run (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (a : Fin (widthX n p) → ZMod 2)
    (hwf : WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin))
    (hout : Prm.bitOut n p Uin < Prm.widthX n p * Prm.wJ4 n p + (Prm.bitCirc n p Uin).length)
    (hrun : ∀ a : Fin (widthX n p) → ZMod 2,
      run (bitIn n p a) (widthX n p * wJ4 n p) (bitCirc n p Uin) (bitOut n p Uin) = oracleBitX n p Uin a) :
    (bitEval n p Uin a).val = oracleBitX n p Uin a ∧
      (bitEval n p Uin a).cost ≤
        widthX n p * wJ4 n p * (2 * evalV n p Uin + 2) +
          ((bitCirc n p Uin).length + 1) * (6 * evalV n p Uin + 8) := by
  have hlen : (bitCircL n p Uin).length = (bitCirc n p Uin).length + 1 := by
    simp [bitCircL]
  have hwfL : WF (widthX n p * wJ4 n p) (bitCircL n p Uin) := by
    refine WF_append hwf fun j hj => ?_
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    show (Gt.and (bitOut n p Uin) (bitOut n p Uin)).Reads _
    exact ⟨by omega, by omega⟩
  have hpow : widthX n p * wJ4 n p + (bitCircL n p Uin).length < 2 ^ evalV n p Uin := by
    have hh := Nat.le_pow_clog (by decide : 1 < 2)
      (widthX n p * wJ4 n p + (bitCircL n p Uin).length + 1)
    have hm : 2 ^ Nat.clog 2 (widthX n p * wJ4 n p + (bitCircL n p Uin).length + 1) ≤
        2 ^ evalV n p Uin :=
      Nat.pow_le_pow_right (by decide) (by unfold evalV EvaluateBit.width; omega)
    omega
  have hreads : ∀ g ∈ bitCircL n p Uin, g.Reads (2 ^ evalV n p Uin) := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    exact reads_mono (hwfL j hj) (by omega)
  have hv : 2 < 2 ^ evalV n p Uin :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 3)
      (Nat.pow_le_pow_right (by decide) (by unfold evalV EvaluateBit.width; omega))
  obtain ⟨h1, h2⟩ := BitEval.evalBits_spec (evalV n p Uin)
    (List.ofFn fun t : Fin (widthX n p * wJ4 n p) => bitIn n p a t) (bitCircL n p Uin)
    (by rw [List.length_ofFn]; exact hpow) hreads hv (by rw [hlen]; omega)
  rw [List.length_ofFn] at h1 h2
  have h2' : (bitEval n p Uin a).cost ≤
      widthX n p * wJ4 n p * (2 * evalV n p Uin + 2) +
        (bitCircL n p Uin).length * (6 * evalV n p Uin + 8) := h2
  rw [hlen] at h2'
  refine ⟨?_, h2'⟩
  have hin : (fun t => if h : t < widthX n p * wJ4 n p then
      (fun t : Fin (widthX n p * wJ4 n p) => bitIn n p a t) ⟨t, h⟩ else 0) = bitIn n p a := by
    funext t
    by_cases h : t < widthX n p * wJ4 n p
    · simp [h]
    · simp [h, bitIn, inBits]
  unfold bitEval
  rw [h1, BitEval.run_inputs, hin, hlen,
    show widthX n p * wJ4 n p + ((bitCirc n p Uin).length + 1) - 1 =
      widthX n p * wJ4 n p + (bitCirc n p Uin).length by omega]
  unfold bitCircL
  rw [run_get]
  show run (bitIn n p a) (widthX n p * wJ4 n p) (bitCirc n p Uin) (bitOut n p Uin) *
      run (bitIn n p a) (widthX n p * wJ4 n p) (bitCirc n p Uin) (bitOut n p Uin) = _
  rw [hrun a]
  have hsq : ∀ x : ZMod 2, x * x = x := by decide
  exact hsq _

/-- **Evaluating the written oracle circuit with charged memory access**: the evaluator returns
the oracle bit `oracleBitX U_in a` at every address, at a cost of at most
`A (2 v + 2) + (G + 1) (6 v + 8)` indexed bit operations (`A = X W₄` input wires, `G` gates,
`v = 3 + ⌈log₂(A + G + 2)⌉` the field width). -/
theorem bitEval_spec (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) :
    (bitEval n p Uin a).val = oracleBitX n p Uin a ∧
      (bitEval n p Uin a).cost ≤
        widthX n p * wJ4 n p * (2 * evalV n p Uin + 2) +
          ((bitCirc n p Uin).length + 1) * (6 * evalV n p Uin + 8) := by
  obtain ⟨hwf, _, _, hrun⟩ := bitCirc_spec n p Uin U hU
  exact bitEval_spec_of_run n p Uin a hwf (bitOut_lt n p Uin U hU) hrun

omit n p in
/-- The arithmetic of the evaluation bound. -/
theorem eval_arith (n T X W G v : ℕ) (hT : 2000 ≤ T) (hn : n ≤ T)
    (hX : X ≤ 2 * T ^ 3) (hW : W ≤ 141 * T ^ 4) (hG : G ≤ 2 ^ 35 * (2 ^ n) ^ 4 * T ^ 13)
    (hv : v = 3 + Nat.clog 2 (X * W + (G + 1) + 1)) :
    X * W * (2 * v + 2) + (G + 1) * (6 * v + 8) ≤ 2 ^ 43 * (2 ^ n) ^ 4 * T ^ 14 := by
  have hT1 : 1 ≤ T := by omega
  have hM : 1 ≤ (2 ^ n) ^ 4 := Nat.one_le_pow _ _ (Nat.two_pow_pos n)
  have p13 : 1 ≤ T ^ 13 := Nat.one_le_pow _ _ hT1
  have e7 : T ^ 7 ≤ T ^ 13 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hu : T ^ 13 ≤ (2 ^ n) ^ 4 * T ^ 13 := Nat.le_mul_of_pos_left _ hM
  have hlen' : G ≤ 2 ^ 35 * ((2 ^ n) ^ 4 * T ^ 13) := by rw [← mul_assoc]; exact hG
  have hXW : X * W ≤ 282 * T ^ 7 := by
    calc X * W ≤ (2 * T ^ 3) * (141 * T ^ 4) := Nat.mul_le_mul hX hW
      _ = 282 * T ^ 7 := by ring
  have hS : X * W + (G + 1) + 1 ≤ 2 ^ 36 * ((2 ^ n) ^ 4 * T ^ 13) := by omega
  have hle : (2 ^ n) ^ 4 * T ^ 13 ≤ 2 ^ (n * 4 + T * 13) := by
    rw [pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 13)
  have hclog : Nat.clog 2 (X * W + (G + 1) + 1) ≤ 36 + (n * 4 + T * 13) := by
    refine Nat.clog_le_of_le_pow ?_
    rw [pow_add]
    exact hS.trans (Nat.mul_le_mul_left _ hle)
  have hv6 : 6 * v + 8 ≤ 115 * T := by omega
  have h0 : 2 * v + 2 ≤ 6 * v + 8 := by omega
  have h1 : X * W * (2 * v + 2) + (G + 1) * (6 * v + 8) ≤ (X * W + (G + 1)) * (6 * v + 8) := by
    calc X * W * (2 * v + 2) + (G + 1) * (6 * v + 8)
        ≤ X * W * (6 * v + 8) + (G + 1) * (6 * v + 8) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (X * W) h0) _
      _ = (X * W + (G + 1)) * (6 * v + 8) := by ring
  calc X * W * (2 * v + 2) + (G + 1) * (6 * v + 8) ≤ (X * W + (G + 1)) * (6 * v + 8) := h1
    _ ≤ (2 ^ 36 * ((2 ^ n) ^ 4 * T ^ 13)) * (115 * T) := Nat.mul_le_mul (by omega) hv6
    _ = 115 * 2 ^ 36 * ((2 ^ n) ^ 4 * T ^ 14) := by ring
    _ ≤ 2 ^ 43 * ((2 ^ n) ^ 4 * T ^ 14) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ 43 * (2 ^ n) ^ 4 * T ^ 14 := by ring

/-- **Evaluating one bit of the written oracle circuit costs `N⁴ poly(n+p)` with memory access
charged**: at most `2^43 N⁴ T^14` indexed bit operations (`N = 2^n`, `T = 2000 (n + p + 1)`). -/
theorem bitEval_cost_le (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) :
    (bitEval n p Uin a).cost ≤ 2 ^ 43 * (2 ^ n) ^ 4 * Tb n p ^ 14 := by
  obtain ⟨-, hcost⟩ := bitEval_spec n p Uin U hU a
  obtain ⟨-, hlenB, -, -⟩ := bitCirc_spec n p Uin U hU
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
