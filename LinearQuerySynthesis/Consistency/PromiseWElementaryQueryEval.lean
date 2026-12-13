import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Consistency.ElementaryQueryEval
import LinearQuerySynthesis.Consistency.PromiseWGenQOracleC
import LinearQuerySynthesis.Consistency.PromiseWBitCircBasics

/-! # Input promise: `Consistency.ElementaryQueryEval` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix SLC

namespace SLC


end SLC

namespace Gen

open Exec SLC SLC.WExp Elem Refined RandomSubcubic

/--  **The number of gates of the generated queried function.** -/
theorem qOracleC_length_w (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1.length ≤
      convG nIn Wd + 1 + Prm.widthX n p * Prm.wJ4 n p + 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 := by
  have hC0 : ((0 : ℕ) : ℤ) < 2 ^ (Wd - 1) := by exact_mod_cast Nat.two_pow_pos _
  obtain ⟨-, hlenA, -, -⟩ := convGs_facts eIn cf 0 hWd hcf hC0
  obtain ⟨-, hlenB, -, -⟩ := Prm.bitCirc_spec_w n p Uin U hU
  rw [qOracleC_val, length_qcomp]
  omega

/--  **The generated queried function has `N⁴ poly(n+p)` gates**: at most `2^36 N⁴ T^16`. -/
theorem qOracleC_length_closed_w (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ}
    (Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p)
    (hnIn : nIn ≤ Prm.Tb n p ^ 8) (hWdT : Wd + 1 ≤ Prm.Tb n p ^ 4) :
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1.length ≤
      2 ^ 36 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 16 := by
  have h := qOracleC_length_w n p Wd eIn cf hWd hcf Uin U hU
  have hX := Prm.widthX_le n p
  have hW := Prm.wJ4_le n p
  have hTb := Prm.Tb_ge n p
  generalize Prm.Tb n p = T at *
  generalize Prm.widthX n p = X at *
  generalize Prm.wJ4 n p = W at *
  have hT : 1 ≤ T := by omega
  have hM : 1 ≤ (2 ^ n) ^ 4 := Nat.one_le_pow _ _ (Nat.two_pow_pos n)
  have p8 : 1 ≤ T ^ 8 := Nat.one_le_pow _ _ hT
  have p16 : 1 ≤ T ^ 16 := Nat.one_le_pow _ _ hT
  have e7 : T ^ 7 ≤ T ^ 16 := Nat.pow_le_pow_right hT (by norm_num)
  have hu : T ^ 16 ≤ (2 ^ n) ^ 4 * T ^ 16 := Nat.le_mul_of_pos_left _ hM
  have h13 : (2 ^ n) ^ 4 * T ^ 13 ≤ (2 ^ n) ^ 4 * T ^ 16 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (by norm_num))
  have hXW : X * W ≤ 282 * T ^ 7 := by
    calc X * W ≤ (2 * T ^ 3) * (141 * T ^ 4) := Nat.mul_le_mul hX hW
      _ = 282 * T ^ 7 := by ring
  have hcv : convG nIn Wd ≤ 26 * T ^ 16 := by
    unfold convG
    calc 2 + 6 * Wd ^ 2 * (3 * nIn + 1) ≤ 2 + 6 * (T ^ 4) ^ 2 * (4 * T ^ 8) := by
          gcongr <;> omega
      _ = 2 + 24 * T ^ 16 := by ring
      _ ≤ 26 * T ^ 16 := by omega
  rw [mul_assoc] at h ⊢
  omega

/--
 **One bit of the queried function of the elementary circuit, evaluated with memory access
charged.** For the address adapter of coefficients `cf` and every promised input `U_in`: the
indexed evaluator on the generated circuit `Gen.qOracleC` (adapter followed by `Prm.bitCirc`) and
the mask bits and register words of a query `q` returns `qOracle q`, at a cost of at most
`A (2 v + 2) + (G + 1)(6 v + 8)` indexed bit operations (`A = K + n_In W_d` input wires, `G` the
gates of the generated circuit, `v` the field width).
-/
theorem qEval_spec_w (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p)
    (q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr)) :
    WF (Kq n p + nIn * Wd) (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1 ∧
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).val =
      qOracle n p Wd eIn (convGs Wd eIn cf 0) (fun j => (convOut Wd eIn cf 0).getD j 0) Uin q ∧
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).cost ≤
      (Kq n p + nIn * Wd) *
          (2 * qEvalV n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) + 2) +
        ((qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1.length + 1) *
          (6 * qEvalV n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) + 8) := by
  exact qEval_spec_of_run n p Wd eIn cf hWd hcf Uin q
    (Prm.bitCirc_spec_w n p Uin U hU).1 (Prm.bitOut_lt_w n p Uin U hU)
    ((qOracleC_spec_w n p Wd eIn cf hWd hcf Uin U hU).1 q)

/--
 **Evaluating one bit of the queried function of the elementary circuit costs `N⁴ poly(n+p)`
with memory access charged**: at most `2^44 N⁴ T^17` indexed bit operations (`N = 2^n`,
`T = 2000 (n + p + 1)`), for `n_In ≤ T⁸` and `W_d + 1 ≤ T⁴`.
-/
theorem qEval_cost_le_w (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p)
    (hnIn : nIn ≤ Prm.Tb n p ^ 8) (hWdT : Wd + 1 ≤ Prm.Tb n p ^ 4)
    (q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr)) :
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).cost ≤
      2 ^ 44 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 17 := by
  obtain ⟨-, -, hcost⟩ := qEval_spec_w n p Wd eIn cf hWd hcf Uin U hU q
  have hG := qOracleC_length_closed_w n p Wd eIn cf hWd hcf Uin U hU hnIn hWdT
  have hn : n ≤ Prm.Tb n p := by
    have : Prm.Tb n p = 2000 * (n + p + 1) := rfl
    omega
  have hTb := Prm.Tb_ge n p
  have hK : Kq n p ≤ Prm.widthX n p := by
    have : Kq n p + awq n p = Prm.widthX n p := rfl
    omega
  have hX := Prm.widthX_le n p
  have hA : Kq n p + nIn * Wd ≤ 3 * Prm.Tb n p ^ 12 := by
    have h1 : nIn * Wd ≤ Prm.Tb n p ^ 8 * Prm.Tb n p ^ 4 := Nat.mul_le_mul hnIn (by omega)
    have h2 : Prm.Tb n p ^ 8 * Prm.Tb n p ^ 4 = Prm.Tb n p ^ 12 := by ring
    have h3 : Prm.Tb n p ^ 3 ≤ Prm.Tb n p ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hvdef : qEvalV n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) =
      3 + Nat.clog 2 (Kq n p + nIn * Wd +
        ((qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1.length + 1) + 1) := by
    unfold qEvalV outV EvaluateBit.width outCirc
    simp
  exact hcost.trans (qeval_arith n _ _ _ _ hTb hn hA hG hvdef)

/--
 **The same bound for the adapter of the elementary circuit of the equal-register construction**: the two size
conditions of `qEval_cost_le_w` hold for the number `nIn` of logical adapter sources (`nIn * Wd` Boolean adapter input wires; full evaluator arity `Kq n p + nIn * Wd`) and the adapter word width `Wd`
of `Elem.thm11_elementary_amp_gen_w` (`PromiseWElemUnifEG.lean:38`, `n_In ≤ 10⁶ (1300 (n+p+1))⁶`, `W_d = awq + 1`), by
`Elem.nIn_le_Tb` and `Elem.awq_le_Tb`.
-/
theorem qEval_cost_le_adapter_w (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p)
    (hnIn : nIn ≤ 1000000 * (1300 * (n + p + 1)) ^ 6) (hWdq : Wd = awq n p + 1)
    (q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr)) :
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).cost ≤
      2 ^ 44 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 17 :=
  qEval_cost_le_w n p Wd eIn cf hWd hcf Uin U hU (Elem.nIn_le_Tb hnIn)
    (by rw [hWdq]; exact Elem.awq_le_Tb n p) q

end Gen

end LinearQuerySynthesis
