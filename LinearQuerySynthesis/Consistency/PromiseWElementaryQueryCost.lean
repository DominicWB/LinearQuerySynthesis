import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Consistency.ElementaryQueryCost
import LinearQuerySynthesis.Consistency.PromiseWElemUnifEG
import LinearQuerySynthesis.Consistency.PromiseWBitCircBasics

/-! # Input promise: `Consistency.ElementaryQueryCost` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis


open Matrix SLC


namespace Gen

open Exec SLC SLC.WExp Elem

/--
 **The numbers of the generator have at most `2 T⁴` bits**, under the operator-norm promise `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p`, for `n_In ≤ T⁸` logical adapter sources (`n_In * W_d` Boolean adapter input wires;
full evaluator arity `Kq n p + n_In * W_d`) and adapter words of `W_d < T⁴` bits.
-/
theorem qZb_le_w (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p)
    (Wd nIn : ℕ) (hnIn : nIn ≤ Prm.Tb n p ^ 8) (hWd : Wd + 1 ≤ Prm.Tb n p ^ 4) :
    qZb n p Uin Wd nIn ≤ 2 * Prm.Tb n p ^ 4 := by
  obtain ⟨-, hlenB, -, -⟩ := Prm.bitCirc_spec_w n p Uin U hU
  have hout := Prm.bitOut_lt_w n p Uin U hU
  have hX := Prm.widthX_le n p
  have hW := Prm.wJ4_le n p
  have hTb := Prm.Tb_ge n p
  have hKq : Kq n p ≤ Prm.widthX n p := by
    have : Kq n p + awq n p = Prm.widthX n p := rfl
    omega
  have hn : n ≤ Prm.Tb n p := by
    have : Prm.Tb n p = 2000 * (n + p + 1) := rfl
    omega
  unfold qZb qSz
  generalize Prm.Tb n p = T at *
  generalize (Prm.bitCirc n p Uin).length = len at *
  generalize Prm.bitOut n p Uin = bo at *
  generalize Prm.widthX n p = X at *
  generalize Prm.wJ4 n p = W at *
  generalize Kq n p = K at *
  have hT : 1 ≤ T := by omega
  have hM : 1 ≤ (2 ^ n) ^ 4 := Nat.one_le_pow _ _ (Nat.two_pow_pos n)
  have p16 : 1 ≤ T ^ 16 := Nat.one_le_pow _ _ hT
  have p8 : 1 ≤ T ^ 8 := Nat.one_le_pow _ _ hT
  have e3 : T ^ 3 ≤ T ^ 16 := Nat.pow_le_pow_right hT (by norm_num)
  have e4 : T ^ 4 ≤ T ^ 16 := Nat.pow_le_pow_right hT (by norm_num)
  have e7 : T ^ 7 ≤ T ^ 16 := Nat.pow_le_pow_right hT (by norm_num)
  have e8 : T ^ 8 ≤ T ^ 16 := Nat.pow_le_pow_right hT (by norm_num)
  have e12 : T ^ 12 ≤ T ^ 16 := Nat.pow_le_pow_right hT (by norm_num)
  have hu : T ^ 16 ≤ (2 ^ n) ^ 4 * T ^ 16 := Nat.le_mul_of_pos_left _ hM
  have h13 : (2 ^ n) ^ 4 * T ^ 13 ≤ (2 ^ n) ^ 4 * T ^ 16 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (by norm_num))
  have hlen' : len ≤ 2 ^ 35 * ((2 ^ n) ^ 4 * T ^ 13) := by rw [← mul_assoc]; exact hlenB
  have hnW : nIn * Wd ≤ T ^ 12 := by
    calc nIn * Wd ≤ T ^ 8 * T ^ 4 := Nat.mul_le_mul hnIn (by omega)
      _ = T ^ 12 := by ring
  have hXW : X * W ≤ 282 * T ^ 7 := by
    calc X * W ≤ (2 * T ^ 3) * (141 * T ^ 4) := Nat.mul_le_mul hX hW
      _ = 282 * T ^ 7 := by ring
  have hcv : convG nIn Wd ≤ 26 * T ^ 16 := by
    unfold convG
    calc 2 + 6 * Wd ^ 2 * (3 * nIn + 1) ≤ 2 + 6 * (T ^ 4) ^ 2 * (4 * T ^ 8) := by
          gcongr <;> omega
      _ = 2 + 24 * T ^ 16 := by ring
      _ ≤ 26 * T ^ 16 := by omega
  have hS : K + nIn + nIn * Wd + convG nIn Wd + 4 * nIn + 2 * Wd + X + X * W + W + len + bo + 10 ≤
      2 ^ 37 * ((2 ^ n) ^ 4 * T ^ 16) := by
    omega
  have hlt : (2 ^ n) ^ 4 * T ^ 16 < 2 ^ (n * 4 + T * 16) := by
    rw [pow_add, pow_mul, pow_mul]
    exact Nat.mul_lt_mul_of_le_of_lt le_rfl
      (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)) (by positivity)
  have hsz : (K + nIn + nIn * Wd + convG nIn Wd + 4 * nIn + 2 * Wd + X + X * W + W + len + bo +
      10).size ≤ 37 + (n * 4 + T * 16) := by
    rw [Nat.size_le, pow_add]
    exact lt_of_le_of_lt hS (Nat.mul_lt_mul_of_pos_left hlt (by positivity))
  have h3 : T ≤ T ^ 3 := Nat.le_self_pow (by norm_num) T
  have h4 : T ^ 4 = T ^ 3 * T := by ring
  have h5 : 2000 * T ≤ T ^ 3 * T := Nat.mul_le_mul_right _ (by omega)
  omega

/--
 **The counted generator of the queried function costs `N⁴ poly(n+p)`**: under the operator-norm promise `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p`, `2 ≤ W_d`, and `cf v < 2^(W_d - 1)` for every supplied coefficient, at most
`2^102 N⁴ T^24` bit operations (`N = 2^n`, `T = 2000 (n + p + 1)`), for `n_In ≤ T⁸` logical adapter sources (`n_In * W_d` Boolean adapter input wires;
full evaluator arity `Kq n p + n_In * W_d`) and adapter words of `W_d < T⁴` bits, in the cost model of `Gen.compileC`.
-/
theorem qOracleC_cost_closed_w (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ}
    (Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p)
    (hnIn : nIn ≤ Prm.Tb n p ^ 8) (hWdT : Wd + 1 ≤ Prm.Tb n p ^ 4) :
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).cost ≤
      2 ^ 102 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 24 := by
  have hTb := Prm.Tb_ge n p
  exact (qOracleC_spec_w n p Wd eIn cf hWd hcf Uin U hU).2.trans
    (closed_arith _ _ nIn Wd _ _ _ (Nat.one_le_pow _ _ (Nat.two_pow_pos n)) (by omega) hnIn hWdT
      (Prm.widthX_le n p) (Prm.wJ4_le n p) (qZb_le_w n p Uin U hU Wd nIn hnIn hWdT))

end Gen

namespace Elem

/--
 **Equal-register synthesis in elementary gates, three calls, with the queried function generated at a
closed cost.** `thm11_elementary_amp_gen` with the cost of the counted generator
`Gen.qOracleC n p U_in W_d n_In cs` bounded by `2^102 N⁴ T^24` bit operations
(`N = 2^n`, `T = 2000 (n + p + 1)`).
-/
theorem thm11_elementary_amp_gen_closed_w (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops ≤ 4680 * n + 106 ∧
      EOps.looks (amp3Ops dW ops) = 3 * EOps.looks ops ∧
      EOps.looks (amp3Ops dW ops) ≤ 3 * (4680 * n + 106) ∧
      (∀ o ∈ amp3Ops dW ops, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      Fintype.card (CW Wr (Kq n p) (Aq n) ⊕ Sc dW) ≤ 4000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates (amp3Ops dW ops) ≤ 70000000000 * (1300 * (n + p + 1)) ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      nIn ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧ Wd = awq n p + 1 ∧
      WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      (∃ cf : Aq n ⊕ Wr → ℕ, 2 ≤ Wd ∧ (∀ v, (cf v : ℤ) < 2 ^ (Wd - 1)) ∧ adC = convGs Wd eIn cf 0 ∧
        adO = fun j : Fin (awq n p) => (convOut Wd eIn cf 0).getD j 0) ∧
      (∃ cs : List ℤ, cs.length = nIn ∧
        ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
        ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
          (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
          (∀ q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr),
            run (SLC.qIn (Kq n p) nIn Wd (qMask q.1)
                (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))))
              (Kq n p + nIn * Wd) (Gen.qOracleC n p Uin Wd nIn cs).val.1
              (Gen.qOracleC n p Uin Wd nIn cs).val.2 = qOracle n p Wd eIn adC adO Uin q) ∧
          (Gen.qOracleC n p Uin Wd nIn cs).cost ≤
            2 ^ 102 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 24) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (qOracle n p Wd eIn adC adO Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (qOracle n p Wd eIn adC adO Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨c, k, hc0, hw⟩ := thm11_elementary_amp_gen_w hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hlen, Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, ⟨cf, hWd2, hcfb, hadC, hadO⟩, ⟨cs, hcs, hgen⟩, hb⟩ := hw n p
  refine ⟨wd, hlen, Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, ⟨cf, hWd2, hcfb, hadC, hadO⟩, ⟨cs, hcs, fun U Uin hU => ?_⟩, hb⟩
  obtain ⟨hrun, hcost⟩ := hgen U Uin hU
  refine ⟨hrun, hcost.trans ?_⟩
  have hTb := Prm.Tb_ge n p
  have hWdT : Wd + 1 ≤ Prm.Tb n p ^ 4 := by rw [h8]; exact awq_le_Tb n p
  exact Gen.closed_arith _ _ nIn Wd _ _ _ (Nat.one_le_pow _ _ (Nat.two_pow_pos n)) (by omega)
    (nIn_le_Tb h7) hWdT (Prm.widthX_le n p) (Prm.wJ4_le n p)
    (Gen.qZb_le_w n p Uin U hU Wd nIn (nIn_le_Tb h7) hWdT)

end Elem

end LinearQuerySynthesis
