import LinearQuerySynthesis.Consistency.ElementaryQueryEval
import LinearQuerySynthesis.Consistency.BitCircInputs

/-! # Theorem A.1: size, generation and one-bit evaluation cost of the queried function, no adapter hypotheses -/

/-!
Manuscript, `oracle_synthesis_10-12-26.tex` l.861 (Theorem A.1): "The time to compile `f`, its
Boolean circuit size and the cost of evaluating one bit are each bounded by `N⁴ poly(n+p)` bit
operations or gates, as appropriate."

`Gen.qOracleC_length_closed`, `Gen.qOracleC_cost_closed`, `Gen.qEval_cost_le` assume
`n_In ≤ T⁸` and `W_d + 1 ≤ T⁴`, and `Gen.qEval_cost_le_adapter` assumes
`n_In ≤ 10⁶ (1300 (n+p+1))⁶` and `W_d = awq + 1`, for a generic adapter. Here the three clauses are
stated for the circuits that Theorem A.1 actually uses, with no hypothesis on their parameters.

* **`Elem.thm11_elementary_amp_query`**: the elementary circuit of `Elem.thm11_elementary_amp`
  (under `RzSynth`), with, for its own adapter (`n_In`, `W_d`, `eIn`, `cf`) and every promised
  input: the generated circuit `Gen.qOracleC` of the queried function is well formed on its
  `Kq + n_In W_d` input wires, has at most `2^36 N⁴ T^16` gates, is generated at a cost of at most
  `2^102 N⁴ T^24`, and the indexed evaluator `Gen.qEval` returns `qOracle q` on every query at a
  cost of at most `2^44 N⁴ T^17` (`N = 2^n`, `T = 2000 (n + p + 1)`).
* `Elem.thm11_elementary_amp_gen_closed_of_query`: the statement of
  `Elem.thm11_elementary_amp_gen_closed` follows from it.
* **`Gen.bitCircA_eval`**: for the circuit queried on the address buffer
  (`Consistency/AddressBuffer.lean`, `Prm.bitCircA` on exactly `widthX` input wires), the indexed
  evaluator returns the oracle bit on every address at a cost of at most `2^44 N⁴ T^17`; its size
  is `Prm.bitCircA_spec` (`≤ 2^36 N⁴ T^13`) and no counted generator of it is proved: the
  counted compiler `Gen.compileC` (cost `Elem.qOracleA_compileC`) returns the padded circuit `Prm.bitCirc`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix SLC

namespace Gen

open Exec SLC SLC.WExp Elem Refined RandomSubcubic

/-- **One bit of the function queried on the address buffer, evaluated with memory access
charged.** For every promised input `U_in` and every address `a` (the `widthX = Kq + awq` bits of
the address buffer): the indexed evaluator `BitEval.evalBits` on the serialised gate list of
`Prm.bitCircA U_in` returns the oracle bit `Prm.oracleBitX U_in a`, at a cost of at most
`2^44 N⁴ T^17` indexed bit operations (`N = 2^n`, `T = 2000 (n + p + 1)`). No hypothesis on the
parameters. -/
theorem bitCircA_eval (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (Prm.widthX n p) → ZMod 2) :
    (evalOut (Prm.widthX n p) a (Prm.bitCircA n p Uin) (Prm.bitOutA n p Uin)).val =
        Prm.oracleBitX n p Uin a ∧
      (evalOut (Prm.widthX n p) a (Prm.bitCircA n p Uin) (Prm.bitOutA n p Uin)).cost ≤
        2 ^ 44 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 17 := by
  obtain ⟨hwf, hlen, hle, hrun⟩ := Prm.bitCircA_spec n p Uin U hU
  have hout := Prm.bitOut_lt n p Uin U hU
  have ho : Prm.bitOutA n p Uin < Prm.widthX n p + (Prm.bitCircA n p Uin).length := by
    rw [hlen]; unfold Prm.bitOutA; omega
  obtain ⟨h1, h2⟩ := evalOut_spec a (Prm.bitCircA n p Uin) (Prm.bitOutA n p Uin) hwf ho
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact hrun a
  · have hTb := Prm.Tb_ge n p
    have hn : n ≤ Prm.Tb n p := by
      have : Prm.Tb n p = 2000 * (n + p + 1) := rfl
      omega
    have hX := Prm.widthX_le n p
    have hA : Prm.widthX n p ≤ 3 * Prm.Tb n p ^ 12 := by
      have h3 : Prm.Tb n p ^ 3 ≤ Prm.Tb n p ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hG : (Prm.bitCircA n p Uin).length ≤ 2 ^ 36 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 16 :=
      hle.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num)))
    have hvdef : outV (Prm.widthX n p) (Prm.bitCircA n p Uin) (Prm.bitOutA n p Uin) =
        3 + Nat.clog 2 (Prm.widthX n p + ((Prm.bitCircA n p Uin).length + 1) + 1) := by
      unfold outV EvaluateBit.width outCirc
      simp
    exact h2.trans (qeval_arith n _ _ _ _ hTb hn hA hG hvdef)

end Gen

namespace Elem

/-- **Theorem A.1 in elementary gates, three calls: size, compile cost and one-bit evaluation cost
of the queried function, for the circuit's own adapter.** The statement of `thm11_elementary_amp`
(under `RzSynth`) and, for the adapter of that circuit (its `n_In` input words of `W_d` bits in the
order `eIn`, with the coefficients `cf`) and every input `U_in` with entries in
`DyC (Prm.inExp n p)` within `2^{-800(n+p+1)}` of those of `U`: the Boolean circuit
`Gen.qOracleC n p U_in W_d n_In cs`, `cs = (cf (eIn i))_i`, of the queried function

* is well formed on its `Kq + n_In W_d` input wires and has at most `2^36 N⁴ T^16` gates,
* is generated at a cost of at most `2^102 N⁴ T^24` bit operations (cost model of `Exec.Cnt`),
* and is evaluated by the indexed evaluator `Gen.qEval` (memory access charged) on the mask bits
  and register words of every query `q`, returning `qOracle q`, at a cost of at most
  `2^44 N⁴ T^17` indexed bit operations

(`N = 2^n`, `T = 2000 (n + p + 1)`). There is no hypothesis on `n_In` or `W_d`: they are those of
the circuit. -/
theorem thm11_elementary_amp_query (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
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
        (adO = fun j : Fin (awq n p) => (convOut Wd eIn cf 0).getD j 0) ∧
        ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
        ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
          (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
            (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
          WF (Kq n p + nIn * Wd)
              (Gen.qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1 ∧
          (Gen.qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1.length ≤
            2 ^ 36 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 16 ∧
          (Gen.qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).cost ≤
            2 ^ 102 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 24 ∧
          ∀ q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr),
            run (SLC.qIn (Kq n p) nIn Wd (qMask q.1)
                (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))))
              (Kq n p + nIn * Wd)
              (Gen.qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1
              (Gen.qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.2 =
                qOracle n p Wd eIn adC adO Uin q ∧
            (Gen.qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
                SLC.qIn (Kq n p) nIn Wd (qMask q.1)
                  (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).val =
              qOracle n p Wd eIn adC adO Uin q ∧
            (Gen.qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
                SLC.qIn (Kq n p) nIn Wd (qMask q.1)
                  (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).cost ≤
              2 ^ 44 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 17) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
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
  obtain ⟨c, k, hc0, hw⟩ := thm11_elementary_amp hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hlen, Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, ⟨cf, hWd2, hcfb, hadC, hadO⟩, hb⟩ := hw n p
  have hnT : nIn ≤ Prm.Tb n p ^ 8 := nIn_le_Tb h7
  have hWdT : Wd + 1 ≤ Prm.Tb n p ^ 4 := by rw [h8]; exact awq_le_Tb n p
  refine ⟨wd, hlen, Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, ⟨cf, hWd2, hcfb, hadC, hadO, fun U Uin hU => ?_⟩, hb⟩
  obtain ⟨hrun, -⟩ := Gen.qOracleC_spec n p Wd eIn cf hWd2 hcfb Uin U hU
  refine ⟨(Gen.qEval_spec n p Wd eIn cf hWd2 hcfb Uin U hU
      (Classical.arbitrary _)).1,
    Gen.qOracleC_length_closed n p Wd eIn cf hWd2 hcfb Uin U hU hnT hWdT,
    Gen.qOracleC_cost_closed n p Wd eIn cf hWd2 hcfb Uin U hU hnT hWdT, fun q => ?_⟩
  obtain ⟨-, hval, -⟩ := Gen.qEval_spec n p Wd eIn cf hWd2 hcfb Uin U hU q
  refine ⟨?_, ?_, Gen.qEval_cost_le n p Wd eIn cf hWd2 hcfb Uin U hU hnT hWdT q⟩
  · rw [hrun q, hadC, hadO]
  · rw [hval, hadC, hadO]

/-- **The statement of `thm11_elementary_amp_gen_closed` follows** from
`thm11_elementary_amp_query`, with `cs = (cf (eIn i))_i`. -/
theorem thm11_elementary_amp_gen_closed_of_query (hRz : RzSynth) :
    ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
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
          (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
            (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
          (∀ q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr),
            run (SLC.qIn (Kq n p) nIn Wd (qMask q.1)
                (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))))
              (Kq n p + nIn * Wd) (Gen.qOracleC n p Uin Wd nIn cs).val.1
              (Gen.qOracleC n p Uin Wd nIn cs).val.2 = qOracle n p Wd eIn adC adO Uin q) ∧
          (Gen.qOracleC n p Uin Wd nIn cs).cost ≤
            2 ^ 102 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 24) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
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
  obtain ⟨c, k, hc0, hw⟩ := thm11_elementary_amp_query hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hlen, Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, ⟨cf, hWd2, hcfb, hadC, hadO, hq⟩, hb⟩ := hw n p
  refine ⟨wd, hlen, Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, ⟨cf, hWd2, hcfb, hadC, hadO⟩, ⟨List.ofFn fun i => (cf (eIn i) : ℤ), List.length_ofFn,
      fun U Uin hU => ?_⟩, hb⟩
  obtain ⟨-, -, hcost, hall⟩ := hq U Uin hU
  exact ⟨fun q => (hall q).1, hcost⟩

end Elem

end LinearQuerySynthesis
