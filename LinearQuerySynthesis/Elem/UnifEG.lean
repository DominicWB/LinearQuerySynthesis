/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.AmpEG
import LinearQuerySynthesis.Elem.RzGen
import LinearQuerySynthesis.Gen.QOracleC

/-!
# Equal-register synthesis in elementary gates: three calls, with the queried function generated

`thm11_elementary_amp` with, on the classical side, **the generated queried function**: the
address adapter of the circuit is `convGs` of explicit coefficients `cf` (in the order `eIn`), and
the counted generator `Gen.qOracleC n p U_in W_d n_In cs` of the list `cs = (cf (eIn i))_i` composes
the adapter with the compiled oracle circuit of `Gen.compileC` into one Boolean circuit which, on the
mask bits and the register words of every query, computes `qOracle` exactly, at a cost of at most
`2^101 N⁴ T²³` bit operations plus a polynomial number of operations on `qZb`-bit numbers
(`Gen.qOracleC_spec`).

* **`thm11_elementary_amp_gen`**: the statement, under `RzSynth`.
* Under the costed synthesis interface `RzGen` (`Elem/RzGen.lean`) the statement holds with
  `hRz := G.rzSynth` (`RzGen.rzSynth`), the words being `G.words t`.

**What is not generated.** The elementary gate list `ops`, its wire type and numbering, the order
`eIn` of the adapter's input wires and the coefficients `cf` of the register wires are still given
by the existence proof of `thm11_elementary_bit_block`; a counted generator of them (and of the
dyadic angles of the rotation words, for `RzGen`) is the remaining part of the uniform generation.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-- **Equal-register synthesis in elementary gates: three calls at the precision parameter `p`, with the queried
function generated on the classical side.** The statement of `thm11_elementary_amp`, and a list
`cs` of the `n_In` adapter coefficients such that, for every input `U_in` with entries in
`DyC (Prm.inExp n p)` within `2^{-800(n+p+1)}` of those of `U`, the counted generator
`Gen.qOracleC n p U_in W_d n_In cs` returns one Boolean circuit and an output wire which compute
the queried function `qOracle n p W_d eIn adC adO U_in` on every query (mask bits, then register
words), at a cost of at most `2^101 N⁴ T²³` plus
`(100 (n_In + 1)(W_d + 1)² + 2 convG + 2^36 N⁴ T^13 + X W (W_d + X W + 7) + 11) · cB(qZb)` bit
operations. -/
theorem thm11_elementary_amp_gen (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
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
            2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) +
              (100 * (nIn + 1) * (Wd + 1) ^ 2 + 2 * convG nIn Wd +
                2 * (2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13) +
                Prm.widthX n p * Prm.wJ4 n p * (Wd + Prm.widthX n p * Prm.wJ4 n p + 7) + 11) *
                Gen.cB (Gen.qZb n p Uin Wd nIn)) ∧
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
  refine ⟨wd, hlen, Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, ⟨cf, hWd2, hcfb, hadC, hadO⟩, ⟨List.ofFn fun i => (cf (eIn i) : ℤ), List.length_ofFn,
      fun U Uin hU => ?_⟩, hb⟩
  obtain ⟨hrun, hcost⟩ := Gen.qOracleC_spec n p Wd eIn cf hWd2 hcfb Uin U hU
  refine ⟨fun q => ?_, hcost⟩
  rw [hrun q, hadC, hadO]

end Elem

end LinearQuerySynthesis
