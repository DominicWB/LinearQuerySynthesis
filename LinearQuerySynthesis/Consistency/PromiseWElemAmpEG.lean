import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Elem.AmpEG
import LinearQuerySynthesis.Consistency.PromiseWElemMainEG

/-! # Input promise: `Elem.AmpEG` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section Adj

variable {T : Type*} {K : ℕ} {W : Type*} [DecidableEq W] [Fintype W]

end Adj

section LiftL

variable {T : Type*} {K : ℕ} {A B : Type*} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]

end LiftL

section Alg

variable {Z Q : Type*} [Fintype Z] [DecidableEq Z] [Fintype Q] [DecidableEq Q]

end Alg

section Amp

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (dW : Fin n ↪ X)

end Amp

/--
 **Equal-register synthesis in elementary gates: clean isometry and joint channel with three calls, at the
precision parameter `p` and with the oracle compiled at `p`.** Under `RzSynth` there are `c ≥ 0`
and `k` such that for every `n` and `p`, with the rotation words of the parameters `(n, p)` (length
at most `ℓ = ⌈c (4n + 5p + 65)^k⌉`): the one-traversal circuit `ops`, data wires `dW` and address
adapter of `thm11_elementary_bit_block` at `(n, p)`, and the three-call circuit
`amp3Ops dW ops = call ++ R₀ ++ call† ++ R₁ ++ call` on the wires `X ⊕ Sc dW` (`X` the wires of
`ops`; `Sc dW` the two Hadamard ancillas and the reflection work wires), with

* `3 · (26 J + 106) ≤ 3 (4680 n + 106)` lookups, each one a lookup of `ops` relabelled into `X`
  (the forward and the adjoint calls query the same words);
* at most `4·10^6 Z^6` wires and `7·10^{10} Z^6 (ℓ + 1)` elementary gates, `Z = 1300 (n + p + 1)`;

for every unitary `U` on `n` qubits and every input `U_in` in `Matrix _ _ (DyC (Prm.inExp n p))` (fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`) satisfying `‖Exec.cm (Prm.inQC n p U_in) - U‖ ≤ Prm.tolW n p` (**the input promise of `thm11_elementary_bit_block` at
`p`**), with **every lookup of all three calls answered by the same Boolean function**, the address
adapter `adC` followed by `Prm.bitCirc n p U_in` (**the oracle compiled at `p`**, `qOracle n p`),
read on the wires `X`: the isometry `V` of the three-call circuit on the clean data satisfies
`‖V - J U‖ ≤ 2^{-p}/2` (`J` the data on the data wires `dWA dW`, every other wire `0`), and the
joint channel `ρ ↦ V ρ V†` on data and workspace is within diamond norm `2^{-p}` of
`ρ ↦ (J U) ρ (J U)†`.
-/
theorem thm11_elementary_amp_w (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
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
  obtain ⟨c, k, hc0, hw⟩ := rz_words hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hok, hlen⟩ := hw n p
  obtain ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, hlk, hJ, hwi, hg, hnIn, hWd, hwf, hlA, hcf,
    hb⟩ := thm11_elementary_bit_block_w n p hok hlen
  have hwi' : Fintype.card (CW Wr (Kq n p) (Aq n)) ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 :=
    hwi.trans (widthE_le n p)
  have hg' : EOps.gates ops ≤ 20000000000 * ((1300 * (n + p + 1)) ^ 6 *
      (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1)) := by
    have := hg.trans (gatesE_le n p _)
    rw [Nat.mul_assoc] at this
    exact this
  have hZ : 1 ≤ (1300 * (n + p + 1)) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hla := looks_amp3Ops dW ops
  refine ⟨wd, hlen, Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, by omega, hla, by omega,
    mem_amp3Ops dW ops, ?_, ?_, hnIn.trans (widthE_le n p), hWd, hwf, hlA, hcf, fun U Uin hU => ?_⟩
  · -- the wires
    have h1 := card_ampW dW
    generalize (1300 * (n + p + 1)) ^ 6 = A at hwi' hZ ⊢
    omega
  · -- the elementary gates
    have h1 := gates_amp3Ops dW ops
    have h4 : (1300 * (n + p + 1)) ^ 6 ≤ (1300 * (n + p + 1)) ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_assoc]
    generalize (1300 * (n + p + 1)) ^ 6 *
      (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) = P at hg' h4 ⊢
    generalize (1300 * (n + p + 1)) ^ 6 = A at hwi' hZ h4
    omega
  · obtain ⟨hbit, -, hB⟩ := hb U Uin hU
    refine ⟨hbit, ?_⟩
    -- the block error at `p`
    have h3 := εE_ηE n p
    have hδ : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops) -
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
      refine hB.trans ?_
      have e1 : (1 / 2 : ℝ) ^ (p + 1) = (1 / 2 : ℝ) ^ p / 2 := by rw [pow_succ]; ring
      rw [e1] at h3 ⊢
      linarith
    -- the clean isometry of the three calls
    have hcl0 := amp3_clean dW (qWord (qOracle n p Wd eIn adC adO Uin)) ops U.2 hδ
    have hs2 : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
    have hcl : ‖cleanV (dWA dW) (EOps.eval
          (fun t y => qWord (qOracle n p Wd eIn adC adO Uin) t (y ∘ Sum.inl)) (amp3Ops dW ops)) -
        cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
      refine hcl0.trans ?_
      have := mul_le_mul_of_nonneg_right hs2 hp0
      linarith
    refine ⟨hcl, ?_⟩
    -- the joint channel
    have hV := cleanV_isometry (dWA dW) (EOps.eval_mem_unitaryGroup
      (fun t y => qWord (qOracle n p Wd eIn adC adO Uin) t (y ∘ Sum.inl)) (amp3Ops dW ops))
    have hJU : (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))ᴴ *
        (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) = 1 := by
      have hUU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
        simpa [star_eq_conjTranspose] using U.2.1
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cleanJ (dWA dW))ᴴ,
        cleanJ_isometry (dWA dW), Matrix.one_mul, hUU]
    have h := isometric_channel_error (norm_le_one_of_isometry hV) (norm_le_one_of_isometry hJU) hcl
    have e3 : 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p := by ring
    rw [e3] at h
    exact h

end Elem

end LinearQuerySynthesis
