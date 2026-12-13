import LinearQuerySynthesis.Elem.UnifEG
import LinearQuerySynthesis.Consistency.AddressBuffer

/-! # Equal-register synthesis: the clean block with the rotation words of the cited synthesis (no supplied words) -/

/-!
## Discharging the supplied rotation words `WordsOK` from `RzSynth`

`checks/Endpoints.lean` reports `Elem.thm11_elementary_bit_block`, which takes rotation words as a
hypothesis (`WordsOK wd η`, with a length bound). The manuscript obtains the words from the cited
synthesis (Appendix E.5, single-qubit rotation synthesis).

* The command `#no_words_ok` (in `checks/ConsistencyEndpoints.lean`) checks,
  on the elaborated statements, that the existing `_rz` endpoints
  `Elem.thm11_elementary_rz`, `Elem.thm11_elementary_bit_rz`, `Elem.thm11_elementary_clean1`,
  `Elem.thm11_elementary_amp`, `Elem.thm11_elementary_amp_gen`,
  `Elem.thm11_elementary_addr_block_rz`, `Elem.thm11_elementary_addr_bit_rz` mention `RzSynth` and
  do not mention `WordsOK`: they are the statements in which that assumption is removed.
* **`Elem.thm11_elementary_bit_block_rz`**: the clean-block statement of
  `thm11_elementary_bit_block` itself with the words taken from `RzSynth` (precision `ηE n p`,
  block within `2^{-p}/8` of `U`); the package had this only inside the proofs of
  `thm11_elementary_clean1` and `thm11_elementary_amp`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-- **Equal-register synthesis in elementary gates with the compiled Boolean oracle: the clean block, with the
rotation synthesis.** `thm11_elementary_bit_block` with the rotation words of `RzSynth` at the
precision `ηE n p` (no words are supplied): there are `c ≥ 0` and `k` such that for every `n`, `p`,
with words of length at most `ℓ = ⌈c (4n + 5p + 65)^k⌉`, the circuit, data wires and adapter of
`thm11_elementary_bit_block` have at most `gatesE n p ℓ` elementary gates, and for every unitary
`U` and promised input `U_in` the isometry `V = cleanV dW M` of the circuit on the clean data has
its clean block `J† V` within `2^{-p}/8` of `U` in operator norm. -/
theorem thm11_elementary_bit_block_rz (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr (Kq n p) (Aq n)) ≤ widthE n p ∧
      EOps.gates ops ≤ gatesE n p ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ ∧
      nIn ≤ widthE n p ∧ Wd = awq n p + 1 ∧ WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      (∃ cf : Aq n ⊕ Wr → ℕ, 2 ≤ Wd ∧ (∀ v, (cf v : ℤ) < 2 ^ (Wd - 1)) ∧ adC = convGs Wd eIn cf 0 ∧
        adO = fun j : Fin (awq n p) => (convOut Wd eIn cf 0).getD j 0) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        (cleanV dW (EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops))ᴴ *
            cleanV dW (EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops) = 1 ∧
        ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops) -
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
  obtain ⟨c, k, hc0, hw⟩ := rz_words hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hok, hlen⟩ := hw n p
  obtain ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5, h6, h7, h8, h9, hb⟩ :=
    thm11_elementary_bit_block n p hok hlen
  refine ⟨wd, hlen, Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, fun U Uin hU => ?_⟩
  obtain ⟨hbit, hV, hB⟩ := hb U Uin hU
  refine ⟨hbit, hV, hB.trans ?_⟩
  have h3 := εE_ηE n p
  have e1 : (1 / 2 : ℝ) ^ (p + 1) = (1 / 2 : ℝ) ^ p / 2 := by rw [pow_succ]; ring
  rw [e1] at h3 ⊢
  linarith

end Elem

end LinearQuerySynthesis
