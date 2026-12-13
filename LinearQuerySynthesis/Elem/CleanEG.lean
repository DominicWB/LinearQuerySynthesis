/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.MainEG

/-!
# Equal-register synthesis in elementary gates: clean isometry and joint channel with one traversal

`thm11_elementary_bit_block` exports, for the elementary circuit with its queries answered by the
address adapter followed by the compiled circuit `Prm.bitCirc U_in`, the isometry `V` of the
circuit on the clean data, the clean embedding `J` (the data on the data wires, every other wire
`0`) and the clean block `B = J† V`, with `‖B - U‖ ≤ δ`. A block bound alone gives a clean isometry
of error `O(√δ)`: for isometries `V`, `J` and a unitary `U`,
`(V - JU)†(V - JU) = 2I - B†U - U†B = (U - B)†U + U†(U - B)`, so `‖V - JU‖² ≤ 2‖B - U‖`.
At the precision parameter `2p` (`δ ≤ 2^{-2p}/8`) this is `2^{-p}/2`, and the joint channel on data
and workspace is within `2^{-p}` (`isometric_channel_error`), with one traversal of the circuit.

* `iso_sub_gram`, **`norm_iso_sub_sq_le`**: the identity and the bound.
* `rz_words`: rotation words within `ηE n p` of length `⌈c (4n + 5p + 65)^k⌉` from `RzSynth`.
* **`thm11_elementary_clean1`**: the elementary circuit **compiled at the precision parameter
  `2p`**: input `U_in` with entries in `DyC (Prm.inExp n (2p))` within `2^{-800(n+2p+1)}` of those of
  `U`, every query answered by the adapter and `Prm.bitCirc` of the parameters `(n, 2p)`, at most
  `4680 n + 106` queries; clean isometry error at most `2^{-p}/2` and joint-channel diamond error at
  most `2^{-p}`. It is not a statement about the oracle compiled at `p`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### Isometries with a close block -/

section Iso

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
/-- **The Gram identity**: for isometries `V`, `J` and a unitary `U`, with `B = J† V`,
`(V - JU)†(V - JU) = 2I - B†U - U†B = (U - B)†U + U†(U - B)`. -/
theorem iso_sub_gram {V J : Matrix Y X ℂ} (hV : Vᴴ * V = 1) (hJ : Jᴴ * J = 1) {U : Matrix X X ℂ}
    (hU : Uᴴ * U = 1) :
    (V - J * U)ᴴ * (V - J * U) = (2 : ℂ) • (1 : Matrix X X ℂ) - (Jᴴ * V)ᴴ * U - Uᴴ * (Jᴴ * V) ∧
      (V - J * U)ᴴ * (V - J * U) = (U - Jᴴ * V)ᴴ * U + Uᴴ * (U - Jᴴ * V) := by
  have e1 : (V - J * U)ᴴ * (V - J * U) =
      Vᴴ * V - (Jᴴ * V)ᴴ * U - Uᴴ * (Jᴴ * V) + Uᴴ * (Jᴴ * J) * U := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hV, hJ, Matrix.mul_one, hU] at e1
  refine ⟨e1.trans ?_, e1.trans ?_⟩
  · rw [two_smul]; abel
  · rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hU]; abel

/-- **A close block gives a close isometry**: `‖V - JU‖² ≤ 2 ‖J† V - U‖`. -/
theorem norm_iso_sub_sq_le {V J : Matrix Y X ℂ} (hV : Vᴴ * V = 1) (hJ : Jᴴ * J = 1)
    {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) :
    ‖V - J * U‖ ^ 2 ≤ 2 * ‖Jᴴ * V - U‖ := by
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  have hUn : ‖U‖ ≤ 1 := norm_le_one_of_isometry hUU
  have hUh : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUn
  rw [← norm_conjTranspose_mul_self', (iso_sub_gram hV hJ hUU).2]
  have hB : ‖U - Jᴴ * V‖ = ‖Jᴴ * V - U‖ := norm_sub_rev _ _
  calc ‖(U - Jᴴ * V)ᴴ * U + Uᴴ * (U - Jᴴ * V)‖
      ≤ ‖(U - Jᴴ * V)ᴴ‖ * ‖U‖ + ‖Uᴴ‖ * ‖U - Jᴴ * V‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le' _ _) (norm_mul_le' _ _))
    _ ≤ ‖U - Jᴴ * V‖ * 1 + 1 * ‖U - Jᴴ * V‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
    _ = 2 * ‖Jᴴ * V - U‖ := by rw [hB]; ring

end Iso

/-! ### Rotation words from the rotation synthesis -/

/-- **Rotation words within `ηE n p`** of length at most `⌈c (4n + 5p + 65)^k⌉`, from `RzSynth`. -/
theorem rz_words (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG, WordsOK wd (ηE n p) ∧
      ∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ := by
  obtain ⟨c, k, hw⟩ := hRz.words
  refine ⟨max c 0, k, le_max_right _ _, fun n p => ?_⟩
  obtain ⟨wd, hok, hlen⟩ := hw (ηE n p) (ηE_pos n p) (ηE_le_one n p)
  refine ⟨wd, hok, fun β => (hlen β).trans (Nat.ceil_mono ?_)⟩
  have h0 := logb_ηE_nonneg n p
  have h1 : Real.logb 2 (1 / ηE n p) + 1 ≤ ((4 * n + 5 * p + 65 : ℕ) : ℝ) := by
    have := logb_ηE_le n p
    push_cast
    linarith
  calc c * (Real.logb 2 (1 / ηE n p) + 1) ^ k
      ≤ max c 0 * (Real.logb 2 (1 / ηE n p) + 1) ^ k :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max c 0 * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k := by gcongr

/-! ### One traversal at the precision parameter `2p` -/

/-- **Equal-register synthesis in elementary gates: clean isometry and joint channel, one traversal, compiled at
precision `2p`.** Under `RzSynth` there are `c ≥ 0` and `k` such that for every `n` and `p`, with
the rotation words of the parameters `(n, 2p)` (length at most `⌈c (4n + 10p + 65)^k⌉`): the
elementary circuit, data wires and address adapter of `thm11_elementary_bit_block` at `(n, 2p)`
(at most `4680 n + 106` queries, `10^6 Z^6` wires, `2·10^{10} Z^6 (ℓ + 1)` elementary gates,
`Z = 1300 (n + 2p + 1)`); for every unitary `U` on `n` qubits and every input `U_in` of entries in
`DyC (Prm.inExp n (2p))` within `2^{-800(n+2p+1)}` of those of `U`, with every query answered by the
adapter followed by `Prm.bitCirc` **of the parameters `(n, 2p)`**, the isometry `V` of the circuit
on the clean data satisfies `‖V - J U‖ ≤ 2^{-p}/2` (`J` the clean embedding: data on the data
wires, every other wire `0`), and the joint channel `ρ ↦ V ρ V†` on data and workspace is within
diamond norm `2^{-p}` of `ρ ↦ (J U) ρ (J U)†`. -/
theorem thm11_elementary_clean1 (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 10 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n (2 * p)) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n (2 * p)) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n (2 * p)) → ℕ),
      EOps.looks ops ≤ 4680 * n + 106 ∧
      Fintype.card (CW Wr (Kq n (2 * p)) (Aq n)) ≤ 1000000 * (1300 * (n + 2 * p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + 2 * p + 1)) ^ 6 *
        (⌈c * ((4 * n + 10 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      nIn ≤ 1000000 * (1300 * (n + 2 * p + 1)) ^ 6 ∧ Wd = awq n (2 * p) + 1 ∧
      WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n (2 * p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + 2 * p + 1))) →
        (WF (Prm.widthX n (2 * p) * Prm.wJ4 n (2 * p)) (Prm.bitCirc n (2 * p) Uin) ∧
          (Prm.bitCirc n (2 * p) Uin).length ≤
            2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n (2 * p) ^ 13 ∧
          ∀ a : Fin (Prm.widthX n (2 * p)) → ZMod 2,
            run (Prm.bitIn n (2 * p) a) (Prm.widthX n (2 * p) * Prm.wJ4 n (2 * p))
              (Prm.bitCirc n (2 * p) Uin) (Prm.bitOut n (2 * p) Uin) =
                Prm.oracleBitX n (2 * p) Uin a) ∧
        ‖cleanV dW (EOps.eval (qWord (qOracle n (2 * p) Wd eIn adC adO Uin)) ops) -
            cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV dW (EOps.eval (qWord (qOracle n (2 * p) Wd eIn adC adO Uin))
              ops)) -
            Channels.conjMap (cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨c, k, hc0, hw⟩ := rz_words hRz
  refine ⟨c, k, hc0, fun n p => ?_⟩
  obtain ⟨wd, hok, hlen⟩ := hw n (2 * p)
  have e10 : 4 * n + 5 * (2 * p) + 65 = 4 * n + 10 * p + 65 := by ring
  rw [e10] at hlen
  obtain ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, hlk, hJ, hwi, hg, hnIn, hWd, hwf, hlA, -,
    hb⟩ := thm11_elementary_bit_block n (2 * p) hok hlen
  refine ⟨wd, hlen, Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, by omega,
    hwi.trans (widthE_le n (2 * p)), hg.trans (gatesE_le n (2 * p) _),
    hnIn.trans (widthE_le n (2 * p)), hWd, hwf, hlA, fun U Uin hU => ?_⟩
  obtain ⟨hbit, hV, hB⟩ := hb U Uin hU
  refine ⟨hbit, ?_⟩
  -- the block error at `2p`
  have h3 := εE_ηE n (2 * p)
  have hδ : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWord (qOracle n (2 * p) Wd eIn adC adO Uin))
      ops) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ (2 * p) / 8 := by
    refine hB.trans ?_
    have e1 : (1 / 2 : ℝ) ^ (2 * p + 1) = (1 / 2 : ℝ) ^ (2 * p) / 2 := by rw [pow_succ]; ring
    rw [e1] at h3 ⊢
    linarith
  -- the clean isometry
  have hsq := norm_iso_sub_sq_le hV (cleanJ_isometry dW) U.2
  have hcl : ‖cleanV dW (EOps.eval (qWord (qOracle n (2 * p) Wd eIn adC adO Uin)) ops) -
      cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
    have h4 : ‖cleanV dW (EOps.eval (qWord (qOracle n (2 * p) Wd eIn adC adO Uin)) ops) -
        cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ p / 2) ^ 2 := by
      have e2 : ((1 / 2 : ℝ) ^ p / 2) ^ 2 = 2 * ((1 / 2 : ℝ) ^ (2 * p) / 8) := by
        rw [div_pow, ← pow_mul, mul_comm p 2]; ring
      rw [e2]
      linarith
    have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p / 2 := by positivity
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hp0 (by norm_num)).1 h4
  refine ⟨hcl, ?_⟩
  -- the joint channel
  have hJU : (cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))ᴴ *
      (cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) = 1 := by
    have hUU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using U.2.1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cleanJ dW)ᴴ,
      cleanJ_isometry dW, Matrix.one_mul, hUU]
  have h := isometric_channel_error (norm_le_one_of_isometry hV) (norm_le_one_of_isometry hJU) hcl
  have e3 : 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p := by ring
  rw [e3] at h
  exact h

end Elem

end LinearQuerySynthesis
