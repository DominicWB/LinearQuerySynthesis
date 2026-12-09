import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Refined.BinOracle

/-! # Input promise: `Refined.BinOracle` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix Exec

namespace PrmB

variable (n p : ℕ)

end PrmB

section Main

/--
 **The refined construction with its oracle bit** (discarded workspace). For every `n` and `p`
there is one oracle circuit `C` on `PrmB.width n p`-bit binary addresses (fixed gates, at most
`4680 n + 106` Boolean queries), a splitting of its register into the data register `Fin (2^n)`
and the workspace, and a clean workspace state `w₀`, such that for **every** unitary `U` on `n`
qubits and **every** input matrix `Uin` in `Matrix _ _ (DyC (Prm.inExp n p))` (fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`) satisfying `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p`, the channel of `C[PrmB.oracleBit n p Uin]` is within diamond
norm `2^{-p}` of `ρ ↦ U ρ U†`. The address width is at most
`K₁ + KW + ⌈log₂(8(J+1)+1)⌉ + n + w`.
-/
theorem refined_synthesis_bit_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (PrmB.width n p + 1 - n)))
      (eR : ((Fin (PrmB.width n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (PrmB.width n p + 1 - n)))
      (C : OCirc (Fin (PrmB.width n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      PrmB.width n p ≤ Prm.K₁ n p + Prm.KW n p + Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n +
        PrmB.w n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hle : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 4 := by
    rw [pow_succ]
    have : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
    nlinarith
  have hJ' := (refined_chain_top n p).mono hle le_rfl
  have hm : n ≤ Prm.K₁ n p + Prm.KW n p + addrW (Prm.J n) (2 ^ n) (PrmB.cRTop n p) + 1 := by
    have := n_le_K₁ n p; omega
  obtain ⟨w₀, eR, C, hCU, hCq, hcR, hC⟩ := topBit_of_levelSpecG hJ' hm
  have hW : addrW (Prm.J n) (2 ^ n) (PrmB.cRTop n p) ≤
      Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n + PrmB.w n p := by
    have e1 := addrW_le (J := Prm.J n) (m := n) hcR
    rw [Nat.mul_comm (Prm.J n + 1) 8] at e1
    exact e1
  refine ⟨w₀, eR, C, hCU, hCq.le.trans (by have := h.hJ; omega), by
    show Prm.K₁ n p + Prm.KW n p + addrW (Prm.J n) (2 ^ n) (PrmB.cRTop n p) ≤ _
    omega, fun U Uin hU' => ?_⟩
  have hf := hC U (PrmB.qEval n p (Prm.inQC n p Uin))
    (PrmB.qEval_goodTop_w n p U (Prm.inQC n p Uin) hU')
  have e : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e] at hf
  exact hf

/--
 **The refined construction with its oracle bit, clean workspace**. One oracle circuit on
`PrmB.width n p`-bit addresses with two extra qubits and at most `3 (4680 n + 106)` queries such
that, for every unitary `U` and every admissible input `Uin`, with **the same** oracle
`PrmB.oracleBit n p Uin` as in `refined_synthesis_bit`:

* the circuit maps `ψ ⊗ |w₀⟩` to `(U ψ) ⊗ |w₀⟩` within `2^{-p}` in operator norm, and
* the joint channel on data and workspace is within diamond norm `2^{-p}` of
  `ρ ↦ (U ρ U†) ⊗ |w₀⟩⟨w₀|`.

The clean guarantee comes from the cleaning construction (`topBitClean_of_levelSpecG`:
attenuation by `1/2` with two Hadamard ancillas and one round of amplification).
-/
theorem refined_synthesis_bit_clean_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (PrmB.width n p + 3 - n)))
      (eR : ((Fin (PrmB.width n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (PrmB.width n p + 3 - n)))
      (C : OCirc (Fin (PrmB.width n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        ‖(C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hm : n ≤ Prm.K₁ n p + Prm.KW n p + addrW (Prm.J n) (2 ^ n) (PrmB.cRTop n p) + 3 := by
    have := n_le_K₁ n p; omega
  obtain ⟨w₀, eR, C, hCU, hCq, hcR, hC⟩ := topBitClean_of_levelSpecG (refined_chain_top n p) hm
  refine ⟨w₀, eR, C, hCU, hCq.le.trans (by have := h.hJ; omega), fun U Uin hU' => ?_⟩
  have hf : ‖(C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
        basisEmb (fun u => (u, w₀)) -
      basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ (p + 1) / 8) :=
    hC U (PrmB.qEval n p (Prm.inQC n p Uin)) (PrmB.qEval_goodTop_w n p U (Prm.inQC n p Uin) hU')
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
  have hα : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [pow_succ]; nlinarith
  have hs2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinj : Function.Injective fun u : Fin (2 ^ n) => (u, w₀) := fun u u' h => by
    simpa using h
  refine ⟨hf.trans ?_, ?_⟩
  · calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ (p + 1) / 8) = Real.sqrt 2 / 8 * (1 / 2) ^ p := by
          rw [pow_succ]; ring
      _ ≤ 1 * (1 / 2) ^ p := by gcongr; linarith
      _ = (1 / 2) ^ p := one_mul _
  · have hV1 : ‖(C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
        basisEmb (fun u => (u, w₀))‖ ≤ 1 :=
      norm_le_one_of_isometry (isometry_mul_basisEmb (WCirc.submatrix_equiv_mem_unitaryGroup
        (OCirc.eval_mem_unitaryGroup _ hCU) eR.symm) hinj)
    have hV2 : ‖basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ 1 :=
      norm_mul_le_of_norm_le_one (norm_le_one_of_isometry (basisEmb_isometry hinj))
        (norm_le_one_of_mem_unitaryGroup U.2)
    exact global_cleaning_channel hV1 hV2 hp0 hf hα

end Main

end Bin

end Refined

end LinearQuerySynthesis
