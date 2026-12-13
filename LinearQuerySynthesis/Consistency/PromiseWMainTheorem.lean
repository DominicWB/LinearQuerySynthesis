import LinearQuerySynthesis.Consistency.PromiseBaseC
import LinearQuerySynthesis.MainTheorem

/-! # Input promise: `MainTheorem` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

section Helpers

end Helpers

section Top

end Top

section Schedule

end Schedule

section Main

/--
 **Equal-register synthesis** (queries, width, accuracy and input precision, for the target-independent
circuit `C_{n,p}`). For every `n` and `p` there is one oracle circuit `C` on a finite address set
`A`, whose gates are fixed unitaries and which makes at most `4680 n + 106` Boolean queries
`O_f |a, b⟩ = |a, b ⊕ f(a)⟩`, whose register and addresses fit in
`464500 (n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)` bits (`ℓ = 1 + p + ⌈log₂(n+1)⌉`), together with a splitting of
its register into the `n`-qubit data register and a workspace with a clean state `w₀`, and a map
`F` from supplied matrices to Boolean functions `A → ZMod 2` (the tagged oracle of the words), such
that for **every** unitary `U` on `n` qubits and **every** matrix `U'` satisfying the whole-matrix operator-norm bound `‖U' - U‖ ≤ Prm.tolW n p` (for any complex matrix `U'`), the channel
`ρ ↦ Tr_W (C[F U'] (ρ ⊗ |w₀⟩⟨w₀|) C[F U']†)` is within diamond norm `2^{-p}` of `ρ ↦ U ρ U†`, for
every finite reference system.

The circuit `C` is chosen before `U`, and the oracle depends only on the supplied matrix `U'`.
The constructed witness uses `26 J + 106` queries (where `J ≤ 180 n` is the number of stages of the
dimension schedule), while the exported existential exposes the upper bound `C.queries ≤ 4680 * n + 106`.
-/
theorem oracle_synthesis_w (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      Fintype.card A ≤ 2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (‖U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F U')).submatrix eR.symm eR.symm * basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨J, L, K₁, K₂, w, hJ, hw, h⟩ := levelSpec_top_w n p
  have hle : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 4 := by
    rw [pow_succ]
    have : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
    nlinarith
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ :=
    top_of_levelSpec (h.mono hle le_rfl)
  rw [Nat.clog_pow 2 n (by norm_num)] at hCw
  have hreg : Fintype.card ((A × ZMod 2) × Unit) ≤
      2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) :=
    hCw.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, by omega, hreg, ?_, fun U U' hU' => ?_⟩
  · refine le_trans ?_ hreg
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_unit]
    omega
  have hf := hC U U' hU'
  have e : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e] at hf
  exact hf

/--
 **Equal-register synthesis, in diamond norm**: the same circuit, with
`‖Tr_W (C[F U'] · C[F U']†) - U · U†‖_⋄ ≤ 2^{-p}` for the diamond norm `Channels.diamondNorm`
(the supremum over all finite reference systems of the induced trace norms), for every unitary `U`
and every `U'` satisfying the whole-matrix operator-norm bound `‖U' - U‖ ≤ Prm.tolW n p` (for any complex matrix `U'`).
-/
theorem oracle_synthesis_diamond_w (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (‖U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        Channels.diamondNorm (Channels.discardChannel
            ((C.eval (F U')).submatrix eR.symm eR.symm * basisEmb fun u => (u, w₀)) -
          Channels.conjMap (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, -, hC⟩ := oracle_synthesis_w n p
  exact ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, fun U U' hU' =>
    Channels.diamondNorm_le_ofReal (by positivity) (hC U U' hU')⟩

/--
 **Equal-register synthesis, the clean isometry and the joint channel**: for every `n`
and `p` there is one oracle circuit `C` with at most `3(4680 n + 106)` queries and register in
`464500 (n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)` bits and a map `F` from supplied matrices to oracles such
that for every unitary `U` and every `U'` satisfying the whole-matrix operator-norm bound `‖U' - U‖ ≤ Prm.tolW n p` (for any complex matrix `U'`),
the isometry `ψ ↦ C[F U'] (ψ ⊗ |w₀⟩)` is within `2^{-p}` of `ψ ↦ (Uψ) ⊗ |w₀⟩` in operator norm,
and its channel on data and workspace together is within diamond norm `2^{-p}` of
`ρ ↦ (U ⊗ |w₀⟩) ρ (U ⊗ |w₀⟩)†`.
-/
theorem oracle_synthesis_clean_w (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (‖U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        ‖(C.eval (F U')).submatrix eR.symm eR.symm * basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (F U')).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨J, L, K₁, K₂, w, hJ, hw, h⟩ := levelSpec_top_w n p
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ := topClean_of_levelSpec h
  rw [Nat.clog_pow 2 n (by norm_num)] at hCw
  refine ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, by omega,
    hCw.trans (Nat.pow_le_pow_right (by norm_num) (by omega)), fun U U' hU' => ?_⟩
  have hf := hC U U' hU'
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
  · have hV1 : ‖(C.eval (F U')).submatrix eR.symm eR.symm * basisEmb (fun u => (u, w₀))‖ ≤ 1 :=
      norm_le_one_of_isometry (isometry_mul_basisEmb (WCirc.submatrix_equiv_mem_unitaryGroup
        (OCirc.eval_mem_unitaryGroup (F U') hCU) eR.symm) hinj)
    have hV2 : ‖basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ 1 :=
      norm_mul_le_of_norm_le_one (norm_le_one_of_isometry (basisEmb_isometry hinj))
        (norm_le_one_of_mem_unitaryGroup U.2)
    exact global_cleaning_channel hV1 hV2 hp0 hf hα

end Main

end LinearQuerySynthesis
