import LinearQuerySynthesis.Consistency.PromiseBaseC
import LinearQuerySynthesis.CleanBit

/-! # Input promise: `CleanBit` re-threaded at the operator tolerance `tolW` (`_w`) -/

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

section IsoExt

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

end IsoExt

section TransportW

variable {A A' W' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  [Fintype W'] [DecidableEq W']

variable {N : ℕ} {Wk Wk' : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Wk'] [DecidableEq Wk']

end TransportW

section TopClean

variable {J L K₁ K₂ : ℕ}

end TopClean

section AddrClean

variable {J K N cR : ℕ} {R : Type}

end AddrClean

section TopBitClean

variable {J L K₁ K₂ : ℕ}

end TopBitClean

section Main

/--
 **Equal-register synthesis with the executable oracle bit and clean workspace.** For every `n` and `p`
there is one oracle circuit `C` on `Prm.width n p`-bit binary addresses with two extra qubits
(fixed gates, at most `3 (4680 n + 106)` Boolean queries, all of them to the address register,
`width + 3 ≤ 464500 (n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)` qubits), a splitting of its register into the
data register `Fin (2^n)` and the workspace, and a clean workspace state `w₀`, such that for
**every** unitary `U` on `n` qubits and **every** input matrix `Uin` in `Matrix _ _ (DyC (Prm.inExp n p))` (fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`) satisfying `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p`, with the oracle
`Prm.oracleBit n p Uin`:

* the circuit maps `ψ ⊗ |w₀⟩` to `(U ψ) ⊗ |w₀⟩` within `2^{-p}` in operator norm, and
* the joint channel on data and workspace, `ρ ↦ V ρ V†` for the isometry `V = C (· ⊗ |w₀⟩)`, is
  within diamond norm `2^{-p}` of `ρ ↦ (U ρ U†) ⊗ |w₀⟩⟨w₀|`.

The clean guarantee comes from the compressed-block estimate of the cleaning construction
(`topCleanG_of_levelSpecG`), not from the discarded-workspace channel of `oracle_synthesis_bit`.
-/
theorem oracle_synthesis_bit_clean_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.width n p + 3 - n)))
      (eR : ((Fin (Prm.width n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.width n p + 3 - n)))
      (C : OCirc (Fin (Prm.width n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.width n p + 3 ≤ 464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        ‖(C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hchain := levelSpecG_chain (J := Prm.J n) (L := Prm.L n p) (K₁ := Prm.K₁ n p)
    (K₂ := Prm.K₂ n p) (d₀ := Prm.d₀ n) (s := Prm.s n) h.hd0 h.hd0' (Nmax := 2 ^ n) h.hDmax
    (P := Prm.P n p) (M := Prm.M n p) (Q := Prm.Q n p) (B := Prm.B n p) (KM := Prm.KM n p) h.hP
    h.hNP h.hLP h.hM h.hL1 h.hLM h.hη hν h.hK h.hK' h.hrec h.hMK h.hδ
    (by have := h.hδτ; have : 0 ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 * Prm.τ₀ n p :=
      mul_nonneg (by positivity) h.hτ₀; linarith) h.hQ h.hBB (Prm.J n) le_rfl
  have hJ' := (hchain.mono h.hacc le_rfl).reindex (Prm.topEquiv n).symm
  have hnK : n ≤ Prm.K₁ n p := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) h.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  have hm : n ≤ Prm.K₁ n p + Prm.K₂ n p + addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 3 := by
    omega
  obtain ⟨w₀, eR, C, hCU, hCq, hcR, hC⟩ := topBitClean_of_levelSpecG hJ' hm
  have hW : addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) ≤
      Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n + Prm.w n p := by
    have e1 := addrW_le (J := Prm.J n) (m := n) hcR
    rw [Nat.mul_comm (Prm.J n + 1) 8] at e1
    exact e1
  have hwidth : Prm.width n p + 3 ≤
      464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) := by
    have e := h.hwidth
    show Prm.K₁ n p + Prm.K₂ n p + addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 3 ≤ _
    omega
  refine ⟨w₀, eR, C, hCU, hCq.le.trans (by have := h.hJ; omega), hwidth, fun U Uin hU' => ?_⟩
  have hf : ‖(C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
        basisEmb (fun u => (u, w₀)) -
      basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ (p + 1) / 8) :=
    hC U (Prm.qEval n p (Prm.inQC n p Uin)) (qEval_goodTop_w n p U (Prm.inQC n p Uin) hU')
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
  · have hV1 : ‖(C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
        basisEmb (fun u => (u, w₀))‖ ≤ 1 :=
      norm_le_one_of_isometry (isometry_mul_basisEmb (WCirc.submatrix_equiv_mem_unitaryGroup
        (OCirc.eval_mem_unitaryGroup _ hCU) eR.symm) hinj)
    have hV2 : ‖basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ 1 :=
      norm_mul_le_of_norm_le_one (norm_le_one_of_isometry (basisEmb_isometry hinj))
        (norm_le_one_of_mem_unitaryGroup U.2)
    exact global_cleaning_channel hV1 hV2 hp0 hf hα

end Main

end LinearQuerySynthesis
