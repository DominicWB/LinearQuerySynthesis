/-
Copyright (c) 2026 The LinearQuerySynthesis authors (adapted from OracleSynthesis). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The LinearQuerySynthesis authors (adapted from OracleSynthesis)
-/
/- Finite-dimensional channel analysis. -/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef

/-! # Attainment in the trace/operator-norm duality

The trace norm of `M` is attained as `tr (Y M)` at an operator-norm contraction `Y`. The proof constructs the polar partial isometry from the spectral decomposition of `M† M`, taking the inverse square root only on its nonzero eigenspaces. -/

section

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.Channels.ChannelsIsometriesClaims1

open Matrix

/-- A Hermitian idempotent matrix has operator norm at most one: `‖Q‖ = ‖Q† Q‖ = ‖Q‖²`. -/
theorem norm_le_one_of_conjTranspose_mul_self_eq {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (h : Qᴴ * Q = Q) : ‖Q‖ ≤ 1 := by
  have h1 := l2_opNorm_conjTranspose_mul_self Q
  rw [h] at h1
  have h0 := norm_nonneg Q
  nlinarith

/-- Attainment: the trace norm `∑ₖ √λₖ(M† M)` of `M` equals `tr (Y M)` for a matrix `Y` of
operator norm at most one, the polar partial isometry `Y = U D U† M†`. -/
theorem exists_norm_le_one_trace_mul_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℂ) :
    ∃ Y : Matrix n m ℂ, ‖Y‖ ≤ 1 ∧
      (Y * M).trace = ((∑ k, √((isHermitian_conjTranspose_mul_self M).eigenvalues k) : ℝ) : ℂ) := by
  set hH := isHermitian_conjTranspose_mul_self M
  set lam := hH.eigenvalues
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hlam : ∀ k, 0 ≤ lam k := eigenvalues_conjTranspose_mul_self_nonneg M
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hΛ : star U * (Mᴴ * M) * U = diagonal (fun k => ((lam k : ℝ) : ℂ)) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  let d : n → ℂ := fun k => ((√(lam k) : ℝ) : ℂ)⁻¹
  let D : Matrix n n ℂ := diagonal d
  -- `λₖ^{-1/2} λₖ = √λₖ` and `λₖ^{-1/2} λₖ λₖ^{-1/2} ∈ {0, 1}`.
  have hdl : ∀ k, d k * ((lam k : ℝ) : ℂ) = ((√(lam k) : ℝ) : ℂ) := fun k => by
    by_cases hk : lam k = 0
    · simp [d, hk]
    · have hs : (√(lam k) : ℝ) ≠ 0 := (Real.sqrt_ne_zero (hlam k)).mpr hk
      have hc : ((√(lam k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
      have : ((lam k : ℝ) : ℂ) = ((√(lam k) : ℝ) : ℂ) * ((√(lam k) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam k)]
      simp only [d]
      rw [this]
      field_simp
  let p : n → ℂ := fun k => d k * ((lam k : ℝ) : ℂ) * d k
  have hp : ∀ k, p k = if lam k = 0 then 0 else 1 := fun k => by
    simp only [p, hdl]
    by_cases hk : lam k = 0
    · simp [d, hk]
    · have hs : (√(lam k) : ℝ) ≠ 0 := (Real.sqrt_ne_zero (hlam k)).mpr hk
      have hc : ((√(lam k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
      simp only [d, hk, ↓reduceIte]
      field_simp
  have hDh : Dᴴ = D := by
    simp only [D, diagonal_conjTranspose]
    congr 1
    funext k
    simp [d, Complex.conj_ofReal]
  refine ⟨U * D * star U * Mᴴ, ?_, ?_⟩
  · -- `Q = Y Y† = U P U†` with `P = D Λ D` a diagonal projection.
    have hQ : (U * D * star U * Mᴴ) * (U * D * star U * Mᴴ)ᴴ = U * diagonal p * star U := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hDh, star_eq_conjTranspose]
      have : U * D * Uᴴ * Mᴴ * (M * (U * (D * Uᴴ))) =
          U * D * (Uᴴ * (Mᴴ * M) * U) * D * Uᴴ := by
        simp only [Matrix.mul_assoc]
      rw [this, ← star_eq_conjTranspose, hΛ]
      simp only [D, diagonal_mul_diagonal, p, Matrix.mul_assoc]
    have hP : (diagonal p)ᴴ = diagonal p ∧ diagonal p * diagonal p = diagonal p := by
      refine ⟨?_, ?_⟩
      · rw [diagonal_conjTranspose]
        congr 1
        funext k
        rw [Pi.star_apply, hp]
        split_ifs <;> simp
      · rw [diagonal_mul_diagonal]
        congr 1
        funext k
        rw [hp]
        split_ifs <;> simp
    have hQQ : (U * diagonal p * star U)ᴴ * (U * diagonal p * star U) =
        U * diagonal p * star U := by
      have hc : (U * diagonal p * star U)ᴴ = U * diagonal p * star U := by
        rw [conjTranspose_mul, conjTranspose_mul, hP.1, star_eq_conjTranspose,
          conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [hc]
      have : U * diagonal p * star U * (U * diagonal p * star U) =
          U * diagonal p * (star U * U) * diagonal p * star U := by
        simp only [Matrix.mul_assoc]
      rw [this, hUU, Matrix.mul_one, Matrix.mul_assoc U (diagonal p) (diagonal p), hP.2]
    have hQn := norm_le_one_of_conjTranspose_mul_self_eq hQQ
    rw [← hQ] at hQn
    have hY := l2_opNorm_conjTranspose_mul_self (U * D * star U * Mᴴ)ᴴ
    rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at hY
    rw [hY] at hQn
    have h0 := norm_nonneg (U * D * star U * Mᴴ)
    nlinarith
  · -- `tr (Y M) = tr (D U† M† M U) = tr (D Λ) = ∑ₖ √λₖ`.
    have : (U * D * star U * Mᴴ * M).trace = (D * (star U * (Mᴴ * M) * U)).trace := by
      rw [show U * D * star U * Mᴴ * M = U * (D * star U * (Mᴴ * M)) by
        simp only [Matrix.mul_assoc], trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [this, hΛ, diagonal_mul_diagonal, trace_diagonal]
    push_cast
    exact Finset.sum_congr rfl fun k _ => hdl k

end LinearQuerySynthesis.Channels.ChannelsIsometriesClaims1

end
