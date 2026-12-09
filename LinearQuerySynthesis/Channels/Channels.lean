/-
Copyright (c) 2026 The LinearQuerySynthesis authors (adapted from OracleSynthesis). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The LinearQuerySynthesis authors (adapted from OracleSynthesis)
-/
/- Finite-dimensional channel analysis. -/

import LinearQuerySynthesis.Channels.Ports
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Basic.ENNReal.Real

/-! # Quantum channels, trace norm and full diamond norm

The diamond norm takes the supremum over finite reference systems and uses no factor of one half. A discarded-workspace channel traces out the work register; clean output instead compares the isometry before tracing out any register. -/

noncomputable section

open scoped Matrix ComplexOrder ENNReal

namespace LinearQuerySynthesis.Channels

variable {X Y R W A D : Type*} [Fintype X] [Fintype Y] [Fintype R] [Fintype W] [Fintype A]
  [Fintype D] [DecidableEq X] [DecidableEq Y] [DecidableEq R] [DecidableEq W] [DecidableEq D]

omit [DecidableEq X] in
/-- The trace norm, given by the sum of singular values. -/
def traceNorm (M : Matrix X Y ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues i)

omit [DecidableEq X] in
/-- The trace norm is nonnegative. -/
theorem traceNorm_nonneg (M : Matrix X Y ℂ) : 0 ≤ traceNorm M :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- Ampliation of a linear map by the identity on a finite reference system; the system index comes first. -/
def ampliation (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (R : Type*) [Fintype R] [DecidableEq R] :
    Matrix (X × R) (X × R) ℂ →ₗ[ℂ] Matrix (Y × R) (Y × R) ℂ where
  toFun M := Matrix.of fun p q => Φ (M.submatrix (fun x => (x, p.2)) (fun x => (x, q.2))) p.1 q.1
  map_add' M N := by
    ext p q
    simp [Matrix.submatrix_add, map_add]
  map_smul' c M := by
    ext p q
    simp [Matrix.submatrix_smul, map_smul]

/-- Complete positivity: the ampliation is positive on every finite reference space. -/
def IsCompletelyPositive (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : Prop :=
  ∀ (n : ℕ) (M : Matrix (X × Fin n) (X × Fin n) ℂ), M.PosSemidef →
    (ampliation Φ (Fin n) M).PosSemidef

/-- Trace preservation. -/
def IsTracePreserving (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : Prop :=
  ∀ M, (Φ M).trace = M.trace

/-- A completely positive trace-preserving linear map. -/
def IsChannel (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ

/-- The full diamond norm, defined using all finite reference spaces and nonzero input matrices. It takes values in `ℝ≥0∞`. -/
def diamondNorm (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (M : Matrix (X × Fin n) (X × Fin n) ℂ) (_ : M ≠ 0),
    ENNReal.ofReal (traceNorm (ampliation Φ (Fin n) M) / traceNorm M)

/-- A trace-norm bound for the ampliation on every finite reference system. -/
def DiamondNormLE (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (c : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (M : Matrix (X × R) (X × R) ℂ),
    traceNorm (ampliation Φ R M) ≤ c * traceNorm M

/-- A bound valid for every finite reference system bounds the diamond norm. -/
theorem diamondNorm_le_ofReal {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : DiamondNormLE Φ c) : diamondNorm Φ ≤ ENNReal.ofReal c := by
  refine iSup_le fun n => iSup_le fun M => iSup_le fun _ => ENNReal.ofReal_le_ofReal ?_
  rcases (traceNorm_nonneg M).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact hc
  · exact (div_le_iff₀ hpos).mpr (h (Fin n) M)

/-- The partial trace over the second tensor factor. -/
def partialTraceRight : Matrix (X × W) (X × W) ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun M := Matrix.of fun x x' => ∑ w, M (x, w) (x', w)
  map_add' M N := by
    ext x x'
    simp [Finset.sum_add_distrib]
  map_smul' c M := by
    ext x x'
    simp [Finset.mul_sum]

/-- The map `ρ ↦ V ρ V†`. -/
def conjMap (V : Matrix Y X ℂ) : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ where
  toFun ρ := V * ρ * Vᴴ
  map_add' ρ σ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- The completely positive map `M ↦ ∑ₐ Kₐ M Kₐ†`. -/
def krausMap (K : A → Matrix Y X ℂ) : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ :=
  ∑ a, conjMap (K a)

/-- The channel `ρ ↦ Tr_W (V ρ V†)`, with data in the first output factor. -/
def discardChannel (V : Matrix (D × W) X ℂ) : Matrix X X ℂ →ₗ[ℂ] Matrix D D ℂ :=
  partialTraceRight ∘ₗ conjMap V

/-- The discarded-workspace output approximates the target channel to full diamond-norm error at most `ε`. -/
def HasDiscardedWorkspaceError (V : Matrix (D × W) X ℂ) (T : Matrix D X ℂ) (ε : ℝ) : Prop :=
  DiamondNormLE (discardChannel V - conjMap T) ε

/-- The output isometry differs in operator norm by at most `ε` from the target with workspace in the state `|w₀⟩`. -/
def HasCleanOutputError (V : Matrix (D × W) X ℂ) (w₀ : W) (T : Matrix D X ℂ) (ε : ℝ) : Prop :=
  ‖toOp V - (Port.ancilla (X := D) w₀).toMap ∘L toOp T‖ ≤ ε

end LinearQuerySynthesis.Channels

end
