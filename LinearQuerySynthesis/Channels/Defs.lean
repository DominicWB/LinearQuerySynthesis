/-
Copyright (c) 2026 The LinearQuerySynthesis authors (adapted from OracleSynthesis). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The LinearQuerySynthesis authors (adapted from OracleSynthesis)
-/
/- Finite-dimensional channel analysis. -/

import LinearQuerySynthesis.Channels.Channels

/-! # Partial traces and decoding a padded register

The stacked Kraus map stores its label in the first tensor factor. A decoder compresses the data to its valid output subspace and sends the unused subspace to a fixed state. The error bound compares the decoded channel to the target after adjoining any finite reference system. -/

noncomputable section

open scoped Matrix

namespace LinearQuerySynthesis.Channels

variable {X Y A D W : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype D] [Fintype W]
  [DecidableEq X] [DecidableEq Y] [DecidableEq D]

/-- The stacked Kraus operator `K x = ∑ₐ |a⟩ ⊗ Kₐ x`, with the Kraus label in the first factor. -/
def stackedKraus (K : A → Matrix Y X ℂ) : Matrix (A × Y) X ℂ :=
  Matrix.of fun p x => K p.1 p.2 x

/-- Partial trace over the first factor of `A × X`. -/
def partialTraceLeft : Matrix (A × X) (A × X) ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun M := Matrix.of fun x x' => ∑ a, M (a, x) (a, x')
  map_add' M N := by
    ext x x'
    simp [Finset.sum_add_distrib]
  map_smul' c M := by
    ext x x'
    simp [Finset.mul_sum]

/-- Kraus operators of the decoder for the output port `ι : Y ↪ D`; the unused output subspace is sent to `|y₀⟩`. -/
def decoderKraus (ι : Y ↪ D) (y₀ : Y) : Option D → Matrix Y D ℂ
  | none => (embeddingMatrix ι)ᴴ
  | some d => if ∃ y, ι y = d then 0 else Matrix.single y₀ d 1

/-- The decoder channel compresses to the valid port and sends the unused output subspace to `|y₀⟩`. -/
def decoderChannel (ι : Y ↪ D) (y₀ : Y) : Matrix D D ℂ →ₗ[ℂ] Matrix Y Y ℂ :=
  krausMap (decoderKraus ι y₀)

/-- Full diamond-norm error of the decoded, discarded-workspace channel `ρ ↦ Dec(Tr_W (V ρ V†))` against `ρ ↦ T ρ T†`. -/
def HasDecodedChannelError (V : Matrix (D × W) X ℂ) (ι : Y ↪ D) (y₀ : Y) (T : Matrix Y X ℂ)
    (ε : ℝ) : Prop :=
  DiamondNormLE (decoderChannel ι y₀ ∘ₗ discardChannel V - conjMap T) ε

end LinearQuerySynthesis.Channels

end
