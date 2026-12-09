/-
Copyright (c) 2026 The LinearQuerySynthesis authors (adapted from OracleSynthesis). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The LinearQuerySynthesis authors (adapted from OracleSynthesis)
-/
/- Finite-dimensional channel analysis. -/

import LinearQuerySynthesis.Channels.Defs
import LinearQuerySynthesis.Channels.TraceNorm
import LinearQuerySynthesis.Channels.TraceDuality
import LinearQuerySynthesis.Channels.Diamond2

/-! # Output-channel guarantees for isometries and padded data registers

A compressed-block operator-norm error of `α` bounds the full discarded-workspace diamond error by `4α`. A bound of `η` on the clean isometry gives `2η`. The padded-register statements compose with the decoder for the valid data port. -/

noncomputable section

open scoped Matrix Kronecker

namespace LinearQuerySynthesis.Channels

variable {X Y Z A D W R : Type*}

/-- If the workspace block of an isometry for a fixed basis state is within `α` of a unitary, the discarded-workspace channel is within full diamond norm `4α` of the unitary channel. -/
theorem hasDiscardedWorkspaceError_of_norm_workspaceKraus_sub_le [Fintype X] [Fintype W]
    [DecidableEq X] (V : Matrix (X × W) X ℂ)
    (hV : IsIsometry (toOp V)) (w₀ : W) (U : Matrix.unitaryGroup X ℂ) {α : ℝ}
    (hα : ‖toOp (workspaceKraus V w₀) - toOp (U : Matrix X X ℂ)‖ ≤ α) :
    HasDiscardedWorkspaceError V (U : Matrix X X ℂ) (4 * α) := by
  -- The Kraus operators are `K_w = (I ⊗ ⟨w|) V`; use
  -- the isometry equation `∑_{w ≠ w₀} K_w† K_w = I - A† A` (`sum_workspaceKraus_erase_eq`), the
  -- residual Kraus-map bound and the identity for the good branch.
  classical
  unfold HasDiscardedWorkspaceError
  have hK₀ : ‖toOp (workspaceKraus V w₀)‖ ≤ 1 := by
    rw [toOp_workspaceKraus]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one_of_le (Port.norm_adjoint_le_one _) (norm_nonneg _) hV.norm_le_one)
  rw [discardChannel_eq_krausMap]
  exact diamondNormLE_krausMap_sub_conjMap_of_erase (workspaceKraus V) w₀ U
    (sum_workspaceKraus_erase_eq V hV w₀) hK₀ hα

/-- The second-factor partial trace remains trace-norm contractive in the presence of a reference. -/
private theorem diamondNormLE_partialTraceRight {X₁ W' : Type*} [Fintype X₁] [Fintype W']
    [DecidableEq X₁] [DecidableEq W'] :
    DiamondNormLE (partialTraceRight (X := X₁) (W := W')) 1 := fun R _ _ N => by
  rw [ampliation_partialTraceRight, one_mul]
  exact (traceNorm_partialTraceRight_le _).trans (traceNorm_submatrix_le _ _ _)

/-- The Kraus operators of `(I ⊗ |w₀⟩) T` are `T` for `w = w₀` and `0` otherwise. -/
private theorem workspaceKraus_ancilla_mul {X₁ D' W' : Type*} [Fintype X₁] [Fintype D']
    [Fintype W'] [DecidableEq X₁] [DecidableEq D'] [DecidableEq W'] (T : Matrix D' X₁ ℂ)
    (w₀ w : W') :
    workspaceKraus (embeddingMatrix (⟨fun d => (d, w₀), fun _ _ h => (Prod.ext_iff.mp h).1⟩ :
      D' ↪ D' × W') * T) w = if w = w₀ then T else 0 := by
  have he : ∀ j, (⟨fun d => (d, w₀), fun _ _ h => (Prod.ext_iff.mp h).1⟩ : D' ↪ D' × W') j =
      (j, w₀) := fun _ => rfl
  ext d x
  by_cases hw : w = w₀
  · subst hw
    simp [workspaceKraus, embeddingMatrix, Matrix.mul_apply, he]
  · simp [workspaceKraus, embeddingMatrix, Matrix.mul_apply, he, hw]

private theorem conjMap_zero {X₁ X₂ : Type*} [Fintype X₁] :
    conjMap (0 : Matrix X₂ X₁ ℂ) = 0 :=
  LinearMap.ext fun ρ => by simp [conjMap]

/-- Discarding the workspace of `(I ⊗ |w₀⟩) T` gives `T (·) T†`. -/
private theorem discardChannel_ancilla_mul {X₁ D' W' : Type*} [Fintype X₁] [Fintype D']
    [Fintype W'] [DecidableEq X₁] [DecidableEq D'] [DecidableEq W'] (T : Matrix D' X₁ ℂ)
    (w₀ : W') :
    discardChannel (embeddingMatrix (⟨fun d => (d, w₀), fun _ _ h => (Prod.ext_iff.mp h).1⟩ :
      D' ↪ D' × W') * T) = conjMap T := by
  rw [discardChannel_eq_krausMap]
  unfold krausMap
  simp only [workspaceKraus_ancilla_mul, apply_ite conjMap, conjMap_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-! ### Channel error from a clean isometry -/

/-- If `‖V - (I ⊗ |w₀⟩) U‖ ≤ η`, the channel obtained by discarding the workspace differs from `ρ ↦ U ρ U†` by at most `2η` in full diamond norm. The partial trace is contractive after adjoining a reference. -/
theorem hasDiscardedWorkspaceError_of_hasCleanOutputError [Fintype X] [Fintype W] [DecidableEq X]
    [DecidableEq W] (V : Matrix (X × W) X ℂ)
    (hV : IsIsometry (toOp V)) (w₀ : W) (U : Matrix.unitaryGroup X ℂ) {η : ℝ}
    (hη : HasCleanOutputError V w₀ (U : Matrix X X ℂ) η) :
    HasDiscardedWorkspaceError V (U : Matrix X X ℂ) (2 * η) := by
  -- Compare the actual and ideal isometries before tracing out the workspace.
  -- With `J = I ⊗ |w₀⟩`, the ideal output traces to `U ρ U†`, so the error channel is
  -- `Tr_W ∘ (V (·) V† - (J U)(·)(J U)†)`; the partial trace is contractive and the good-branch
  -- identity with `‖V - J U‖ ≤ η` gives `2η` (`V` and `J U` are isometries).
  unfold HasDiscardedWorkspaceError
  unfold HasCleanOutputError at hη
  set E₀ := embeddingMatrix (⟨fun x => (x, w₀), fun _ _ h => (Prod.ext_iff.mp h).1⟩ :
    X ↪ X × W) with hE₀def
  have hE₀ : E₀ᴴ * E₀ = 1 := embeddingMatrix_conjTranspose_mul _
  have hU : (U : Matrix X X ℂ)ᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact U.2.1
  have hη' : ‖toOp (V - E₀ * (U : Matrix X X ℂ))‖ ≤ η := by
    rw [map_sub, toOp_mul]
    exact hη
  have hEU : (E₀ * (U : Matrix X X ℂ))ᴴ * (E₀ * (U : Matrix X X ℂ)) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E₀ᴴ, hE₀, Matrix.one_mul, hU]
  have hsplit : discardChannel V - conjMap (U : Matrix X X ℂ) =
      partialTraceRight ∘ₗ (conjMap V - conjMap (E₀ * (U : Matrix X X ℂ))) := by
    rw [← discardChannel_ancilla_mul (U : Matrix X X ℂ) w₀, discardChannel, discardChannel,
      LinearMap.comp_sub]
  rw [hsplit]
  exact (diamondNormLE_partialTraceRight.comp zero_le_one
    (diamondNormLE_conjMap_sub_conjMap_of_le V (E₀ * (U : Matrix X X ℂ)) hV.norm_le_one
      (isIsometry_toOp_of_conjTranspose_mul_self hEU).norm_le_one hη')).mono
    (le_of_eq (by ring))

/-! ### Decoding the valid output port of a padded register -/

/-- The composition of two Kraus maps is the Kraus map of the products. -/
private theorem krausMap_comp_krausMap {X₁ X₂ X₃ B' A' : Type*} [Fintype X₁] [Fintype X₂]
    [Fintype B'] [Fintype A'] (D' : B' → Matrix X₃ X₂ ℂ) (K : A' → Matrix X₂ X₁ ℂ) :
    krausMap D' ∘ₗ krausMap K = krausMap (fun p : B' × A' => D' p.1 * K p.2) := by
  refine LinearMap.ext fun ρ => ?_
  simp only [krausMap, LinearMap.comp_apply, LinearMap.sum_apply, conjMap, LinearMap.coe_mk,
    AddHom.coe_mk, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- A Kraus map after a conjugation is the Kraus map of the products. -/
private theorem krausMap_comp_conjMap {X₁ X₂ X₃ B' : Type*} [Fintype X₁] [Fintype X₂]
    [Fintype B'] (D' : B' → Matrix X₃ X₂ ℂ) (T : Matrix X₂ X₁ ℂ) :
    krausMap D' ∘ₗ conjMap T = krausMap (fun b => D' b * T) := by
  refine LinearMap.ext fun ρ => ?_
  simp only [krausMap, LinearMap.comp_apply, LinearMap.sum_apply, conjMap, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The decoder is trace preserving: its Kraus Gram operators sum to the identity. -/
private theorem sum_decoderKraus_conjTranspose_mul {Y' D' : Type*} [Fintype Y'] [Fintype D']
    [DecidableEq Y'] [DecidableEq D'] (ι : Y' ↪ D') (y₀ : Y') :
    ∑ b, (decoderKraus ι y₀ b)ᴴ * decoderKraus ι y₀ b = 1 := by
  have hs : ∀ d, (decoderKraus ι y₀ (some d))ᴴ * decoderKraus ι y₀ (some d) =
      if ∃ y, ι y = d then 0 else Matrix.single d d 1 := fun d => by
    simp only [decoderKraus]
    split_ifs
    · simp
    · rw [Matrix.conjTranspose_single, Matrix.single_mul_single_same]
      simp
  rw [Fintype.sum_option, Finset.sum_congr rfl fun d _ => hs d]
  ext d d'
  simp only [decoderKraus, Matrix.add_apply, Matrix.sum_apply, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_apply, embeddingMatrix, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, apply_ite (fun M : Matrix D' D' ℂ => M d d'), Matrix.zero_apply,
    Matrix.single_apply]
  by_cases hd : ∃ y, ι y = d
  · obtain ⟨y, rfl⟩ := hd
    have h2 : (∑ c, if ∃ y, ι y = c then (0 : ℂ) else if c = ι y ∧ c = d' then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun c _ => by
        split_ifs with h1 h3
        · rfl
        · exact absurd ⟨y, h3.1.symm⟩ h1
        · rfl
    rw [h2, add_zero, Finset.sum_eq_single y (fun j _ hj => by simp [ι.injective.ne (Ne.symm hj)])
      (by simp)]
    by_cases h : d' = ι y
    · simp [h]
    · simp [h, Ne.symm h]
  · have h1 : (∑ j, (if d = ι j then (1 : ℂ) else 0) * star (if d' = ι j then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have : d ≠ ι j := fun h => hd ⟨j, h.symm⟩
        simp [this]
    rw [h1, zero_add, Finset.sum_eq_single d (fun c _ hc => by simp [hc]) (by simp)]
    simp [hd]

/-- The decoder Kraus operators on the valid port: `D_none E = I` and `D_(some d) E = 0`. -/
private theorem decoderKraus_mul_embeddingMatrix {Y' D' : Type*} [Fintype Y'] [Fintype D']
    [DecidableEq Y'] [DecidableEq D'] (ι : Y' ↪ D') (y₀ : Y') (b : Option D') :
    decoderKraus ι y₀ b * embeddingMatrix ι = if b = none then 1 else 0 := by
  cases b with
  | none => exact embeddingMatrix_conjTranspose_mul ι
  | some d =>
    simp only [decoderKraus, reduceCtorEq, ite_false]
    by_cases hd : ∃ y, ι y = d
    · simp [hd]
    · simp only [hd, ite_false]
      ext y x
      simp only [Matrix.mul_apply, embeddingMatrix, Matrix.of_apply, Matrix.zero_apply,
        Matrix.single_apply]
      refine Finset.sum_eq_zero fun d' _ => ?_
      by_cases h : d = d' <;> by_cases h' : d' = ι x
      · exact absurd ⟨x, (h.trans h').symm⟩ hd
      · simp [h']
      · simp [h]
      · simp [h']

/-- The decoder is bounded by `1` after adjoining any reference system. -/
private theorem diamondNormLE_decoderChannel {Y' D' : Type*} [Fintype Y'] [Fintype D']
    [DecidableEq Y'] [DecidableEq D'] (ι : Y' ↪ D') (y₀ : Y') :
    DiamondNormLE (decoderChannel ι y₀) 1 := by
  refine (diamondNormLE_krausMap _).mono ?_
  rw [sum_decoderKraus_conjTranspose_mul, toOp_one]
  exact ContinuousLinearMap.norm_id_le

/-- If the compressed block between the workspace and valid data port is within `α` of a unitary, discarding the workspace and decoding the data gives full diamond error at most `4α`. The decoder maps unused data to the fixed output state. -/
theorem hasDecodedChannelError_of_norm_block_sub_le [Fintype X] [Fintype D] [Fintype W]
    [DecidableEq X] [DecidableEq D] (V : Matrix (D × W) X ℂ)
    (hV : IsIsometry (toOp V)) (ι : X ↪ D) (y₀ : X) (w₀ : W) (U : Matrix.unitaryGroup X ℂ)
    {α : ℝ}
    (hα : ‖toOp ((embeddingMatrix ι)ᴴ * workspaceKraus V w₀) - toOp (U : Matrix X X ℂ)‖ ≤ α) :
    HasDecodedChannelError V ι y₀ (U : Matrix X X ℂ) (4 * α) := by
  -- Compose the workspace Kraus operators with the decoder Kraus operators.
  -- The decoded channel is the Kraus map of `D_b K_w`, with `K_w = (I ⊗ ⟨w|) V`. Its
  -- operator for `(b, w) = (none, w₀)` is the compressed block `A = E† K_{w₀}`; the decoder is
  -- trace preserving, so `∑ (D_b K_w)† (D_b K_w) = V† V = I`, and the argument of
  -- the distinguished-Kraus-operator estimate applies to this family.
  classical
  unfold HasDecodedChannelError decoderChannel
  rw [discardChannel_eq_krausMap, krausMap_comp_krausMap]
  have hK₀ : ‖toOp (workspaceKraus V w₀)‖ ≤ 1 := by
    rw [toOp_workspaceKraus]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one_of_le (Port.norm_adjoint_le_one _) (norm_nonneg _) hV.norm_le_one)
  have hEH : ‖toOp (embeddingMatrix ι)ᴴ‖ ≤ 1 := by
    rw [norm_toOp_conjTranspose_ci1]
    exact (Port.ofEmbedding ι).norm_le_one
  have hA : ‖toOp (decoderKraus ι y₀ none * workspaceKraus V w₀)‖ ≤ 1 := by
    rw [toOp_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_one_of_le hEH (norm_nonneg _) hK₀)
  have hVV : ∑ w, (workspaceKraus V w)ᴴ * workspaceKraus V w = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀), sum_workspaceKraus_erase_eq V hV w₀]
    abel
  have hall : ∑ p : Option D × W, (decoderKraus ι y₀ p.1 * workspaceKraus V p.2)ᴴ *
      (decoderKraus ι y₀ p.1 * workspaceKraus V p.2) = 1 := by
    calc _ = ∑ w, (workspaceKraus V w)ᴴ * (∑ b, (decoderKraus ι y₀ b)ᴴ * decoderKraus ι y₀ b) *
          workspaceKraus V w := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [sum_decoderKraus_conjTranspose_mul]
          simp only [Matrix.mul_one]
          exact hVV
  have hrest : ∑ p ∈ Finset.univ.erase ((none, w₀) : Option D × W),
      (decoderKraus ι y₀ p.1 * workspaceKraus V p.2)ᴴ *
        (decoderKraus ι y₀ p.1 * workspaceKraus V p.2) =
      1 - (decoderKraus ι y₀ none * workspaceKraus V w₀)ᴴ *
        (decoderKraus ι y₀ none * workspaceKraus V w₀) := by
    rw [← hall, ← Finset.add_sum_erase _ _ (Finset.mem_univ ((none, w₀) : Option D × W))]
    abel
  exact diamondNormLE_krausMap_sub_conjMap_of_erase
    (fun p : Option D × W => decoderKraus ι y₀ p.1 * workspaceKraus V p.2) (none, w₀) U hrest hA hα

/-- A clean implementation with valid data port `E` and isometry error `η` gives full diamond error at most `2η` after the workspace is discarded and the data decoded. The decoder fixes ideal outputs in the image of `E`. -/
theorem hasDecodedChannelError_of_hasCleanOutputError [Fintype X] [Fintype D] [Fintype W]
    [DecidableEq X] [DecidableEq D] [DecidableEq W] (V : Matrix (D × W) X ℂ)
    (hV : IsIsometry (toOp V)) (ι : X ↪ D) (y₀ : X) (w₀ : W) (U : Matrix.unitaryGroup X ℂ)
    {η : ℝ} (hη : HasCleanOutputError V w₀ (embeddingMatrix ι * (U : Matrix X X ℂ)) η) :
    HasDecodedChannelError V ι y₀ (U : Matrix X X ℂ) (2 * η) := by
  -- The decoder and partial trace fix the ideal channel and are contractive on every reference.
  -- With `J = I ⊗ |w₀⟩` and `E = embeddingMatrix ι`, `Dec (Tr_W (J E U ρ U† E† J†)) = U ρ U†`, so
  -- the error channel is `Dec ∘ Tr_W ∘ (V (·) V† - (J E U)(·)(J E U)†)`; the decoder and the
  -- partial trace are bounded by `1` and the good-branch identity gives `2η`.
  classical
  unfold HasDecodedChannelError
  unfold HasCleanOutputError at hη
  set E := embeddingMatrix ι with hEdef
  set E₀ := embeddingMatrix (⟨fun d => (d, w₀), fun _ _ h => (Prod.ext_iff.mp h).1⟩ :
    D ↪ D × W) with hE₀def
  have hE₀ : E₀ᴴ * E₀ = 1 := embeddingMatrix_conjTranspose_mul _
  have hE : Eᴴ * E = 1 := embeddingMatrix_conjTranspose_mul _
  have hU : (U : Matrix X X ℂ)ᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact U.2.1
  have hη' : ‖toOp (V - E₀ * (E * (U : Matrix X X ℂ)))‖ ≤ η := by
    rw [map_sub, toOp_mul]
    exact hη
  have hEU : (E₀ * (E * (U : Matrix X X ℂ)))ᴴ * (E₀ * (E * (U : Matrix X X ℂ))) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc E₀ᴴ, hE₀, Matrix.one_mul, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul, hU]
  have hdec : decoderChannel ι y₀ ∘ₗ conjMap (E * (U : Matrix X X ℂ)) =
      conjMap (U : Matrix X X ℂ) := by
    unfold decoderChannel
    rw [krausMap_comp_conjMap]
    have hb : ∀ b, decoderKraus ι y₀ b * (E * (U : Matrix X X ℂ)) =
        if b = none then (U : Matrix X X ℂ) else 0 := fun b => by
      rw [← Matrix.mul_assoc, decoderKraus_mul_embeddingMatrix]
      split_ifs <;> simp
    simp only [hb]
    unfold krausMap
    simp only [apply_ite conjMap, conjMap_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsplit : decoderChannel ι y₀ ∘ₗ discardChannel V - conjMap (U : Matrix X X ℂ) =
      decoderChannel ι y₀ ∘ₗ
        (partialTraceRight ∘ₗ (conjMap V - conjMap (E₀ * (E * (U : Matrix X X ℂ))))) := by
    rw [← hdec, ← discardChannel_ancilla_mul (E * (U : Matrix X X ℂ)) w₀, discardChannel,
      discardChannel, LinearMap.comp_sub, LinearMap.comp_sub]
  rw [hsplit]
  exact ((diamondNormLE_decoderChannel ι y₀).comp zero_le_one
    (diamondNormLE_partialTraceRight.comp zero_le_one
      (diamondNormLE_conjMap_sub_conjMap_of_le V (E₀ * (E * (U : Matrix X X ℂ)))
        hV.norm_le_one (isIsometry_toOp_of_conjTranspose_mul_self hEU).norm_le_one hη'))).mono
    (le_of_eq (by ring))

end LinearQuerySynthesis.Channels

end
