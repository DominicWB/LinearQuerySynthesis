/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ColRangeZ
import LinearQuerySynthesis.Refined.BinExec

/-!
# Analytic bounds of the column records on the binary grid

The bounds of `FbCirc/ColBridge.lean` and `FbCirc/ColRange.lean` for the phases `phaseQB` of the
binary grid: the exact column amplitudes have squared norm at most `(4/5)²` (`colAmpB_sq_le`), the
computed masses sum to at most `1` (`colMassQB_sum_le`), and the computed path rows and outputs have
parts at most `2` (`pathRow_part_leB`, `pathOut_part_leB`).
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace ColB

open Exec Matrix FbC Bin ColS

variable {k s L : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {nR : ℕ} (Kc : Code 𝔽 s nR)

/-- The path matrix of a general matrix: `‖Z (DZ)^h C‖ ≤ r^h c`. -/
theorem norm_pathMB_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {D : Matrix (Fin s) (Fin s) ℂ} {C : Matrix (Fin s) κ ℂ} {r c : ℝ} (hD : ‖D‖ ≤ r)
    (hC : ‖C‖ ≤ c) (h : ℕ) (z : BGrid L nR) : ‖Bin.pathMatrix Kc.coord Kc.α D C h z‖ ≤ r ^ h * c := by
  have hZ := binPhase_mem_unitaryGroup Kc z
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hD
  rw [Bin.pathMatrix, Matrix.mul_assoc, norm_unitary_mul hZ]
  calc ‖(D * Refined.binPhase Kc.coord Kc.α z) ^ h * C‖ ≤ ‖(D * Refined.binPhase Kc.coord Kc.α z) ^ h‖ * ‖C‖ := norm_mul_le' _ _
    _ ≤ r ^ h * c := by
        refine mul_le_mul ((norm_pow_le' _ h).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ h)) hC
          (norm_nonneg _) (pow_nonneg hr0 h)
        rw [norm_mul_unitary hZ]; exact hD

/-- **The exact column amplitudes** of a matrix with `‖D‖ ≤ 9/16`, `‖C‖ ≤ 17/16` have squared
norm at most `(4/5)²`. -/
theorem colAmpB_sq_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hD : ‖blkD V‖ ≤ 9 / 16) (hC : ‖blkC V‖ ≤ 17 / 16)
    (i : Fin s) (z : BGrid L nR) :
    ∑ ma : Fin (L + 1) × κ, ‖Bin.colAmp Kc V (Sum.inr i) z ma‖ ^ 2 ≤ (4 / 5) ^ 2 := by
  rw [Fintype.sum_prod_type]
  have hrow : ∀ m : Fin (L + 1), ∑ a : κ, ‖Bin.colAmp Kc V (Sum.inr i) z (m, a)‖ ^ 2 ≤
      ((m : ℕ) : ℝ) / 4 * ((17 / 16) ^ 2 * ((9 / 16) ^ 2) ^ ((m : ℕ) - 1)) := by
    intro m
    by_cases hm : (m : ℕ) = 0
    · have h0 : ∀ a : κ, Bin.colAmp Kc V (Sum.inr i) z (m, a) = 0 := fun a => by
        simp [Bin.colAmp, Bin.inCol, hm]
      simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, hm, Nat.cast_zero, zero_div, zero_mul, le_refl]
    · have e : ∀ a : κ, ‖Bin.colAmp Kc V (Sum.inr i) z (m, a)‖ ^ 2 =
          ((m : ℕ) : ℝ) / 4 * ‖Bin.pathMatrix Kc.coord Kc.α (blkD V) (blkC V) ((m : ℕ) - 1) z i a‖ ^ 2 :=
        fun a => by
          simp only [Bin.colAmp, Bin.inCol, hm, ite_false, Bin.hdeg]
          rw [norm_mul, norm_mul, norm_star, mul_pow, mul_pow,
            norm_sq_ofReal_sqrt (Nat.cast_nonneg _), show ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 by norm_num]
          ring
      rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (sum_row_normSq_le _ i).trans ?_
      have := norm_pathMB_le Kc hD hC ((m : ℕ) - 1) z
      calc ‖Bin.pathMatrix Kc.coord Kc.α (blkD V) (blkC V) ((m : ℕ) - 1) z‖ ^ 2
          ≤ ((9 / 16) ^ ((m : ℕ) - 1) * (17 / 16)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = (17 / 16) ^ 2 * ((9 / 16) ^ 2) ^ ((m : ℕ) - 1) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm ((m : ℕ) - 1) 2]; ring
  calc ∑ m : Fin (L + 1), ∑ a : κ, ‖Bin.colAmp Kc V (Sum.inr i) z (m, a)‖ ^ 2
      ≤ ∑ m : Fin (L + 1), ((m : ℕ) : ℝ) / 4 * ((17 / 16) ^ 2 * ((9 / 16) ^ 2) ^ ((m : ℕ) - 1)) :=
        Finset.sum_le_sum fun m _ => hrow m
    _ = (17 / 16) ^ 2 / 4 * ∑ m ∈ Finset.range (L + 1), (m : ℝ) * ((9 / 16) ^ 2) ^ (m - 1) := by
        rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range
          (fun m => (m : ℝ) / 4 * ((17 / 16) ^ 2 * ((9 / 16 : ℝ) ^ 2) ^ (m - 1)))]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ (17 / 16) ^ 2 / 4 * (1 / (1 - (9 / 16) ^ 2) ^ 2) := by
        gcongr
        exact sum_mul_pow_le _ (by norm_num) (by norm_num) L
    _ ≤ (4 / 5) ^ 2 := by norm_num

/-- **The computed masses sum to at most `1`.** -/
theorem colMassQB_sum_le {Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    (hD : ‖blkD (cm Vq)‖ ≤ 9 / 16) (hC : ‖blkC (cm Vq)‖ ≤ 17 / 16) (z : BGrid L nR) {bZ : ℕ} {εZ : ℝ}
    (hZt : ‖cm (phaseQB bZ Kc z).get - Refined.binPhase Kc.coord Kc.α z‖ ≤ εZ) (hεZ : εZ ≤ 1 / 2) (bR : ℕ)
    (hb : ((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 64) (i : Fin s) :
    ∑ ma : Fin (L + 1) × Fin k, colMassQ bR (phaseQB bZ Kc z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get)) (QArr.ofMat Vq.toBlocks₂₁) i ma
      ≤ 1 := by
  have hεZ0 : 0 ≤ εZ := (norm_nonneg _).trans hZt
  have hcomp := colAmpQB_err Kc hD (hC.trans (by norm_num)) z hZt hεZ bR i
  have hex := colAmpB_sq_le Kc hD hC i z (L := L)
  have hB0 : 0 ≤ ((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) := by positivity
  have hsum := sum_sq_tri (by norm_num : (0 : ℝ) ≤ 4 / 5) hB0 hex hcomp
  have h2 : ∑ ma : Fin (L + 1) × Fin k, ‖colAmpQ bR (phaseQB bZ Kc z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get)) (QArr.ofMat Vq.toBlocks₂₁) i ma‖ ^ 2
      ≤ 1 := by
    refine le_trans (le_of_eq_of_le (Finset.sum_congr rfl fun ma _ => ?_) hsum) ?_
    · congr 2; ring
    · nlinarith
  have h3 : ((∑ ma : Fin (L + 1) × Fin k, colMassQ bR (phaseQB bZ Kc z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get)) (QArr.ofMat Vq.toBlocks₂₁) i ma :
        ℚ) : ℝ) ≤ 1 := by
    push_cast
    simp only [colMassQ_eq]
    exact h2
  exact_mod_cast h3

/-- **The computed path outputs have parts at most `2`.** -/
theorem pathOut_part_leB {Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    (hD : ‖blkD (cm Vq)‖ ≤ 9 / 16) (hC : ‖blkC (cm Vq)‖ ≤ 17 / 16) (z : BGrid L nR) {bZ : ℕ} {εZ : ℝ}
    (hZt : ‖cm (phaseQB bZ Kc z).get - Refined.binPhase Kc.coord Kc.α z‖ ≤ εZ) (hεZ : εZ ≤ 1 / 2) (bR : ℕ)
    (hb : ((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 64) (i : Fin s)
    {h : ℕ} (hh : h < L) (a : Fin k) (q : ℕ) :
    |part q ((pathOut bR (pathRow bR (phaseQB bZ Kc z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get)) i h)
      (QArr.ofMat Vq.toBlocks₂₁)).get 0 a)| ≤ 2 := by
  have hεZ0 : 0 ≤ εZ := (norm_nonneg _).trans hZt
  have hZ1 : ‖Refined.binPhase Kc.coord Kc.α z‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (binPhase_mem_unitaryGroup Kc z)
  have hX : cm (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get)).get =
      blkD (cm Vq) * cm (phaseQB bZ Kc z).get := by
    rw [QArr.get_ofMat, cm_mul]; rfl
  have hCt : cm (QArr.ofMat Vq.toBlocks₂₁).get = blkC (cm Vq) := by rw [QArr.get_ofMat]; rfl
  have hCt2 : ‖cm (QArr.ofMat Vq.toBlocks₂₁).get‖ ≤ 2 := by rw [hCt]; linarith
  have herr := pathOut_err hD hZ1 hZt hεZ hX hCt2 bR i h
  have hR : ‖(Refined.binPhase Kc.coord Kc.α z * (blkD (cm Vq) * Refined.binPhase Kc.coord Kc.α z) ^ h *
      cm (QArr.ofMat Vq.toBlocks₂₁).get).submatrix (fun _ : Fin 1 => i) id‖ ≤ 17 / 16 := by
    refine (norm_submatrix_le _ (row_inj i) Function.injective_id).trans ?_
    have h1 := norm_pathMB_le Kc hD (show ‖cm (QArr.ofMat Vq.toBlocks₂₁).get‖ ≤ 17 / 16 by
      rw [hCt]; exact hC) h z
    have h2 : (9 / 16 : ℝ) ^ h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : (9 / 16 : ℝ) ^ h * (17 / 16) ≤ 17 / 16 := by nlinarith
    exact h1.trans h3
  have hrho : (2 * (h : ℝ) + 3) * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 64 := by
    have h1 : (2 * (h : ℝ) + 3) ≤ ((L : ℝ) + 1) ^ 2 := by
      have : (h : ℝ) + 1 ≤ L := by exact_mod_cast hh
      nlinarith
    have : 0 ≤ εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR := by positivity
    nlinarith
  have hg : ‖cm (pathOut bR (pathRow bR (phaseQB bZ Kc z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get)) i h)
      (QArr.ofMat Vq.toBlocks₂₁)).get‖ ≤ 2 := by
    have := norm_sub_norm_le (cm (pathOut bR (pathRow bR (phaseQB bZ Kc z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get)) i h)
      (QArr.ofMat Vq.toBlocks₂₁)).get)
      ((Refined.binPhase Kc.coord Kc.α z * (blkD (cm Vq) * Refined.binPhase Kc.coord Kc.α z) ^ h *
        cm (QArr.ofMat Vq.toBlocks₂₁).get).submatrix (fun _ : Fin 1 => i) id)
    linarith
  exact part_entry_le hg (by norm_num) 0 a q


/-- **The computed path rows have parts at most `2`.** -/
theorem pathRow_part_leB {Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    (hD : ‖blkD (cm Vq)‖ ≤ 9 / 16) (z : BGrid L nR) {bZ : ℕ} {εZ : ℝ}
    (hZt : ‖cm (phaseQB bZ Kc z).get - Refined.binPhase Kc.coord Kc.α z‖ ≤ εZ) (hεZ : εZ ≤ 1 / 2) (bR : ℕ)
    (hb : ((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 64) (i : Fin s)
    {h : ℕ} (hh : h < L) (j : Fin s) (q : ℕ) :
    |part q ((pathRow bR (phaseQB bZ Kc z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get)) i h).get 0 j)| ≤ 2 := by
  have hεZ0 : 0 ≤ εZ := (norm_nonneg _).trans hZt
  have hZ1 : ‖Refined.binPhase Kc.coord Kc.α z‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (binPhase_mem_unitaryGroup Kc z)
  have hX : cm (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get)).get =
      blkD (cm Vq) * cm (phaseQB bZ Kc z).get := by
    rw [QArr.get_ofMat, cm_mul]; rfl
  have herr := pathRow_err hD hZ1 hZt hεZ hX bR i h
  have hDZ : ‖blkD (cm Vq) * Refined.binPhase Kc.coord Kc.α z‖ ≤ 1 :=
    (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg (blkD (cm Vq)), norm_nonneg (Refined.binPhase Kc.coord Kc.α z)])
  have hR : ‖(Refined.binPhase Kc.coord Kc.α z * (blkD (cm Vq) * Refined.binPhase Kc.coord Kc.α z) ^ h).submatrix
      (fun _ : Fin 1 => i) id‖ ≤ 1 :=
    (norm_submatrix_le _ (row_inj i) Function.injective_id).trans
      (norm_mul_le_of_norm_le_one hZ1 (norm_pow_le_one hDZ h))
  have hrho : ((h : ℝ) + 1) * (εZ + (1 + s) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 64 := by
    have h1 : (h : ℝ) + 1 ≤ ((L : ℝ) + 1) ^ 2 := by
      have : (h : ℝ) + 1 ≤ L := by exact_mod_cast hh
      nlinarith
    have h2 : (1 + (s : ℝ)) * (1 / 2 : ℝ) ^ bR ≤ (1 + s + k) * (1 / 2 : ℝ) ^ bR := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ bR := by positivity
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have : 0 ≤ εZ + (1 + s) * (1 / 2 : ℝ) ^ bR := by positivity
    calc ((h : ℝ) + 1) * (εZ + (1 + s) * (1 / 2 : ℝ) ^ bR)
        ≤ ((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) := by
          apply mul_le_mul h1 (by linarith) this (by positivity)
      _ ≤ 1 / 64 := hb
  have hg : ‖cm (pathRow bR (phaseQB bZ Kc z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get)) i h).get‖ ≤ 2 := by
    have := norm_sub_norm_le (cm (pathRow bR (phaseQB bZ Kc z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get)) i h).get)
      ((Refined.binPhase Kc.coord Kc.α z * (blkD (cm Vq) * Refined.binPhase Kc.coord Kc.α z) ^ h).submatrix (fun _ : Fin 1 => i) id)
    linarith
  exact part_entry_le hg (by norm_num) 0 j q


end ColB

end Refined

end LinearQuerySynthesis
