/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.ColSpec

/-!
# The column-word block computes the column words

* `ColS.cMass`, `ColS.cPh`: the masses and phase residues of the column records `colRecsQ`
  (`colRecsQ_eq`).
* Analytic bounds for a supplied matrix with `‖D‖ ≤ 9/16`, `‖C‖ ≤ 17/16` and the evaluator's
  budget `(L+1)²(ε_Z + (1+s+k)2^{-b_R}) ≤ 1/64`: the exact column amplitudes have squared norm at
  most `(4/5)²` (`colAmp_sq_le`), the computed masses sum to at most `1` (`colMassQ_sum_le`), and
  the computed path outputs have parts at most `2` (`pathOut_part_le`).
* `ClC.CPar.CIn.Spec`: the data of the records read by the block (the scanned matrix, the bits of
  the exponents, the phase point, the column label). Under it the mass numerators of the block are
  the masses of the records (`MN_mOf`), the floors are the floors of the records (`FN_Fc`,
  `FRN_Fc`) and the phase residues are those of the records (`ph_phX`).
* **`col_par1`, `col_par2`**: the parities `P₁`, `P₂` of the block are the parities of the complete
  column words `gWord (wordR₁ …)`, `gWord (wordR₂ …)` with the mask.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace ColS

open Exec Matrix FbC

/-! ### The masses and the phases of the column records -/

section Recs

variable {k s L : ℕ}

/-- The masses of the column records of the index `x` at the phase point `z`. -/
def cMass (bR bZ K P : ℕ) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : Grid (2 ^ K) L) : Fin (L + 1) × Fin k → ℚ :=
  match x with
  | Sum.inl (Sum.inl b) => keptMass b
  | Sum.inl (Sum.inr i) =>
    colMassQ bR (phaseQ (s := s) bZ K P z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) (QArr.ofMat Vq.toBlocks₂₁) i
  | Sum.inr _ => fun _ => 0

/-- The phase residues of the column records of the index `x` at the phase point `z`. -/
def cPh (prec bB bR bZ K P : ℕ) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : Grid (2 ^ K) L) : Fin (L + 1) × Fin k → ℕ :=
  match x with
  | Sum.inl (Sum.inl _) => fun _ => 0
  | Sum.inl (Sum.inr i) =>
    colPhQ prec bB bR (phaseQ (s := s) bZ K P z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) (QArr.ofMat Vq.toBlocks₂₁) i
  | Sum.inr _ => fun _ => 0

theorem colRecsQ_cMass (Q prec bB bR bZ K P : ℕ) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : Grid (2 ^ K) L) :
    colRecsQ Q prec bB bR bZ K P Vq x z =
      ampRecs Q (colLabels L k) (cMass bR bZ K P Vq x z) (cPh prec bB bR bZ K P Vq x z) := by
  rcases x with (b | i) | l <;> rfl

theorem cMass_nonneg (bR bZ K P : ℕ) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : Grid (2 ^ K) L) (y : Fin (L + 1) × Fin k) :
    0 ≤ cMass bR bZ K P Vq x z y := by
  rcases x with (b | i) | l
  · show 0 ≤ keptMass b y
    unfold keptMass; split_ifs <;> norm_num
  · show 0 ≤ colMassQ _ _ _ _ i y
    unfold colMassQ; split_ifs
    · exact le_rfl
    · unfold QC.normSq
      exact mul_nonneg (by positivity) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  · exact le_rfl

theorem cPh_lt (prec bB bR bZ K P : ℕ) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : Grid (2 ^ K) L) (y : Fin (L + 1) × Fin k) :
    cPh prec bB bR bZ K P Vq x z y < 2 ^ bB := by
  rcases x with (b | i) | l
  · exact Nat.two_pow_pos _
  · show colPhQ _ _ _ _ _ _ i y < _
    unfold colPhQ angleIdx; split_ifs
    · exact Nat.two_pow_pos _
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.two_pow_pos _

/-- The label of index `y < (L+1)k` is `(⌊y/k⌋, y mod k)`. -/
theorem symm_pair {y : ℕ} (h : y < Enum.card (Fin (L + 1) × Fin k)) :
    (Enum.equiv.symm ⟨y, h⟩ : Fin (L + 1) × Fin k) =
      (⟨y / k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)⟩,
        ⟨y % k, Nat.mod_lt _ (by
          rcases Nat.eq_zero_or_pos k with hk | hk
          · rw [card_pair, hk, Nat.mul_zero] at h; omega
          · exact hk)⟩) := by
  apply Enum.equiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [idx_pair]
  exact (Nat.div_add_mod' y k).symm

theorem symm_unit {ι : Type*} [Enum ι] (h : Enum.card ι < Enum.card (ι ⊕ Unit)) :
    (Enum.equiv.symm ⟨Enum.card ι, h⟩ : ι ⊕ Unit) = Sum.inr () := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rfl

end Recs

/-! ### Analytic bounds -/

section Bounds

variable {k s L : ℕ}

theorem cm_conjTranspose {m n : Type*} (A : Matrix m n QC) : cm Aᴴ = (cm A)ᴴ := by
  ext i j
  simp only [cm, Matrix.map_apply, Matrix.conjTranspose_apply, QC.toC_star]

theorem blkD_conjTranspose {κ σ : Type*} (A : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) :
    blkD Aᴴ = (blkD A)ᴴ := by
  ext i j; rfl

theorem blkC_conjTranspose {κ σ : Type*} (A : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) :
    blkC Aᴴ = (blkB A)ᴴ := by
  ext i j; rfl

/-- The path matrix of a general matrix: `‖Z (DZ)^h C‖ ≤ r^h c`. -/
theorem norm_pathM_le {κ : Type*} [Fintype κ] [DecidableEq κ] {M : ℕ} [NeZero M] (P : ℕ)
    {D : Matrix (Fin s) (Fin s) ℂ} {C : Matrix (Fin s) κ ℂ} {r c : ℝ} (hD : ‖D‖ ≤ r)
    (hC : ‖C‖ ≤ c) (h : ℕ) (z : Grid M L) : ‖pathMatrix P D C h z‖ ≤ r ^ h * c := by
  have hZ := gridPhase_mem_unitaryGroup (s := s) P z
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hD
  rw [pathMatrix, Matrix.mul_assoc, norm_unitary_mul hZ]
  calc ‖(D * gridPhase P z) ^ h * C‖ ≤ ‖(D * gridPhase P z) ^ h‖ * ‖C‖ := norm_mul_le' _ _
    _ ≤ r ^ h * c := by
        refine mul_le_mul ((norm_pow_le' _ h).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ h)) hC
          (norm_nonneg _) (pow_nonneg hr0 h)
        rw [norm_mul_unitary hZ]; exact hD

/-- **The exact column amplitudes** of a matrix with `‖D‖ ≤ 9/16`, `‖C‖ ≤ 17/16` have squared
norm at most `(4/5)²`. -/
theorem colAmp_sq_le {κ : Type*} [Fintype κ] [DecidableEq κ] {M : ℕ} [NeZero M] (P : ℕ)
    {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hD : ‖blkD V‖ ≤ 9 / 16) (hC : ‖blkC V‖ ≤ 17 / 16)
    (i : Fin s) (z : Grid M L) :
    ∑ ma : Fin (L + 1) × κ, ‖colAmp P V (Sum.inr i) z ma‖ ^ 2 ≤ (4 / 5) ^ 2 := by
  rw [Fintype.sum_prod_type]
  have hrow : ∀ m : Fin (L + 1), ∑ a : κ, ‖colAmp P V (Sum.inr i) z (m, a)‖ ^ 2 ≤
      ((m : ℕ) : ℝ) / 4 * ((17 / 16) ^ 2 * ((9 / 16) ^ 2) ^ ((m : ℕ) - 1)) := by
    intro m
    by_cases hm : (m : ℕ) = 0
    · have h0 : ∀ a : κ, colAmp P V (Sum.inr i) z (m, a) = 0 := fun a => by
        simp [colAmp, inCol, hm]
      simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, hm, Nat.cast_zero, zero_div, zero_mul, le_refl]
    · have e : ∀ a : κ, ‖colAmp P V (Sum.inr i) z (m, a)‖ ^ 2 =
          ((m : ℕ) : ℝ) / 4 * ‖pathMatrix P (blkD V) (blkC V) ((m : ℕ) - 1) z i a‖ ^ 2 :=
        fun a => by
          simp only [colAmp, inCol, hm, ite_false, hdeg]
          rw [norm_mul, norm_mul, norm_star, mul_pow, mul_pow,
            norm_sq_ofReal_sqrt (Nat.cast_nonneg _), show ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 by norm_num]
          ring
      rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (sum_row_normSq_le _ i).trans ?_
      have := norm_pathM_le P hD hC ((m : ℕ) - 1) z
      calc ‖pathMatrix P (blkD V) (blkC V) ((m : ℕ) - 1) z‖ ^ 2
          ≤ ((9 / 16) ^ ((m : ℕ) - 1) * (17 / 16)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = (17 / 16) ^ 2 * ((9 / 16) ^ 2) ^ ((m : ℕ) - 1) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm ((m : ℕ) - 1) 2]; ring
  calc ∑ m : Fin (L + 1), ∑ a : κ, ‖colAmp P V (Sum.inr i) z (m, a)‖ ^ 2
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
theorem colMassQ_sum_le {Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    (hD : ‖blkD (cm Vq)‖ ≤ 9 / 16) (hC : ‖blkC (cm Vq)‖ ≤ 17 / 16) {K : ℕ} (P : ℕ)
    (z : Grid (2 ^ K) L) {bZ : ℕ} {εZ : ℝ}
    (hZt : ‖cm (phaseQ (s := s) bZ K P z).get - gridPhase P z‖ ≤ εZ) (hεZ : εZ ≤ 1 / 2) (bR : ℕ)
    (hb : ((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 64) (i : Fin s) :
    ∑ ma : Fin (L + 1) × Fin k, colMassQ bR (phaseQ (s := s) bZ K P z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) (QArr.ofMat Vq.toBlocks₂₁) i ma
      ≤ 1 := by
  have hεZ0 : 0 ≤ εZ := (norm_nonneg _).trans hZt
  have hcomp := colAmpQ_err P hD (hC.trans (by norm_num)) z hZt hεZ bR i (L := L)
  have hex := colAmp_sq_le P hD hC i z (L := L)
  have hB0 : 0 ≤ ((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) := by positivity
  have hsum := sum_sq_tri (by norm_num : (0 : ℝ) ≤ 4 / 5) hB0 hex hcomp
  have h2 : ∑ ma : Fin (L + 1) × Fin k, ‖colAmpQ bR (phaseQ (s := s) bZ K P z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) (QArr.ofMat Vq.toBlocks₂₁) i ma‖ ^ 2
      ≤ 1 := by
    refine le_trans (le_of_eq_of_le (Finset.sum_congr rfl fun ma _ => ?_) hsum) ?_
    · congr 2; ring
    · nlinarith
  have h3 : ((∑ ma : Fin (L + 1) × Fin k, colMassQ bR (phaseQ (s := s) bZ K P z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) (QArr.ofMat Vq.toBlocks₂₁) i ma :
        ℚ) : ℝ) ≤ 1 := by
    push_cast
    simp only [colMassQ_eq]
    exact h2
  exact_mod_cast h3

/-- **The computed path outputs have parts at most `2`.** -/
theorem pathOut_part_le {Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    (hD : ‖blkD (cm Vq)‖ ≤ 9 / 16) (hC : ‖blkC (cm Vq)‖ ≤ 17 / 16) {K : ℕ} (P : ℕ)
    (z : Grid (2 ^ K) L) {bZ : ℕ} {εZ : ℝ}
    (hZt : ‖cm (phaseQ (s := s) bZ K P z).get - gridPhase P z‖ ≤ εZ) (hεZ : εZ ≤ 1 / 2) (bR : ℕ)
    (hb : ((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 64) (i : Fin s)
    {h : ℕ} (hh : h < L) (a : Fin k) (q : ℕ) :
    |part q ((pathOut bR (pathRow bR (phaseQ (s := s) bZ K P z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) i h)
      (QArr.ofMat Vq.toBlocks₂₁)).get 0 a)| ≤ 2 := by
  have hεZ0 : 0 ≤ εZ := (norm_nonneg _).trans hZt
  have hZ1 : ‖gridPhase (M := 2 ^ K) (L := L) (s := s) P z‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (gridPhase_mem_unitaryGroup P z)
  have hX : cm (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)).get =
      blkD (cm Vq) * cm (phaseQ (s := s) bZ K P z).get := by
    rw [QArr.get_ofMat, cm_mul]; rfl
  have hCt : cm (QArr.ofMat Vq.toBlocks₂₁).get = blkC (cm Vq) := by rw [QArr.get_ofMat]; rfl
  have hCt2 : ‖cm (QArr.ofMat Vq.toBlocks₂₁).get‖ ≤ 2 := by rw [hCt]; linarith
  have herr := pathOut_err hD hZ1 hZt hεZ hX hCt2 bR i h
  have hR : ‖(gridPhase P z * (blkD (cm Vq) * gridPhase P z) ^ h *
      cm (QArr.ofMat Vq.toBlocks₂₁).get).submatrix (fun _ : Fin 1 => i) id‖ ≤ 17 / 16 := by
    refine (norm_submatrix_le _ (row_inj i) Function.injective_id).trans ?_
    have h1 := norm_pathM_le P hD (show ‖cm (QArr.ofMat Vq.toBlocks₂₁).get‖ ≤ 17 / 16 by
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
  have hg : ‖cm (pathOut bR (pathRow bR (phaseQ (s := s) bZ K P z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) i h)
      (QArr.ofMat Vq.toBlocks₂₁)).get‖ ≤ 2 := by
    have := norm_sub_norm_le (cm (pathOut bR (pathRow bR (phaseQ (s := s) bZ K P z)
      (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) i h)
      (QArr.ofMat Vq.toBlocks₂₁)).get)
      ((gridPhase P z * (blkD (cm Vq) * gridPhase P z) ^ h *
        cm (QArr.ofMat Vq.toBlocks₂₁).get).submatrix (fun _ : Fin 1 => i) id)
    linarith
  exact part_entry_le hg (by norm_num) 0 a q

end Bounds

end ColS

namespace ClC

namespace CPar

open SLC SLC.WExp Exec FbC Matrix ColS

namespace CIn

variable {C : CPar} {pq pρ pκ pW pB o : ℕ} {G : ℕ → ℤ} {qr ρ κ A : ℕ}

/-- **The data of the column records read by the block**: the scanned words hold `W`, the bit
words hold the exponents `c_j` of the phase point `z` (frequency modulus `P`), and the padded
index is the index of the column label `x`. -/
structure Spec (S : C.CIn pq pρ pκ pW pB o G qr ρ κ A)
    (Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC) (cz : ℕ → ℕ) (P : ℕ)
    (z : Grid (2 ^ C.K) C.L) (x : (Fin C.k ⊕ Fin C.s) ⊕ Fin C.L) : Prop where
  hW : C.RepW G pW Wm
  hB : C.RepB G pB cz
  hcz : ∀ j < C.s, cz j < 2 ^ C.K
  hbR : C.bR ≤ C.bZ
  hZ : (phaseQ (s := C.s) C.bZ C.K P z).get = diagonal (C.Zd cz)
  hρx : ρ = (Enum.equiv x : ℕ)

namespace Spec

variable {S : C.CIn pq pρ pκ pW pB o G qr ρ κ A}
  {Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC} {cz : ℕ → ℕ} {P : ℕ}
  {z : Grid (2 ^ C.K) C.L} {x : (Fin C.k ⊕ Fin C.s) ⊕ Fin C.L}

/-- The masses of the records. -/
abbrev ms (_T : S.Spec Wm cz P z x) : Fin (C.L + 1) × Fin C.k → ℚ :=
  cMass C.bR C.bZ C.K P (C.Vsel κ Wm) x z

/-- The phase residues of the records. -/
abbrev phs (_T : S.Spec Wm cz P z x) : Fin (C.L + 1) × Fin C.k → ℕ :=
  cPh C.prec C.bB C.bR C.bZ C.K P (C.Vsel κ Wm) x z

/-- The output numerators of the block. -/
abbrev gv (_T : S.Spec Wm cz P z x) : ℕ → ℕ → ℕ → ℤ := fun h a q => G (C.gP o h a q)

variable (T : S.Spec Wm cz P z x)
include T

/-- The outputs of the block for the eliminated label `inr i`. -/
theorem g_mid {i : Fin C.s} (hx : x = Sum.inl (Sum.inr i)) {h : ℕ} (hL : h < C.L) (a : Fin C.k)
    {q : ℕ} (hq : q < 2) :
    ((G (C.gP o h a q) : ℤ) : ℚ) = part q ((colRow C.bR (phaseQ (s := C.s) C.bZ C.K P z)
      (QArr.ofMat ((C.Vsel κ Wm).toBlocks₂₂ * (phaseQ (s := C.s) C.bZ C.K P z).get))
      (QArr.ofMat (C.Vsel κ Wm).toBlocks₂₁) i (h + 1)).get 0 a) * 2 ^ C.bR := by
  have hρi : ρ = C.k + i := by rw [T.hρx, hx]; rfl
  exact S.g_val T.hW T.hB T.hcz T.hbR T.hZ (by rw [QArr.get_ofMat, T.hZ]) (QArr.get_ofMat _) i hρi
    hL a hq

omit T in
theorem mass_arith (m : ℕ) (G0 G1 : ℤ) (g : QC) (b : ℕ) (h0 : (G0 : ℚ) = part 0 g * 2 ^ b)
    (h1 : (G1 : ℚ) = part 1 g * 2 ^ b) :
    ((((m : ℕ) : ℤ) * (G0 * G0 + G1 * G1) : ℤ) : ℚ) / 2 ^ (2 * b + 2) =
      (m : ℚ) / 4 * QC.normSq g := by
  push_cast
  rw [h0, h1, show part 0 g = g.re from rfl, show part 1 g = g.im from rfl]
  unfold QC.normSq
  rw [pow_add, show (2 : ℚ) ^ (2 * b) = (2 ^ b) ^ 2 by rw [← pow_mul, mul_comm]]
  field_simp
  ring

/-- **The mass numerators are the masses of the records.** -/
theorem MN_mOf {y : ℕ} (hy : y < C.D) :
    ((C.MN ρ T.gv y : ℤ) : ℚ) / 2 ^ C.eM = mOf T.ms y := by
  have hk := S.hk
  have hyc : y < Enum.card (Fin (C.L + 1) × Fin C.k) := hy
  unfold mOf
  rw [dite_eq_left hyc, symm_pair hyc]
  have hρ := T.hρx
  have hD : C.D = C.k + C.L * C.k := by simp only [CPar.D]; ring
  rcases x with (b | i) | l
  · have hρb : ρ = b := hρ
    have hb := b.2
    show _ = keptMass b _
    unfold keptMass MN
    by_cases hyk : y < C.k
    · rw [ite_eq_left hyk]
      have hy0 : y / C.k = 0 := Nat.div_eq_of_lt hyk
      have hym : y % C.k = y := Nat.mod_eq_of_lt hyk
      by_cases hby : ρ = y
      · rw [ite_eq_left hby, ite_eq_left ⟨hy0, Fin.ext (show y % C.k = (b : ℕ) by omega)⟩]
        push_cast
        rw [show C.eM = 2 * C.bR + 2 from rfl, pow_add, div_eq_iff (by positivity)]
        ring
      · rw [ite_eq_right hby, ite_eq_right (fun h => hby (by
          have : y % C.k = (b : ℕ) := congrArg Fin.val h.2
          omega))]
        simp
    · have hpos : 0 < y / C.k := Nat.div_pos (by omega) hk
      rw [ite_eq_right hyk, ite_eq_right (by omega), ite_eq_right (fun h => by
        have : y / C.k = 0 := h.1
        omega)]
      simp
  · have hρi : ρ = C.k + i := hρ
    have hi := i.2
    show _ = colMassQ C.bR _ _ _ i _
    unfold colMassQ MN
    by_cases hyk : y < C.k
    · rw [ite_eq_left hyk, ite_eq_right (by omega),
        ite_eq_left (show (((⟨y / C.k, _⟩ : Fin (C.L + 1))) : ℕ) = 0 from Nat.div_eq_of_lt hyk)]
      simp
    · have hcond : C.k ≤ ρ ∧ ρ < C.d := by simp only [CPar.d]; omega
      rw [ite_eq_right hyk, ite_eq_left hcond]
      have hpos : 0 < y / C.k := Nat.div_pos (by omega) hk
      rw [ite_eq_right (show (((⟨y / C.k, _⟩ : Fin (C.L + 1))) : ℕ) ≠ 0 by
        show y / C.k ≠ 0
        omega)]
      have e1 : (y - C.k) / C.k = y / C.k - 1 := by
        have := Nat.add_div_right (y - C.k) hk
        rw [Nat.sub_add_cancel (by omega)] at this
        omega
      have e2 : (y - C.k) % C.k = y % C.k := by
        conv_rhs => rw [← Nat.sub_add_cancel (show C.k ≤ y by omega)]
        rw [Nat.add_mod_right]
      rw [e1, e2]
      have hh : y / C.k - 1 < C.L := by
        have : y / C.k < C.L + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hyc)
        omega
      have g0 := T.g_mid rfl hh ⟨y % C.k, Nat.mod_lt _ hk⟩ (q := 0) (by norm_num)
      have g1 := T.g_mid rfl hh ⟨y % C.k, Nat.mod_lt _ hk⟩ (q := 1) (by norm_num)
      rw [show y / C.k - 1 + 1 = y / C.k by omega] at g0 g1 ⊢
      exact mass_arith (y / C.k) _ _ _ C.bR g0 g1
  · have hρl : ρ = C.k + C.s + l := hρ
    show _ = (0 : ℚ)
    unfold MN
    by_cases hyk : y < C.k
    · rw [ite_eq_left hyk, ite_eq_right (by omega)]; simp
    · rw [ite_eq_right hyk, ite_eq_right (by simp only [CPar.d]; omega)]; simp

/-- The prefix sums of the mass numerators are the cumulative masses of the records. -/
theorem PN_sum {x' : ℕ} (hx : x' ≤ C.D) :
    ((C.PN ρ T.gv x' : ℤ) : ℚ) / 2 ^ C.eM = ∑ y ∈ Finset.range x', mOf T.ms y := by
  unfold PN
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun y hy => T.MN_mOf (by have := Finset.mem_range.1 hy; omega)

/-- **The floors of the block are the floors of the records.** -/
theorem FN_Fc {x' : ℕ} (hx : x' ≤ C.D) : C.FN ρ T.gv x' = Fc C.Q T.ms x' := by
  rw [Fc, flI_le_card C.Q T.ms (show x' ≤ Enum.card (Fin (C.L + 1) × Fin C.k) from hx),
    ← T.PN_sum hx]
  have hP := PN_nonneg (C := C) ρ T.gv x'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C.PN ρ T.gv x' = (N : ℤ) := ⟨_, (Int.toNat_of_nonneg hP).symm⟩
  unfold FN
  rw [hN, Int.toNat_natCast]
  have e : ((C.Q : ℕ) : ℚ) * (((N : ℤ) : ℚ) / 2 ^ C.eM) =
      ((N * 2 ^ C.qQ : ℕ) : ℚ) / ((2 ^ C.eM : ℕ) : ℚ) := by
    push_cast; ring
  rw [e, Nat.floor_div_eq_div]

/-- The right ends of the intervals. -/
theorem FRN_Fc {x' : ℕ} (hx : x' ≤ C.D) : C.FRN ρ T.gv x' = Fc C.Q T.ms (x' + 1) := by
  unfold FRN
  split_ifs with h
  · exact T.FN_Fc (by omega)
  · have : x' = C.D := by omega
    subst this
    exact (flI_top C.Q T.ms).symm

/-- The last floor is at most `Q` when the masses sum to at most `1`. -/
theorem FN_D_le (hsum : ∑ y, T.ms y ≤ 1) : C.FN ρ T.gv C.D ≤ C.Q := by
  rw [T.FN_Fc le_rfl]
  exact Fc_le (cMass_nonneg _ _ _ _ _ _ _) hsum (Nat.le_succ _)

/-- **The phase residues of the block are those of the records.** -/
theorem ph_phX {xs : ℕ} (hxs : xs ≤ C.D) {px py : ℕ} (hX : G px = C.gx T.gv xs 0)
    (hY : G py = -C.gx T.gv xs 1) (hc : xs < Enum.card ((Fin (C.L + 1) × Fin C.k) ⊕ Unit)) :
    C.flN ρ xs * angleIdx C.prec C.bB (zOfB C.bR G px py) =
      phX T.phs (Enum.equiv.symm ⟨xs, hc⟩) := by
  have hk := S.hk
  have hρ := T.hρx
  by_cases hxD : xs < C.D
  · have hxc : xs < Enum.card (Fin (C.L + 1) × Fin C.k) := hxD
    rw [symm_inl hc hxc, symm_pair hxc]
    show _ = T.phs _
    rcases x with (b | i) | l
    · have hρb : ρ = b := hρ
      have hb := b.2
      rw [show C.flN ρ xs = 0 by unfold flN; rw [ite_eq_right (by omega)], zero_mul]
      rfl
    · have hρi : ρ = C.k + i := hρ
      have hi := i.2
      show _ = colPhQ C.prec C.bB C.bR _ _ _ i _
      unfold colPhQ
      by_cases hxk : xs < C.k
      · rw [show C.flN ρ xs = 0 by unfold flN; rw [ite_eq_right (by omega)], zero_mul,
          ite_eq_left (show (((⟨xs / C.k, _⟩ : Fin (C.L + 1))) : ℕ) = 0 from Nat.div_eq_of_lt hxk)]
      · have hpos : 0 < xs / C.k := Nat.div_pos (by omega) hk
        rw [show C.flN ρ xs = 1 by unfold flN; rw [ite_eq_left (by simp only [CPar.d]; omega)], one_mul,
          ite_eq_right (show (((⟨xs / C.k, _⟩ : Fin (C.L + 1))) : ℕ) ≠ 0 by
            show xs / C.k ≠ 0
            omega)]
        congr 1
        have e1 : (xs - C.k) / C.k = xs / C.k - 1 := by
          have := Nat.add_div_right (xs - C.k) hk
          rw [Nat.sub_add_cancel (by omega)] at this
          omega
        have e2 : (xs - C.k) % C.k = xs % C.k := by
          conv_rhs => rw [← Nat.sub_add_cancel (show C.k ≤ xs by omega)]
          rw [Nat.add_mod_right]
        have hh : xs / C.k - 1 < C.L := by
          have : xs / C.k < C.L + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hxc)
          omega
        have g0 : ((G (C.gP o (xs / C.k - 1) (xs % C.k) 0) : ℤ) : ℚ) = _ :=
          T.g_mid rfl hh ⟨xs % C.k, Nat.mod_lt _ hk⟩ (q := 0) (by norm_num)
        have g1 : ((G (C.gP o (xs / C.k - 1) (xs % C.k) 1) : ℤ) : ℚ) = _ :=
          T.g_mid rfl hh ⟨xs % C.k, Nat.mod_lt _ hk⟩ (q := 1) (by norm_num)
        rw [show xs / C.k - 1 + 1 = xs / C.k by omega] at g0 g1
        have hgx : ∀ q, C.gx T.gv xs q = G (C.gP o (xs / C.k - 1) (xs % C.k) q) := fun q => by
          unfold gx; rw [ite_eq_left ⟨by omega, hxD⟩, e1, e2]
        apply QC.ext
        · show ((G px : ℤ) : ℚ) / 2 ^ C.bR = _
          rw [hX, hgx 0, g0, mul_div_cancel_right₀ _ (by positivity)]
          rfl
        · show ((G py : ℤ) : ℚ) / 2 ^ C.bR = _
          rw [hY, hgx 1, Int.cast_neg, g1, neg_div, mul_div_cancel_right₀ _ (by positivity)]
          rfl
    · have hρl : ρ = C.k + C.s + l := hρ
      rw [show C.flN ρ xs = 0 by unfold flN; rw [ite_eq_right (by simp only [CPar.d]; omega)], zero_mul]
      rfl
  · have hxD' : xs = C.D := by omega
    subst hxD'
    have hu : (Enum.equiv.symm ⟨C.D, hc⟩ : (Fin (C.L + 1) × Fin C.k) ⊕ Unit) = Sum.inr () :=
      symm_unit hc
    rw [hu, show C.flN ρ C.D = 0 by unfold flN; rw [ite_eq_right (by omega)], zero_mul]
    rfl

/-- **The outputs of the block are at most `2^{b_R + 1}`.** -/
theorem gv_bd (hD : ‖blkD (cm (C.Vsel κ Wm))‖ ≤ 9 / 16)
    (hC : ‖blkC (cm (C.Vsel κ Wm))‖ ≤ 17 / 16) {εZ : ℝ}
    (hZt : ‖cm (phaseQ (s := C.s) C.bZ C.K P z).get - gridPhase P z‖ ≤ εZ) (hεZ : εZ ≤ 1 / 2)
    (hb : ((C.L : ℝ) + 1) ^ 2 * (εZ + (1 + C.s + C.k) * (1 / 2 : ℝ) ^ C.bR) ≤ 1 / 64) :
    ∀ h < C.L, ∀ a < C.k, ∀ q < 2, (G (C.gP o h a q)).natAbs ≤ 2 ^ (C.bR + 1) := by
  intro h hh a ha q hq
  have hρ := T.hρx
  rcases x with (b | i) | l
  · have hρb : ρ = b := hρ
    have hb := b.2
    rw [S.g_zero (by omega) hh ha hq]; simp
  · have g0 : ((G (C.gP o h a q) : ℤ) : ℚ) = _ := T.g_mid rfl hh ⟨a, ha⟩ hq
    have hp := pathOut_part_le hD hC P z hZt hεZ C.bR hb i hh ⟨a, ha⟩ q
    have h1 : |((G (C.gP o h a q) : ℤ) : ℚ)| ≤ 2 ^ (C.bR + 1) := by
      rw [g0, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ C.bR), pow_succ]
      have : (0 : ℚ) < 2 ^ C.bR := by positivity
      exact (mul_le_mul_of_nonneg_right hp this.le).trans (le_of_eq (by ring))
    have h2 : (((G (C.gP o h a q)).natAbs : ℕ) : ℚ) ≤ ((2 ^ (C.bR + 1) : ℕ) : ℚ) := by
      rw [Nat.cast_natAbs]; push_cast; exact h1
    exact_mod_cast h2
  · have hρl : ρ = C.k + C.s + l := hρ
    rw [S.g_zero (by simp only [CPar.d]; omega) hh ha hq]; simp

end Spec

end CIn

namespace CIn2

open ColS

variable {C : CPar} {pq pρ pκ pW pB o : ℕ} {G : ℕ → ℤ} {qr ρ κ A : ℕ}
  {Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC} {cz : ℕ → ℕ} {P : ℕ}
  {z : Grid (2 ^ C.K) C.L} {x : (Fin C.k ⊕ Fin C.s) ⊕ Fin C.L}

/-- **The parity of the first column word**: `P₁ mod 2` is the parity of the complete first
column word of the records with the mask. -/
theorem col_par1 [NeZero C.k] (S2 : C.CIn2 pq pρ pκ pW pB o G qr ρ κ A)
    (T : S2.toCIn.Spec Wm cz P z x) (hsum : ∑ y, T.ms y ≤ 1)
    (hrec : (C.Q + 1) * (C.Q + 1) * 2 ^ C.bB ≤ 2 ^ C.K₂)
    {mk : Fin (C.K₁ + (C.K₂ + (C.Kh + C.bF))) → ZMod 2}
    (hmask : ∀ (m : ℕ) (hm : m < C.K₁ + (C.K₂ + (C.Kh + C.bF))), G m = ((mk ⟨m, hm⟩).val : ℤ))
    (t : Fin C.Q) (ht : (t : ℕ) = C.tN qr) :
    G (C.oT o) % 2 = ((dot (gWord C.K₁ C.K₂ C.Q (2 ^ C.bB) C.Kh C.bF
      (wordR₁ C.K₁ C.K₂ C.Q (2 ^ C.bB) (codeCol (L := C.L) (0 : Fin C.k))
        (colRecsQ C.Q C.prec C.bB C.bR C.bZ C.K P (C.Vsel κ Wm) x z) (lgC 0) t)) mk).val : ℤ) := by
  have hm := cMass_nonneg C.bR C.bZ C.K P (C.Vsel κ Wm) x z
  have hph := cPh_lt C.prec C.bB C.bR C.bZ C.K P (C.Vsel κ Wm) x z
  obtain ⟨hk1D, hk1a, hk1b⟩ := k1N_spec (C := C) (ρ := ρ) (gv := S2.gW) S2.tQ
  have hk1c : S2.k1 < Enum.card ((Fin (C.L + 1) × Fin C.k) ⊕ Unit) := Nat.lt_succ_of_le hk1D
  have hx₁ : ((Enum.equiv (Enum.equiv.symm ⟨S2.k1, hk1c⟩ : (Fin (C.L + 1) × Fin C.k) ⊕ Unit) :
      Fin _) : ℕ) = S2.k1 := by rw [Equiv.apply_symm_apply]
  have hFN := T.FN_Fc hk1D
  have hFR := T.FRN_Fc hk1D
  rw [colRecsQ_cMass, wordR₁_col hm hsum hph t (Enum.equiv.symm ⟨S2.k1, hk1c⟩)
    (by rw [hx₁, ← hFN, ht]; exact hk1a) (by rw [hx₁, ← hFR, ht]; exact hk1b), hx₁]
  have hl : Fc C.Q T.ms S2.k1 ≤ C.Q := Fc_le hm hsum (le_trans hk1D (Nat.le_succ _))
  have hr : Fc C.Q T.ms (S2.k1 + 1) ≤ C.Q := Fc_le hm hsum (Nat.succ_le_succ hk1D)
  have hp : phX T.phs (Enum.equiv.symm ⟨S2.k1, hk1c⟩) < 2 ^ C.bB := by
    rcases (Enum.equiv.symm ⟨S2.k1, hk1c⟩ : (Fin (C.L + 1) × Fin C.k) ⊕ Unit) with y | u
    · exact hph y
    · exact Nat.two_pow_pos _
  rw [TermS.gWord_rec _ hl ((Nat.sub_le _ _).trans hr) hp hrec, Prm.dot_four _ _ _ _ mk G hmask,
    S2.P1_val, ← hFN, ← hFR, ← T.ph_phX hk1D S2.X1_val S2.Y1_val hk1c]
  rfl

/-- **The parity of the second column word**: `P₂ mod 2` is the parity of the complete second
column word of the records at the label word `lb` with the mask. -/
theorem col_par2 [NeZero C.k] (S2 : C.CIn2 pq pρ pκ pW pB o G qr ρ κ A)
    (T : S2.toCIn.Spec Wm cz P z x) (hsum : ∑ y, T.ms y ≤ 1)
    (hrec : (C.Q + 1) * (C.Q + 1) * 2 ^ C.bB ≤ 2 ^ C.K₂)
    {mk : Fin (C.K₁ + (C.K₂ + (C.Kh + C.bF))) → ZMod 2}
    (hmask : ∀ (m : ℕ) (hm : m < C.K₁ + (C.K₂ + (C.Kh + C.bF))), G m = ((mk ⟨m, hm⟩).val : ℤ))
    (lb : Fin C.K₁ → ZMod 2) (hlb : bitsNat lb = C.NN qr) :
    G (C.oT o + 1) % 2 = ((dot (gWord C.K₁ C.K₂ C.Q (2 ^ C.bB) C.Kh C.bF
      (wordR₂ C.K₁ C.K₂ C.Q (2 ^ C.bB) (decCol (L := C.L) (K₁ := C.K₁) (0 : Fin C.k))
        (colRecsQ C.Q C.prec C.bB C.bR C.bZ C.K P (C.Vsel κ Wm) x z) lb)) mk).val : ℤ) := by
  have hm := cMass_nonneg C.bR C.bZ C.K P (C.Vsel κ Wm) x z
  have hph := cPh_lt C.prec C.bB C.bR C.bZ C.K P (C.Vsel κ Wm) x z
  have hk2D : S2.k2 ≤ C.D := x2N_le qr
  have hk2c : S2.k2 < Enum.card ((Fin (C.L + 1) × Fin C.k) ⊕ Unit) := Nat.lt_succ_of_le hk2D
  have hx2 : x2V ((C.L + 1) * C.k) (bitsNat lb) = S2.k2 := by rw [hlb]; rfl
  have hdec : decCol (L := C.L) (K₁ := C.K₁) (0 : Fin C.k) lb =
      Enum.equiv.symm ⟨S2.k2, hk2c⟩ := by
    rw [Equiv.eq_symm_apply]; apply Fin.ext; rw [decCol_idx, hx2]
  have hFN := T.FN_Fc hk2D
  have hFR := T.FRN_Fc hk2D
  rw [colRecsQ_cMass, wordR₂_col hm hsum hph lb, hx2, hdec, ← natBits_zero_word C.K₁]
  have hl : Fc C.Q T.ms S2.k2 ≤ C.Q := Fc_le hm hsum (le_trans hk2D (Nat.le_succ _))
  have hr : Fc C.Q T.ms (S2.k2 + 1) ≤ C.Q := Fc_le hm hsum (Nat.succ_le_succ hk2D)
  have hp : phX T.phs (Enum.equiv.symm ⟨S2.k2, hk2c⟩) < 2 ^ C.bB := by
    rcases (Enum.equiv.symm ⟨S2.k2, hk2c⟩ : (Fin (C.L + 1) × Fin C.k) ⊕ Unit) with y | u
    · exact hph y
    · exact Nat.two_pow_pos _
  rw [TermS.gWord_rec _ hl ((Nat.sub_le _ _).trans hr) hp hrec, Prm.dot_four _ _ _ _ mk G hmask,
    Prm.bsum_zero, zero_add, S2.P2_val, ← hFN, ← hFR, ← T.ph_phX hk2D S2.X2_val S2.Y2_val hk2c]

end CIn2

end CPar

end ClC

end LinearQuerySynthesis
