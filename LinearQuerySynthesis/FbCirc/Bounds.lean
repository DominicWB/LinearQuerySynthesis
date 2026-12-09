/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Compose

/-!
# The magnitudes of the words of the program of two stages

Bounds on every stored word of the feedback blocks, from the analysis of the evaluator:

* the numerators of `V` and of the scanned matrix: `|·| ≤ 2^{e_V+1}` (entries `≤ 17/16`);
* the rounded powers of the phases: `|ζ̃| ≤ 9/8` (`qpow_err`), so the value words are
  `≤ 2^{b_ph+1}`;
* the iterates of the rounded Neumann iteration: `‖H_m‖ ≤ 7` (`neuIter_err`, contraction `5/8`),
  so `|·| ≤ 2^{b_S+3}`;
* the child: entries `≤ 17/16`, so `|·| ≤ 2^{b_S+1}`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace FbC

open SLC SLC.WExp Exec SelC Matrix

/-! ### Entries and numerators -/

theorem part_le_of_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n QC} {c : ℚ} (h : ‖cm A‖ ≤ c) (i : m) (j : n) (q : ℕ) :
    |part q (A i j)| ≤ c := by
  have h1 : ‖QC.toC (A i j)‖ ≤ c := (norm_apply_le_norm (cm A) i j).trans h
  have h2 : |((part q (A i j) : ℚ) : ℝ)| ≤ ‖QC.toC (A i j)‖ := by
    unfold part; split_ifs
    · rw [← QC.toC_re]; exact Complex.abs_re_le_norm _
    · rw [← QC.toC_im]; exact Complex.abs_im_le_norm _
  have h3 : ((|part q (A i j)| : ℚ) : ℝ) ≤ ((c : ℚ) : ℝ) := by
    push_cast; exact h2.trans h1
  exact_mod_cast h3

/-- A numerator `y = a S` with `|a| ≤ c` and `c S ≤ N` has `|y| ≤ N`. -/
theorem natAbs_le_of {y : ℤ} {a S c : ℚ} {N : ℕ} (h : (y : ℚ) = a * S) (hS : 0 ≤ S) (ha : |a| ≤ c)
    (hN : c * S ≤ N) : y.natAbs ≤ N := by
  have h1 : |(y : ℚ)| ≤ N := by
    rw [h, abs_mul, abs_of_nonneg hS]
    exact (mul_le_mul_of_nonneg_right ha hS).trans hN
  have h2 : ((y.natAbs : ℕ) : ℚ) = |(y : ℚ)| := by
    rw [Nat.cast_natAbs]; push_cast; rfl
  have : ((y.natAbs : ℕ) : ℚ) ≤ N := by rw [h2]; exact h1
  exact_mod_cast this

theorem natAbs_le_pow {y : ℤ} {a : ℚ} {b : ℕ} (h : (y : ℚ) = a * 2 ^ b) (ha : |a| ≤ 2) :
    y.natAbs ≤ 2 ^ (b + 1) :=
  natAbs_le_of h (by positivity) ha (by push_cast; rw [pow_succ]; linarith)

/-! ### The iterates -/

/-- **The iterates of the rounded Neumann iteration are bounded**: under the hypotheses of
`feedbackQ_err` and `(s + k) 2^{-b} ≤ 3/8`, `‖H_m‖ ≤ 7` for every `m`. -/
theorem neuIter_norm {k s : ℕ} {W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    {Zt : Matrix (Fin s) (Fin s) QC} {Z : Matrix (Fin s) (Fin s) ℂ} (hZ : ‖Z‖ ≤ 1)
    (hC : ‖blkC (cm W)‖ ≤ 17 / 16) (hD : ‖blkD (cm W)‖ ≤ 9 / 16) (hZt : ‖cm Zt - Z‖ ≤ 1 / 16)
    {b : ℕ} (hω : ((s : ℝ) + k) * (1 / 2) ^ b ≤ 3 / 8) (m : ℕ) :
    ‖cm (neuIter b (QArr.ofMat W.toBlocks₂₁) (QArr.ofMat (W.toBlocks₂₂ * Zt)) m).get‖ ≤ 7 := by
  set Cc := blkC (cm W)
  set Dc := blkD (cm W)
  set Zc := cm Zt
  have hZc : ‖Zc‖ ≤ 17 / 16 := by have := norm_sub_norm_le Zc Z; linarith
  have hX : ‖Dc * Zc‖ ≤ 5 / 8 := by
    refine (norm_mul_le' _ _).trans ?_
    nlinarith [norm_nonneg Dc, norm_nonneg Zc]
  have hX1 : ‖Dc * Zc‖ < 1 := by linarith
  set Hs := (1 - Dc * Zc)⁻¹ * Cc with hHs
  have hfix : Hs = Cc + (Dc * Zc) * Hs := by
    conv_lhs => rw [hHs, inv_one_sub_eq hX1]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hHn : ‖Hs‖ ≤ 3 := by
    have h1 := norm_inv_one_sub_le hX1
    have h2 : (1 - ‖Dc * Zc‖)⁻¹ ≤ 8 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc ‖Hs‖ ≤ ‖(1 - Dc * Zc)⁻¹‖ * ‖Cc‖ := norm_mul_le' _ _
      _ ≤ 8 / 3 * (17 / 16) := by
          apply mul_le_mul (h1.trans h2) hC (norm_nonneg _) (by norm_num)
      _ ≤ 3 := by norm_num
  have hXc : cm (QArr.ofMat (W.toBlocks₂₂ * Zt)).get = Dc * Zc := by
    rw [QArr.get_ofMat, cm_mul]; rfl
  have hCc : cm (QArr.ofMat W.toBlocks₂₁).get = Cc := by rw [QArr.get_ofMat]; rfl
  have hit := neuIter_err (C := QArr.ofMat W.toBlocks₂₁) (X := QArr.ofMat (W.toBlocks₂₂ * Zt))
    (Hs := Hs) (by rw [hXc]; exact hX) (by rw [hXc, hCc]; exact hfix) b m
  have hp : (5 / 8 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 := norm_sub_norm_le
    (cm (neuIter b (QArr.ofMat W.toBlocks₂₁) (QArr.ofMat (W.toBlocks₂₂ * Zt)) m).get) Hs
  have h4 : (5 / 8 : ℝ) ^ m * ‖Hs‖ ≤ 3 := by nlinarith [norm_nonneg Hs]
  linarith

/-! ### The phases -/

theorem norm_root (K : ℕ) : ‖Complex.exp (2 * Real.pi * Complex.I / 2 ^ K)‖ = 1 := by
  rw [show (2 * Real.pi * Complex.I / 2 ^ K : ℂ) = ((2 * Real.pi / 2 ^ K : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The approximate root has modulus at most `2`. -/
theorem rootQ_norm {b : ℕ} (hb : 7 ≤ b) (K : ℕ) : ‖QC.toC (rootQ b K)‖ ≤ 2 := by
  have h := rootQ_err hb K
  have h1 := norm_sub_norm_le (QC.toC (rootQ b K)) (Complex.exp (2 * Real.pi * Complex.I / 2 ^ K))
  rw [norm_root] at h1
  have : (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 7 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
  norm_num at this ⊢
  linarith

/-- **The rounded powers of the root have modulus at most `9/8`.** -/
theorem qpow_norm {b K : ℕ} (hb : 9 ≤ b) (hK : (4 : ℝ) ^ K * (30 * (1 / 2) ^ b) ≤ 1 / 8) {c : ℕ}
    (hc : c < 2 ^ K) : ‖QC.toC (qpow b (rootQ b K) c)‖ ≤ 9 / 8 := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / 2 ^ K)
  have hζ : ‖ζ‖ = 1 := norm_root K
  have hw := rootQ_err (b := b) (by omega) K
  have h28 : 28 * (1 / 2 : ℝ) ^ b ≤ 1 / 16 := by
    have : (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 9 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
    norm_num at this ⊢
    linarith
  have hηe : 28 * (1 / 2 : ℝ) ^ b + 2 * (1 / 2) ^ b = 30 * (1 / 2) ^ b := by ring
  have hpow := qpow_err b hζ hw h28 K (by rw [hηe]; exact hK) c hc
  rw [hηe] at hpow
  have hζc : ‖ζ ^ c‖ = 1 := by rw [norm_pow, hζ, one_pow]
  have h1 := norm_sub_norm_le (QC.toC (qpow b (rootQ b K) c)) (ζ ^ c)
  rw [hζc] at h1
  have h30 : (0 : ℝ) ≤ 30 * (1 / 2) ^ b := by positivity
  have h2 : ((4 : ℝ) ^ K - 1) * (30 * (1 / 2) ^ b) ≤ 1 / 8 := by nlinarith
  linarith

end FbC

end LinearQuerySynthesis
