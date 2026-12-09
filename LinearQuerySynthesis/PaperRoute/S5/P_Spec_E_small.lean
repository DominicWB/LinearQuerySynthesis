/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Block E (small space) of Theorem F.1

`Spec_E_small`: the operator `hadS` (`H^{⊗m}` on the output index) and every block rotation
`rotBlock amp` are unitary, and the block rotation is `3`-Lipschitz in its amplitudes (the requested amplitude is clipped to the disk of radius
`3/4`, where the rotation with first column `(√(1-|a|²), a)ᵀ` is a smooth two-dimensional
unitary).

* `hadS` is `1 ⊗ (H^{⊗m} ⊗ 1)` with `H^{⊗m} = walshSigned (fun _ => false)` unitary
  (`walshSigned_mem_unitaryGroup`, the character sum `∑_a (-1)^{a·(c+c')} = 2^m δ`).
* `rotBlock amp` is the controlled map `∑_{λ,a} |λ,a⟩⟨λ,a| ⊗ flagRot (amp λ a)`, each block
  unitary (`flagRot_mem_unitaryGroup`).
* The clipping is the metric projection onto the closed disk, hence `1`-Lipschitz
  (`norm_clipAmp_sub_le`); on the disk of radius `3/4` the rotation is `3`-Lipschitz in operator
  norm (`norm_rotMat_sub_le`, via the Frobenius norm: the diagonal entries change by at most
  `(3/2)|a - a'|` since both square roots are at least `1/2`); a block-diagonal matrix has norm
  at most its largest block norm (`norm_ctrl_le`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Sec6

namespace Col

open Matrix LinearQuerySynthesis.Gates

/-! Helper lemmas live in `ESmall` so that they cannot clash with the other block files. -/

namespace ESmall

/-! ### The clipping is `1`-Lipschitz -/

/-- The variational inequality of the projection onto the closed disk of radius `3/4`. -/
theorem inner_sub_clipAmp_le (x z : ℂ) (hz : ‖z‖ ≤ 3 / 4) :
    inner ℝ (x - clipAmp x) (z - clipAmp x) ≤ 0 := by
  unfold clipAmp
  split_ifs with h
  · simp
  · have hx : 3 / 4 < ‖x‖ := not_le.mp h
    have hx0 : 0 < ‖x‖ := by linarith
    set t : ℝ := 3 / 4 / ‖x‖ with ht
    have htx : t * ‖x‖ = 3 / 4 := div_mul_cancel₀ _ hx0.ne'
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hx0]; linarith
    rw [← Complex.real_smul]
    have e : x - t • x = (1 - t) • x := by rw [sub_smul, one_smul]
    rw [e, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hxz : inner ℝ x z ≤ ‖x‖ * ‖z‖ := real_inner_le_norm x z
    have h1 : 0 ≤ 1 - t := by linarith
    have h2 : inner ℝ x z - t * ‖x‖ ^ 2 ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2

/-- **The clipping is `1`-Lipschitz** (radial projection onto a closed disk of a Hilbert space). -/
theorem norm_clipAmp_sub_le (x y : ℂ) : ‖clipAmp x - clipAmp y‖ ≤ ‖x - y‖ := by
  have h1 := inner_sub_clipAmp_le x (clipAmp y) (norm_clipAmp_le y)
  have h2 := inner_sub_clipAmp_le y (clipAmp x) (norm_clipAmp_le x)
  set p := clipAmp x
  set q := clipAmp y
  have hxy : inner ℝ (x - y) (p - q) ≤ ‖x - y‖ * ‖p - q‖ := real_inner_le_norm _ _
  have hsq : ‖p - q‖ ^ 2 = inner ℝ (p - q) (p - q) := (real_inner_self_eq_norm_sq _).symm
  simp only [inner_sub_left, inner_sub_right] at h1 h2 hxy hsq
  have hc1 : inner ℝ q p = inner ℝ p q := real_inner_comm _ _
  have hc2 : inner ℝ q x = inner ℝ x q := real_inner_comm _ _
  have hc3 : inner ℝ p y = inner ℝ y p := real_inner_comm _ _
  have key : ‖p - q‖ ^ 2 ≤ ‖x - y‖ * ‖p - q‖ := by linarith
  nlinarith [norm_nonneg (p - q), norm_nonneg (x - y)]

/-! ### The rotation is `3`-Lipschitz on the disk of radius `3/4` -/

theorem abs_sqrt_sub_le {u v : ℂ} (hu : ‖u‖ ≤ 3 / 4) (hv : ‖v‖ ≤ 3 / 4) :
    |Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖v‖ ^ 2)| ≤ 3 / 2 * ‖u - v‖ := by
  have hu0 := norm_nonneg u
  have hv0 := norm_nonneg v
  have hu2 : ‖u‖ ^ 2 ≤ 9 / 16 := by nlinarith
  have hv2 : ‖v‖ ^ 2 ≤ 9 / 16 := by nlinarith
  set su := Real.sqrt (1 - ‖u‖ ^ 2)
  set sv := Real.sqrt (1 - ‖v‖ ^ 2)
  have hsu : 1 / 2 ≤ su := Real.le_sqrt_of_sq_le (by linarith)
  have hsv : 1 / 2 ≤ sv := Real.le_sqrt_of_sq_le (by linarith)
  have hsu2 : su ^ 2 = 1 - ‖u‖ ^ 2 := Real.sq_sqrt (by linarith)
  have hsv2 : sv ^ 2 = 1 - ‖v‖ ^ 2 := Real.sq_sqrt (by linarith)
  have e : |su - sv| * (su + sv) = |‖v‖ - ‖u‖| * (‖v‖ + ‖u‖) := by
    rw [← abs_of_pos (by linarith : (0 : ℝ) < su + sv), ← abs_mul,
      ← abs_of_nonneg (by linarith : (0 : ℝ) ≤ ‖v‖ + ‖u‖), ← abs_mul]
    congr 1
    linear_combination hsu2 - hsv2
  have hd : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
    rw [← norm_sub_rev]; exact abs_norm_sub_norm_le v u
  calc |su - sv| ≤ |su - sv| * (su + sv) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    _ = |‖v‖ - ‖u‖| * (‖v‖ + ‖u‖) := e
    _ ≤ ‖u - v‖ * (3 / 2) :=
        mul_le_mul hd (by linarith) (by linarith) (norm_nonneg _)
    _ = 3 / 2 * ‖u - v‖ := mul_comm _ _

theorem norm_rotMat_sub_le {u v : ℂ} (hu : ‖u‖ ≤ 3 / 4) (hv : ‖v‖ ≤ 3 / 4) :
    ‖rotMat u - rotMat v‖ ≤ 3 * ‖u - v‖ := by
  have hs := abs_sqrt_sub_le hu hv
  have hS : ∑ i, ∑ j, ‖(rotMat u - rotMat v) i j‖ ^ 2 ≤ (3 * ‖u - v‖) ^ 2 := by
    simp only [Fintype.sum_bool, Matrix.sub_apply, rotMat, Matrix.of_apply, ↓reduceIte,
      Bool.true_eq_false, Bool.false_eq_true, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, neg_sub_neg, ← map_sub, Complex.norm_conj]
    rw [norm_sub_rev v u]
    have h0 := abs_nonneg (Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖v‖ ^ 2))
    nlinarith [norm_nonneg (u - v)]
  calc ‖rotMat u - rotMat v‖ ≤ Real.sqrt (∑ i, ∑ j, ‖(rotMat u - rotMat v) i j‖ ^ 2) :=
        norm_le_frobenius _
    _ ≤ Real.sqrt ((3 * ‖u - v‖) ^ 2) := Real.sqrt_le_sqrt hS
    _ = 3 * ‖u - v‖ := Real.sqrt_sq (by positivity)

theorem norm_flagRot_sub_le (x y : ℂ) : ‖flagRot x - flagRot y‖ ≤ 3 * ‖x - y‖ :=
  (norm_rotMat_sub_le (norm_clipAmp_le x) (norm_clipAmp_le y)).trans
    (mul_le_mul_of_nonneg_left (norm_clipAmp_sub_le x y) (by norm_num))

/-! ### The small-space operators -/

theorem hadS_eq_kronecker {b k m : ℕ} :
    (hadS : Matrix (Sm b k m) (Sm b k m) ℂ) =
      (1 : Matrix (Lab b k) (Lab b k) ℂ) ⊗ₖ
        (walshSigned (fun _ => false) ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
  ext ⟨l, a, f⟩ ⟨l', a', f'⟩
  simp only [hadS, Matrix.of_apply, kroneckerMap_apply, one_apply]
  by_cases h1 : l = l' <;> by_cases h2 : f = f' <;> simp [h1, h2]

theorem rotBlock_eq_ctrl {b k m : ℕ} (amp : Lab b k → (Fin m → Bool) → ℂ) :
    rotBlock amp = ctrl fun l => ctrl fun a => flagRot (amp l a) := by
  ext ⟨l, a, f⟩ ⟨l', a', f'⟩
  simp only [rotBlock, Matrix.of_apply, ctrl_apply]
  by_cases h1 : l = l' <;> by_cases h2 : a = a' <;> simp [h1, h2]

end ESmall

open ESmall in
/-- **Block E (small space)** of Theorem F.1. -/
theorem Spec_E_small_holds : Spec_E_small := by
  intro b k m
  refine ⟨?_, fun amp => ?_, fun amp amp' η hη h => ?_⟩
  · rw [hadS_eq_kronecker]
    exact kronecker_mem_unitary (one_mem _)
      (kronecker_mem_unitary (walshSigned_mem_unitaryGroup _) (one_mem _))
  · rw [rotBlock_eq_ctrl]
    exact ctrl_mem_unitaryGroup fun l => ctrl_mem_unitaryGroup fun a => flagRot_mem_unitaryGroup _
  · rw [rotBlock_eq_ctrl, rotBlock_eq_ctrl, ← ctrl_sub]
    refine norm_ctrl_le (by positivity) fun l => ?_
    rw [← ctrl_sub]
    refine norm_ctrl_le (by positivity) fun a => ?_
    exact (norm_flagRot_sub_le _ _).trans (by linarith [h l a])

end Col

end Sec6

end LinearQuerySynthesis
