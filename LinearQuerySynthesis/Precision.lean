/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Feedback
import LinearQuerySynthesis.RowSelection
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Appendix E.6: finite-precision estimates

* `feedback_inverse_bounds`: with `‖D‖ ≤ 1/2` the inverse in (C.2) has norm at most two, and a
  perturbation `‖D' - D‖ ≤ 1/16` keeps it below three.
* `product_perturbation`: telescoping a product of `L` factors of norm at most one with errors
  `τ'` gives error at most `(1+τ')^L - 1 ≤ L τ' (1+τ')^L` (`pow_sub_one_le`).

Finite-precision bounds:

* `norm_submatrix_le`, `norm_toBlocks₁₁_le` …: restrictions and blocks are compressions.
* `robust_selection`: rows that pass the barrier certificate for the rational frame
  `Y'/(1 + 1/16)` give `‖D‖ ≤ (17/16)√(8s/d) + e < 1/2` for the exact matrix (`robust_row_bound`).
* `neumann_inverse_approx`, `neumann_doubling`: for `(4/d)I ⪯ Q ⪯ I`,
  `‖Q⁻¹ - ∑_{a<m}(I-Q)^a‖ ≤ (d/4) exp(-4m/d)`, and the doubling recursion.
* `feedback_perturbation`: `‖F_{V'}(Z) - F_V(Z)‖ < 16e` for `‖V' - V‖ ≤ e ≤ 1/16`.
* `phase_rounding_bound`: rounding the phases changes the feedback by at most
  `20‖Z̃ - Z‖`.
* `error_propagation`, `error_below_budget`: `e_{j+1} ≤ 16e_j + τ` with
  `τ = 16^{-(J+1)} e_*` keeps `e_j < e_*` for `j ≤ J`.
* `encoder_entry_error`: the encoder entries move by at most `2(L+1)² e_*`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem feedback_inverse_bounds {D D' Z : Matrix n n ℂ} (hZ : Z ∈ unitaryGroup n ℂ)
    (hD : ‖D‖ ≤ 1 / 2) (hD' : ‖D' - D‖ ≤ 1 / 16) :
    ‖(1 - D * Z)⁻¹‖ ≤ 2 ∧ ‖(1 - D' * Z)⁻¹‖ < 3 := by
  have hZ1 : ‖Z‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hZ
  have hDZ : ‖D * Z‖ ≤ 1 / 2 :=
    (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg D, norm_nonneg Z])
  have hD'n : ‖D'‖ ≤ 9 / 16 := by
    have := norm_sub_norm_le D' D
    linarith
  have hD'Z : ‖D' * Z‖ ≤ 9 / 16 :=
    (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg D', norm_nonneg Z])
  constructor
  · refine (norm_inv_one_sub_le (by linarith)).trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  · refine (norm_inv_one_sub_le (by linarith)).trans_lt ?_
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith

theorem pow_sub_one_le {τ : ℝ} (hτ : 0 ≤ τ) (L : ℕ) : (1 + τ) ^ L - 1 ≤ L * τ * (1 + τ) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 : 1 ≤ (1 + τ) ^ (L + 1) := one_le_pow₀ (by linarith)
    have h2 : (0 : ℝ) ≤ (1 + τ) ^ L := pow_nonneg (by linarith) L
    calc (1 + τ) ^ (L + 1) - 1 = (1 + τ) * ((1 + τ) ^ L - 1) + τ := by ring
      _ ≤ (1 + τ) * (L * τ * (1 + τ) ^ L) + τ * (1 + τ) ^ (L + 1) := by
          gcongr
          nlinarith [mul_le_mul_of_nonneg_left h1 hτ]
      _ = ((L + 1 : ℕ) : ℝ) * τ * (1 + τ) ^ (L + 1) := by push_cast; ring

theorem norm_list_prod_le_one (A : ℕ → Matrix n n ℂ) (hA : ∀ i, ‖A i‖ ≤ 1) (L : ℕ) :
    ‖((List.range L).map A).prod‖ ≤ 1 := by
  induction L with
  | zero => simpa using norm_one_le'
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    calc ‖((List.range L).map A).prod * A L‖ ≤ ‖((List.range L).map A).prod‖ * ‖A L‖ :=
          norm_mul_le' _ _
      _ ≤ 1 * 1 := by gcongr; exact hA L
      _ = 1 := by ring

/-- "Telescoping a product of at most `L` factors with errors `τ'` gives error at most
`Lτ'(1+τ')^L` when all ideal factors have norm at most one." -/
theorem product_perturbation (A A' : ℕ → Matrix n n ℂ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hA' : ∀ i, ‖A' i - A i‖ ≤ τ) (L : ℕ) :
    ‖((List.range L).map A').prod - ((List.range L).map A).prod‖ ≤ (1 + τ) ^ L - 1 ∧
      ‖((List.range L).map A').prod - ((List.range L).map A).prod‖ ≤ L * τ * (1 + τ) ^ L := by
  suffices h : ‖((List.range L).map A').prod - ((List.range L).map A).prod‖ ≤ (1 + τ) ^ L - 1 from
    ⟨h, h.trans (pow_sub_one_le hτ L)⟩
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    set P' := ((List.range L).map A').prod
    set P := ((List.range L).map A).prod
    have hP : ‖P‖ ≤ 1 := norm_list_prod_le_one A hA L
    have hAL' : ‖A' L‖ ≤ 1 + τ := by
      have := norm_sub_norm_le (A' L) (A L)
      linarith [hA L, hA' L]
    have e : P' * A' L - P * A L = (P' - P) * A' L + P * (A' L - A L) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e]
    have h0 : 0 ≤ (1 + τ) ^ L - 1 := by
      have := one_le_pow₀ (M₀ := ℝ) (a := 1 + τ) (by linarith) (n := L); linarith
    calc ‖(P' - P) * A' L + P * (A' L - A L)‖
        ≤ ‖P' - P‖ * ‖A' L‖ + ‖P‖ * ‖A' L - A L‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le' _ _) (norm_mul_le' _ _))
      _ ≤ ((1 + τ) ^ L - 1) * (1 + τ) + 1 * τ := by
          gcongr
          · exact hA' L
      _ = (1 + τ) ^ (L + 1) - 1 := by ring

section Submatrix

variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq m]
  [DecidableEq n] [DecidableEq m'] [DecidableEq n']

/-- The selection matrix of a map `f : m' → m`. -/
def selMat (f : m' → m) : Matrix m m' ℂ := Matrix.of fun i i' => if f i' = i then 1 else 0

theorem selMat_conjTranspose_apply (f : m' → m) (a : m') (i : m) :
    (selMat f)ᴴ a i = if f a = i then 1 else 0 := by
  rw [conjTranspose_apply, selMat, Matrix.of_apply]; split_ifs <;> simp

theorem selMat_isometry {f : m' → m} (hf : Function.Injective f) : (selMat f)ᴴ * selMat f = 1 := by
  ext a a'
  rw [Matrix.mul_apply]
  simp only [selMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = a'
  · subst h; simp
  · have h' : ¬ f a' = f a := fun e => h (hf e).symm
    have h'' : ¬ f a = f a' := fun e => h (hf e)
    simp [h, h'']

theorem submatrix_eq_sel (X : Matrix m n ℂ) (f : m' → m) (g : n' → n) :
    X.submatrix f g = (selMat f)ᴴ * X * selMat g := by
  ext a b
  simp [selMat, Matrix.mul_apply, conjTranspose_apply]

theorem norm_submatrix_le (X : Matrix m n ℂ) {f : m' → m} {g : n' → n}
    (hf : Function.Injective f) (hg : Function.Injective g) : ‖X.submatrix f g‖ ≤ ‖X‖ := by
  rw [submatrix_eq_sel]
  calc ‖(selMat f)ᴴ * X * selMat g‖ ≤ ‖(selMat f)ᴴ * X‖ * ‖selMat g‖ := norm_mul_le' _ _
    _ ≤ (‖(selMat f)ᴴ‖ * ‖X‖) * 1 := by
        gcongr
        · exact norm_mul_le' _ _
        · exact norm_le_one_of_isometry (selMat_isometry hg)
    _ ≤ (1 * ‖X‖) * 1 := by
        gcongr; rw [norm_conjTranspose']; exact norm_le_one_of_isometry (selMat_isometry hf)
    _ = ‖X‖ := by ring

end Submatrix

section Blocks

variable {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ]

theorem norm_toBlocks₁₁_le (X : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) : ‖X.toBlocks₁₁‖ ≤ ‖X‖ :=
  norm_submatrix_le X Sum.inl_injective Sum.inl_injective
theorem norm_toBlocks₁₂_le (X : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) : ‖X.toBlocks₁₂‖ ≤ ‖X‖ :=
  norm_submatrix_le X Sum.inl_injective Sum.inr_injective
theorem norm_toBlocks₂₁_le (X : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) : ‖X.toBlocks₂₁‖ ≤ ‖X‖ :=
  norm_submatrix_le X Sum.inr_injective Sum.inl_injective
theorem norm_toBlocks₂₂_le (X : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) : ‖X.toBlocks₂₂‖ ≤ ‖X‖ :=
  norm_submatrix_le X Sum.inr_injective Sum.inr_injective

theorem norm_mul4_le {a b c d e : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    [Fintype e] [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq d] [DecidableEq e]
    (P : Matrix a b ℂ) (Q : Matrix b c ℂ) (R : Matrix c d ℂ) (S : Matrix d e ℂ) :
    ‖P * Q * R * S‖ ≤ ‖P‖ * ‖Q‖ * ‖R‖ * ‖S‖ := by
  refine (norm_mul_le' _ _).trans ?_
  gcongr
  refine (norm_mul_le' _ _).trans ?_
  gcongr
  exact norm_mul_le' _ _

/-- **Feedback on a fixed history**: if `‖V' - V‖ ≤ e ≤ 1/16`, `V` is unitary with
`‖D‖ ≤ 1/2` and `Z` is unitary, then `‖F_{V'}(Z) - F_V(Z)‖ ≤ 16e`. -/
theorem feedback_perturbation {V V' : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {Z : Matrix σ σ ℂ}
    (hZ : Z ∈ unitaryGroup σ ℂ) {e : ℝ} (he : ‖V' - V‖ ≤ e) (he1 : e ≤ 1 / 16) :
    ‖feedback V' Z - feedback V Z‖ ≤ 16 * e := by
  have hZ1 : ‖Z‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hZ
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hA : ‖blkA V' - blkA V‖ ≤ e := by
    have : blkA V' - blkA V = (V' - V).toBlocks₁₁ := by ext i j; rfl
    rw [this]; exact (norm_toBlocks₁₁_le _).trans he
  have hB : ‖blkB V' - blkB V‖ ≤ e := by
    have : blkB V' - blkB V = (V' - V).toBlocks₁₂ := by ext i j; rfl
    rw [this]; exact (norm_toBlocks₁₂_le _).trans he
  have hC : ‖blkC V' - blkC V‖ ≤ e := by
    have : blkC V' - blkC V = (V' - V).toBlocks₂₁ := by ext i j; rfl
    rw [this]; exact (norm_toBlocks₂₁_le _).trans he
  have hDd : ‖blkD V' - blkD V‖ ≤ e := by
    have : blkD V' - blkD V = (V' - V).toBlocks₂₂ := by ext i j; rfl
    rw [this]; exact (norm_toBlocks₂₂_le _).trans he
  have hB1 : ‖blkB V‖ ≤ 1 := norm_blkB_le hV
  have hC1 : ‖blkC V‖ ≤ 1 := norm_blkC_le hV
  have hB' : ‖blkB V'‖ ≤ 17 / 16 := by
    have := norm_sub_norm_le (blkB V') (blkB V); linarith
  have hC' : ‖blkC V'‖ ≤ 17 / 16 := by
    have := norm_sub_norm_le (blkC V') (blkC V); linarith
  obtain ⟨hR, hR'⟩ := feedback_inverse_bounds hZ hD (hDd.trans he1)
  have hDZ : ‖blkD V * Z‖ < 1 :=
    lt_of_le_of_lt ((norm_mul_le' _ _).trans (by nlinarith [norm_nonneg (blkD V), norm_nonneg Z]))
      (by norm_num : (1 / 2 : ℝ) < 1)
  have hD'n : ‖blkD V'‖ ≤ 9 / 16 := by
    have := norm_sub_norm_le (blkD V') (blkD V); linarith
  have hD'Z : ‖blkD V' * Z‖ < 1 :=
    lt_of_le_of_lt ((norm_mul_le' _ _).trans (by nlinarith [norm_nonneg (blkD V'), norm_nonneg Z]))
      (by norm_num : (9 / 16 : ℝ) < 1)
  have hres : (1 - blkD V' * Z)⁻¹ - (1 - blkD V * Z)⁻¹ =
      (1 - blkD V' * Z)⁻¹ * ((blkD V' - blkD V) * Z) * (1 - blkD V * Z)⁻¹ := by
    have e : (blkD V' - blkD V) * Z = (1 - blkD V * Z) - (1 - blkD V' * Z) := by
      rw [Matrix.sub_mul]; abel
    rw [e, Matrix.mul_sub, Matrix.sub_mul, inv_mul_one_sub hD'Z, Matrix.one_mul, Matrix.mul_assoc,
      one_sub_mul_inv hDZ, Matrix.mul_one]
  have hRR : ‖(1 - blkD V' * Z)⁻¹ - (1 - blkD V * Z)⁻¹‖ ≤ 6 * e := by
    rw [hres]
    calc ‖(1 - blkD V' * Z)⁻¹ * ((blkD V' - blkD V) * Z) * (1 - blkD V * Z)⁻¹‖
        ≤ ‖(1 - blkD V' * Z)⁻¹‖ * ‖(blkD V' - blkD V) * Z‖ * ‖(1 - blkD V * Z)⁻¹‖ := by
          refine (norm_mul_le' _ _).trans ?_; gcongr; exact norm_mul_le' _ _
      _ ≤ 3 * (e * 1) * 2 := by
          gcongr
          exact (norm_mul_le' _ _).trans (mul_le_mul hDd hZ1 (norm_nonneg _) he0)
      _ = 6 * e := by ring
  have hsplit : feedback V' Z - feedback V Z = (blkA V' - blkA V) +
      (blkB V' - blkB V) * Z * (1 - blkD V' * Z)⁻¹ * blkC V' +
      blkB V * Z * ((1 - blkD V' * Z)⁻¹ - (1 - blkD V * Z)⁻¹) * blkC V' +
      blkB V * Z * (1 - blkD V * Z)⁻¹ * (blkC V' - blkC V) := by
    simp only [feedback, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [hsplit]
  have t2 := norm_mul4_le (blkB V' - blkB V) Z (1 - blkD V' * Z)⁻¹ (blkC V')
  have t3 := norm_mul4_le (blkB V) Z ((1 - blkD V' * Z)⁻¹ - (1 - blkD V * Z)⁻¹) (blkC V')
  have t4 := norm_mul4_le (blkB V) Z (1 - blkD V * Z)⁻¹ (blkC V' - blkC V)
  have b2 : ‖blkB V' - blkB V‖ * ‖Z‖ * ‖(1 - blkD V' * Z)⁻¹‖ * ‖blkC V'‖ ≤ e * 1 * 3 * (17 / 16) := by
    gcongr
  have b3 : ‖blkB V‖ * ‖Z‖ * ‖(1 - blkD V' * Z)⁻¹ - (1 - blkD V * Z)⁻¹‖ * ‖blkC V'‖ ≤
      1 * 1 * (6 * e) * (17 / 16) := by gcongr
  have b4 : ‖blkB V‖ * ‖Z‖ * ‖(1 - blkD V * Z)⁻¹‖ * ‖blkC V' - blkC V‖ ≤ 1 * 1 * 2 * e := by
    gcongr
  refine norm_add₄_le.trans ?_
  linarith

/-- **Rounding the phases**: with `‖D'‖ ≤ 9/16`, primed outer blocks of norm at most
`17/16` and `‖Z̃ - Z‖ ≤ 1/16`, the feedback term changes by at most `20 ‖Z̃ - Z‖`. -/
theorem phase_rounding_bound {B' : Matrix κ σ ℂ} {C' : Matrix σ κ ℂ} {D' Z Zt : Matrix σ σ ℂ}
    (hZ : ‖Z‖ ≤ 1) (hB : ‖B'‖ ≤ 17 / 16) (hC : ‖C'‖ ≤ 17 / 16) (hD : ‖D'‖ ≤ 9 / 16)
    (hZt : ‖Zt - Z‖ ≤ 1 / 16) :
    ‖B' * Zt * (1 - D' * Zt)⁻¹ * C' - B' * Z * (1 - D' * Z)⁻¹ * C'‖ ≤ 20 * ‖Zt - Z‖ := by
  set δ := ‖Zt - Z‖
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hZt1 : ‖Zt‖ ≤ 17 / 16 := by have := norm_sub_norm_le Zt Z; linarith
  have hDZt : ‖D' * Zt‖ ≤ 5 / 8 :=
    (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg D', norm_nonneg Zt])
  have hDZ : ‖D' * Z‖ ≤ 9 / 16 := (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg D', norm_nonneg Z])
  have hRt : ‖(1 - D' * Zt)⁻¹‖ ≤ 3 := by
    refine (norm_inv_one_sub_le (by linarith)).trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hR : ‖(1 - D' * Z)⁻¹‖ ≤ 3 := by
    refine (norm_inv_one_sub_le (by linarith)).trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hres : (1 - D' * Zt)⁻¹ - (1 - D' * Z)⁻¹ = (1 - D' * Zt)⁻¹ * (D' * (Zt - Z)) * (1 - D' * Z)⁻¹ := by
    have e : D' * (Zt - Z) = (1 - D' * Z) - (1 - D' * Zt) := by rw [Matrix.mul_sub]; abel
    rw [e, Matrix.mul_sub, Matrix.sub_mul, inv_mul_one_sub (by linarith), Matrix.one_mul,
      Matrix.mul_assoc, one_sub_mul_inv (by linarith), Matrix.mul_one]
  have hsplit : B' * Zt * (1 - D' * Zt)⁻¹ * C' - B' * Z * (1 - D' * Z)⁻¹ * C' =
      B' * (Zt - Z) * (1 - D' * Zt)⁻¹ * C' +
        B' * Z * ((1 - D' * Zt)⁻¹ * (D' * (Zt - Z)) * (1 - D' * Z)⁻¹) * C' := by
    rw [← hres]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hsplit]
  have t1 := norm_mul4_le B' (Zt - Z) (1 - D' * Zt)⁻¹ C'
  have t2 := norm_mul4_le B' Z ((1 - D' * Zt)⁻¹ * (D' * (Zt - Z)) * (1 - D' * Z)⁻¹) C'
  have hmid : ‖(1 - D' * Zt)⁻¹ * (D' * (Zt - Z)) * (1 - D' * Z)⁻¹‖ ≤ 3 * (9 / 16 * δ) * 3 := by
    have h1 : ‖D' * (Zt - Z)‖ ≤ 9 / 16 * δ := (norm_mul_le' _ _).trans (by gcongr)
    calc ‖(1 - D' * Zt)⁻¹ * (D' * (Zt - Z)) * (1 - D' * Z)⁻¹‖
        ≤ ‖(1 - D' * Zt)⁻¹‖ * ‖D' * (Zt - Z)‖ * ‖(1 - D' * Z)⁻¹‖ := by
          refine (norm_mul_le' _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _)
      _ ≤ 3 * (9 / 16 * δ) * 3 := by gcongr
  have b1 : ‖B'‖ * ‖Zt - Z‖ * ‖(1 - D' * Zt)⁻¹‖ * ‖C'‖ ≤ 17 / 16 * δ * 3 * (17 / 16) := by gcongr
  have b2 : ‖B'‖ * ‖Z‖ * ‖(1 - D' * Zt)⁻¹ * (D' * (Zt - Z)) * (1 - D' * Z)⁻¹‖ * ‖C'‖ ≤
      17 / 16 * 1 * (3 * (9 / 16 * δ) * 3) * (17 / 16) := by gcongr
  have := norm_add_le (B' * (Zt - Z) * (1 - D' * Zt)⁻¹ * C')
    (B' * Z * ((1 - D' * Zt)⁻¹ * (D' * (Zt - Z)) * (1 - D' * Z)⁻¹) * C')
  nlinarith

end Blocks

/-- `(17/16)√(8s/d) + e ≤ (17/16)/4 + 1/16 < 1/2` when `s ≤ d/128` and `e ≤ 1/16`. -/
theorem robust_row_bound {d s : ℕ} (hd : 0 < d) (hs : 128 * s ≤ d) {e : ℝ} (he : e ≤ 1 / 16) :
    (17 / 16 : ℝ) * Real.sqrt (8 * s / d) + e < 1 / 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (8 * s / d : ℝ) ≤ (1 / 4) ^ 2 := by
    rw [div_le_iff₀ hd']
    have : (128 * s : ℝ) ≤ d := by exact_mod_cast hs
    nlinarith
  have h2 : Real.sqrt (8 * s / d) ≤ 1 / 4 := by
    calc Real.sqrt (8 * s / d) ≤ Real.sqrt ((1 / 4) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / 4 := Real.sqrt_sq (by norm_num)
  nlinarith

/-- **The robust row choice**. Let `Y` be the exact contraction and `Y'` a computed
matrix with `‖Y' - Y‖ ≤ e ≤ 1/16`. Any rows passing the barrier certificate of the moving-barrier lemma `lemma_2_1` for the
rational frame `(16/17) Y'` give a block of the *exact* matrix of norm below `1/2`, and such rows
exist. -/
theorem robust_selection {ρ σ : Type*} [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]
    {Y Y' : Matrix ρ σ ℂ} (hY : ‖Y‖ ≤ 1) {e : ℝ} (he : ‖Y' - Y‖ ≤ e) (he1 : e ≤ 1 / 16)
    (hs : 1 ≤ Fintype.card σ) (h128 : 128 * Fintype.card σ ≤ Fintype.card ρ) :
    ‖((16 / 17 : ℂ)) • Y'‖ ≤ 1 ∧
    (∀ I : Finset ρ, ‖restrictRows ((16 / 17 : ℂ) • Y') I‖ ^ 2 <
        8 * Fintype.card σ / Fintype.card ρ → ‖restrictRows Y I‖ < 1 / 2) ∧
    ∃ I : Finset ρ, I.card = Fintype.card σ ∧ ‖restrictRows Y I‖ < 1 / 2 := by
  have hd : 0 < Fintype.card ρ := by omega
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hY'n : ‖Y'‖ ≤ 17 / 16 := by have := norm_sub_norm_le Y' Y; linarith
  have h17 : ‖(16 / 17 : ℂ)‖ = 16 / 17 := by
    rw [show (16 / 17 : ℂ) = ((16 / 17 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hframe : ‖((16 / 17 : ℂ)) • Y'‖ ≤ 1 := by
    rw [norm_smul, h17]; nlinarith [norm_nonneg Y']
  have key : ∀ I : Finset ρ, ‖restrictRows ((16 / 17 : ℂ) • Y') I‖ ^ 2 <
      8 * Fintype.card σ / Fintype.card ρ → ‖restrictRows Y I‖ < 1 / 2 := by
    intro I hI
    have hsq : ‖restrictRows ((16 / 17 : ℂ) • Y') I‖ < Real.sqrt (8 * Fintype.card σ / Fintype.card ρ) :=
      Real.lt_sqrt (norm_nonneg _) |>.2 hI
    have hsm : restrictRows ((16 / 17 : ℂ) • Y') I = (16 / 17 : ℂ) • restrictRows Y' I := rfl
    have hY'I : ‖restrictRows Y' I‖ < 17 / 16 * Real.sqrt (8 * Fintype.card σ / Fintype.card ρ) := by
      rw [hsm, norm_smul, h17] at hsq; linarith
    have hdiff : ‖restrictRows Y I - restrictRows Y' I‖ ≤ e := by
      rw [norm_sub_rev]
      have : restrictRows Y' I - restrictRows Y I = restrictRows (Y' - Y) I := rfl
      rw [this]
      exact (norm_submatrix_le (Y' - Y) Subtype.val_injective Function.injective_id).trans he
    have htri : ‖restrictRows Y I‖ ≤ ‖restrictRows Y' I‖ + ‖restrictRows Y I - restrictRows Y' I‖ := by
      have := norm_add_le (restrictRows Y' I) (restrictRows Y I - restrictRows Y' I)
      simpa using this
    have := robust_row_bound hd h128 he1
    linarith
  refine ⟨hframe, key, ?_⟩
  obtain ⟨I, hIc, hI⟩ := lemma_2_1 ((16 / 17 : ℂ) • Y') hframe hs (by omega)
  exact ⟨I, hIc, key I hI⟩

section Neumann

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- for `(4/d)I ⪯ Q ⪯ I`, `‖Q⁻¹ - ∑_{a<m}(I-Q)^a‖ ≤ (d/4) exp(-4m/d)`. -/
theorem neumann_inverse_approx {Q : Matrix n n ℂ} {d : ℝ} (hd : 4 ≤ d) (h0 : 0 ≤ 1 - Q)
    (h1 : 1 - Q ≤ (1 - 4 / d) • (1 : Matrix n n ℂ)) (m : ℕ) :
    ‖Q⁻¹ - ∑ a ∈ Finset.range m, (1 - Q) ^ a‖ ≤ d / 4 * Real.exp (-4 * m / d) := by
  have hd0 : 0 < d := by linarith
  have hc0 : 0 ≤ 1 - 4 / d := by rw [sub_nonneg, div_le_one hd0]; exact hd
  have hX : ‖1 - Q‖ ≤ 1 - 4 / d := norm_le_of_nonneg_of_le h0 hc0 h1
  have h4d : 0 < 4 / d := by positivity
  have hX1 : ‖1 - Q‖ < 1 := lt_of_le_of_lt hX (by linarith)
  have hQ : Q⁻¹ = (1 - (1 - Q))⁻¹ := by rw [sub_sub_cancel]
  rw [hQ, inv_one_sub_eq_geom_add hX1 m, add_sub_cancel_left]
  have hinv : ‖(1 - (1 - Q))⁻¹‖ ≤ d / 4 := by
    refine (norm_inv_one_sub_le hX1).trans ?_
    rw [inv_le_comm₀ (by linarith) (by positivity)]
    rw [inv_div]; linarith
  have hexp : (1 - 4 / d) ^ m ≤ Real.exp (-4 * m / d) := by
    have h := Real.add_one_le_exp (-(4 / d))
    calc (1 - 4 / d) ^ m ≤ Real.exp (-(4 / d)) ^ m :=
          pow_le_pow_left₀ hc0 (by linarith) m
      _ = Real.exp (-4 * m / d) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  calc ‖(1 - Q) ^ m * (1 - (1 - Q))⁻¹‖ ≤ ‖(1 - Q) ^ m‖ * ‖(1 - (1 - Q))⁻¹‖ := norm_mul_le' _ _
    _ ≤ (1 - 4 / d) ^ m * (d / 4) := by
        gcongr
        exact (norm_pow_le' _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hX m)
    _ ≤ Real.exp (-4 * m / d) * (d / 4) := by gcongr
    _ = d / 4 * Real.exp (-4 * m / d) := by ring

/-- The doubling recursion `P_{2m} = P_m²`, `S_{2m} = S_m + P_m S_m`. -/
theorem neumann_doubling (X : Matrix n n ℂ) (m : ℕ) :
    X ^ (2 * m) = X ^ m * X ^ m ∧
      ∑ a ∈ Finset.range (2 * m), X ^ a =
        ∑ a ∈ Finset.range m, X ^ a + X ^ m * ∑ a ∈ Finset.range m, X ^ a := by
  refine ⟨by rw [two_mul, pow_add], ?_⟩
  rw [two_mul, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pow_add]

end Neumann

/-- Iterating `e_{j+1} ≤ 16 e_j + τ` from `e_0 ≤ τ`. -/
theorem error_propagation (e : ℕ → ℝ) {τ : ℝ} (h0 : e 0 ≤ τ)
    (hstep : ∀ j, e (j + 1) ≤ 16 * e j + τ) (j : ℕ) :
    e j ≤ (∑ i ∈ Finset.range (j + 1), (16 : ℝ) ^ i) * τ := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    calc e (j + 1) ≤ 16 * e j + τ := hstep j
      _ ≤ 16 * ((∑ i ∈ Finset.range (j + 1), (16 : ℝ) ^ i) * τ) + τ := by
          linarith [mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 16)]
      _ = (∑ i ∈ Finset.range (j + 1 + 1), (16 : ℝ) ^ i) * τ := by
          rw [Finset.sum_range_succ' (fun i => (16 : ℝ) ^ i) (j + 1), pow_zero]
          simp only [pow_succ, ← Finset.sum_mul]
          ring

/-- with `τ = 16^{-(J+1)} e_*`, every stage error stays below `e_*`. -/
theorem error_below_budget {e : ℕ → ℝ} {τ estar : ℝ} {J : ℕ} (hes : 0 < estar)
    (hτ : τ * 16 ^ (J + 1) = estar) (h0 : e 0 ≤ τ) (hstep : ∀ j, e (j + 1) ≤ 16 * e j + τ)
    {j : ℕ} (hj : j ≤ J) : e j < estar := by
  have hτ0 : 0 < τ := by
    by_contra h; push Not at h
    have : τ * 16 ^ (J + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
    linarith
  have hsum : ∑ i ∈ Finset.range (j + 1), (16 : ℝ) ^ i < 16 ^ (J + 1) := by
    rw [geom_sum_eq (by norm_num : (16 : ℝ) ≠ 1)]
    have h1 : (16 : ℝ) ^ (j + 1) ≤ 16 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_lt_iff₀ (by norm_num)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 16) (j + 1)]
  calc e j ≤ (∑ i ∈ Finset.range (j + 1), (16 : ℝ) ^ i) * τ := error_propagation e h0 hstep j
    _ < 16 ^ (J + 1) * τ := by gcongr
    _ = estar := by rw [← hτ]; ring

/-- if each of the `m` matrix factors moves by at most `e` and `Le < 1`, then
`∑_{m=1}^L (√m/2 · m e (1+e)^{m-1})² ≤ (2(L+1)² e)²`, so the encoder entries move by at most
`2(L+1)² e` in Euclidean norm. -/
theorem encoder_entry_error {L : ℕ} {e : ℝ} (he : 0 ≤ e) (hLe : L * e < 1) :
    ∑ m ∈ Finset.Icc 1 L, (Real.sqrt m / 2 * (m * e * (1 + e) ^ (m - 1))) ^ 2 ≤
      (2 * (L + 1) ^ 2 * e) ^ 2 := by
  have hpow : ∀ m ∈ Finset.Icc 1 L, (1 + e) ^ (m - 1) ≤ 3 := by
    intro m hm
    have hmL : m - 1 ≤ L := by have := (Finset.mem_Icc.1 hm).2; omega
    calc (1 + e) ^ (m - 1) ≤ (1 + e) ^ L := pow_le_pow_right₀ (by linarith) hmL
      _ ≤ Real.exp e ^ L := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp e]) L
      _ = Real.exp (L * e) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 hLe.le
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hterm : ∀ m ∈ Finset.Icc 1 L,
      (Real.sqrt m / 2 * (m * e * (1 + e) ^ (m - 1))) ^ 2 ≤ 9 / 4 * (L : ℝ) ^ 3 * e ^ 2 := by
    intro m hm
    have hmL : (m : ℝ) ≤ L := by exact_mod_cast (Finset.mem_Icc.1 hm).2
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hp := hpow m hm
    have hp0 : 0 ≤ (1 + e) ^ (m - 1) := pow_nonneg (by linarith) _
    have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
    have : (Real.sqrt m / 2 * (m * e * (1 + e) ^ (m - 1))) ^ 2 =
        m / 4 * (m ^ 2 * e ^ 2 * ((1 + e) ^ (m - 1)) ^ 2) := by rw [mul_pow, div_pow, hsq]; ring
    rw [this]
    have h9 : ((1 + e) ^ (m - 1)) ^ 2 ≤ 9 := by nlinarith
    have hm3 : (m : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ hm0 hmL 3
    have he2 : 0 ≤ e ^ 2 := sq_nonneg e
    calc m / 4 * (m ^ 2 * e ^ 2 * ((1 + e) ^ (m - 1)) ^ 2) ≤ m / 4 * (m ^ 2 * e ^ 2 * 9) := by
          gcongr
      _ = 9 / 4 * (m : ℝ) ^ 3 * e ^ 2 := by ring
      _ ≤ 9 / 4 * (L : ℝ) ^ 3 * e ^ 2 := by gcongr
  calc ∑ m ∈ Finset.Icc 1 L, (Real.sqrt m / 2 * (m * e * (1 + e) ^ (m - 1))) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 L, 9 / 4 * (L : ℝ) ^ 3 * e ^ 2 := Finset.sum_le_sum hterm
    _ = L * (9 / 4 * (L : ℝ) ^ 3 * e ^ 2) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2 * (L + 1) ^ 2 * e) ^ 2 := by
        have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        have : (L : ℝ) ^ 4 ≤ ((L : ℝ) + 1) ^ 4 := pow_le_pow_left₀ hL0 (by linarith) 4
        nlinarith [sq_nonneg e, pow_nonneg hL0 4]

end LinearQuerySynthesis
