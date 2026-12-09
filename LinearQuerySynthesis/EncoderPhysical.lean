/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Budget
import LinearQuerySynthesis.EncoderNorms
import LinearQuerySynthesis.Precision

/-!
# The physical encoder: `‖2K₀ - T‖ ≤ η`

This module uses the binary index
embedding and the clean-adjoint estimate to identify the selected block and bound `‖2K₀ - T‖`.

* `norm_le_of_orthogonal_rows`, `norm_le_of_orthogonal_cols`: orthogonal rows (columns) of squared
  norm at most `c²` give operator norm at most `c`.
* `colCtrl`, `rowCtrl`: column states and row functionals controlled by a retained index.
  `norm_colCtrl_le`, `norm_rowCtrl_le`: "the induced isometry error is at most the largest of the
  individual vector errors" and "the error after controlling on the Fourier row is again the
  maximum".
* The ideal factors are contractions: `norm_prepBlock_le` (`≤ 2/3`, from (D.4)),
  `norm_iftStep_le`, `norm_eraseIdxStep_le`, `norm_eraseDegStep_le`, `norm_ftStep_le`; the
  transforms are `F ⊗ I` for the unitary `fourierMat` (`fourierMat_isometry`).
* `embedded_state_error`: the clean-adjoint estimate with the binary index embedding — if `W`
  prepares `ι φ` to error `δ`, the clean component `ι† W |0⟩` is within `δ` of `φ` in `ℓ²`.
* `selected_block_five`: if no step returns the leakage of the actual circuit prefix to its clean
  output, `ι_k† W_k (1 - ι_{k-1} ι_{k-1}†) F_{k-1} = 0`, the selected block of the five-step circuit
  is the product of the selected blocks of its steps (`compress_step`). The condition is tested only
  on the actual prefix; `prefix_condition_of_reachable` and `reachable_step` derive it from a
  reachable space, and `untouched_leakage` (in `ChildPort.lean`) from untouched registers.
* `eraseDegStep_row_eq_zero`: an out-of-range signed degree gives a zero row of the degree test.
* **`physical_in_encoder`**, **`physical_out_encoder`**: with errors `η/8` in (i) the column
  states, (ii) the row states, (iii) the inverse and (iv) the forward transform, the actual selected
  block satisfies `‖2K₀ - T‖ ≤ η` for `T = 𝓔_L, 𝓡_L`; the degree test is exact.
  `physical_in_encoder_circuit`: the same for the selected block `ι_G† W₅⋯W₁ ι_D` of a circuit,
  which is the hypothesis `hin` of `stage_bound_coherent`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

section Orthogonal

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Orthogonal rows of squared norm at most `c²` give `‖A‖ ≤ c`. -/
theorem norm_le_of_orthogonal_rows {A : Matrix m n ℂ}
    (horth : ∀ i i', i ≠ i' → ∑ j, A i j * star (A i' j) = 0) {c : ℝ} (hc : 0 ≤ c)
    (hrow : ∀ i, ∑ j, ‖A i j‖ ^ 2 ≤ c ^ 2) : ‖A‖ ≤ c := by
  have hdiag : A * Aᴴ = diagonal (fun i => ((∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ)) := by
    ext i i'
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply]
    by_cases h : i = i'
    · subst h
      rw [diagonal_apply_eq]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj']
    · rw [diagonal_apply_ne _ h]
      exact horth i i' h
  have h1 : ‖A‖ ^ 2 ≤ c ^ 2 := by
    rw [← norm_mul_conjTranspose_self', hdiag, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hrow i
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc two_ne_zero).1 h1

/-- Orthogonal columns of squared norm at most `c²` give `‖A‖ ≤ c`. -/
theorem norm_le_of_orthogonal_cols {A : Matrix m n ℂ}
    (horth : ∀ j j', j ≠ j' → ∑ i, star (A i j) * A i j' = 0) {c : ℝ} (hc : 0 ≤ c)
    (hcol : ∀ j, ∑ i, ‖A i j‖ ^ 2 ≤ c ^ 2) : ‖A‖ ≤ c := by
  rw [← norm_conjTranspose']
  refine norm_le_of_orthogonal_rows (fun j j' h => ?_) hc (fun j => ?_)
  · simpa only [conjTranspose_apply, star_star] using horth j j' h
  · simpa only [conjTranspose_apply, norm_star] using hcol j

/-- A column vector has `ℓ²` norm at most its operator norm. -/
theorem sum_col_normSq_le (v : Matrix m Unit ℂ) : ∑ i, ‖v i ()‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h := sum_row_normSq_le vᴴ ()
  simpa only [conjTranspose_apply, norm_star, norm_conjTranspose'] using h

end Orthogonal

section Contraction

variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l] [DecidableEq m] [DecidableEq n]
  [DecidableEq l]

theorem norm_mul_le_of_norm_le_one {A : Matrix m n ℂ} {B : Matrix n l ℂ} (hA : ‖A‖ ≤ 1) {c : ℝ}
    (hB : ‖B‖ ≤ c) : ‖A * B‖ ≤ c :=
  (norm_mul_le' A B).trans (by nlinarith [norm_nonneg A, norm_nonneg B])

theorem norm_mul_le_of_norm_le_one_right {A : Matrix m n ℂ} {B : Matrix n l ℂ} {c : ℝ}
    (hA : ‖A‖ ≤ c) (hB : ‖B‖ ≤ 1) : ‖A * B‖ ≤ c :=
  (norm_mul_le' A B).trans (by nlinarith [norm_nonneg A, norm_nonneg B])

end Contraction

section Controlled

variable {X T : Type*} [Fintype X] [Fintype T] [DecidableEq X] [DecidableEq T]

/-- Column states controlled by a retained index: `|x⟩ ↦ |x⟩ ⊗ b_x`. -/
def colCtrl (b : X → T → ℂ) : Matrix (X × T) X ℂ :=
  Matrix.of fun p x => if p.1 = x then b x p.2 else 0

/-- Row functionals controlled by a retained index: `|x⟩ ⊗ |t⟩ ↦ r_t(x) |t⟩`. -/
def rowCtrl (r : T → X → ℂ) : Matrix T (X × T) ℂ :=
  Matrix.of fun t q => if t = q.2 then r t q.1 else 0

theorem colCtrl_sub (b b' : X → T → ℂ) : colCtrl b - colCtrl b' = colCtrl (b - b') := by
  ext p x; by_cases h : p.1 = x <;> simp [colCtrl, h]

theorem rowCtrl_sub (r r' : T → X → ℂ) : rowCtrl r - rowCtrl r' = rowCtrl (r - r') := by
  ext t q; by_cases h : t = q.2 <;> simp [rowCtrl, h]

/-- The norm of controlled column states is the largest column norm. -/
theorem norm_colCtrl_le (b : X → T → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ∑ t, ‖b x t‖ ^ 2 ≤ c ^ 2) : ‖colCtrl b‖ ≤ c := by
  refine norm_le_of_orthogonal_cols (fun x x' hxx' => ?_) hc (fun x => ?_)
  · refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h1 : p.1 = x
    · have h2 : ¬ p.1 = x' := fun h2 => hxx' (h1.symm.trans h2)
      simp [colCtrl, h2]
    · simp [colCtrl, h1]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simpa [colCtrl] using h x
    · intro y _ hy; simp [colCtrl, hy]
    · simp

/-- The norm of controlled row functionals is the largest row norm. -/
theorem norm_rowCtrl_le (r : T → X → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, ∑ x, ‖r t x‖ ^ 2 ≤ c ^ 2) : ‖rowCtrl r‖ ≤ c := by
  refine norm_le_of_orthogonal_rows (fun t t' htt' => ?_) hc (fun t => ?_)
  · refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h1 : t = q.2
    · have h2 : ¬ t' = q.2 := fun h2 => htt' (h1.trans h2.symm)
      simp [rowCtrl, h2]
    · simp [rowCtrl, h1]
  · rw [Fintype.sum_prod_type]
    have e : ∀ x, ∑ t' : T, ‖rowCtrl r t (x, t')‖ ^ 2 = ‖r t x‖ ^ 2 := by
      intro x
      rw [Finset.sum_eq_single t]
      · simp [rowCtrl]
      · intro t' _ ht'; simp [rowCtrl, Ne.symm ht']
      · simp
    simp only [e]
    exact h t

end Controlled

/-- Restricting an `ℓ²` sum to the left summand. -/
theorem sum_inl_le {A B : Type*} [Fintype A] [Fintype B] (f : A ⊕ B → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ a, f (Sum.inl a) ≤ ∑ y, f y := by
  rw [Fintype.sum_sum_type]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hf _)

section Embedding

variable {Y R : Type*} [Fintype Y] [Fintype R] [DecidableEq Y] [DecidableEq R]

/-- **The clean-adjoint estimate with the binary index embedding**: if `W`
prepares `ι φ` (the row on the padded label register, embedded with clean scratch) to error `δ`,
the clean component `ι† W |0⟩` of its output is within `δ` of `φ` in `ℓ²`. Its conjugate is the
row functional `⟨0|W† ι`, whatever the other columns of `W` (`clean_adjoint_estimate`). -/
theorem embedded_state_error {W : Matrix Y Y ℂ} {e₀ : Matrix Y Unit ℂ} {ι : Matrix Y R ℂ}
    (hι : ιᴴ * ι = 1) {φ : Matrix R Unit ℂ} {δ : ℝ} (h : ‖W * e₀ - ι * φ‖ ≤ δ) :
    ∑ y, ‖(ιᴴ * W * e₀) y () - φ y ()‖ ^ 2 ≤ δ ^ 2 := by
  have e : ιᴴ * W * e₀ - φ = ιᴴ * (W * e₀ - ι * φ) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc ιᴴ ι, hι, Matrix.one_mul, Matrix.mul_assoc]
  have hle : ‖ιᴴ * W * e₀ - φ‖ ≤ δ := by
    rw [e]
    refine (norm_mul_le' _ _).trans ?_
    have : ‖ιᴴ‖ ≤ 1 := by rw [norm_conjTranspose']; exact norm_le_one_of_isometry hι
    exact (mul_le_mul this le_rfl (norm_nonneg _) zero_le_one).trans (by rw [one_mul]; exact h)
  have := sum_col_normSq_le (ιᴴ * W * e₀ - φ)
  simp only [Matrix.sub_apply] at this
  exact this.trans (pow_le_pow_left₀ (norm_nonneg _) hle 2)

/-- The clean component of the output of a contraction on a unit input has squared Euclidean norm (sum of squared moduli) at most `1`. -/
theorem embedded_state_norm {W : Matrix Y Y ℂ} (hW : ‖W‖ ≤ 1) {e₀ : Matrix Y Unit ℂ}
    (he₀ : ‖e₀‖ ≤ 1) {ι : Matrix Y R ℂ} (hι : ιᴴ * ι = 1) :
    ∑ y, ‖(ιᴴ * W * e₀) y ()‖ ^ 2 ≤ 1 := by
  have hι' : ‖ιᴴ‖ ≤ 1 := by rw [norm_conjTranspose']; exact norm_le_one_of_isometry hι
  have hle : ‖ιᴴ * W * e₀‖ ≤ 1 :=
    norm_mul_le_of_norm_le_one_right (norm_mul_le_of_norm_le_one hι' hW) he₀
  exact (sum_col_normSq_le _).trans (by rw [← one_pow 2]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2)

end Embedding

section Selected

variable {Y X₀ X₁ X₂ X₃ X₄ X₅ S : Type*} [Fintype Y] [DecidableEq Y] [Fintype X₀] [Fintype X₁]
  [Fintype X₂] [Fintype X₃] [Fintype X₄] [Fintype X₅] [Fintype S]

/-- One deferred clean projection, relative to the actual prefix `F`: if the step returns none of
the prefix's leakage to its clean output, `ι'† W (1 - ι ι†) F = 0`, then
`ι'† W F = (ι'† W ι)(ι† F)`. -/
theorem compress_step {X X' Z : Type*} [Fintype X] [Fintype X'] [Fintype Z]
    {ι : Matrix Y X ℂ} {ι' : Matrix Y X' ℂ} {W : Matrix Y Y ℂ} {F : Matrix Y Z ℂ}
    (h : ι'ᴴ * W * (1 - ι * ιᴴ) * F = 0) : ι'ᴴ * (W * F) = (ι'ᴴ * W * ι) * (ιᴴ * F) := by
  have e : ι'ᴴ * W * (1 - ι * ιᴴ) * F = ι'ᴴ * (W * F) - (ι'ᴴ * W * ι) * (ιᴴ * F) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [e, sub_eq_zero] at h
  exact h

/-- **Deferred clean projections along the actual prefix**. Write
`F_k = W_k ⋯ W_1 ι₀` for the actual circuit prefix. If no step returns the leakage of the actual
prefix to its clean output, `ι_k† W_k (1 - ι_{k-1} ι_{k-1}†) F_{k-1} = 0`, the selected block of the
circuit is the product of the selected blocks of its steps. Only states the preceding circuit can
produce are tested. The global condition `ι_k† W_k (1 - ι_{k-1} ι_{k-1}†) = 0` would be false for the
row eraser, whose row functional is nonzero on dummy labels (`global_no_return_fails`). -/
theorem selected_block_five {ι₀ : Matrix Y X₀ ℂ} {ι₁ : Matrix Y X₁ ℂ} {ι₂ : Matrix Y X₂ ℂ}
    {ι₃ : Matrix Y X₃ ℂ} {ι₄ : Matrix Y X₄ ℂ} {ι₅ : Matrix Y X₅ ℂ} {W₁ W₂ W₃ W₄ W₅ : Matrix Y Y ℂ}
    (h₂ : ι₂ᴴ * W₂ * (1 - ι₁ * ι₁ᴴ) * (W₁ * ι₀) = 0)
    (h₃ : ι₃ᴴ * W₃ * (1 - ι₂ * ι₂ᴴ) * (W₂ * (W₁ * ι₀)) = 0)
    (h₄ : ι₄ᴴ * W₄ * (1 - ι₃ * ι₃ᴴ) * (W₃ * (W₂ * (W₁ * ι₀))) = 0)
    (h₅ : ι₅ᴴ * W₅ * (1 - ι₄ * ι₄ᴴ) * (W₄ * (W₃ * (W₂ * (W₁ * ι₀)))) = 0) :
    ι₅ᴴ * (W₅ * W₄ * W₃ * W₂ * W₁) * ι₀ =
      (ι₅ᴴ * W₅ * ι₄) * (ι₄ᴴ * W₄ * ι₃) * (ι₃ᴴ * W₃ * ι₂) * (ι₂ᴴ * W₂ * ι₁) *
        (ι₁ᴴ * W₁ * ι₀) := by
  have e : ι₅ᴴ * (W₅ * W₄ * W₃ * W₂ * W₁) * ι₀ =
      ι₅ᴴ * (W₅ * (W₄ * (W₃ * (W₂ * (W₁ * ι₀))))) := by simp only [Matrix.mul_assoc]
  rw [e, compress_step h₅, compress_step h₄, compress_step h₃, compress_step h₂]
  simp only [Matrix.mul_assoc]

/-- **A criterion for the prefix condition**: if the actual prefix lies in a reachable space
(`σ σ† F = F`) and the step returns no leakage from the reachable part of the complement of its
clean input, `ι'† W (σ σ† - ι ι†) = 0`, then `ι'† W (1 - ι ι†) F = 0`. For the row eraser the
reachable space has a valid original index and fresh row scratch. -/
theorem prefix_condition_of_reachable {X X' Z : Type*} [Fintype X] [Fintype X'] [Fintype Z]
    {ι : Matrix Y X ℂ} {ι' : Matrix Y X' ℂ} {W : Matrix Y Y ℂ} {σ : Matrix Y S ℂ}
    {F : Matrix Y Z ℂ} (hF : σ * σᴴ * F = F) (h : ι'ᴴ * W * (σ * σᴴ - ι * ιᴴ) = 0) :
    ι'ᴴ * W * (1 - ι * ιᴴ) * F = 0 := by
  have e : (1 - ι * ιᴴ) * F = (σ * σᴴ - ι * ιᴴ) * F := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hF]
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, h, Matrix.zero_mul]

/-- A step that maps the reachable space `σ` into the reachable space `σ'` propagates the
reachability of the actual prefix. -/
theorem reachable_step {S' Z : Type*} [Fintype S'] [Fintype Z] {σ : Matrix Y S ℂ}
    {σ' : Matrix Y S' ℂ} {W : Matrix Y Y ℂ} {F : Matrix Y Z ℂ} (hW : σ' * σ'ᴴ * W * σ = W * σ)
    (hF : σ * σᴴ * F = F) : σ' * σ'ᴴ * (W * F) = W * F := by
  calc σ' * σ'ᴴ * (W * F) = σ' * σ'ᴴ * (W * (σ * σᴴ * F)) := by rw [hF]
    _ = (σ' * σ'ᴴ * W * σ) * (σᴴ * F) := by simp only [Matrix.mul_assoc]
    _ = W * σ * (σᴴ * F) := by rw [hW]
    _ = W * (σ * σᴴ * F) := by simp only [Matrix.mul_assoc]
    _ = W * F := by rw [hF]

end Selected

section Lift

variable {G R : Type*} [Fintype G] [Fintype R] [DecidableEq G] [DecidableEq R]

/-- `F ⊗ I`, with the identity on the second register. -/
def liftR (F : Matrix G G ℂ) : Matrix (G × R) (G × R) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then F p.1 q.1 else 0

theorem liftR_eq_submatrix (F : Matrix G G ℂ) :
    (liftR F : Matrix (G × R) (G × R) ℂ) = (ctrl fun _ : R => F).submatrix Prod.swap Prod.swap := by
  ext p q; simp [liftR, ctrl_apply]

theorem norm_liftR_le (F : Matrix G G ℂ) : ‖(liftR F : Matrix (G × R) (G × R) ℂ)‖ ≤ ‖F‖ := by
  rw [liftR_eq_submatrix]
  exact (norm_submatrix_le _ Prod.swap_injective Prod.swap_injective).trans
    (norm_ctrl_le (norm_nonneg F) fun _ => le_rfl)

end Lift

section Factors

variable {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (P : ℕ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)

theorem norm_gridNorm_sq : ‖gridNorm M L‖ ^ 2 = (Fintype.card (Grid M L) : ℝ)⁻¹ := by
  rw [gridNorm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem star_gridNorm : star (gridNorm M L) = gridNorm M L := by
  rw [gridNorm, star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- The forward transform on the phase register alone, `F_{z,w} = |G|^{-1/2} χ_w(z)`. -/
noncomputable def fourierMat : Matrix (Grid M L) (Grid M L) ℂ :=
  Matrix.of fun z w => gridNorm M L * chi w z

theorem fourierMat_isometry : (fourierMat (M := M) (L := L))ᴴ * fourierMat = 1 := by
  ext w w'
  simp only [Matrix.mul_apply, conjTranspose_apply, fourierMat, Matrix.of_apply, Matrix.one_apply]
  have e : ∀ z, star (gridNorm M L * chi w z) * (gridNorm M L * chi w' z) =
      (Fintype.card (Grid M L) : ℂ)⁻¹ * (chi w' z * star (chi w z)) := by
    intro z
    rw [star_mul', star_gridNorm, ← gridNorm_mul_self]; ring
  simp only [e, ← Finset.mul_sum, sum_chi_mul_star]
  by_cases h : w = w'
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, inv_mul_cancel₀ card_grid_ne_zero]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

theorem norm_fourierMat_le : ‖fourierMat (M := M) (L := L)‖ ≤ 1 :=
  norm_le_one_of_isometry fourierMat_isometry

theorem ftStep_eq_liftR : ftStep (M := M) (L := L) (κ := κ) = liftR fourierMat := by
  ext p q; simp [ftStep, liftR, fourierMat]

theorem iftStep_eq_ctrl : iftStep (M := M) (L := L) (κ := κ) (s := s) =
    ctrl fun _ : κ ⊕ Fin s => liftR (fourierMat (M := M) (L := L))ᴴ := by
  ext p q
  simp only [iftStep, ctrl_apply, liftR, fourierMat, conjTranspose_apply, Matrix.of_apply,
    star_mul', star_gridNorm]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2.2 = q.2.2 <;> simp [h1, h2]

/-- (iv) The forward transform is a contraction. -/
theorem norm_ftStep_le : ‖ftStep (M := M) (L := L) (κ := κ)‖ ≤ 1 := by
  rw [ftStep_eq_liftR]; exact (norm_liftR_le _).trans norm_fourierMat_le

/-- (iii) The inverse transform is a contraction. -/
theorem norm_iftStep_le : ‖iftStep (M := M) (L := L) (κ := κ) (s := s)‖ ≤ 1 := by
  rw [iftStep_eq_ctrl]
  refine norm_ctrl_le zero_le_one fun _ => (norm_liftR_le _).trans ?_
  rw [norm_conjTranspose']; exact norm_fourierMat_le

/-- The ideal column states `b_x`, as a function of `(z, m, a)`. -/
noncomputable def prepCol : (κ ⊕ Fin s) → Grid M L × (Fin (L + 1) × κ) → ℂ :=
  fun x t => gridNorm M L * ((1 / 2 : ℂ) * ((Real.sqrt (hdeg t.2.1) : ℝ) : ℂ) *
    inCol P V t.2.1 x t.1 t.2.2)

theorem prepBlock_eq_colCtrl :
    prepBlock (M := M) (L := L) P V = colCtrl (prepCol (M := M) (L := L) P V) := by
  ext p x; simp only [prepBlock, colCtrl, prepCol, Matrix.of_apply]

/-- (i) The ideal column states have squared norm at most `4/9` (eq. (D.4)). -/
theorem prepCol_norm_sq_le (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2)
    (x : κ ⊕ Fin s) : ∑ t, ‖prepCol (M := M) (L := L) P V x t‖ ^ 2 ≤ (2 / 3) ^ 2 := by
  have e : ∀ t : Grid M L × (Fin (L + 1) × κ), ‖prepCol (M := M) (L := L) P V x t‖ ^ 2 =
      (Fintype.card (Grid M L) : ℝ)⁻¹ * ‖(1 / 2 : ℂ) * ((Real.sqrt (hdeg t.2.1) : ℝ) : ℂ) *
        inCol P V t.2.1 x t.1 t.2.2‖ ^ 2 := by
    intro t; rw [prepCol, norm_mul, mul_pow, norm_gridNorm_sq]
  rw [Finset.sum_congr rfl fun t _ => e t, ← Finset.mul_sum, Fintype.sum_prod_type]
  dsimp only
  have hb : ∀ z : Grid M L, ∑ r : Fin (L + 1) × κ,
      ‖(1 / 2 : ℂ) * ((Real.sqrt (hdeg r.1) : ℝ) : ℂ) * inCol P V r.1 x z r.2‖ ^ 2 ≤ 4 / 9 := by
    intro z
    rw [Fintype.sum_prod_type]
    exact prep_norm_sq_le_four_ninths P V hV hD x z
  have hc : (0 : ℝ) < Fintype.card (Grid M L) := by exact_mod_cast Fintype.card_pos
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hb z)
    (inv_nonneg.2 hc.le)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  norm_num

/-- (i) The ideal column preparation is a contraction, with norm at most `2/3`. -/
theorem norm_prepBlock_le (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) :
    ‖prepBlock (M := M) (L := L) P V‖ ≤ 2 / 3 := by
  rw [prepBlock_eq_colCtrl]
  exact norm_colCtrl_le _ (by norm_num) (prepCol_norm_sq_le P V hV hD)

theorem eraseIdxStep_eq_rowCtrl : eraseIdxStep (M := M) (L := L) (κ := κ) (s := s) P =
    rowCtrl fun t x => star (rowAmp (s := s) P t.1 t.2.1 t.2.2 (Sum.inl x)) := by
  ext t q; simp only [eraseIdxStep, rowCtrl, Matrix.of_apply]

/-- (ii) The ideal row functionals form a contraction: every row state is a unit vector on the
padded register, and only its restriction to the embedded input labels is used. -/
theorem norm_eraseIdxStep_le : ‖eraseIdxStep (M := M) (L := L) (κ := κ) (s := s) P‖ ≤ 1 := by
  rw [eraseIdxStep_eq_rowCtrl]
  refine norm_rowCtrl_le _ zero_le_one fun t => ?_
  have h := rowAmp_norm_sq (s := s) (κ := κ) P t.1 (Fin.is_le t.2.1) t.2.2
  simp only [norm_star, one_pow]
  exact (sum_inl_le (fun y => ‖rowAmp (s := s) P t.1 t.2.1 t.2.2 y‖ ^ 2)
    (fun _ => by positivity)).trans h.le

/-- The exact degree test is a partial isometry. -/
theorem norm_eraseDegStep_le : ‖eraseDegStep (M := M) (L := L) (κ := κ)‖ ≤ 1 := by
  refine norm_le_of_orthogonal_rows (fun p p' hpp' => ?_) zero_le_one (fun p => ?_)
  · refine Finset.sum_eq_zero fun q _ => ?_
    simp only [eraseDegStep, Matrix.of_apply]
    by_cases h : p.1 = q.1 ∧ p.2 = q.2.2 ∧ (q.2.1 : ℕ) = degIn p.1
    · have h' : ¬ (p'.1 = q.1 ∧ p'.2 = q.2.2 ∧ (q.2.1 : ℕ) = degIn p'.1) := by
        rintro ⟨h1, h2, -⟩
        exact hpp' (Prod.ext (h.1.trans h1.symm) (h.2.1.trans h2.symm))
      rw [ite_eq_right h', star_zero, mul_zero]
    · rw [ite_eq_right h, zero_mul]
  · by_cases hd : degIn p.1 ≤ L
    · rw [Finset.sum_eq_single (p.1, (⟨degIn p.1, Nat.lt_succ_of_le hd⟩, p.2))]
      · simp [eraseDegStep]
      · intro q _ hq
        simp only [eraseDegStep, Matrix.of_apply]
        rw [ite_eq_right ?_]
        · simp
        rintro ⟨h1, h2, h3⟩
        exact hq (Prod.ext h1.symm (Prod.ext (Fin.ext h3) h2.symm))
      · simp
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun q _ => ?_)) (by norm_num)
      simp only [eraseDegStep, Matrix.of_apply]
      rw [ite_eq_right ?_]
      · simp
      rintro ⟨-, -, h3⟩
      have := Fin.is_le q.2.1
      omega

/-- An out-of-range signed degree `degIn w > L` gives a zero row of the exact degree test: no clean
output is produced there, whatever the input. -/
theorem eraseDegStep_row_eq_zero {w : Grid M L} (hw : L < degIn w) (a : κ)
    (q : Grid M L × (Fin (L + 1) × κ)) : eraseDegStep (M := M) (L := L) (κ := κ) (w, a) q = 0 := by
  simp only [eraseDegStep, Matrix.of_apply]
  rw [ite_eq_right]
  rintro ⟨-, -, h3⟩
  have := Fin.is_le q.2.1
  omega

/-- The relabelling `z ↦ -z` is a permutation of the basis. -/
theorem norm_negPhase_le : ‖negPhase (M := M) (L := L) (κ := κ)‖ ≤ 1 := by
  refine norm_le_of_orthogonal_rows (fun p p' hpp' => ?_) zero_le_one (fun p => ?_)
  · refine Finset.sum_eq_zero fun q _ => ?_
    simp only [negPhase, Matrix.of_apply]
    by_cases h : q.1 = -p.1 ∧ q.2 = p.2
    · have h' : ¬ (q.1 = -p'.1 ∧ q.2 = p'.2) := by
        rintro ⟨h1, h2⟩
        exact hpp' (Prod.ext (neg_injective (h.1.symm.trans h1)) (h.2.symm.trans h2))
      rw [ite_eq_right h', star_zero, mul_zero]
    · rw [ite_eq_right h, zero_mul]
  · rw [Finset.sum_eq_single (-p.1, p.2)]
    · simp [negPhase]
    · intro q _ hq
      simp only [negPhase, Matrix.of_apply]
      rw [ite_eq_right ?_]
      · simp
      rintro ⟨h1, h2⟩; exact hq (Prod.ext h1 h2)
    · simp

end Factors

section Physical

variable {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {P : ℕ} {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}

/-- **The physical input encoder**. Let `b_x` be the clean component of the
implemented column preparation (index and phase controls retained), `ψ_{w,m,a}` the clean component
of the implemented row preparation on the padded label register, and `C₂`, `C₄` the implemented
inverse and forward transforms. If each of (i) the column states, (ii) the row states, (iii) the
inverse transform and (iv) the forward transform has error at most `η/8` (the transforms in
operator norm, the states in `ℓ²` for every value of their control), then the actual selected block
`K₀ = C₄ · (degree test) · (row functionals) · C₂ · (column states)` satisfies `‖2K₀ - 𝓔_L‖ ≤ η`,
without a factor for the number of rows, columns or coherent histories. -/
theorem physical_in_encoder (hP : P.Prime) (hs : s < P) (hLP : L < P) (hM : L * (P - 1) < M)
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ}
    {b : (κ ⊕ Fin s) → Grid M L × (Fin (L + 1) × κ) → ℂ}
    (hb : ∀ x, ∑ t, ‖b x t - prepCol (M := M) (L := L) P V x t‖ ^ 2 ≤ (η / 8) ^ 2)
    {C₂ : Matrix ((κ ⊕ Fin s) × (Grid M L × (Fin (L + 1) × κ)))
      ((κ ⊕ Fin s) × (Grid M L × (Fin (L + 1) × κ))) ℂ}
    (hC₂ : ‖C₂‖ ≤ 1) (e₂ : ‖C₂ - iftStep (M := M) (L := L) (κ := κ) (s := s)‖ ≤ η / 8)
    {ψ : Grid M L × (Fin (L + 1) × κ) → (κ ⊕ Fin s) ⊕ Fin L → ℂ}
    (hψ1 : ∀ t, ∑ y, ‖ψ t y‖ ^ 2 ≤ 1)
    (hψ : ∀ t, ∑ y, ‖ψ t y - rowAmp (s := s) P t.1 t.2.1 t.2.2 y‖ ^ 2 ≤ (η / 8) ^ 2)
    {C₄ : Matrix (Grid M L × κ) (Grid M L × κ) ℂ} (hC₄ : ‖C₄‖ ≤ 1)
    (e₄ : ‖C₄ - ftStep (M := M) (L := L) (κ := κ)‖ ≤ η / 8) :
    ‖(2 : ℂ) • (C₄ * eraseDegStep (M := M) (L := L) (κ := κ) *
        rowCtrl (fun t x => star (ψ t (Sum.inl x))) * C₂ * colCtrl b) -
      gridInFieldMap P V L‖ ≤ η := by
  have hη : 0 ≤ η / 8 := (norm_nonneg _).trans e₂
  have hE := norm_eraseDegStep_le (M := M) (L := L) (κ := κ)
  have hR : ‖rowCtrl (fun t x => star (ψ t (Sum.inl x)))‖ ≤ 1 := by
    refine norm_rowCtrl_le _ zero_le_one fun t => ?_
    simp only [norm_star, one_pow]
    exact (sum_inl_le (fun y => ‖ψ t y‖ ^ 2) (fun _ => by positivity)).trans (hψ1 t)
  have hP₄ : ‖C₄ * eraseDegStep (M := M) (L := L) (κ := κ)‖ ≤ 1 :=
    norm_mul_le_of_norm_le_one hC₄ hE
  have hQ₁ : ‖colCtrl (prepCol (M := M) (L := L) P V)‖ ≤ 1 :=
    (norm_colCtrl_le _ (by norm_num) (prepCol_norm_sq_le P V hV hD)).trans (by norm_num)
  have hQ₃ : ‖rowCtrl (fun (t : Grid M L × (Fin (L + 1) × κ)) (x : κ ⊕ Fin s) =>
      star (rowAmp (s := s) P t.1 t.2.1 t.2.2 (Sum.inl x)))‖ ≤ 1 := by
    rw [← eraseIdxStep_eq_rowCtrl]; exact norm_eraseIdxStep_le P
  have h₁ : ‖colCtrl b - colCtrl (prepCol (M := M) (L := L) P V)‖ ≤ η / 8 := by
    rw [colCtrl_sub]
    refine norm_colCtrl_le _ hη fun x => ?_
    simp only [Pi.sub_apply]
    exact hb x
  have h₃ : ‖rowCtrl (fun t x => star (ψ t (Sum.inl x))) -
      rowCtrl (fun (t : Grid M L × (Fin (L + 1) × κ)) (x : κ ⊕ Fin s) =>
      star (rowAmp (s := s) P t.1 t.2.1 t.2.2 (Sum.inl x)))‖ ≤ η / 8 := by
    rw [rowCtrl_sub]
    refine norm_rowCtrl_le _ hη fun t => ?_
    simp only [Pi.sub_apply, ← star_sub, norm_star]
    exact (sum_inl_le (fun y => ‖ψ t y - rowAmp (s := s) P t.1 t.2.1 t.2.2 y‖ ^ 2)
      (fun _ => by positivity)).trans (hψ t)
  have h₄ : ‖C₄ * eraseDegStep (M := M) (L := L) (κ := κ) -
      ftStep (M := M) (L := L) (κ := κ) * eraseDegStep (M := M) (L := L) (κ := κ)‖ ≤ η / 8 := by
    rw [← Matrix.sub_mul]; exact norm_mul_le_of_norm_le_one_right e₄ hE
  apply two_K0_sub_le
  rw [← inEncoderBlock_eq P V hP hs hLP hM, inEncoderBlock, prepBlock_eq_colCtrl,
    eraseIdxStep_eq_rowCtrl]
  refine (encoder_budget hC₂ hR hP₄ hQ₁ norm_iftStep_le hQ₃ h₁ e₂ h₃ h₄).trans (le_of_eq ?_)
  ring

/-- **The physical output encoder**: the same budget for the steps of the input encoder of `V†`,
followed by the exact relabelling `z ↦ -z`, gives `‖2K₀ - 𝓡_L‖ ≤ η`. -/
theorem physical_out_encoder (hP : P.Prime) (hs : s < P) (hLP : L < P) (hM : L * (P - 1) < M)
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ}
    {b : (κ ⊕ Fin s) → Grid M L × (Fin (L + 1) × κ) → ℂ}
    (hb : ∀ x, ∑ t, ‖b x t - prepCol (M := M) (L := L) P Vᴴ x t‖ ^ 2 ≤ (η / 8) ^ 2)
    {C₂ : Matrix ((κ ⊕ Fin s) × (Grid M L × (Fin (L + 1) × κ)))
      ((κ ⊕ Fin s) × (Grid M L × (Fin (L + 1) × κ))) ℂ}
    (hC₂ : ‖C₂‖ ≤ 1) (e₂ : ‖C₂ - iftStep (M := M) (L := L) (κ := κ) (s := s)‖ ≤ η / 8)
    {ψ : Grid M L × (Fin (L + 1) × κ) → (κ ⊕ Fin s) ⊕ Fin L → ℂ}
    (hψ1 : ∀ t, ∑ y, ‖ψ t y‖ ^ 2 ≤ 1)
    (hψ : ∀ t, ∑ y, ‖ψ t y - rowAmp (s := s) P t.1 t.2.1 t.2.2 y‖ ^ 2 ≤ (η / 8) ^ 2)
    {C₄ : Matrix (Grid M L × κ) (Grid M L × κ) ℂ} (hC₄ : ‖C₄‖ ≤ 1)
    (e₄ : ‖C₄ - ftStep (M := M) (L := L) (κ := κ)‖ ≤ η / 8) :
    ‖(2 : ℂ) • (negPhase * (C₄ * eraseDegStep (M := M) (L := L) (κ := κ) *
        rowCtrl (fun t x => star (ψ t (Sum.inl x))) * C₂ * colCtrl b)) -
      gridOutFieldMap P V L‖ ≤ η := by
  have hV' : Vᴴ ∈ unitaryGroup (κ ⊕ Fin s) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
  have h := physical_in_encoder hP hs hLP hM hV' (norm_blkD_conjTranspose_le hD) hb hC₂ e₂ hψ1
    hψ hC₄ e₄
  rw [gridOutFieldMap_eq_negPhase, ← Matrix.mul_smul, ← Matrix.mul_sub]
  exact norm_mul_le_of_norm_le_one norm_negPhase_le h

/-- **The selected block of a physical encoder circuit** `W₅ W₄ W₃ W₂ W₁`, with clean spaces
`ι_D = ι₀, ι₁, …, ι₅ = ι_G`: if no step returns the leakage of the actual prefix to its clean output
(`selected_block_five`; see `prefix_condition_of_reachable` and `untouched_leakage` for how the
conditions follow from the wires) and the selected blocks of the steps are the physical factors of
`physical_in_encoder`, then `‖2 ι_G† W₅⋯W₁ ι_D - 𝓔_L‖ ≤ η`. This is the hypothesis `hin` of
`stage_bound_coherent`. -/
theorem physical_in_encoder_circuit (hP : P.Prime) (hs : s < P) (hLP : L < P)
    (hM : L * (P - 1) < M) (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ}
    {Y : Type*} [Fintype Y] [DecidableEq Y] {ι₀ : Matrix Y (κ ⊕ Fin s) ℂ}
    {ι₁ ι₂ : Matrix Y ((κ ⊕ Fin s) × (Grid M L × (Fin (L + 1) × κ))) ℂ}
    {ι₃ : Matrix Y (Grid M L × (Fin (L + 1) × κ)) ℂ} {ι₄ ι₅ : Matrix Y (Grid M L × κ) ℂ}
    {W₁ W₂ W₃ W₄ W₅ : Matrix Y Y ℂ}
    (h₂ : ι₂ᴴ * W₂ * (1 - ι₁ * ι₁ᴴ) * (W₁ * ι₀) = 0)
    (h₃ : ι₃ᴴ * W₃ * (1 - ι₂ * ι₂ᴴ) * (W₂ * (W₁ * ι₀)) = 0)
    (h₄ : ι₄ᴴ * W₄ * (1 - ι₃ * ι₃ᴴ) * (W₃ * (W₂ * (W₁ * ι₀))) = 0)
    (h₅ : ι₅ᴴ * W₅ * (1 - ι₄ * ι₄ᴴ) * (W₄ * (W₃ * (W₂ * (W₁ * ι₀)))) = 0)
    {b : (κ ⊕ Fin s) → Grid M L × (Fin (L + 1) × κ) → ℂ} (hW₁ : ι₁ᴴ * W₁ * ι₀ = colCtrl b)
    (hb : ∀ x, ∑ t, ‖b x t - prepCol (M := M) (L := L) P V x t‖ ^ 2 ≤ (η / 8) ^ 2)
    (hC₂ : ‖ι₂ᴴ * W₂ * ι₁‖ ≤ 1)
    (e₂ : ‖ι₂ᴴ * W₂ * ι₁ - iftStep (M := M) (L := L) (κ := κ) (s := s)‖ ≤ η / 8)
    {ψ : Grid M L × (Fin (L + 1) × κ) → (κ ⊕ Fin s) ⊕ Fin L → ℂ}
    (hW₃ : ι₃ᴴ * W₃ * ι₂ = rowCtrl (fun t x => star (ψ t (Sum.inl x))))
    (hψ1 : ∀ t, ∑ y, ‖ψ t y‖ ^ 2 ≤ 1)
    (hψ : ∀ t, ∑ y, ‖ψ t y - rowAmp (s := s) P t.1 t.2.1 t.2.2 y‖ ^ 2 ≤ (η / 8) ^ 2)
    (hW₄ : ι₄ᴴ * W₄ * ι₃ = eraseDegStep (M := M) (L := L) (κ := κ))
    (hC₄ : ‖ι₅ᴴ * W₅ * ι₄‖ ≤ 1)
    (e₄ : ‖ι₅ᴴ * W₅ * ι₄ - ftStep (M := M) (L := L) (κ := κ)‖ ≤ η / 8) :
    ‖(2 : ℂ) • (ι₅ᴴ * (W₅ * W₄ * W₃ * W₂ * W₁) * ι₀) - gridInFieldMap P V L‖ ≤ η := by
  rw [selected_block_five h₂ h₃ h₄ h₅, hW₁, hW₃, hW₄]
  exact physical_in_encoder hP hs hLP hM hV hD hb hC₂ e₂ hψ1 hψ hC₄ e₄

end Physical

end LinearQuerySynthesis
