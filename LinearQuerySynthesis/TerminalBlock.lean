/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.EncoderPhysical
import LinearQuerySynthesis.TerminalRobust

/-!
# The terminal clean block

"At fixed inherited controls, keep the input `j` while preparing the vector whose successful part
is `U_{:,j}/2`, with the unused amplitude on a separate failure flag. Project `j` against
`d^{-1/2} ∑_{j<d} |j⟩` by unpreparing that interval state. The resulting ideal clean block is
`U/(2√d)`. Put `q = 26`, `θ = π/(4q+2)` and attenuate the successful branch by the known scalar
`2√d sin θ`. … The desired unamplified block is now `B_* = (sin θ) U`."

* `rowCtrl_mul_colCtrl`: the product of controlled row functionals and controlled column states.
* `terminal_ideal_block`: the ideal clean block is `U/(2√d)`; `terminal_attenuated_block`: after
  the attenuation `2√d sin θ` it is `(sin θ) U`.
* `terminal_block_error`: with column states within `ν₁`, row functionals within `ν₂` (each in
  `ℓ²` for every value of its control) and the attenuation within `ν₃`, the actual unamplified
  block satisfies `‖B - B_*‖ ≤ ν₁ + ν₂ + ν₃` ("the direct-sum argument used for `K₀`").
* **`terminal_circuit_error`**: combined with `terminal_robust`, the terminal compressed block after
  `q ≥ π√d/2` rounds is within `L_q (ν₁ + ν₂ + ν₃)` of `U`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

section Product

variable {X T : Type*} [Fintype X] [Fintype T] [DecidableEq X] [DecidableEq T]

theorem rowCtrl_mul_colCtrl (r : T → X → ℂ) (b : X → T → ℂ) :
    rowCtrl r * colCtrl b = Matrix.of fun t x => r t x * b x t := by
  ext t x
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [rowCtrl, colCtrl, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ ht'; simp [Ne.symm ht']
    · simp
  · intro x' _ hx'; refine Finset.sum_eq_zero fun t' _ => ?_; simp [hx']
  · simp

end Product

section Terminal

variable {d : ℕ}

/-- The terminal column states on the successful branch: `|j⟩ ↦ |j⟩ ⊗ U_{:,j}/2`. -/
noncomputable def termCol (U : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin d) (Fin d) ℂ :=
  colCtrl fun j i => U i j / 2

/-- The projection of `j` against `d^{-1/2} ∑_j |j⟩` (unpreparing the uniform interval state). -/
noncomputable def termRow (d : ℕ) : Matrix (Fin d) (Fin d × Fin d) ℂ :=
  rowCtrl fun _ _ => ((Real.sqrt d : ℝ) : ℂ)⁻¹

/-- **The ideal terminal clean block is `U/(2√d)`.** -/
theorem terminal_ideal_block (U : Matrix (Fin d) (Fin d) ℂ) :
    termRow d * termCol U = (((2 * Real.sqrt d : ℝ) : ℂ))⁻¹ • U := by
  rw [termRow, termCol, rowCtrl_mul_colCtrl]
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- After the attenuation by `2√d sin θ`, the ideal unamplified block is `B_* = (sin θ) U`. -/
theorem terminal_attenuated_block (hd : 1 ≤ d) (U : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    ((2 * Real.sqrt d * Real.sin θ : ℝ) : ℂ) • (termRow d * termCol U) =
      (Real.sin θ : ℂ) • U := by
  have hs : (Real.sqrt d : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < d))
    exact_mod_cast this.ne'
  rw [terminal_ideal_block, smul_smul]
  congr 1
  push_cast
  field_simp

/-- The terminal half-columns: column `j` of `termCol U` has squared norm at most `‖U‖²/4`. -/
theorem norm_termCol_le {U : Matrix (Fin d) (Fin d) ℂ} (hU : ‖U‖ ≤ 1) : ‖termCol U‖ ≤ 1 := by
  refine norm_colCtrl_le _ zero_le_one fun j => ?_
  have h := sum_row_normSq_le Uᴴ j
  simp only [conjTranspose_apply, norm_star, norm_conjTranspose'] at h
  have e : ∀ i, ‖U i j / 2‖ ^ 2 = ‖U i j‖ ^ 2 / 4 := fun i => by
    rw [norm_div, div_pow]; norm_num
  simp only [e, ← Finset.sum_div]
  have : ‖U‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg U]
  rw [one_pow]
  linarith

/-- The uniform row functional is a contraction. -/
theorem norm_termRow_le (hd : 1 ≤ d) : ‖termRow d‖ ≤ 1 := by
  refine norm_rowCtrl_le _ zero_le_one fun i => ?_
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have e : ‖(((Real.sqrt d : ℝ) : ℂ))⁻¹‖ ^ 2 = (d : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hd'.le]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_inv_cancel₀ hd'.ne']; norm_num

/-- **The terminal block budget**: column states within `ν₁`, row functionals within `ν₂` and the
attenuation within `ν₃` give `‖B - (sin θ) U‖ ≤ ν₁ + ν₂ + ν₃` for the actual unamplified block
`B = a' · (row functionals) · (column states)`. -/
theorem terminal_block_error (hd : 1 ≤ d) {U : Matrix (Fin d) (Fin d) ℂ} (hU : ‖U‖ ≤ 1) {θ : ℝ}
    (ha0 : 0 ≤ 2 * Real.sqrt d * Real.sin θ) (ha1 : 2 * Real.sqrt d * Real.sin θ ≤ 1)
    {b : Fin d → Fin d → ℂ} (hb1 : ∀ j, ∑ i, ‖b j i‖ ^ 2 ≤ 1) {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁)
    (hb : ∀ j, ∑ i, ‖b j i - U i j / 2‖ ^ 2 ≤ ν₁ ^ 2)
    {r : Fin d → Fin d → ℂ} (hr1 : ∀ i, ∑ j, ‖r i j‖ ^ 2 ≤ 1) {ν₂ : ℝ} (hν₂ : 0 ≤ ν₂)
    (hr : ∀ i, ∑ j, ‖r i j - ((Real.sqrt d : ℝ) : ℂ)⁻¹‖ ^ 2 ≤ ν₂ ^ 2)
    {a' : ℂ} {ν₃ : ℝ} (ha' : ‖a' - ((2 * Real.sqrt d * Real.sin θ : ℝ) : ℂ)‖ ≤ ν₃) :
    ‖a' • (rowCtrl r * colCtrl b) - (Real.sin θ : ℂ) • U‖ ≤ ν₁ + ν₂ + ν₃ := by
  set a : ℂ := ((2 * Real.sqrt d * Real.sin θ : ℝ) : ℂ)
  have hC' : ‖colCtrl b‖ ≤ 1 := norm_colCtrl_le _ zero_le_one fun j => by simpa using hb1 j
  have hR' : ‖rowCtrl r‖ ≤ 1 := norm_rowCtrl_le _ zero_le_one fun i => by simpa using hr1 i
  have hC : ‖termCol U‖ ≤ 1 := norm_termCol_le hU
  have eC : ‖colCtrl b - termCol U‖ ≤ ν₁ := by
    rw [termCol, colCtrl_sub]; exact norm_colCtrl_le _ hν₁ fun j => by simpa using hb j
  have eR : ‖rowCtrl r - termRow d‖ ≤ ν₂ := by
    rw [termRow, rowCtrl_sub]; exact norm_rowCtrl_le _ hν₂ fun i => by simpa using hr i
  have hRC' : ‖rowCtrl r * colCtrl b‖ ≤ 1 := norm_mul_le_of_norm_le_one hR' hC'
  have hdiff : ‖rowCtrl r * colCtrl b - termRow d * termCol U‖ ≤ ν₁ + ν₂ := by
    have e : rowCtrl r * colCtrl b - termRow d * termCol U =
        rowCtrl r * (colCtrl b - termCol U) + (rowCtrl r - termRow d) * termCol U := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_mul_le_of_norm_le_one hR' eC)
      (norm_mul_le_of_norm_le_one_right eR hC))
  have ha : ‖a‖ ≤ 1 := by
    simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]; exact ha1
  have e : a' • (rowCtrl r * colCtrl b) - (Real.sin θ : ℂ) • U =
      (a' - a) • (rowCtrl r * colCtrl b) + a • (rowCtrl r * colCtrl b - termRow d * termCol U) := by
    rw [← terminal_attenuated_block hd U θ, smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 : ‖a' - a‖ * ‖rowCtrl r * colCtrl b‖ ≤ ν₃ :=
    (mul_le_mul ha' hRC' (norm_nonneg _) ((norm_nonneg _).trans ha')).trans (by rw [mul_one])
  have h2 : ‖a‖ * ‖rowCtrl r * colCtrl b - termRow d * termCol U‖ ≤ ν₁ + ν₂ :=
    (mul_le_mul ha hdiff (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  linarith

/-- **The terminal circuit**: if the selected block `υ† W ι` of the terminal
unitary is the actual unamplified block of `terminal_block_error`, then after `q ≥ π√d/2` rounds
the compressed block is within `L_q (ν₁ + ν₂ + ν₃)` of `U`, uniformly over the coherent history. -/
theorem terminal_circuit_error (hd : 1 ≤ d) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) {q : ℕ} (hq : Real.pi * Real.sqrt d / 2 ≤ q)
    {X : Type*} [Fintype X] [DecidableEq X] {W : Matrix X X ℂ} (hW : W ∈ unitaryGroup X ℂ)
    {ι υ : Matrix X (Fin d) ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1)
    {b : Fin d → Fin d → ℂ} (hb1 : ∀ j, ∑ i, ‖b j i‖ ^ 2 ≤ 1) {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁)
    (hb : ∀ j, ∑ i, ‖b j i - U i j / 2‖ ^ 2 ≤ ν₁ ^ 2)
    {r : Fin d → Fin d → ℂ} (hr1 : ∀ i, ∑ j, ‖r i j‖ ^ 2 ≤ 1) {ν₂ : ℝ} (hν₂ : 0 ≤ ν₂)
    (hr : ∀ i, ∑ j, ‖r i j - ((Real.sqrt d : ℝ) : ℂ)⁻¹‖ ^ 2 ≤ ν₂ ^ 2)
    {a' : ℂ} {ν₃ : ℝ}
    (ha' : ‖a' - ((2 * Real.sqrt d * Real.sin (Real.pi / (4 * q + 2)) : ℝ) : ℂ)‖ ≤ ν₃)
    (hB : υᴴ * W * ι = a' • (rowCtrl r * colCtrl b)) :
    ‖υᴴ * ((-groverIterate W ι υ) ^ q * (W * ι)) - U‖ ≤ ampLip q * (ν₁ + ν₂ + ν₃) := by
  obtain ⟨-, -, ha0, ha1⟩ := terminal_amplitude hd hq
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  refine terminal_robust hW hι hυ hUU q ?_
  rw [hB]
  exact terminal_block_error hd (norm_le_one_of_mem_unitaryGroup hU) ha0.le ha1 hb1 hν₁ hb hr1
    hν₂ hr ha'

end Terminal

end LinearQuerySynthesis
