/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinStage
import LinearQuerySynthesis.EncoderPhysical
import LinearQuerySynthesis.ChildPort

/-!
# The physical encoder on the binary grid: `‖2K₀ - T‖ ≤ η`

The port of the grid-specific parts of `LinearQuerySynthesis.EncoderPhysical` (sections
`Factors` and `Physical`) and of `LinearQuerySynthesis.ChildPort` (`stage_bound_child`) to the
binary grid; the generic lemmas are those of these modules.

* `fourierMat`: the Fourier transform on the binary grid, `F_{z,w} = |G|^{-1/2} χ_w(z)`, an isometry.
* **`physical_in_encoder`**, **`physical_out_encoder`**, `physical_in_encoder_circuit`: with errors
  `η/8` in the column states, the row states and the two transforms, the actual selected block
  satisfies `‖2K₀ - T‖ ≤ η` for `T = 𝓔_L, 𝓡_L` on the binary grid.
* **`stage_bound_child`**: the stage bound with the child port identity.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix

section Factors

variable {L nR s : ℕ} {F : Type*} [Field F] [DecidableEq F] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (K : Code F s nR) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)

theorem norm_gridNorm_sq : ‖bgridNorm L nR‖ ^ 2 = (Fintype.card (BGrid L nR) : ℝ)⁻¹ := by
  rw [bgridNorm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem star_gridNorm : star (bgridNorm L nR) = bgridNorm L nR := by
  rw [bgridNorm, star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- The forward transform on the phase register alone, `F_{z,w} = |G|^{-1/2} χ_w(z)`. -/
noncomputable def fourierMat : Matrix (BGrid L nR) (BGrid L nR) ℂ :=
  Matrix.of fun z w => bgridNorm L nR * chiB w z

theorem fourierMat_isometry : (fourierMat (L := L) (nR := nR))ᴴ * fourierMat = 1 := by
  ext w w'
  simp only [Matrix.mul_apply, conjTranspose_apply, fourierMat, Matrix.of_apply, Matrix.one_apply]
  have e : ∀ z, star (bgridNorm L nR * chiB w z) * (bgridNorm L nR * chiB w' z) =
      (Fintype.card (BGrid L nR) : ℂ)⁻¹ * (chiB w' z * star (chiB w z)) := by
    intro z
    rw [star_mul', star_gridNorm, ← bgridNorm_mul_self]; ring
  simp only [e, ← Finset.mul_sum, sum_chiB_mul_star]
  by_cases h : w = w'
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, inv_mul_cancel₀ card_bgrid_ne_zero]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

theorem norm_fourierMat_le : ‖fourierMat (L := L) (nR := nR)‖ ≤ 1 :=
  norm_le_one_of_isometry fourierMat_isometry

theorem ftStep_eq_liftR : ftStep (L := L) (nR := nR) (κ := κ) = liftR fourierMat := by
  ext p q; simp [ftStep, liftR, fourierMat]

theorem iftStep_eq_ctrl : iftStep (L := L) (nR := nR) (κ := κ) (s := s) =
    ctrl fun _ : κ ⊕ Fin s => liftR (fourierMat (L := L) (nR := nR))ᴴ := by
  ext p q
  simp only [iftStep, ctrl_apply, liftR, fourierMat, conjTranspose_apply, Matrix.of_apply,
    star_mul', star_gridNorm]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2.2 = q.2.2 <;> simp [h1, h2]

/-- (iv) The forward transform is a contraction. -/
theorem norm_ftStep_le : ‖ftStep (L := L) (nR := nR) (κ := κ)‖ ≤ 1 := by
  rw [ftStep_eq_liftR]; exact (norm_liftR_le _).trans norm_fourierMat_le

/-- (iii) The inverse transform is a contraction. -/
theorem norm_iftStep_le : ‖iftStep (L := L) (nR := nR) (κ := κ) (s := s)‖ ≤ 1 := by
  rw [iftStep_eq_ctrl]
  refine norm_ctrl_le zero_le_one fun _ => (norm_liftR_le _).trans ?_
  rw [norm_conjTranspose']; exact norm_fourierMat_le

/-- The ideal column states `b_x`, as a function of `(z, m, a)`. -/
noncomputable def prepCol : (κ ⊕ Fin s) → BGrid L nR × (Fin (L + 1) × κ) → ℂ :=
  fun x t => bgridNorm L nR * ((1 / 2 : ℂ) * ((Real.sqrt (hdeg t.2.1) : ℝ) : ℂ) *
    inCol K V t.2.1 x t.1 t.2.2)

theorem prepBlock_eq_colCtrl :
    prepBlock (L := L) (nR := nR) K V = colCtrl (prepCol (L := L) (nR := nR) K V) := by
  ext p x; simp only [prepBlock, colCtrl, prepCol, Matrix.of_apply]

/-- (i) The ideal column states have squared norm at most `4/9` (eq. (D.4)). -/
theorem prepCol_norm_sq_le (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2)
    (x : κ ⊕ Fin s) : ∑ t, ‖prepCol (L := L) (nR := nR) K V x t‖ ^ 2 ≤ (2 / 3) ^ 2 := by
  have e : ∀ t : BGrid L nR × (Fin (L + 1) × κ), ‖prepCol (L := L) (nR := nR) K V x t‖ ^ 2 =
      (Fintype.card (BGrid L nR) : ℝ)⁻¹ * ‖(1 / 2 : ℂ) * ((Real.sqrt (hdeg t.2.1) : ℝ) : ℂ) *
        inCol K V t.2.1 x t.1 t.2.2‖ ^ 2 := by
    intro t; rw [prepCol, norm_mul, mul_pow, norm_gridNorm_sq]
  rw [Finset.sum_congr rfl fun t _ => e t, ← Finset.mul_sum, Fintype.sum_prod_type]
  dsimp only
  have hb : ∀ z : BGrid L nR, ∑ r : Fin (L + 1) × κ,
      ‖(1 / 2 : ℂ) * ((Real.sqrt (hdeg r.1) : ℝ) : ℂ) * inCol K V r.1 x z r.2‖ ^ 2 ≤ 4 / 9 := by
    intro z
    rw [Fintype.sum_prod_type]
    exact prep_norm_sq_le_four_ninths K V hV hD x z
  have hc : (0 : ℝ) < Fintype.card (BGrid L nR) := by exact_mod_cast Fintype.card_pos
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hb z)
    (inv_nonneg.2 hc.le)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  norm_num

/-- (i) The ideal column preparation is a contraction, with norm at most `2/3`. -/
theorem norm_prepBlock_le (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) :
    ‖prepBlock (L := L) (nR := nR) K V‖ ≤ 2 / 3 := by
  rw [prepBlock_eq_colCtrl]
  exact norm_colCtrl_le _ (by norm_num) (prepCol_norm_sq_le K V hV hD)

theorem eraseIdxStep_eq_rowCtrl : eraseIdxStep (L := L) (nR := nR) (κ := κ) (s := s) K =
    rowCtrl fun t x => star (rowAmp (s := s) K t.1 t.2.1 t.2.2 (Sum.inl x)) := by
  ext t q; simp only [eraseIdxStep, rowCtrl, Matrix.of_apply]

/-- (ii) The ideal row functionals form a contraction: every row state is a unit vector on the
padded register, and only its restriction to the embedded input labels is used. -/
theorem norm_eraseIdxStep_le : ‖eraseIdxStep (L := L) (nR := nR) (κ := κ) (s := s) K‖ ≤ 1 := by
  rw [eraseIdxStep_eq_rowCtrl]
  refine norm_rowCtrl_le _ zero_le_one fun t => ?_
  have h := rowAmp_norm_sq (s := s) (κ := κ) K t.1 (Fin.is_le t.2.1) t.2.2
  simp only [norm_star, one_pow]
  exact (sum_inl_le (fun y => ‖rowAmp (s := s) K t.1 t.2.1 t.2.2 y‖ ^ 2)
    (fun _ => by positivity)).trans h.le

/-- The exact degree test is a partial isometry. -/
theorem norm_eraseDegStep_le : ‖eraseDegStep (L := L) (nR := nR) (κ := κ)‖ ≤ 1 := by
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
theorem eraseDegStep_row_eq_zero {w : BGrid L nR} (hw : L < degIn w) (a : κ)
    (q : BGrid L nR × (Fin (L + 1) × κ)) : eraseDegStep (L := L) (nR := nR) (κ := κ) (w, a) q = 0 := by
  simp only [eraseDegStep, Matrix.of_apply]
  rw [ite_eq_right]
  rintro ⟨-, -, h3⟩
  have := Fin.is_le q.2.1
  omega

/-- The relabelling `z ↦ -z` is a permutation of the basis. -/
theorem norm_negPhase_le : ‖negPhase (L := L) (nR := nR) (κ := κ)‖ ≤ 1 := by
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

variable {L nR s : ℕ} {F : Type*} [Field F] [DecidableEq F] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {K : Code F s nR} {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}

/-- **The physical input encoder**. Let `b_x` be the clean component of the
implemented column preparation (index and phase controls retained), `ψ_{w,m,a}` the clean component
of the implemented row preparation on the padded label register, and `C₂`, `C₄` the implemented
inverse and forward transforms. If each of (i) the column states, (ii) the row states, (iii) the
inverse transform and (iv) the forward transform has error at most `η/8` (the transforms in
operator norm, the states in `ℓ²` for every value of their control), then the actual selected block
`K₀ = C₄ · (degree test) · (row functionals) · C₂ · (column states)` satisfies `‖2K₀ - 𝓔_L‖ ≤ η`,
without a factor for the number of rows, columns or coherent histories. -/
theorem physical_in_encoder [CharP F 2] (hK : K.Valid)
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ}
    {b : (κ ⊕ Fin s) → BGrid L nR × (Fin (L + 1) × κ) → ℂ}
    (hb : ∀ x, ∑ t, ‖b x t - prepCol (L := L) (nR := nR) K V x t‖ ^ 2 ≤ (η / 8) ^ 2)
    {C₂ : Matrix ((κ ⊕ Fin s) × (BGrid L nR × (Fin (L + 1) × κ)))
      ((κ ⊕ Fin s) × (BGrid L nR × (Fin (L + 1) × κ))) ℂ}
    (hC₂ : ‖C₂‖ ≤ 1) (e₂ : ‖C₂ - iftStep (L := L) (nR := nR) (κ := κ) (s := s)‖ ≤ η / 8)
    {ψ : BGrid L nR × (Fin (L + 1) × κ) → (κ ⊕ Fin s) ⊕ Fin L → ℂ}
    (hψ1 : ∀ t, ∑ y, ‖ψ t y‖ ^ 2 ≤ 1)
    (hψ : ∀ t, ∑ y, ‖ψ t y - rowAmp (s := s) K t.1 t.2.1 t.2.2 y‖ ^ 2 ≤ (η / 8) ^ 2)
    {C₄ : Matrix (BGrid L nR × κ) (BGrid L nR × κ) ℂ} (hC₄ : ‖C₄‖ ≤ 1)
    (e₄ : ‖C₄ - ftStep (L := L) (nR := nR) (κ := κ)‖ ≤ η / 8) :
    ‖(2 : ℂ) • (C₄ * eraseDegStep (L := L) (nR := nR) (κ := κ) *
        rowCtrl (fun t x => star (ψ t (Sum.inl x))) * C₂ * colCtrl b) -
      binInFieldMap K.coord K.α V L‖ ≤ η := by
  have hη : 0 ≤ η / 8 := (norm_nonneg _).trans e₂
  have hE := norm_eraseDegStep_le (L := L) (nR := nR) (κ := κ)
  have hR : ‖rowCtrl (fun t x => star (ψ t (Sum.inl x)))‖ ≤ 1 := by
    refine norm_rowCtrl_le _ zero_le_one fun t => ?_
    simp only [norm_star, one_pow]
    exact (sum_inl_le (fun y => ‖ψ t y‖ ^ 2) (fun _ => by positivity)).trans (hψ1 t)
  have hP₄ : ‖C₄ * eraseDegStep (L := L) (nR := nR) (κ := κ)‖ ≤ 1 :=
    norm_mul_le_of_norm_le_one hC₄ hE
  have hQ₁ : ‖colCtrl (prepCol (L := L) (nR := nR) K V)‖ ≤ 1 :=
    (norm_colCtrl_le _ (by norm_num) (prepCol_norm_sq_le K V hV hD)).trans (by norm_num)
  have hQ₃ : ‖rowCtrl (fun (t : BGrid L nR × (Fin (L + 1) × κ)) (x : κ ⊕ Fin s) =>
      star (rowAmp (s := s) K t.1 t.2.1 t.2.2 (Sum.inl x)))‖ ≤ 1 := by
    rw [← eraseIdxStep_eq_rowCtrl]; exact norm_eraseIdxStep_le K
  have h₁ : ‖colCtrl b - colCtrl (prepCol (L := L) (nR := nR) K V)‖ ≤ η / 8 := by
    rw [colCtrl_sub]
    refine norm_colCtrl_le _ hη fun x => ?_
    simp only [Pi.sub_apply]
    exact hb x
  have h₃ : ‖rowCtrl (fun t x => star (ψ t (Sum.inl x))) -
      rowCtrl (fun (t : BGrid L nR × (Fin (L + 1) × κ)) (x : κ ⊕ Fin s) =>
      star (rowAmp (s := s) K t.1 t.2.1 t.2.2 (Sum.inl x)))‖ ≤ η / 8 := by
    rw [rowCtrl_sub]
    refine norm_rowCtrl_le _ hη fun t => ?_
    simp only [Pi.sub_apply, ← star_sub, norm_star]
    exact (sum_inl_le (fun y => ‖ψ t y - rowAmp (s := s) K t.1 t.2.1 t.2.2 y‖ ^ 2)
      (fun _ => by positivity)).trans (hψ t)
  have h₄ : ‖C₄ * eraseDegStep (L := L) (nR := nR) (κ := κ) -
      ftStep (L := L) (nR := nR) (κ := κ) * eraseDegStep (L := L) (nR := nR) (κ := κ)‖ ≤ η / 8 := by
    rw [← Matrix.sub_mul]; exact norm_mul_le_of_norm_le_one_right e₄ hE
  apply two_K0_sub_le
  rw [← inEncoderBlock_eq K V hK, inEncoderBlock, prepBlock_eq_colCtrl,
    eraseIdxStep_eq_rowCtrl]
  refine (encoder_budget hC₂ hR hP₄ hQ₁ norm_iftStep_le hQ₃ h₁ e₂ h₃ h₄).trans (le_of_eq ?_)
  ring

/-- **The physical output encoder**: the same budget for the steps of the input encoder of `V†`,
followed by the exact relabelling `z ↦ -z`, gives `‖2K₀ - 𝓡_L‖ ≤ η`. -/
theorem physical_out_encoder [CharP F 2] (hK : K.Valid)
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ}
    {b : (κ ⊕ Fin s) → BGrid L nR × (Fin (L + 1) × κ) → ℂ}
    (hb : ∀ x, ∑ t, ‖b x t - prepCol (L := L) (nR := nR) K Vᴴ x t‖ ^ 2 ≤ (η / 8) ^ 2)
    {C₂ : Matrix ((κ ⊕ Fin s) × (BGrid L nR × (Fin (L + 1) × κ)))
      ((κ ⊕ Fin s) × (BGrid L nR × (Fin (L + 1) × κ))) ℂ}
    (hC₂ : ‖C₂‖ ≤ 1) (e₂ : ‖C₂ - iftStep (L := L) (nR := nR) (κ := κ) (s := s)‖ ≤ η / 8)
    {ψ : BGrid L nR × (Fin (L + 1) × κ) → (κ ⊕ Fin s) ⊕ Fin L → ℂ}
    (hψ1 : ∀ t, ∑ y, ‖ψ t y‖ ^ 2 ≤ 1)
    (hψ : ∀ t, ∑ y, ‖ψ t y - rowAmp (s := s) K t.1 t.2.1 t.2.2 y‖ ^ 2 ≤ (η / 8) ^ 2)
    {C₄ : Matrix (BGrid L nR × κ) (BGrid L nR × κ) ℂ} (hC₄ : ‖C₄‖ ≤ 1)
    (e₄ : ‖C₄ - ftStep (L := L) (nR := nR) (κ := κ)‖ ≤ η / 8) :
    ‖(2 : ℂ) • (negPhase * (C₄ * eraseDegStep (L := L) (nR := nR) (κ := κ) *
        rowCtrl (fun t x => star (ψ t (Sum.inl x))) * C₂ * colCtrl b)) -
      binOutFieldMap K.coord K.α V L‖ ≤ η := by
  have hV' : Vᴴ ∈ unitaryGroup (κ ⊕ Fin s) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
  have h := physical_in_encoder hK hV' (norm_blkD_conjTranspose_le hD) hb hC₂ e₂ hψ1
    hψ hC₄ e₄
  rw [binOutFieldMap_eq_negPhase, ← Matrix.mul_smul, ← Matrix.mul_sub]
  exact norm_mul_le_of_norm_le_one norm_negPhase_le h

/-- **The selected block of a physical encoder circuit** `W₅ W₄ W₃ W₂ W₁`, with clean spaces
`ι_D = ι₀, ι₁, …, ι₅ = ι_G`: if no step returns the leakage of the actual prefix to its clean output
(`selected_block_five`; see `prefix_condition_of_reachable` and `untouched_leakage` for how the
conditions follow from the wires) and the selected blocks of the steps are the physical factors of
`physical_in_encoder`, then `‖2 ι_G† W₅⋯W₁ ι_D - 𝓔_L‖ ≤ η`. This is the hypothesis `hin` of
`stage_bound_coherent`. -/
theorem physical_in_encoder_circuit [CharP F 2] (hK : K.Valid) (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ}
    {Y : Type*} [Fintype Y] [DecidableEq Y] {ι₀ : Matrix Y (κ ⊕ Fin s) ℂ}
    {ι₁ ι₂ : Matrix Y ((κ ⊕ Fin s) × (BGrid L nR × (Fin (L + 1) × κ))) ℂ}
    {ι₃ : Matrix Y (BGrid L nR × (Fin (L + 1) × κ)) ℂ} {ι₄ ι₅ : Matrix Y (BGrid L nR × κ) ℂ}
    {W₁ W₂ W₃ W₄ W₅ : Matrix Y Y ℂ}
    (h₂ : ι₂ᴴ * W₂ * (1 - ι₁ * ι₁ᴴ) * (W₁ * ι₀) = 0)
    (h₃ : ι₃ᴴ * W₃ * (1 - ι₂ * ι₂ᴴ) * (W₂ * (W₁ * ι₀)) = 0)
    (h₄ : ι₄ᴴ * W₄ * (1 - ι₃ * ι₃ᴴ) * (W₃ * (W₂ * (W₁ * ι₀))) = 0)
    (h₅ : ι₅ᴴ * W₅ * (1 - ι₄ * ι₄ᴴ) * (W₄ * (W₃ * (W₂ * (W₁ * ι₀)))) = 0)
    {b : (κ ⊕ Fin s) → BGrid L nR × (Fin (L + 1) × κ) → ℂ} (hW₁ : ι₁ᴴ * W₁ * ι₀ = colCtrl b)
    (hb : ∀ x, ∑ t, ‖b x t - prepCol (L := L) (nR := nR) K V x t‖ ^ 2 ≤ (η / 8) ^ 2)
    (hC₂ : ‖ι₂ᴴ * W₂ * ι₁‖ ≤ 1)
    (e₂ : ‖ι₂ᴴ * W₂ * ι₁ - iftStep (L := L) (nR := nR) (κ := κ) (s := s)‖ ≤ η / 8)
    {ψ : BGrid L nR × (Fin (L + 1) × κ) → (κ ⊕ Fin s) ⊕ Fin L → ℂ}
    (hW₃ : ι₃ᴴ * W₃ * ι₂ = rowCtrl (fun t x => star (ψ t (Sum.inl x))))
    (hψ1 : ∀ t, ∑ y, ‖ψ t y‖ ^ 2 ≤ 1)
    (hψ : ∀ t, ∑ y, ‖ψ t y - rowAmp (s := s) K t.1 t.2.1 t.2.2 y‖ ^ 2 ≤ (η / 8) ^ 2)
    (hW₄ : ι₄ᴴ * W₄ * ι₃ = eraseDegStep (L := L) (nR := nR) (κ := κ))
    (hC₄ : ‖ι₅ᴴ * W₅ * ι₄‖ ≤ 1)
    (e₄ : ‖ι₅ᴴ * W₅ * ι₄ - ftStep (L := L) (nR := nR) (κ := κ)‖ ≤ η / 8) :
    ‖(2 : ℂ) • (ι₅ᴴ * (W₅ * W₄ * W₃ * W₂ * W₁) * ι₀) - binInFieldMap K.coord K.α V L‖ ≤ η := by
  rw [selected_block_five h₂ h₃ h₄ h₅, hW₁, hW₃, hW₄]
  exact physical_in_encoder hK hV hD hb hC₂ e₂ hψ1 hψ hC₄ e₄

end Physical

/-- **`stage_bound` with the child port identity on the binary grid.** -/
theorem stage_bound_child {κ : Type*} [Fintype κ] [DecidableEq κ] {s L nR : ℕ} {F : Type*} [Field F]
    (coord : F →+ (Fin nR → ZMod 2)) (α : Fin s → F)
    {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) (hL1 : 1 ≤ L)
    {I Sc Sp : Type*} [Fintype I] [Fintype Sc] [Fintype Sp] [DecidableEq I] [DecidableEq Sc]
    [DecidableEq Sp] {JI : Matrix I κ ℂ} (hJI : JIᴴ * JI = 1) (c₀ : Sc) (p₀ : Sp)
    {ιD : Matrix (BGrid L nR × (I × Sp)) (κ ⊕ Fin s) ℂ} (hιD : ιDᴴ * ιD = 1)
    {Uin Uout : Matrix (BGrid L nR × (I × Sp)) (BGrid L nR × (I × Sp)) ℂ}
    (hUin : Uin ∈ unitaryGroup _ ℂ) (hUout : Uout ∈ unitaryGroup _ ℂ)
    {W : BGrid L nR → Matrix (I × Sc) (I × Sc) ℂ} (hW : ∀ z, ‖W z‖ ≤ 1) {η α' : ℝ} (hα' : 0 ≤ α')
    (hin : ‖(2 : ℂ) • ((ctrl fun _ : BGrid L nR => withZero JI p₀)ᴴ * Uin * ιD) -
      binInFieldMap coord α V L‖ ≤ η)
    (hout : ‖(2 : ℂ) • ((ctrl fun _ : BGrid L nR => withZero JI p₀)ᴴ * Uout * ιD) -
      binOutFieldMap coord α V L‖ ≤ η)
    (hz : ∀ z, ‖(withZero JI c₀)ᴴ * W z * withZero JI c₀ - feedback V (binPhase coord α z)‖ ≤ α') :
    ‖ιDᴴ * ((oaaRound Uout ιD (ctrl fun _ : BGrid L nR => withZero JI p₀))ᴴ * childOp W c₀ *
        oaaRound Uin ιD (ctrl fun _ : BGrid L nR => withZero JI p₀)) * ιD - V‖ ≤
      α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η) :=
  stage_bound_coherent coord α hV hD hL1 hιD (ctrl_withZero_isometry hJI p₀) hUin hUout
    (norm_childOp_le hW c₀) hα' hin hout (child_port_identity W c₀ p₀ JI) hz


end Bin

end Refined

end LinearQuerySynthesis
