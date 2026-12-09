/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinEncoder
import LinearQuerySynthesis.EncoderNorms

/-!
# The output encoder, the normalisation bound (D.4) and the row states on the binary grid

The port of `LinearQuerySynthesis.EncoderNorms` to the binary grid (namespace `Refined.Bin`).

* `outEncoderBlock_eq`: the selected block of the output encoder is `𝓡_L / 2`.
* `prep_norm_sq_le`, `prep_norm_sq_le_four_ninths`: the selected amplitudes satisfy
  `‖b_j(z)‖² ≤ ¼ ∑_{m=1}^L m r^{2(m-1)} ≤ 1/(4(1 - r²)²)`, which is `4/9` at `r = 1/2`
  (eq. (D.4)); a retained column has squared norm `1/4`.
* `rowAmp_norm_sq`: every row state is a unit vector on the input-index register padded with
  `L` dummy labels.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix

variable {L nR s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {F : Type*} [Field F] [DecidableEq F]

/-! ### The output encoder -/

section Output

theorem chiB_neg_right (w z : BGrid L nR) : chiB w (-z) = star (chiB w z) := by
  rw [chiB_comm, chiB_neg_left, chiB_comm]

variable (K : Code F s nR)

omit [DecidableEq F] in
theorem binPhase_mem_unitaryGroup (z : BGrid L nR) :
    binPhase K.coord K.α z ∈ unitaryGroup (Fin s) ℂ := by
  rw [binPhase_eq_phaseFamily]
  exact phaseFamily_mem_unitaryGroup (binRest_mem_unitaryGroup K.coord K.α) z

omit [DecidableEq F] in
theorem binPhase_conjTranspose (z : BGrid L nR) :
    (binPhase K.coord K.α z)ᴴ = binPhase K.coord K.α (-z) := by
  rw [binPhase, binPhase, diagonal_conjTranspose]
  congr 1; funext j; simp [chiB_neg_right]

/-- The relabelling `z ↦ -z` of the phase register. -/
def negPhase : Matrix (BGrid L nR × κ) (BGrid L nR × κ) ℂ :=
  Matrix.of fun p q => if q.1 = -p.1 ∧ q.2 = p.2 then 1 else 0

omit [DecidableEq F] in
theorem negPhase_mul_apply {n : Type*} (X : Matrix (BGrid L nR × κ) n ℂ) (p : BGrid L nR × κ)
    (x : n) : (negPhase (L := L) (nR := nR) (κ := κ) * X) p x = X (-p.1, p.2) x := by
  rw [mul_apply, Finset.sum_eq_single (-p.1, p.2)]
  · simp [negPhase]
  · intro q _ hq
    simp only [negPhase, of_apply]
    rw [ite_eq_right, zero_mul]
    rintro ⟨h1, h2⟩; exact hq (Prod.ext h1 h2)
  · simp

omit [DecidableEq F] in
/-- `𝓡_L(V) = (z ↦ -z) 𝓔_L(V†)` on the binary grid. -/
theorem binOutFieldMap_eq_negPhase (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (t : ℕ) :
    binOutFieldMap (L := L) K.coord K.α V t = negPhase * binInFieldMap K.coord K.α Vᴴ t := by
  ext p x
  rw [negPhase_mul_apply, binOutFieldMap, binInFieldMap, stack_apply, stack_apply,
    outputField_eq_inputField_conjTranspose, binPhase_conjTranspose]

/-- The selected block of the output encoder: the input encoder of `V†`, followed by the
relabelling `z ↦ -z`. -/
noncomputable def outEncoderBlock (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) :
    Matrix (BGrid L nR × κ) (κ ⊕ Fin s) ℂ :=
  negPhase * inEncoderBlock (L := L) (nR := nR) K Vᴴ

/-- **The selected block of the output encoder on the binary grid** is `𝓡_L / 2`. -/
theorem outEncoderBlock_eq [CharP F 2] (hK : K.Valid) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) :
    outEncoderBlock (L := L) K V = (1 / 2 : ℂ) • binOutFieldMap K.coord K.α V L := by
  rw [outEncoderBlock, inEncoderBlock_eq K Vᴴ hK, Matrix.mul_smul, binOutFieldMap_eq_negPhase]

end Output

/-! ### The normalisation bound (D.4) -/

section Normalisation

variable (K : Code F s nR) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)

omit [DecidableEq F] in
theorem norm_pathMatrix_le (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) {r : ℝ} (hD : ‖blkD V‖ ≤ r)
    (h : ℕ) (z : BGrid L nR) : ‖pathMatrix K.coord K.α (blkD V) (blkC V) h z‖ ≤ r ^ h := by
  have hZ := binPhase_mem_unitaryGroup K z
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hD
  rw [pathMatrix, Matrix.mul_assoc, norm_unitary_mul hZ]
  calc ‖(blkD V * binPhase K.coord K.α z) ^ h * blkC V‖ ≤ ‖(blkD V * binPhase K.coord K.α z) ^ h‖ * ‖blkC V‖ :=
        norm_mul_le' _ _
    _ ≤ r ^ h * 1 := by
        apply mul_le_mul _ (norm_blkC_le hV) (norm_nonneg _) (pow_nonneg hr0 h)
        exact (norm_pow_le' _ h).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_DZ_le hZ hD) h)
    _ = r ^ h := mul_one _

omit [DecidableEq F] in
/-- **Eq. (D.4)**: the selected amplitudes of the column preparation have squared norm at most
`1/(4(1 - r²)²)` (for an eliminated input; a retained input gives `1/4`). -/
theorem prep_norm_sq_le (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) {r : ℝ} (hD : ‖blkD V‖ ≤ r)
    (hr : r < 1) (x : κ ⊕ Fin s) (z : BGrid L nR) :
    ∑ m : Fin (L + 1), ∑ a : κ,
      ‖(1 / 2 : ℂ) * ((Real.sqrt (hdeg m) : ℝ) : ℂ) * inCol K V m x z a‖ ^ 2 ≤
      1 / (4 * (1 - r ^ 2) ^ 2) := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hD
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hpos : 0 < 1 - r ^ 2 := by linarith
  have hterm : ∀ (m : ℕ) (a : κ), ‖(1 / 2 : ℂ) * ((Real.sqrt (hdeg m) : ℝ) : ℂ) *
      inCol K V m x z a‖ ^ 2 = (hdeg m : ℝ) / 4 * ‖inCol K V m x z a‖ ^ 2 := by
    intro m a
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    ring
  simp_rw [hterm]
  cases x with
  | inl b =>
    -- only `m = 0`, `a = b`
    rw [Finset.sum_eq_single (0 : Fin (L + 1))]
    · rw [Finset.sum_eq_single b]
      · have e : (hdeg ((0 : Fin (L + 1)) : ℕ) : ℝ) / 4 *
            ‖inCol K V ((0 : Fin (L + 1)) : ℕ) (Sum.inl b) z b‖ ^ 2 = 1 / 4 := by
          simp [inCol, hdeg]
        rw [e]
        have hq : (1 - r ^ 2) ^ 2 ≤ 1 := by
          have : 0 ≤ 1 - r ^ 2 := hpos.le
          nlinarith [sq_nonneg r]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      · intro a _ hab; simp [inCol, hab]
      · simp
    · intro m _ hm
      refine Finset.sum_eq_zero fun a _ => ?_
      have : (m : ℕ) ≠ 0 := fun h => hm (Fin.ext h)
      simp [inCol, this]
    · simp
  | inr i =>
    have hrow : ∀ m : ℕ, ∑ a, (hdeg m : ℝ) / 4 * ‖inCol K V m (Sum.inr i) z a‖ ^ 2 ≤
        (m : ℝ) / 4 * (r ^ 2) ^ (m - 1) := by
      intro m
      by_cases hm : m = 0
      · subst hm; simp [inCol]
      · simp only [inCol, hm, ite_false, norm_star, hdeg]
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_row_normSq_le _ i).trans ?_
        rw [← pow_mul, mul_comm 2, pow_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_pathMatrix_le K V hV hD (m - 1) z) 2
    calc ∑ m : Fin (L + 1), ∑ a, (hdeg m : ℝ) / 4 * ‖inCol K V m (Sum.inr i) z a‖ ^ 2
        ≤ ∑ m : Fin (L + 1), (m : ℝ) / 4 * (r ^ 2) ^ ((m : ℕ) - 1) :=
          Finset.sum_le_sum fun m _ => hrow m
      _ = (1 / 4) * ∑ m ∈ Finset.range (L + 1), (m : ℝ) * (r ^ 2) ^ (m - 1) := by
          rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m => (m : ℝ) / 4 * (r ^ 2) ^ (m - 1))]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (1 / 4) * (1 / (1 - r ^ 2) ^ 2) := by
          gcongr; exact sum_mul_pow_le _ (sq_nonneg r) hr2 L
      _ = 1 / (4 * (1 - r ^ 2) ^ 2) := by field_simp

omit [DecidableEq F] in
/-- Eq. (D.4) at `r = 1/2`: `‖b_j(z)‖² ≤ 4/9`. -/
theorem prep_norm_sq_le_four_ninths (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) (x : κ ⊕ Fin s) (z : BGrid L nR) :
    ∑ m : Fin (L + 1), ∑ a : κ,
      ‖(1 / 2 : ℂ) * ((Real.sqrt (hdeg m) : ℝ) : ℂ) * inCol K V m x z a‖ ^ 2 ≤ 4 / 9 := by
  have := prep_norm_sq_le K V hV hD (by norm_num) x z
  norm_num at this ⊢
  linarith

end Normalisation

/-! ### The row states are unit vectors -/

section RowNorm

variable (K : Code F s nR)

/-- Every row state is a unit vector on the input-index register padded with `L` dummy labels,
for degrees `m ≤ L` (Appendix D.1: "Padding uses dummy labels outside the valid input range"). -/
theorem rowAmp_norm_sq (w : BGrid L nR) {m : ℕ} (hmL : m ≤ L) (a : κ) :
    ∑ y, ‖rowAmp (s := s) K w m a y‖ ^ 2 = 1 := by
  have hbasis : ∑ y : (κ ⊕ Fin s) ⊕ Fin L,
      ‖(if y = Sum.inl (Sum.inl a) then (1 : ℂ) else 0)‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (Sum.inl (Sum.inl a))]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  unfold rowAmp
  split
  · rename_i μ hμ
    split_ifs with hc
    · obtain ⟨hm, hμc⟩ := hc
      have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hc2 : ‖(((Real.sqrt m : ℝ) : ℂ))⁻¹‖ ^ 2 = 1 / m := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          inv_pow, Real.sq_sqrt hmpos.le, one_div]
      have ht : μ.toFinset.card ≤ m := by rw [← hμc]; exact Multiset.toFinset_card_le μ
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, zero_add]
      have hpt : ∀ (p : Prop) [Decidable p], ‖(if p then (((Real.sqrt m : ℝ) : ℂ))⁻¹ else 0)‖ ^ 2 =
          if p then 1 / (m : ℝ) else 0 := by
        intro p _; split_ifs <;> simp
      have h1 : ∑ i : Fin s, ‖(if i ∈ μ then (((Real.sqrt m : ℝ) : ℂ))⁻¹ else 0)‖ ^ 2 =
          μ.toFinset.card * (1 / m) := by
        simp_rw [hpt]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 2
        congr 1; ext i; simp
      have h2 : ∑ k : Fin L, ‖(if (k : ℕ) < m - μ.toFinset.card then
          (((Real.sqrt m : ℝ) : ℂ))⁻¹ else 0)‖ ^ 2 = (m - μ.toFinset.card : ℕ) * (1 / m) := by
        simp_rw [hpt]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 2
        rw [Fin.card_filter_val_lt]
        omega
      rw [h1, h2, Nat.cast_sub ht]
      field_simp
      ring
    · exact hbasis
  · exact hbasis

end RowNorm

end Bin

end Refined

end LinearQuerySynthesis
