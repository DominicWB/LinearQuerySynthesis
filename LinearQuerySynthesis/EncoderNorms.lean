/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Encoder
import LinearQuerySynthesis.RowSelection

/-!
# The output encoder, the normalisation bound (D.4) and the row states

* `outEncoderBlock_eq`: the selected block of the output encoder is `𝓡_L / 2`.
* `prep_norm_sq_le`, `prep_norm_sq_le_four_ninths`: the selected amplitudes satisfy
  `‖b_j(z)‖² ≤ ¼ ∑_{m=1}^L m r^{2(m-1)} ≤ 1/(4(1 - r²)²)`, which is `4/9` at `r = 1/2`
  (eq. (D.4)); a retained column has squared norm `1/4`.
* `rowAmp_norm_sq`: every row state is a unit vector on the input-index register padded with
  `L` dummy labels.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

open Matrix

variable {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### The output encoder -/

section Output

theorem pairing_neg_right (w z : Grid M L) : pairing w (-z) = -pairing w z := by
  rw [pairing_comm, pairing_neg_left, pairing_comm]

theorem chi_neg_right (w z : Grid M L) : chi w (-z) = star (chi w z) := by
  rw [chi, pairing_neg_right, AddChar.map_neg_eq_conj]; rfl

theorem gridPhase_conjTranspose (P : ℕ) (z : Grid M L) :
    (gridPhase (s := s) P z)ᴴ = gridPhase P (-z) := by
  rw [gridPhase, gridPhase, diagonal_conjTranspose]
  congr 1; funext j; simp [chi_neg_right]

/-- The relabelling `z ↦ -z` of the phase register: a permutation of the basis, so a known
unitary. -/
def negPhase : Matrix (Grid M L × κ) (Grid M L × κ) ℂ :=
  Matrix.of fun p q => if q.1 = -p.1 ∧ q.2 = p.2 then 1 else 0

theorem negPhase_mul_apply {n : Type*} (X : Matrix (Grid M L × κ) n ℂ) (p : Grid M L × κ)
    (x : n) : (negPhase (M := M) (L := L) (κ := κ) * X) p x = X (-p.1, p.2) x := by
  rw [mul_apply, Finset.sum_eq_single (-p.1, p.2)]
  · simp [negPhase]
  · intro q _ hq
    simp only [negPhase, of_apply]
    rw [ite_eq_right, zero_mul]
    rintro ⟨h1, h2⟩; exact hq (Prod.ext h1 h2)
  · simp

/-- `𝓡_L(V) = (z ↦ -z) 𝓔_L(V†)`: the output field map is the input field map of the inverse,
with the phase register relabelled. -/
theorem gridOutFieldMap_eq_negPhase (P : ℕ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (t : ℕ) :
    gridOutFieldMap (M := M) (L := L) P V t = negPhase * gridInFieldMap P Vᴴ t := by
  ext p x
  rw [negPhase_mul_apply, gridOutFieldMap, gridInFieldMap, stack_apply, stack_apply,
    outputField_eq_inputField_conjTranspose, gridPhase_conjTranspose]

/-- The selected block of the output encoder: the input encoder of `V†`, followed by the
relabelling `z ↦ -z`. -/
noncomputable def outEncoderBlock (P : ℕ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) :
    Matrix (Grid M L × κ) (κ ⊕ Fin s) ℂ :=
  negPhase * inEncoderBlock (M := M) (L := L) P Vᴴ

/-- **The selected block of the output encoder** is `𝓡_L / 2` (Appendix D.1: "for either field
map `T = 𝓔_L, 𝓡_L`, the implemented unitary has selected block `T/2` in exact arithmetic"). -/
theorem outEncoderBlock_eq (P : ℕ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (hP : P.Prime)
    (hs : s < P) (hLP : L < P) (hM : L * (P - 1) < M) :
    outEncoderBlock (M := M) (L := L) P V = (1 / 2 : ℂ) • gridOutFieldMap P V L := by
  rw [outEncoderBlock, inEncoderBlock_eq (hP := hP) (hs := hs) (hLP := hLP) (hM := hM),
    Matrix.mul_smul, gridOutFieldMap_eq_negPhase]

end Output

/-! ### The normalisation bound (D.4) -/

section Normalisation

/-- A row of a matrix has Euclidean norm at most the operator norm: `∑_a |X_{ia}|² ≤ ‖X‖²`. -/
theorem sum_row_normSq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix m n ℂ) (i : m) : ∑ a, ‖X i a‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  set S : Matrix Unit m ℂ := Matrix.of fun _ j => if j = i then 1 else 0
  have hS : S * Sᴴ = 1 := by
    ext ⟨⟩ ⟨⟩; simp [S, mul_apply]
  have hSX : S * X = rowVec X i := by
    ext ⟨⟩ a; simp [S, rowVec, mul_apply]
  have h1 : ‖rowVec X i‖ ≤ ‖X‖ := by
    rw [← hSX]
    refine (norm_mul_le' _ _).trans ?_
    have : ‖S‖ ≤ 1 := by
      rw [← norm_conjTranspose']; apply norm_le_one_of_isometry; simpa using hS
    nlinarith [norm_nonneg X]
  have h2 : ∑ a, ‖X i a‖ ^ 2 ≤ ‖rowVec X i‖ ^ 2 := by
    rw [← norm_mul_conjTranspose_self']
    set c : ℂ := ((∑ a, ‖X i a‖ ^ 2 : ℝ) : ℂ)
    have e : rowVec X i * (rowVec X i)ᴴ = diagonal fun _ : Unit => c := by
      ext ⟨⟩ ⟨⟩
      simp only [mul_apply, rowVec, conjTranspose_apply, of_apply, diagonal_apply_eq, c]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.mul_conj']
    rw [e, l2_opNorm_diagonal]
    have := norm_le_pi_norm (fun _ : Unit => c) ()
    refine le_trans ?_ this
    simp only [c, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  exact h2.trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)

/-- `∑_{m=0}^{L} m x^{m-1} ≤ 1/(1-x)²` for `0 ≤ x < 1`. -/
theorem sum_mul_pow_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (L : ℕ) :
    ∑ m ∈ Finset.range (L + 1), (m : ℝ) * x ^ (m - 1) ≤ 1 / (1 - x) ^ 2 := by
  have hid : ∀ L : ℕ, (1 - x) ^ 2 * ∑ m ∈ Finset.range (L + 1), (m : ℝ) * x ^ (m - 1) =
      1 - (L + 1) * x ^ L + L * x ^ (L + 1) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  have hpos : 0 < (1 - x) ^ 2 := by nlinarith
  rw [le_div_iff₀ hpos, mul_comm, hid]
  have h1 : 0 ≤ x ^ L * ((L + 1) - L * x) := by
    apply mul_nonneg (pow_nonneg hx0 L); nlinarith
  have h2 : ((L : ℝ) + 1) * x ^ L - L * x ^ (L + 1) = x ^ L * ((L + 1) - L * x) := by ring
  linarith

variable (P : ℕ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)

theorem norm_pathMatrix_le (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) {r : ℝ} (hD : ‖blkD V‖ ≤ r)
    (h : ℕ) (z : Grid M L) : ‖pathMatrix P (blkD V) (blkC V) h z‖ ≤ r ^ h := by
  have hZ := gridPhase_mem_unitaryGroup (s := s) P z
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hD
  rw [pathMatrix, Matrix.mul_assoc, norm_unitary_mul hZ]
  calc ‖(blkD V * gridPhase P z) ^ h * blkC V‖ ≤ ‖(blkD V * gridPhase P z) ^ h‖ * ‖blkC V‖ :=
        norm_mul_le' _ _
    _ ≤ r ^ h * 1 := by
        apply mul_le_mul _ (norm_blkC_le hV) (norm_nonneg _) (pow_nonneg hr0 h)
        exact (norm_pow_le' _ h).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_DZ_le hZ hD) h)
    _ = r ^ h := mul_one _

/-- **Eq. (D.4)**: the selected amplitudes of the column preparation have squared norm at most
`1/(4(1 - r²)²)` (for an eliminated input; a retained input gives `1/4`). -/
theorem prep_norm_sq_le (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) {r : ℝ} (hD : ‖blkD V‖ ≤ r)
    (hr : r < 1) (x : κ ⊕ Fin s) (z : Grid M L) :
    ∑ m : Fin (L + 1), ∑ a : κ,
      ‖(1 / 2 : ℂ) * ((Real.sqrt (hdeg m) : ℝ) : ℂ) * inCol P V m x z a‖ ^ 2 ≤
      1 / (4 * (1 - r ^ 2) ^ 2) := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hD
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hpos : 0 < 1 - r ^ 2 := by linarith
  have hterm : ∀ (m : ℕ) (a : κ), ‖(1 / 2 : ℂ) * ((Real.sqrt (hdeg m) : ℝ) : ℂ) *
      inCol P V m x z a‖ ^ 2 = (hdeg m : ℝ) / 4 * ‖inCol P V m x z a‖ ^ 2 := by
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
            ‖inCol P V ((0 : Fin (L + 1)) : ℕ) (Sum.inl b) z b‖ ^ 2 = 1 / 4 := by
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
    have hrow : ∀ m : ℕ, ∑ a, (hdeg m : ℝ) / 4 * ‖inCol P V m (Sum.inr i) z a‖ ^ 2 ≤
        (m : ℝ) / 4 * (r ^ 2) ^ (m - 1) := by
      intro m
      by_cases hm : m = 0
      · subst hm; simp [inCol]
      · simp only [inCol, hm, ite_false, norm_star, hdeg]
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_row_normSq_le _ i).trans ?_
        rw [← pow_mul, mul_comm 2, pow_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_pathMatrix_le P V hV hD (m - 1) z) 2
    calc ∑ m : Fin (L + 1), ∑ a, (hdeg m : ℝ) / 4 * ‖inCol P V m (Sum.inr i) z a‖ ^ 2
        ≤ ∑ m : Fin (L + 1), (m : ℝ) / 4 * (r ^ 2) ^ ((m : ℕ) - 1) :=
          Finset.sum_le_sum fun m _ => hrow m
      _ = (1 / 4) * ∑ m ∈ Finset.range (L + 1), (m : ℝ) * (r ^ 2) ^ (m - 1) := by
          rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m => (m : ℝ) / 4 * (r ^ 2) ^ (m - 1))]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (1 / 4) * (1 / (1 - r ^ 2) ^ 2) := by
          gcongr; exact sum_mul_pow_le _ (sq_nonneg r) hr2 L
      _ = 1 / (4 * (1 - r ^ 2) ^ 2) := by field_simp

/-- Eq. (D.4) at `r = 1/2`: `‖b_j(z)‖² ≤ 4/9`. -/
theorem prep_norm_sq_le_four_ninths (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) (x : κ ⊕ Fin s) (z : Grid M L) :
    ∑ m : Fin (L + 1), ∑ a : κ,
      ‖(1 / 2 : ℂ) * ((Real.sqrt (hdeg m) : ℝ) : ℂ) * inCol P V m x z a‖ ^ 2 ≤ 4 / 9 := by
  have := prep_norm_sq_le P V hV hD (by norm_num) x z
  norm_num at this ⊢
  linarith

end Normalisation

/-! ### The row states are unit vectors -/

section RowNorm

variable (P : ℕ)

/-- Every row state is a unit vector on the input-index register padded with `L` dummy labels,
for degrees `m ≤ L` (Appendix D.1: "Padding uses dummy labels outside the valid input range"). -/
theorem rowAmp_norm_sq (w : Grid M L) {m : ℕ} (hmL : m ≤ L) (a : κ) :
    ∑ y, ‖rowAmp (s := s) P w m a y‖ ^ 2 = 1 := by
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

end LinearQuerySynthesis
