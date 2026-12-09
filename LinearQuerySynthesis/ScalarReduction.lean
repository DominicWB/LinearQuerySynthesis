/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Precision

/-!
# Appendix G: an exact scalar reduction and Householder facts

The scalar form of the feedback step. For a unitary `V` on `κ ⊕ Unit` with last entry `d₁`,
`|d₁| < 1`, and `z` on the unit circle, put
`t = (1 - |d₁|²)^{1/2}`, `v = C†/t`, `β = (1 - z d₁)/(z - d̄₁)` and `F = A + B z C/(1 - z d₁)`.

* `scalar_factorisation`: `V = (F ⊕ 1) H_v`, where `H_v` fixes the retained vectors orthogonal to
  `v` and acts on `(v, e_last)` as `[[-β d̄₁, β t], [t, d₁]]`.
* `scalar_v_unit`: `v` is a unit vector; `scalar_norm_beta`: `|β| = 1`;
  `one_le_norm_one_sub`: `|1 - z d₁| ≥ 1` when `Re(z d₁) ≤ 0`;
  `exists_small_entry`: a unit vector of dimension `d` has an entry with `|d₁|² ≤ 1/d`.
* `scalar_F_eq_feedback`: `F` is the feedback map of Appendix C with `Z = z`, so it is unitary
  (`scalar_F_mem_unitaryGroup`), and then so is `H_v` (`scalar_Hv_mem_unitaryGroup`).
* `householder_reflection`: `P (I - 2|0⟩⟨0|) P† = I - 2 v v†` for `v = P|0⟩`.
* `sub_inv_conjTranspose_eq` and `norm_sub_inv_conjTranspose_le`: if `R†R = I + E` then
  `R - R^{-†} = R^{-†} E` and `‖R - R^{-†}‖ ≤ ‖R⁻¹‖ ‖E‖`; for upper-triangular `R` the strictly
  upper entries obey `|R_{ij}| ≤ ‖R⁻¹‖ ‖E‖` (`upper_entry_le`).

Stability of Householder reduction:

* `reflection_perturbation`: `‖(I - 2pp†) - (I - 2ww†)‖ ≤ 4‖p - w‖` for unit `p, w`, and
  `list_prod_telescope`: products of contractions telescope, so the joint error is `4 ∑_v e_v`.
* `triangular_inverse_norm`: if `R†R = I + E` with `‖E‖ ≤ 1/2`, then `R` is invertible,
  `‖R⁻¹‖ ≤ √2` and `h = ‖R - R^{-†}‖ ≤ √2 ‖E‖`.
* `norm_le_frobenius`: the operator norm is at most the Frobenius norm.
* `householder_diag_approx`: for upper-triangular `R`, every entry of `R - V₀`,
  `V₀ = diag(R_ii/|R_ii|)`, is at most `h`, and `‖R - V₀‖ ≤ N h`.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace LinearQuerySynthesis

open Matrix

section Unit

theorem unit_matrix_eq_smul (M : Matrix Unit Unit ℂ) : M = M () () • (1 : Matrix Unit Unit ℂ) := by
  ext ⟨⟩ ⟨⟩; simp

theorem norm_entry_unit_le (M : Matrix Unit Unit ℂ) : ‖M () ()‖ ≤ ‖M‖ := by
  conv_rhs => rw [unit_matrix_eq_smul M]
  rw [norm_smul, norm_one, mul_one]

end Unit

/-- The operator norm bounds every entry. -/
theorem norm_apply_le_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℂ) (i : m) (j : n) : ‖M i j‖ ≤ ‖M‖ := by
  let ei : Matrix m Unit ℂ := Matrix.of fun a _ => if a = i then 1 else 0
  let ej : Matrix n Unit ℂ := Matrix.of fun a _ => if a = j then 1 else 0
  have hei : eiᴴ * ei = 1 := by
    ext ⟨⟩ ⟨⟩; simp [ei, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  have hej : ejᴴ * ej = 1 := by
    ext ⟨⟩ ⟨⟩; simp [ej, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  have hentry : (eiᴴ * M * ej) () () = M i j := by
    simp [ei, ej, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  rw [← hentry]
  refine (norm_entry_unit_le _).trans ?_
  calc ‖eiᴴ * M * ej‖ ≤ ‖eiᴴ * M‖ * ‖ej‖ := norm_mul_le' _ _
    _ ≤ ‖eiᴴ‖ * ‖M‖ * 1 := by
        gcongr
        · exact norm_mul_le' _ _
        · exact norm_le_one_of_isometry hej
    _ ≤ 1 * ‖M‖ * 1 := by
        gcongr; rw [norm_conjTranspose']; exact norm_le_one_of_isometry hei
    _ = ‖M‖ := by ring

section Scalar

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The last diagonal entry `d₁`. -/
abbrev lastEntry (V : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ) : ℂ := blkD V () ()

/-- `t = (1 - |d₁|²)^{1/2}`. -/
noncomputable def scalarT (V : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ) : ℝ :=
  Real.sqrt (1 - ‖lastEntry V‖ ^ 2)

/-- `β = (1 - z d₁)/(z - d̄₁)`. -/
noncomputable def scalarBeta (V : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ) (z : ℂ) : ℂ :=
  (1 - z * lastEntry V) / (z - star (lastEntry V))

/-- `v = C†/t`. -/
noncomputable def scalarV (V : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ) : Matrix κ Unit ℂ :=
  ((scalarT V : ℂ)⁻¹) • (blkC V)ᴴ

/-- `F = A + B z C/(1 - z d₁)`. -/
noncomputable def scalarF (V : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ) (z : ℂ) : Matrix κ κ ℂ :=
  blkA V + (z / (1 - z * lastEntry V)) • (blkB V * blkC V)

/-- `H_v`: identity on `v^⊥`, and `[[-β d̄₁, β t], [t, d₁]]` on `(v, e_last)`. -/
noncomputable def scalarH (V : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ) (z : ℂ) :
    Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ :=
  fromBlocks (1 - (1 - (-(scalarBeta V z * star (lastEntry V)))) • (scalarV V * (scalarV V)ᴴ))
    ((scalarBeta V z * scalarT V) • scalarV V) ((scalarT V : ℂ) • (scalarV V)ᴴ)
    ((lastEntry V) • (1 : Matrix Unit Unit ℂ))

variable {V : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ} {z : ℂ}

theorem scalarT_sq_complex (hd : ‖lastEntry V‖ < 1) :
    ((scalarT V : ℂ)) * (scalarT V : ℂ) = 1 - lastEntry V * star (lastEntry V) := by
  have h0 : 0 ≤ 1 - ‖lastEntry V‖ ^ 2 := by nlinarith [norm_nonneg (lastEntry V)]
  have hsq : scalarT V * scalarT V = 1 - ‖lastEntry V‖ ^ 2 := Real.mul_self_sqrt h0
  have : ((scalarT V * scalarT V : ℝ) : ℂ) = 1 - lastEntry V * star (lastEntry V) := by
    rw [hsq, Complex.star_def, Complex.mul_conj']; push_cast; ring
  exact_mod_cast this

theorem scalarT_pos (hd : ‖lastEntry V‖ < 1) : 0 < scalarT V := by
  apply Real.sqrt_pos.2; nlinarith [norm_nonneg (lastEntry V)]

theorem blkD_eq_smul : blkD V = lastEntry V • (1 : Matrix Unit Unit ℂ) :=
  unit_matrix_eq_smul _

/-- `A C† = -d̄₁ B` and `C C† = 1 - |d₁|²` (rows of the unitary `V`). -/
theorem scalar_relations (hV : V ∈ unitaryGroup (κ ⊕ Unit) ℂ) :
    blkA V * (blkC V)ᴴ = (-star (lastEntry V)) • blkB V ∧
    blkC V * (blkC V)ᴴ = (1 - lastEntry V * star (lastEntry V)) • (1 : Matrix Unit Unit ℂ) := by
  obtain ⟨-, h12, -, h22⟩ := mul_conjTranspose_self_blocks hV
  have hDh : (blkD V)ᴴ = star (lastEntry V) • (1 : Matrix Unit Unit ℂ) := by
    rw [blkD_eq_smul, conjTranspose_smul, conjTranspose_one]
  rw [hDh, Matrix.mul_smul, Matrix.mul_one] at h12
  rw [hDh, blkD_eq_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at h22
  constructor
  · rw [neg_smul, eq_neg_iff_add_eq_zero]; exact h12
  · rw [sub_smul, one_smul, eq_sub_iff_add_eq]; exact h22

theorem scalar_F_mul_Ch (hV : V ∈ unitaryGroup (κ ⊕ Unit) ℂ) (h1 : 1 - z * lastEntry V ≠ 0) :
    scalarF V z * (blkC V)ᴴ = ((z - star (lastEntry V)) / (1 - z * lastEntry V)) • blkB V := by
  obtain ⟨hAC, hCC⟩ := scalar_relations hV
  rw [scalarF, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hCC, hAC, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, ← add_smul]
  congr 1
  field_simp
  ring

/-- **Appendix G**: `V = (F ⊕ 1) H_v`. -/
theorem scalar_factorisation (hV : V ∈ unitaryGroup (κ ⊕ Unit) ℂ) (hd : ‖lastEntry V‖ < 1)
    (h1 : 1 - z * lastEntry V ≠ 0) (h2 : z - star (lastEntry V) ≠ 0) :
    V = fromBlocks (scalarF V z) 0 0 1 * scalarH V z := by
  have ht : (scalarT V : ℂ) ≠ 0 := by exact_mod_cast (scalarT_pos hd).ne'
  have htt := scalarT_sq_complex hd
  have htsq : 1 - lastEntry V * star (lastEntry V) ≠ 0 := by
    rw [← htt]; exact mul_ne_zero ht ht
  have hFC := scalar_F_mul_Ch hV h1
  have hstar_t : star (scalarT V : ℂ) = scalarT V := Complex.conj_ofReal _
  -- `v v† = C† C / t²`, `t v† = C`, `β t v = β C†`
  have hvv : scalarV V * (scalarV V)ᴴ =
      ((1 - lastEntry V * star (lastEntry V))⁻¹) • ((blkC V)ᴴ * blkC V) := by
    rw [scalarV, conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, star_inv₀, hstar_t, ← mul_inv, htt]
  have htv : (scalarT V : ℂ) • (scalarV V)ᴴ = blkC V := by
    rw [scalarV, conjTranspose_smul, conjTranspose_conjTranspose, smul_smul, star_inv₀, hstar_t,
      mul_inv_cancel₀ ht, one_smul]
  have hbv : (scalarBeta V z * scalarT V) • scalarV V = scalarBeta V z • (blkC V)ᴴ := by
    rw [scalarV, smul_smul, mul_assoc, mul_inv_cancel₀ ht, mul_one]
  rw [scalarH, fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero, Matrix.one_mul, zero_add]
  conv_lhs => rw [eq_fromBlocks V]
  rw [← blkD_eq_smul, htv, hbv, hvv]
  congr 1
  · -- `A = F (I - (1 + β d̄₁) v v†)`
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, hFC,
      Matrix.smul_mul, smul_smul, smul_smul, scalarF, add_sub_assoc, ← sub_smul]
    have : z / (1 - z * lastEntry V) - (1 - -(scalarBeta V z * star (lastEntry V))) *
        (1 - lastEntry V * star (lastEntry V))⁻¹ * ((z - star (lastEntry V)) /
          (1 - z * lastEntry V)) = 0 := by
      rw [scalarBeta]; field_simp; ring
    rw [this, zero_smul, add_zero]
  · -- `B = F (β t v)`
    rw [Matrix.mul_smul, hFC, smul_smul, scalarBeta]
    have : (1 - z * lastEntry V) / (z - star (lastEntry V)) *
        ((z - star (lastEntry V)) / (1 - z * lastEntry V)) = 1 := by field_simp
    rw [this, one_smul]

/-- `v` is a unit vector. -/
theorem scalar_v_unit (hV : V ∈ unitaryGroup (κ ⊕ Unit) ℂ) (hd : ‖lastEntry V‖ < 1) :
    (scalarV V)ᴴ * scalarV V = 1 := by
  have ht : (scalarT V : ℂ) ≠ 0 := by exact_mod_cast (scalarT_pos hd).ne'
  have htt := scalarT_sq_complex hd
  have htsq : 1 - lastEntry V * star (lastEntry V) ≠ 0 := by
    rw [← htt]; exact mul_ne_zero ht ht
  have hstar_t : star (scalarT V : ℂ) = scalarT V := Complex.conj_ofReal _
  obtain ⟨-, hCC⟩ := scalar_relations hV
  rw [scalarV, conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hCC, smul_smul, star_inv₀, hstar_t, ← mul_inv, htt, inv_mul_cancel₀ htsq,
    one_smul]

/-- `|1 - z d₁| = |z - d̄₁|` for `|z| = 1`. -/
theorem norm_one_sub_eq (hz : ‖z‖ = 1) (d : ℂ) : ‖z - star d‖ = ‖1 - z * d‖ := by
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hz]; norm_num
  have : z - star d = z * star (1 - z * d) := by
    rw [star_sub, star_one, star_mul', mul_sub, mul_one, ← mul_assoc, hzz, one_mul]
  rw [this, norm_mul, hz, one_mul, norm_star]

/-- `|β| = 1`. -/
theorem scalar_norm_beta (hz : ‖z‖ = 1) (h2 : z - star (lastEntry V) ≠ 0) :
    ‖scalarBeta V z‖ = 1 := by
  rw [scalarBeta, norm_div, norm_one_sub_eq hz, div_self]
  rwa [← norm_one_sub_eq hz, norm_ne_zero_iff]

/-- "The denominator `|1 - z d₁|` is at least one." -/
theorem one_le_norm_one_sub {w : ℂ} (hw : w.re ≤ 0) : 1 ≤ ‖1 - w‖ := by
  have := Complex.re_le_norm (1 - w)
  simp only [Complex.sub_re, Complex.one_re] at this
  linarith

/-- A unit vector in dimension `d` has an entry with `|u_i|² ≤ 1/d`. -/
theorem exists_small_entry {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℂ)
    (hu : ∑ i, ‖u i‖ ^ 2 = 1) : ∃ i, ‖u i‖ ^ 2 ≤ 1 / Fintype.card ι := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty
    (f := fun i => ‖u i‖ ^ 2) (g := fun _ => 1 / (Fintype.card ι : ℝ)) (by
      rw [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hc.ne'])
  exact ⟨i, hi⟩

/-- `F` is the feedback map `F(z)` of Appendix C. -/
theorem scalar_F_eq_feedback (h1 : 1 - z * lastEntry V ≠ 0) :
    scalarF V z = feedback V (z • (1 : Matrix Unit Unit ℂ)) := by
  have hm : 1 - blkD V * (z • (1 : Matrix Unit Unit ℂ)) =
      (1 - z * lastEntry V) • (1 : Matrix Unit Unit ℂ) := by
    rw [blkD_eq_smul]; ext ⟨⟩ ⟨⟩; simp [mul_comm]
  have hinv : (1 - blkD V * (z • (1 : Matrix Unit Unit ℂ)))⁻¹ =
      (1 - z * lastEntry V)⁻¹ • (1 : Matrix Unit Unit ℂ) := by
    rw [hm]
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ h1, one_smul]
  rw [scalarF, feedback, hinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_comm]

theorem scalar_F_mem_unitaryGroup (hV : V ∈ unitaryGroup (κ ⊕ Unit) ℂ) (hz : ‖z‖ = 1)
    (hd : ‖lastEntry V‖ < 1) (h1 : 1 - z * lastEntry V ≠ 0) :
    scalarF V z ∈ unitaryGroup κ ℂ := by
  rw [scalar_F_eq_feedback h1]
  have hZ : z • (1 : Matrix Unit Unit ℂ) ∈ unitaryGroup Unit ℂ := by
    rw [mem_unitaryGroup_iff]
    rw [star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.star_def, Complex.mul_conj', hz]
    norm_num
  have hD : ‖blkD V‖ ≤ ‖lastEntry V‖ := by
    rw [blkD_eq_smul, norm_smul, norm_one, mul_one]
  exact feedback_mem_unitaryGroup hV hZ hD hd

/-- `H_v` is unitary, being `(F ⊕ 1)† V`. -/
theorem scalar_Hv_mem_unitaryGroup (hV : V ∈ unitaryGroup (κ ⊕ Unit) ℂ) (hz : ‖z‖ = 1)
    (hd : ‖lastEntry V‖ < 1) (h1 : 1 - z * lastEntry V ≠ 0) (h2 : z - star (lastEntry V) ≠ 0) :
    scalarH V z ∈ unitaryGroup (κ ⊕ Unit) ℂ := by
  have hF := scalar_F_mem_unitaryGroup hV hz hd h1
  set G : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ := fromBlocks (scalarF V z) 0 0 1
  have hG : G ∈ unitaryGroup (κ ⊕ Unit) ℂ := by
    have hFF : (scalarF V z)ᴴ * scalarF V z = 1 := by
      simpa [star_eq_conjTranspose] using hF.1
    have hFF' : scalarF V z * (scalarF V z)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using hF.2
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    simp only [G, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
      conjTranspose_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
      hFF', fromBlocks_one]
  have hH : scalarH V z = star G * V := by
    have hfac : V = G * scalarH V z := scalar_factorisation hV hd h1 h2
    calc scalarH V z = (star G * G) * scalarH V z := by
          rw [show star G * G = 1 from (mem_unitaryGroup_iff'.1 hG), Matrix.one_mul]
      _ = star G * (G * scalarH V z) := by rw [Matrix.mul_assoc]
      _ = star G * V := by rw [← hfac]
  rw [hH]
  exact Submonoid.mul_mem _ (Unitary.star_mem hG) hV

end Scalar

section Householder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The reflection about a prepared vector: `P (I - 2|0⟩⟨0|) P† = I - 2 v v†` with `v = P|0⟩`. -/
theorem householder_reflection {P : Matrix n n ℂ} (hP : P ∈ unitaryGroup n ℂ)
    (e₀ : Matrix n Unit ℂ) :
    P * (1 - (2 : ℂ) • (e₀ * e₀ᴴ)) * Pᴴ = 1 - (2 : ℂ) • ((P * e₀) * (P * e₀)ᴴ) := by
  have hPP : P * Pᴴ = 1 := by simpa [star_eq_conjTranspose] using hP.2
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPP, Matrix.mul_smul, Matrix.smul_mul,
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- If `R†R = I + E`, then `R - R^{-†} = R^{-†} E`. -/
theorem sub_inv_conjTranspose_eq {R : Matrix n n ℂ} (hR : IsUnit R.det) :
    R - (R⁻¹)ᴴ = (R⁻¹)ᴴ * (Rᴴ * R - 1) := by
  have h : (R⁻¹)ᴴ * Rᴴ = 1 := by
    rw [← conjTranspose_mul, Matrix.mul_nonsing_inv _ hR, conjTranspose_one]
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_one]

/-- `‖R - R^{-†}‖ ≤ ‖R⁻¹‖ ‖E‖`. -/
theorem norm_sub_inv_conjTranspose_le {R : Matrix n n ℂ} (hR : IsUnit R.det) :
    ‖R - (R⁻¹)ᴴ‖ ≤ ‖R⁻¹‖ * ‖Rᴴ * R - 1‖ := by
  rw [sub_inv_conjTranspose_eq hR, ← norm_conjTranspose' R⁻¹]
  exact norm_mul_le' _ _

/-- For upper-triangular invertible `R`, the strictly upper entries are individually at most
`‖R⁻¹‖ ‖E‖`, because `R^{-†}` is lower triangular. -/
theorem upper_entry_le {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ} (hR : IsUnit R.det)
    (hup : R.BlockTriangular id) {i j : Fin N} (hij : i < j) :
    ‖R i j‖ ≤ ‖R⁻¹‖ * ‖Rᴴ * R - 1‖ := by
  have := R.invertibleOfIsUnitDet hR
  have hinv : (R⁻¹).BlockTriangular id := blockTriangular_inv_of_blockTriangular hup
  have hz : (R⁻¹)ᴴ i j = 0 := by
    rw [conjTranspose_apply, hinv hij, star_zero]
  have : R i j = (R - (R⁻¹)ᴴ) i j := by rw [Matrix.sub_apply, hz, sub_zero]
  rw [this]
  exact (norm_apply_le_norm _ i j).trans (norm_sub_inv_conjTranspose_le hR)

section Revision

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- two reflections about nearby unit vectors differ by at most `4e`. -/
theorem reflection_perturbation {p w : Matrix X Unit ℂ} (hp : pᴴ * p = 1) (hw : wᴴ * w = 1) :
    ‖(1 - (2 : ℂ) • (p * pᴴ)) - (1 - (2 : ℂ) • (w * wᴴ))‖ ≤ 4 * ‖p - w‖ := by
  have hp1 : ‖p‖ ≤ 1 := norm_le_one_of_isometry hp
  have hw1 : ‖w‖ ≤ 1 := norm_le_one_of_isometry hw
  have e : (1 - (2 : ℂ) • (p * pᴴ)) - (1 - (2 : ℂ) • (w * wᴴ)) =
      (2 : ℂ) • (w * (w - p)ᴴ + (w - p) * pᴴ) := by
    simp only [conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, smul_add, smul_sub]; abel
  rw [e, norm_smul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have h1 : ‖w * (w - p)ᴴ‖ ≤ ‖p - w‖ := by
    refine (norm_mul_le' _ _).trans ?_
    rw [norm_conjTranspose', norm_sub_rev]; nlinarith [norm_nonneg (p - w)]
  have h3 : ‖(w - p) * pᴴ‖ ≤ ‖p - w‖ := by
    refine (norm_mul_le' _ _).trans ?_
    rw [norm_conjTranspose', norm_sub_rev]; nlinarith [norm_nonneg (p - w)]
  have := norm_add_le (w * (w - p)ᴴ) ((w - p) * pᴴ)
  linarith

/-- Products of contractions telescope: `‖∏ A'_i - ∏ A_i‖ ≤ ∑ ‖A'_i - A_i‖`. -/
theorem list_prod_telescope (A A' : ℕ → Matrix X X ℂ) (hA : ∀ i, ‖A i‖ ≤ 1)
    (hA' : ∀ i, ‖A' i‖ ≤ 1) (L : ℕ) :
    ‖((List.range L).map A').prod - ((List.range L).map A).prod‖ ≤
      ∑ i ∈ Finset.range L, ‖A' i - A i‖ := by
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Finset.sum_range_succ]
    have hP' : ‖((List.range L).map A').prod‖ ≤ 1 := norm_list_prod_le_one A' hA' L
    have e : ((List.range L).map A').prod * A' L - ((List.range L).map A).prod * A L =
        ((List.range L).map A').prod * (A' L - A L) +
          (((List.range L).map A').prod - ((List.range L).map A).prod) * A L := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e]
    calc ‖((List.range L).map A').prod * (A' L - A L) +
          (((List.range L).map A').prod - ((List.range L).map A).prod) * A L‖
        ≤ ‖((List.range L).map A').prod‖ * ‖A' L - A L‖ +
            ‖((List.range L).map A').prod - ((List.range L).map A).prod‖ * ‖A L‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le' _ _) (norm_mul_le' _ _))
      _ ≤ 1 * ‖A' L - A L‖ + (∑ i ∈ Finset.range L, ‖A' i - A i‖) * 1 := by
          gcongr
          exact hA L
      _ = _ := by ring

/-- if `R†R = I + E` with `‖E‖ ≤ 1/2`, then `R` is invertible, `‖R⁻¹‖ ≤ √2` and
`h = ‖R - R^{-†}‖ ≤ √2 ‖E‖`. -/
theorem triangular_inverse_norm {R : Matrix X X ℂ} (hE : ‖Rᴴ * R - 1‖ ≤ 1 / 2) :
    IsUnit R.det ∧ ‖R⁻¹‖ ≤ Real.sqrt 2 ∧ ‖R - (R⁻¹)ᴴ‖ ≤ Real.sqrt 2 * ‖Rᴴ * R - 1‖ := by
  set E := Rᴴ * R - 1
  have hE1 : ‖-E‖ < 1 := by rw [norm_neg]; linarith
  have hRR : Rᴴ * R = 1 - -E := by simp [E]
  have hdet : IsUnit (Rᴴ * R).det := by rw [hRR]; exact isUnit_det_one_sub hE1
  have hR : IsUnit R.det := by
    rw [Matrix.det_mul] at hdet
    exact isUnit_of_mul_isUnit_right hdet
  have hinvsq : ‖R⁻¹‖ ^ 2 ≤ 2 := by
    rw [← norm_mul_conjTranspose_self', conjTranspose_nonsing_inv, ← Matrix.mul_inv_rev, hRR]
    refine (norm_inv_one_sub_le hE1).trans ?_
    rw [norm_neg, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinv : ‖R⁻¹‖ ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le hinvsq
  refine ⟨hR, hinv, ?_⟩
  exact (norm_sub_inv_conjTranspose_le hR).trans
    (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))

end Revision

/-- The operator norm is at most the Frobenius norm. -/
theorem norm_le_frobenius {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) : ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  rw [EuclideanSpace.norm_eq x, ← Real.sqrt_mul (by positivity)]
  have happ : ((toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A) x = WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) := rfl
  rw [happ, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)) i = ∑ j, A i j * x j := rfl
  rw [hi]
  calc ‖∑ j, A i j * x j‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖x j‖) ^ 2 := by
        gcongr
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- If every entry of an `N × N` matrix has modulus at most `h`, its norm is at most `N h`. -/
theorem norm_le_card_mul_of_entry_le {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} {h : ℝ} (hh : 0 ≤ h)
    (hM : ∀ i j, ‖M i j‖ ≤ h) : ‖M‖ ≤ N * h := by
  refine (norm_le_frobenius M).trans ?_
  have : ∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ ((N : ℝ) * h) ^ 2 := by
    calc ∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ ∑ _i : Fin N, ∑ _j : Fin N, h ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2
      _ = ((N : ℝ) * h) ^ 2 := by simp [Finset.card_univ]; ring
  calc Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2) ≤ Real.sqrt (((N : ℝ) * h) ^ 2) := Real.sqrt_le_sqrt this
    _ = N * h := Real.sqrt_sq (by positivity)

/-- `|t - 1| ≤ |t - 1/t|` for `t > 0`. -/
theorem abs_sub_one_le {t : ℝ} (ht : 0 < t) : |t - 1| ≤ |t - 1 / t| := by
  have e : t - 1 / t = (t - 1) * ((t + 1) / t) := by field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < (t + 1) / t)]
  have : 1 ≤ (t + 1) / t := by rw [le_div_iff₀ ht]; linarith
  nlinarith [abs_nonneg (t - 1)]

/-- for upper-triangular invertible `R` with `h = ‖R - R^{-†}‖`, every entry of
`R - V₀` with `V₀ = diag(R_ii/|R_ii|)` is at most `h`, and `‖R - V₀‖ ≤ N h`. -/
theorem householder_diag_approx {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ} (hR : IsUnit R.det)
    (hup : R.BlockTriangular id) :
    (∀ i j, ‖(R - diagonal fun i => R i i / (‖R i i‖ : ℂ)) i j‖ ≤ ‖R - (R⁻¹)ᴴ‖) ∧
      ‖R - diagonal fun i => R i i / (‖R i i‖ : ℂ)‖ ≤ N * ‖R - (R⁻¹)ᴴ‖ := by
  set h := ‖R - (R⁻¹)ᴴ‖
  have := R.invertibleOfIsUnitDet hR
  have hinv : (R⁻¹).BlockTriangular id := blockTriangular_inv_of_blockTriangular hup
  -- diagonal of the inverse
  have hdiag : ∀ i, (R⁻¹) i i * R i i = 1 := by
    intro i
    have h1 : (R⁻¹ * R) i i = 1 := by rw [Matrix.nonsing_inv_mul _ hR, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
    · exact h1
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · rw [hinv hlt, zero_mul]
      · rw [hup hgt, mul_zero]
    · simp
  have hne : ∀ i, R i i ≠ 0 := fun i h0 => by have := hdiag i; rw [h0, mul_zero] at this; simp at this
  have hentry : ∀ i j, ‖(R - (R⁻¹)ᴴ) i j‖ ≤ h := fun i j => norm_apply_le_norm _ i j
  have hent : ∀ i j, ‖(R - diagonal fun i => R i i / (‖R i i‖ : ℂ)) i j‖ ≤ h := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · -- strictly upper: the entry of `R - R^{-†}`
      have hz : (R⁻¹)ᴴ i j = 0 := by rw [conjTranspose_apply, hinv hij, star_zero]
      have : (R - diagonal fun i => R i i / (‖R i i‖ : ℂ)) i j = (R - (R⁻¹)ᴴ) i j := by
        rw [Matrix.sub_apply, Matrix.sub_apply, diagonal_apply_ne _ hij.ne, hz]
      rw [this]; exact hentry i j
    · -- diagonal: `|t - 1| ≤ |t - 1/t| ≤ h`
      set z := R i i
      have hz : z ≠ 0 := hne i
      set t := ‖z‖
      have ht : 0 < t := norm_pos_iff.2 hz
      have hinvii : (R⁻¹) i i = z⁻¹ := eq_inv_of_mul_eq_one_left (hdiag i)
      have hconj : ((R⁻¹)ᴴ) i i = (star z)⁻¹ := by rw [conjTranspose_apply, hinvii, star_inv₀]
      have hzz : z * star z = (t : ℂ) ^ 2 := by rw [Complex.star_def, Complex.mul_conj']
      have hstar : star z ≠ 0 := star_ne_zero.2 hz
      have h1 : ‖(R - (R⁻¹)ᴴ) i i‖ = |t - 1 / t| := by
        rw [Matrix.sub_apply, hconj]
        have : z - (star z)⁻¹ = z * ((1 : ℂ) - 1 / (t : ℂ) ^ 2) := by
          rw [← hzz]; field_simp
        rw [this, norm_mul]
        change t * _ = _
        have h2 : (1 : ℂ) - 1 / (t : ℂ) ^ 2 = ((1 - 1 / t ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [h2, Complex.norm_real, Real.norm_eq_abs]
        rw [show t * |1 - 1 / t ^ 2| = |t * (1 - 1 / t ^ 2)| by rw [abs_mul, abs_of_pos ht]]
        have e1 : t * (1 - 1 / t ^ 2) = t - 1 / t := by field_simp
        rw [e1]
      have h3 : ‖(R - diagonal fun i => R i i / (‖R i i‖ : ℂ)) i i‖ = |t - 1| := by
        rw [Matrix.sub_apply, diagonal_apply_eq]
        have : z - z / (t : ℂ) = z * ((1 - 1 / t : ℝ) : ℂ) := by push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        change t * _ = _
        rw [show t * |1 - 1 / t| = |t * (1 - 1 / t)| by rw [abs_mul, abs_of_pos ht]]
        have e1 : t * (1 - 1 / t) = t - 1 := by field_simp
        rw [e1]
      rw [h3]
      calc |t - 1| ≤ |t - 1 / t| := abs_sub_one_le ht
        _ = ‖(R - (R⁻¹)ᴴ) i i‖ := h1.symm
        _ ≤ h := hentry i i
    · -- strictly lower: zero
      have : (R - diagonal fun i => R i i / (‖R i i‖ : ℂ)) i j = 0 := by
        simp [Matrix.sub_apply, diagonal_apply_ne _ hji.ne', hup hji]
      rw [this, norm_zero]; exact norm_nonneg _
  exact ⟨hent, norm_le_card_mul_of_entry_le (norm_nonneg _) hent⟩

end Householder

end LinearQuerySynthesis
