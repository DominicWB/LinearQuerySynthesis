/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Basic

/-!
# Feedback through the eliminated coordinates (Appendix C)

After the row permutation of Appendix B the current unitary is
`V = [[A, B], [C, D]]` on `ℓ₂(κ) ⊕ ℓ₂(σ)`, retained coordinates `κ` first and eliminated
coordinates `σ` last, with `‖D‖ ≤ r < 1` (eq. (C.1)). For a unitary `Z` on `ℓ₂(σ)` the
feedback is `F(Z) = A + B Z (I - D Z)⁻¹ C` (eq. (C.2)).

Main results:
* `feedback_mem_unitaryGroup`: `F(Z)` is unitary (Appendix C, "every `F(Z)` is a
  `k`-dimensional unitary"). The manuscript uses a diagonal unitary `Z`; the proof only needs `Z`
  unitary.
* `colligation_mul_exactInputField`: `V E_∞(Z) = R_∞(Z) F(Z)` (proof of Lemma C.1, "pointwise
  identity"), and its adjoint form `feedback_mul_exactInputField_conjTranspose`:
  `F(Z) E_∞(Z)† = R_∞(Z)† V`.
* `norm_exactInputField_sub_le`, `norm_exactOutputField_sub_le`: the truncated fields `E_t`, `R_t` of
  eq. (C.9)–(C.10) differ from the infinite fields by `Z (DZ)^t (I - DZ)⁻¹ C`, resp.
  `(Z†D†)^t (I - Z†D†)⁻¹ Z†B†`, hence by at most `r^t/(1-r)` in norm.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

open Matrix

/-! ### Neumann-series facts for `I - X` with `‖X‖ < 1` -/

section Neumann

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem norm_pow_le' (X : Matrix σ σ ℂ) (t : ℕ) : ‖X ^ t‖ ≤ ‖X‖ ^ t := by
  induction t with
  | zero => simpa using norm_one_le'
  | succ t ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem isUnit_one_sub_of_norm_lt_one {X : Matrix σ σ ℂ} (h : ‖X‖ < 1) : IsUnit (1 - X) :=
  (Units.oneSub X h).isUnit

theorem isUnit_det_one_sub {X : Matrix σ σ ℂ} (h : ‖X‖ < 1) : IsUnit (1 - X).det :=
  (isUnit_iff_isUnit_det _).1 (isUnit_one_sub_of_norm_lt_one h)

theorem one_sub_mul_inv {X : Matrix σ σ ℂ} (h : ‖X‖ < 1) : (1 - X) * (1 - X)⁻¹ = 1 :=
  mul_nonsing_inv _ (isUnit_det_one_sub h)

theorem inv_mul_one_sub {X : Matrix σ σ ℂ} (h : ‖X‖ < 1) : (1 - X)⁻¹ * (1 - X) = 1 :=
  nonsing_inv_mul _ (isUnit_det_one_sub h)

/-- `(I - X)⁻¹ = I + X (I - X)⁻¹`. -/
theorem inv_one_sub_eq {X : Matrix σ σ ℂ} (h : ‖X‖ < 1) :
    (1 - X)⁻¹ = 1 + X * (1 - X)⁻¹ := by
  have h1 := one_sub_mul_inv h
  rw [Matrix.sub_mul, Matrix.one_mul] at h1
  exact eq_add_of_sub_eq h1

/-- `‖(I - X)⁻¹‖ ≤ (1 - ‖X‖)⁻¹`. -/
theorem norm_inv_one_sub_le {X : Matrix σ σ ℂ} (h : ‖X‖ < 1) :
    ‖(1 - X)⁻¹‖ ≤ (1 - ‖X‖)⁻¹ := by
  set Y := (1 - X)⁻¹
  have hY : ‖Y‖ ≤ 1 + ‖X‖ * ‖Y‖ := by
    calc ‖Y‖ = ‖1 + X * Y‖ := by rw [← inv_one_sub_eq h]
      _ ≤ ‖(1 : Matrix σ σ ℂ)‖ + ‖X * Y‖ := norm_add_le _ _
      _ ≤ 1 + ‖X‖ * ‖Y‖ := add_le_add norm_one_le' (norm_mul_le' _ _)
  have hpos : 0 < 1 - ‖X‖ := by linarith
  rw [← one_div, le_div_iff₀ hpos]
  nlinarith

/-- The finite geometric identity `(I - X)⁻¹ = ∑_{h<t} X^h + X^t (I - X)⁻¹`. -/
theorem inv_one_sub_eq_geom_add {X : Matrix σ σ ℂ} (h : ‖X‖ < 1) (t : ℕ) :
    (1 - X)⁻¹ = ∑ i ∈ Finset.range t, X ^ i + X ^ t * (1 - X)⁻¹ := by
  induction t with
  | zero => simp
  | succ t ih =>
    have key : X ^ t * (1 - X)⁻¹ = X ^ t + X ^ (t + 1) * (1 - X)⁻¹ := by
      conv_lhs => rw [inv_one_sub_eq h]
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← pow_succ]
    rw [Finset.sum_range_succ, add_assoc, ← key]
    exact ih

end Neumann

/-! ### The colligation and its blocks -/

section Colligation

variable {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ]

/-- The block `A : ℓ₂(κ) → ℓ₂(κ)` of `V` (eq. (C.1)). -/
abbrev blkA (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) : Matrix κ κ ℂ := V.toBlocks₁₁
/-- The block `B : ℓ₂(σ) → ℓ₂(κ)` of `V`. -/
abbrev blkB (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) : Matrix κ σ ℂ := V.toBlocks₁₂
/-- The block `C : ℓ₂(κ) → ℓ₂(σ)` of `V`. -/
abbrev blkC (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) : Matrix σ κ ℂ := V.toBlocks₂₁
/-- The block `D : ℓ₂(σ) → ℓ₂(σ)` of `V`. -/
abbrev blkD (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) : Matrix σ σ ℂ := V.toBlocks₂₂

variable {V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ}

theorem eq_fromBlocks (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) :
    V = fromBlocks (blkA V) (blkB V) (blkC V) (blkD V) :=
  (fromBlocks_toBlocks V).symm

theorem conjTranspose_mul_self_blocks (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ) :
    (blkA V)ᴴ * blkA V + (blkC V)ᴴ * blkC V = 1 ∧
    (blkA V)ᴴ * blkB V + (blkC V)ᴴ * blkD V = 0 ∧
    (blkB V)ᴴ * blkA V + (blkD V)ᴴ * blkC V = 0 ∧
    (blkB V)ᴴ * blkB V + (blkD V)ᴴ * blkD V = 1 := by
  have h : Vᴴ * V = 1 := by simpa [star_eq_conjTranspose] using hV.1
  rw [eq_fromBlocks V, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one] at h
  simp only [fromBlocks_inj] at h
  exact h

theorem mul_conjTranspose_self_blocks (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ) :
    blkA V * (blkA V)ᴴ + blkB V * (blkB V)ᴴ = 1 ∧
    blkA V * (blkC V)ᴴ + blkB V * (blkD V)ᴴ = 0 ∧
    blkC V * (blkA V)ᴴ + blkD V * (blkB V)ᴴ = 0 ∧
    blkC V * (blkC V)ᴴ + blkD V * (blkD V)ᴴ = 1 := by
  have h : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using hV.2
  rw [eq_fromBlocks V, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one] at h
  simp only [fromBlocks_inj] at h
  exact h

theorem norm_blkB_le (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ) : ‖blkB V‖ ≤ 1 := by
  rw [norm_le_iff_conjTranspose_mul_self_le _ zero_le_one, one_pow, one_smul]
  have h := (conjTranspose_mul_self_blocks hV).2.2.2
  rw [← h]
  exact le_add_of_nonneg_right (conjTranspose_mul_self_nonneg _)

theorem norm_blkC_le (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ) : ‖blkC V‖ ≤ 1 := by
  rw [norm_le_iff_conjTranspose_mul_self_le _ zero_le_one, one_pow, one_smul]
  have h := (conjTranspose_mul_self_blocks hV).1
  rw [← h]
  exact le_add_of_nonneg_left (conjTranspose_mul_self_nonneg _)

/-- The conjugate transpose of `V` is unitary and has the blocks `A†, C†, B†, D†`. -/
theorem conjTranspose_mem_unitaryGroup (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ) :
    Vᴴ ∈ unitaryGroup (κ ⊕ σ) ℂ := by
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV

theorem blkA_conjTranspose : blkA Vᴴ = (blkA V)ᴴ := by
  ext i j; simp [blkA, toBlocks₁₁]
theorem blkB_conjTranspose : blkB Vᴴ = (blkC V)ᴴ := by
  ext i j; simp [blkB, blkC, toBlocks₁₂, toBlocks₂₁]
theorem blkC_conjTranspose : blkC Vᴴ = (blkB V)ᴴ := by
  ext i j; simp [blkB, blkC, toBlocks₁₂, toBlocks₂₁]
theorem blkD_conjTranspose : blkD Vᴴ = (blkD V)ᴴ := by
  ext i j; simp [blkD, toBlocks₂₂]

end Colligation

/-! ### Feedback, infinite and truncated fields -/

section Fields

variable {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ]

/-- The feedback `F(Z) = A + B Z (I - D Z)⁻¹ C` (eq. (C.2)). -/
noncomputable def feedback (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) (Z : Matrix σ σ ℂ) : Matrix κ κ ℂ :=
  blkA V + blkB V * Z * (1 - blkD V * Z)⁻¹ * blkC V

/-- The infinite input field `E_∞(Z) = (I_k ; Z (I - DZ)⁻¹ C)` (proof of Lemma C.1). -/
noncomputable def exactInputField (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) (Z : Matrix σ σ ℂ) :
    Matrix (κ ⊕ σ) κ ℂ :=
  fromRows 1 (Z * ((1 - blkD V * Z)⁻¹ * blkC V))

/-- The infinite output field `R_∞(Z) = (I_k ; (I - Z†D†)⁻¹ Z† B†)` (proof of Lemma C.1). -/
noncomputable def exactOutputField (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) (Z : Matrix σ σ ℂ) :
    Matrix (κ ⊕ σ) κ ℂ :=
  fromRows 1 ((1 - Zᴴ * (blkD V)ᴴ)⁻¹ * (Zᴴ * (blkB V)ᴴ))

/-- The truncated input field `E_t(Z) = (I_k ; ∑_{m=1}^t Z (DZ)^{m-1} C)` (eq. (C.9)). -/
noncomputable def inputField (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) (t : ℕ) (Z : Matrix σ σ ℂ) :
    Matrix (κ ⊕ σ) κ ℂ :=
  fromRows 1 (∑ h ∈ Finset.range t, Z * (blkD V * Z) ^ h * blkC V)

/-- The truncated output field `R_t(Z) = (I_k ; ∑_{m=1}^t (Z†D†)^{m-1} Z† B†)` (eq. (C.10)). -/
noncomputable def outputField (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) (t : ℕ) (Z : Matrix σ σ ℂ) :
    Matrix (κ ⊕ σ) κ ℂ :=
  fromRows 1 (∑ h ∈ Finset.range t, (Zᴴ * (blkD V)ᴴ) ^ h * (Zᴴ * (blkB V)ᴴ))

variable {V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ} {Z : Matrix σ σ ℂ} {r : ℝ}

theorem norm_DZ_le (hZ : Z ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) : ‖blkD V * Z‖ ≤ r := by
  rw [norm_mul_unitary hZ]; exact hD

theorem norm_ZD_conj_le (hZ : Z ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) :
    ‖Zᴴ * (blkD V)ᴴ‖ ≤ r := by
  rw [← conjTranspose_mul, norm_conjTranspose']; exact norm_DZ_le hZ hD

theorem fromRows_conjTranspose_mul_fromRows {m₁ m₂ n n' : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ n ℂ) (B : Matrix m₂ n ℂ) (A' : Matrix m₁ n' ℂ) (B' : Matrix m₂ n' ℂ) :
    (fromRows A B)ᴴ * fromRows A' B' = Aᴴ * A' + Bᴴ * B' := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

theorem fromBlocks_mul_fromRows' {n : Type*} (A : Matrix κ κ ℂ) (B : Matrix κ σ ℂ)
    (C : Matrix σ κ ℂ) (D : Matrix σ σ ℂ) (P : Matrix κ n ℂ) (Q : Matrix σ n ℂ) :
    fromBlocks A B C D * fromRows P Q = fromRows (A * P + B * Q) (C * P + D * Q) :=
  fromBlocks_mul_fromRows P Q A B C D

/-- The vector `v = (I - DZ)⁻¹ C u` solves `v = C u + D Z v` (eq. (C.2)). -/
theorem feedback_solve (hZ : Z ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) (hr : r < 1) :
    blkC V + blkD V * Z * ((1 - blkD V * Z)⁻¹ * blkC V) = (1 - blkD V * Z)⁻¹ * blkC V := by
  have h := inv_one_sub_eq (lt_of_le_of_lt (norm_DZ_le hZ hD) hr)
  conv_rhs => rw [h, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- The forward equation `V (u, Z v) = (F(Z) u, v)` in matrix form: `V E_∞(Z) = (F(Z) ; X)` with
`X = (I - DZ)⁻¹ C` (Appendix C). -/
theorem colligation_mul_exactInputField' (hZ : Z ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r)
    (hr : r < 1) :
    V * exactInputField V Z = fromRows (feedback V Z) ((1 - blkD V * Z)⁻¹ * blkC V) := by
  nth_rewrite 1 [eq_fromBlocks V]
  rw [exactInputField, fromBlocks_mul_fromRows', Matrix.mul_one, Matrix.mul_one,
    ← Matrix.mul_assoc (blkD V), feedback_solve hZ hD hr]
  congr 1
  simp only [feedback, Matrix.mul_assoc]

/-- `F(Z)` is unitary (Appendix C: "Thus every `F(Z)` is a `k`-dimensional unitary"). -/
theorem feedback_mem_unitaryGroup (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hZ : Z ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) (hr : r < 1) :
    feedback V Z ∈ unitaryGroup κ ℂ := by
  set X := (1 - blkD V * Z)⁻¹ * blkC V
  have hVV : Vᴴ * V = 1 := by simpa [star_eq_conjTranspose] using hV.1
  have hZZ : Zᴴ * Z = 1 := by simpa [star_eq_conjTranspose] using hZ.1
  have h1 : (V * exactInputField V Z)ᴴ * (V * exactInputField V Z) = 1 + Xᴴ * X := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVV, Matrix.one_mul,
      exactInputField, fromRows_conjTranspose_mul_fromRows, conjTranspose_one, Matrix.mul_one,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, hZZ, Matrix.one_mul]
  rw [colligation_mul_exactInputField' hZ hD hr, fromRows_conjTranspose_mul_fromRows] at h1
  have h2 : (feedback V Z)ᴴ * feedback V Z = 1 := add_right_cancel h1
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact h2

/-- The pointwise intertwining `V E_∞(Z) = R_∞(Z) F(Z)` (proof of Lemma C.1). -/
theorem colligation_mul_exactInputField (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hZ : Z ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) (hr : r < 1) :
    V * exactInputField V Z = exactOutputField V Z * feedback V Z := by
  set X := (1 - blkD V * Z)⁻¹ * blkC V with hXdef
  have hVV : Vᴴ * V = 1 := by simpa [star_eq_conjTranspose] using hV.1
  have hZZ : Z * Zᴴ = 1 := by simpa [star_eq_conjTranspose] using hZ.2
  have hfwd := colligation_mul_exactInputField' hZ hD hr
  -- Applying `V†` back: `B† F + D† X = Z X`.
  have hback : Vᴴ * fromRows (feedback V Z) X = exactInputField V Z := by
    rw [← hfwd, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have hlow : (blkB V)ᴴ * feedback V Z + (blkD V)ᴴ * X = Z * X := by
    have := congrArg toRows₂ hback
    nth_rewrite 1 [eq_fromBlocks V] at this
    rw [fromBlocks_conjTranspose, fromBlocks_mul_fromRows'] at this
    simpa [exactInputField, toRows₂_fromRows] using this
  -- Hence `(I - Z†D†) X = Z† B† F`.
  have hW : ‖Zᴴ * (blkD V)ᴴ‖ < 1 := lt_of_le_of_lt (norm_ZD_conj_le hZ hD) hr
  have hsolve : (1 - Zᴴ * (blkD V)ᴴ) * X = Zᴴ * (blkB V)ᴴ * feedback V Z := by
    have h3 : Zᴴ * ((blkB V)ᴴ * feedback V Z) + Zᴴ * ((blkD V)ᴴ * X) = X := by
      rw [← Matrix.mul_add, hlow, ← Matrix.mul_assoc,
        show Zᴴ * Z = 1 by simpa [star_eq_conjTranspose] using hZ.1, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc Zᴴ (blkD V)ᴴ X,
      Matrix.mul_assoc Zᴴ (blkB V)ᴴ]
    exact (eq_sub_of_add_eq h3).symm
  have hX : X = (1 - Zᴴ * (blkD V)ᴴ)⁻¹ * (Zᴴ * (blkB V)ᴴ) * feedback V Z := by
    calc X = (1 - Zᴴ * (blkD V)ᴴ)⁻¹ * ((1 - Zᴴ * (blkD V)ᴴ) * X) := by
          rw [← Matrix.mul_assoc, inv_mul_one_sub hW, Matrix.one_mul]
      _ = _ := by rw [hsolve]; simp only [Matrix.mul_assoc]
  rw [hfwd, exactOutputField, fromRows_mul, Matrix.one_mul, ← hX]

/-- The adjoint form `F(Z) E_∞(Z)† = R_∞(Z)† V` of the intertwining (proof of Lemma C.1, "Taking
adjoints and using unitarity intertwines the two infinite field maps"). -/
theorem feedback_mul_exactInputField_conjTranspose (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hZ : Z ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) (hr : r < 1) :
    feedback V Z * (exactInputField V Z)ᴴ = (exactOutputField V Z)ᴴ * V := by
  have hF := feedback_mem_unitaryGroup hV hZ hD hr
  have hFF : feedback V Z * (feedback V Z)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using hF.2
  have hVV : Vᴴ * V = 1 := by simpa [star_eq_conjTranspose] using hV.1
  have h := congrArg conjTranspose (colligation_mul_exactInputField hV hZ hD hr)
  rw [conjTranspose_mul, conjTranspose_mul] at h
  -- `E† V† = F† R†`; multiply by `F` on the left and `V` on the right.
  calc feedback V Z * (exactInputField V Z)ᴴ
      = feedback V Z * (exactInputField V Z)ᴴ * (Vᴴ * V) := by rw [hVV, Matrix.mul_one]
    _ = feedback V Z * ((exactInputField V Z)ᴴ * Vᴴ) * V := by simp only [Matrix.mul_assoc]
    _ = feedback V Z * ((feedback V Z)ᴴ * (exactOutputField V Z)ᴴ) * V := by rw [h]
    _ = (exactOutputField V Z)ᴴ * V := by rw [← Matrix.mul_assoc (feedback V Z), hFF,
          Matrix.one_mul]

/-! ### Truncation tails -/

theorem fromRows_sub' {m₁ m₂ n : Type*} (A A' : Matrix m₁ n ℂ) (B B' : Matrix m₂ n ℂ) :
    fromRows A B - fromRows A' B' = fromRows (A - A') (B - B') := by
  ext (i | i) j <;> simp

theorem exactInputField_sub_inputField (hZ : Z ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r)
    (hr : r < 1) (t : ℕ) :
    exactInputField V Z - inputField V t Z =
      fromRows 0 (Z * (blkD V * Z) ^ t * ((1 - blkD V * Z)⁻¹ * blkC V)) := by
  have hW : ‖blkD V * Z‖ < 1 := lt_of_le_of_lt (norm_DZ_le hZ hD) hr
  have hg := inv_one_sub_eq_geom_add hW t
  rw [exactInputField, inputField, fromRows_sub', sub_self]
  congr 1
  have e : Z * ((1 - blkD V * Z)⁻¹ * blkC V) = Z * ((∑ i ∈ Finset.range t, (blkD V * Z) ^ i +
      (blkD V * Z) ^ t * (1 - blkD V * Z)⁻¹) * blkC V) := by rw [← hg]
  rw [e]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
  abel

theorem exactOutputField_sub_outputField (hZ : Z ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r)
    (hr : r < 1) (t : ℕ) :
    exactOutputField V Z - outputField V t Z =
      fromRows 0 ((Zᴴ * (blkD V)ᴴ) ^ t * (1 - Zᴴ * (blkD V)ᴴ)⁻¹ * (Zᴴ * (blkB V)ᴴ)) := by
  have hW : ‖Zᴴ * (blkD V)ᴴ‖ < 1 := lt_of_le_of_lt (norm_ZD_conj_le hZ hD) hr
  have hg := inv_one_sub_eq_geom_add hW t
  rw [exactOutputField, outputField, fromRows_sub', sub_self]
  congr 1
  have e : (1 - Zᴴ * (blkD V)ᴴ)⁻¹ * (Zᴴ * (blkB V)ᴴ) = (∑ i ∈ Finset.range t,
      (Zᴴ * (blkD V)ᴴ) ^ i + (Zᴴ * (blkD V)ᴴ) ^ t * (1 - Zᴴ * (blkD V)ᴴ)⁻¹) *
      (Zᴴ * (blkB V)ᴴ) := by rw [← hg]
  rw [e]
  simp only [Matrix.add_mul, Matrix.sum_mul]
  abel

theorem norm_fromRows_zero {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n] (Q : Matrix m₂ n ℂ) :
    ‖(fromRows (0 : Matrix m₁ n ℂ) Q)‖ = ‖Q‖ := by
  have h1 := norm_conjTranspose_mul_self' (fromRows (0 : Matrix m₁ n ℂ) Q)
  rw [fromRows_conjTranspose_mul_fromRows, conjTranspose_zero, Matrix.zero_mul, zero_add,
    norm_conjTranspose_mul_self'] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1.symm

theorem norm_exactInputField_sub_le (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hZ : Z ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) (hr : r < 1) (t : ℕ) :
    ‖exactInputField V Z - inputField V t Z‖ ≤ r ^ t / (1 - r) := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hD
  have hDZ := norm_DZ_le hZ hD
  have hW : ‖blkD V * Z‖ < 1 := lt_of_le_of_lt hDZ hr
  rw [exactInputField_sub_inputField hZ hD hr t, norm_fromRows_zero, Matrix.mul_assoc,
    norm_unitary_mul hZ, ← Matrix.mul_assoc]
  have h1 : ‖(blkD V * Z) ^ t‖ ≤ r ^ t :=
    (norm_pow_le' _ t).trans (pow_le_pow_left₀ (norm_nonneg _) hDZ t)
  have h2 : ‖(1 - blkD V * Z)⁻¹‖ ≤ (1 - r)⁻¹ :=
    (norm_inv_one_sub_le hW).trans (inv_anti₀ (by linarith) (by linarith))
  have h3 : ‖blkC V‖ ≤ 1 := norm_blkC_le hV
  calc ‖(blkD V * Z) ^ t * (1 - blkD V * Z)⁻¹ * blkC V‖
      ≤ ‖(blkD V * Z) ^ t‖ * ‖(1 - blkD V * Z)⁻¹‖ * ‖blkC V‖ :=
        (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _))
    _ ≤ r ^ t * (1 - r)⁻¹ * 1 := by
        apply mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _)
        exact mul_nonneg (by positivity) (inv_nonneg.2 (by linarith))
    _ = r ^ t / (1 - r) := by ring

theorem norm_exactOutputField_sub_le (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hZ : Z ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) (hr : r < 1) (t : ℕ) :
    ‖exactOutputField V Z - outputField V t Z‖ ≤ r ^ t / (1 - r) := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hD
  have hWr := norm_ZD_conj_le hZ hD
  have hW : ‖Zᴴ * (blkD V)ᴴ‖ < 1 := lt_of_le_of_lt hWr hr
  rw [exactOutputField_sub_outputField hZ hD hr t, norm_fromRows_zero]
  have hZB : ‖Zᴴ * (blkB V)ᴴ‖ ≤ 1 := by
    rw [← conjTranspose_mul, norm_conjTranspose', norm_mul_unitary hZ]
    exact norm_blkB_le hV
  have h1 : ‖(Zᴴ * (blkD V)ᴴ) ^ t‖ ≤ r ^ t :=
    (norm_pow_le' _ t).trans (pow_le_pow_left₀ (norm_nonneg _) hWr t)
  have h2 : ‖(1 - Zᴴ * (blkD V)ᴴ)⁻¹‖ ≤ (1 - r)⁻¹ :=
    (norm_inv_one_sub_le hW).trans (inv_anti₀ (by linarith) (by linarith))
  calc ‖(Zᴴ * (blkD V)ᴴ) ^ t * (1 - Zᴴ * (blkD V)ᴴ)⁻¹ * (Zᴴ * (blkB V)ᴴ)‖
      ≤ ‖(Zᴴ * (blkD V)ᴴ) ^ t‖ * ‖(1 - Zᴴ * (blkD V)ᴴ)⁻¹‖ * ‖Zᴴ * (blkB V)ᴴ‖ :=
        (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _))
    _ ≤ r ^ t * (1 - r)⁻¹ * 1 := by
        apply mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) hZB (norm_nonneg _)
        exact mul_nonneg (by positivity) (inv_nonneg.2 (by linarith))
    _ = r ^ t / (1 - r) := by ring

/-! ### Reduction of the output field to an input field -/

theorem pow_mul_eq_mul_pow {α : Type*} [Monoid α] (a b : α) (n : ℕ) :
    (a * b) ^ n * a = a * (b * a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (a * b) ^ (n + 1) * a = (a * b) ^ n * a * (b * a) := by
          rw [pow_succ]; simp only [mul_assoc]
      _ = a * (b * a) ^ n * (b * a) := by rw [ih]
      _ = a * (b * a) ^ (n + 1) := by rw [pow_succ]; simp only [mul_assoc]

/-- The output field of `V` at `Z` is the input field of `V†` at `Z†`. -/
theorem outputField_eq_inputField_conjTranspose (t : ℕ) :
    outputField V t Z = inputField Vᴴ t Zᴴ := by
  rw [outputField, inputField, blkD_conjTranspose, blkC_conjTranspose]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Matrix.mul_assoc, pow_mul_eq_mul_pow]

end Fields

end LinearQuerySynthesis
