/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Conventions: matrices, operator norms, the Loewner order and grid averages

Throughout, a linear map between finite-dimensional Hilbert spaces `ℓ₂(X)` is a complex matrix
indexed by finite types, and `‖·‖` is the Euclidean operator norm (the scoped instance
`Matrix.Norms.L2Operator`), as in the manuscript, where `‖·‖` on a matrix is always the operator
norm. `A ≤ B` on square matrices is the Loewner order (scoped `MatrixOrder`): `B - A` is positive
semidefinite. Square complex matrices are then a C⋆-algebra, so the order and the norm are related
by the usual C⋆ identities.

The file also defines

* `avg Γ f`, the uniform average `|Γ|⁻¹ ∑_z f z` over a finite grid `Γ`;
* `stack Y`, the map `x ↦ |Γ|^{-1/2} ∑_z |z⟩ ⊗ Y(z) x` of a family of matrices (the shape of the
  field maps `𝓔_t`, `𝓡_t` of eq. (C.11)–(C.12) of the manuscript);
* `ctrl F`, the phase-controlled map `∑_z |z⟩⟨z| ⊗ F(z)` (the shape of `F̃`, Appendix C.1).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

open Matrix

section Norms

variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
  [DecidableEq m] [DecidableEq n] [DecidableEq l]

theorem norm_mul_le' (A : Matrix m n ℂ) (B : Matrix n l ℂ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  Matrix.l2_opNorm_mul A B

theorem norm_conjTranspose' (A : Matrix m n ℂ) : ‖Aᴴ‖ = ‖A‖ :=
  Matrix.l2_opNorm_conjTranspose A

theorem norm_conjTranspose_mul_self' (A : Matrix m n ℂ) : ‖Aᴴ * A‖ = ‖A‖ ^ 2 := by
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]

theorem norm_mul_conjTranspose_self' (A : Matrix m n ℂ) : ‖A * Aᴴ‖ = ‖A‖ ^ 2 := by
  have := norm_conjTranspose_mul_self' Aᴴ
  rwa [conjTranspose_conjTranspose, norm_conjTranspose'] at this

theorem norm_one_le' : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  have h := norm_conjTranspose_mul_self' (1 : Matrix n n ℂ)
  rw [conjTranspose_one, one_mul] at h
  nlinarith [norm_nonneg (1 : Matrix n n ℂ)]

/-- A matrix with `Aᴴ A = 1` (an isometry) has norm at most one. -/
theorem norm_le_one_of_isometry {A : Matrix m n ℂ} (hA : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h := norm_conjTranspose_mul_self' A
  rw [hA] at h
  nlinarith [norm_one_le' (n := n), norm_nonneg A]

theorem norm_le_one_of_mem_unitaryGroup {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    ‖U‖ ≤ 1 :=
  norm_le_one_of_isometry (by simpa [star_eq_conjTranspose] using hU.1)

/-- Left multiplication by an isometry preserves the norm. -/
theorem norm_isometry_mul {U : Matrix l m ℂ} (hU : Uᴴ * U = 1) (A : Matrix m n ℂ) :
    ‖U * A‖ = ‖A‖ := by
  have h1 := norm_conjTranspose_mul_self' (U * A)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul,
    norm_conjTranspose_mul_self'] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1.symm

/-- Right multiplication by a co-isometry preserves the norm. -/
theorem norm_mul_coisometry {U : Matrix m l ℂ} (hU : U * Uᴴ = 1) (A : Matrix n m ℂ) :
    ‖A * U‖ = ‖A‖ := by
  rw [← norm_conjTranspose' (A * U), conjTranspose_mul, norm_isometry_mul (by
    simpa using hU), norm_conjTranspose']

theorem norm_unitary_mul {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    ‖U * A‖ = ‖A‖ :=
  norm_isometry_mul (by simpa [star_eq_conjTranspose] using hU.1) A

theorem norm_mul_unitary {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) (A : Matrix n m ℂ) :
    ‖A * U‖ = ‖A‖ :=
  norm_mul_coisometry (by simpa [star_eq_conjTranspose] using hU.2) A

end Norms

section Order

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem conjTranspose_mul_self_nonneg (A : Matrix m n ℂ) : 0 ≤ Aᴴ * A :=
  (Matrix.nonneg_iff_posSemidef).2 (Matrix.posSemidef_conjTranspose_mul_self A)

theorem mul_conjTranspose_self_nonneg (A : Matrix m n ℂ) : 0 ≤ A * Aᴴ :=
  (Matrix.nonneg_iff_posSemidef).2 (Matrix.posSemidef_self_mul_conjTranspose A)

theorem algebraMap_eq_smul_one' (c : ℝ) :
    algebraMap ℝ (Matrix n n ℂ) c = c • (1 : Matrix n n ℂ) :=
  Algebra.algebraMap_eq_smul_one c

/-- For a positive semidefinite matrix and `0 ≤ c`, `‖A‖ ≤ c ↔ A ≤ c I`. -/
theorem norm_le_iff_le_smul_one {A : Matrix n n ℂ} (hA : 0 ≤ A) {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ A ≤ c • (1 : Matrix n n ℂ) := by
  rw [← algebraMap_eq_smul_one']
  exact CStarAlgebra.norm_le_iff_le_algebraMap A hc hA

/-- For `0 ≤ c`, `‖A‖ ≤ c ↔ Aᴴ A ≤ c² I`. -/
theorem norm_le_iff_conjTranspose_mul_self_le (A : Matrix m n ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ Aᴴ * A ≤ (c ^ 2) • (1 : Matrix n n ℂ) := by
  rw [← norm_le_iff_le_smul_one (conjTranspose_mul_self_nonneg A) (sq_nonneg c),
    norm_conjTranspose_mul_self']
  constructor
  · intro h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  · intro h; exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc two_ne_zero).1 h

/-- For `0 ≤ c`, a positive semidefinite matrix below `c I` has norm at most `c`. -/
theorem norm_le_of_nonneg_of_le {A : Matrix n n ℂ} (h0 : 0 ≤ A) {c : ℝ} (hc : 0 ≤ c)
    (h : A ≤ c • (1 : Matrix n n ℂ)) : ‖A‖ ≤ c :=
  (norm_le_iff_le_smul_one h0 hc).2 h

/-- `A ≤ ‖A‖ I` for positive semidefinite `A`, in the form `Xᴴ X ≤ ‖X‖² I`. -/
theorem conjTranspose_mul_self_le_norm_sq (A : Matrix m n ℂ) :
    Aᴴ * A ≤ (‖A‖ ^ 2) • (1 : Matrix n n ℂ) :=
  (norm_le_iff_conjTranspose_mul_self_le A (norm_nonneg A)).1 le_rfl

/-- Conjugation is monotone in the Loewner order. -/
theorem conj_le_conj {A B : Matrix m m ℂ} (h : A ≤ B) (X : Matrix m n ℂ) :
    Xᴴ * A * X ≤ Xᴴ * B * X := by
  rw [Matrix.le_iff] at h ⊢
  have := h.conjTranspose_mul_mul_same X
  simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using this

theorem conj_nonneg {A : Matrix m m ℂ} (h : 0 ≤ A) (X : Matrix m n ℂ) : 0 ≤ Xᴴ * A * X := by
  simpa using conj_le_conj h X

end Order

/-! ### Averages over a finite grid -/

section Average

variable (Γ : Type*) [Fintype Γ]
variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
  [DecidableEq m] [DecidableEq n] [DecidableEq l]

/-- The uniform average `|Γ|⁻¹ ∑_{z ∈ Γ} f(z)` of a family of matrices over a finite grid. -/
noncomputable def avg (f : Γ → Matrix m n ℂ) : Matrix m n ℂ :=
  (Fintype.card Γ : ℝ)⁻¹ • ∑ z, f z

variable {Γ}

theorem avg_add (f g : Γ → Matrix m n ℂ) : avg Γ (f + g) = avg Γ f + avg Γ g := by
  simp [avg, Finset.sum_add_distrib, smul_add]

theorem avg_add' (f g : Γ → Matrix m n ℂ) :
    avg Γ (fun z => f z + g z) = avg Γ f + avg Γ g :=
  avg_add f g

theorem avg_sub' (f g : Γ → Matrix m n ℂ) :
    avg Γ (fun z => f z - g z) = avg Γ f - avg Γ g := by
  simp [avg, Finset.sum_sub_distrib, smul_sub]

theorem avg_zero : avg Γ (fun _ => (0 : Matrix m n ℂ)) = 0 := by
  simp [avg]

theorem avg_const [Nonempty Γ] (A : Matrix m n ℂ) : avg Γ (fun _ => A) = A := by
  have h : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [avg, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → Γ → Matrix m n ℂ) :
    avg Γ (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, avg Γ (f i) := by
  simp only [avg]
  rw [Finset.sum_comm, Finset.smul_sum]

theorem avg_mul_left (A : Matrix l m ℂ) (f : Γ → Matrix m n ℂ) :
    avg Γ (fun z => A * f z) = A * avg Γ f := by
  simp [avg, Matrix.mul_sum, Matrix.mul_smul]

theorem avg_mul_right (f : Γ → Matrix m n ℂ) (A : Matrix n l ℂ) :
    avg Γ (fun z => f z * A) = avg Γ f * A := by
  simp [avg, Matrix.sum_mul, Matrix.smul_mul]

theorem avg_conjTranspose (f : Γ → Matrix m n ℂ) :
    (avg Γ f)ᴴ = avg Γ (fun z => (f z)ᴴ) := by
  simp [avg, conjTranspose_sum, conjTranspose_smul]

theorem avg_smul (c : ℂ) (f : Γ → Matrix m n ℂ) : avg Γ (fun z => c • f z) = c • avg Γ f := by
  simp only [avg, ← Finset.smul_sum]
  rw [smul_comm]

theorem avg_congr {f g : Γ → Matrix m n ℂ} (h : ∀ z, f z = g z) : avg Γ f = avg Γ g := by
  rw [funext h]

/-- Reindexing an average by a bijection of the grid. -/
theorem avg_equiv (e : Γ ≃ Γ) (f : Γ → Matrix m n ℂ) : avg Γ (fun z => f (e z)) = avg Γ f := by
  simp only [avg]
  congr 1
  exact Equiv.sum_comp e f

theorem avg_nonneg {f : Γ → Matrix n n ℂ} (h : ∀ z, 0 ≤ f z) : 0 ≤ avg Γ f := by
  unfold avg
  refine smul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => h z)

theorem avg_le_avg {f g : Γ → Matrix n n ℂ} (h : ∀ z, f z ≤ g z) : avg Γ f ≤ avg Γ g := by
  have : 0 ≤ avg Γ (fun z => g z - f z) := avg_nonneg fun z => sub_nonneg.2 (h z)
  rw [avg_sub'] at this
  exact sub_nonneg.1 this

theorem avg_le_const [Nonempty Γ] {f : Γ → Matrix n n ℂ} {A : Matrix n n ℂ} (h : ∀ z, f z ≤ A) :
    avg Γ f ≤ A := by
  simpa [avg_const] using avg_le_avg (g := fun _ => A) h

theorem norm_avg_le {f : Γ → Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ z, ‖f z‖ ≤ c) :
    ‖avg Γ f‖ ≤ c := by
  unfold avg
  rcases isEmpty_or_nonempty Γ with hΓ | hΓ
  · simp [hc]
  have hcard : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  calc (Fintype.card Γ : ℝ)⁻¹ * ‖∑ z, f z‖ ≤ (Fintype.card Γ : ℝ)⁻¹ * ∑ z : Γ, c := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => h z)
    _ = c := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

/-- Averages over a product grid are iterated averages. -/
theorem avg_prod {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [Fintype Γ₂] (f : Γ₁ × Γ₂ → Matrix m n ℂ) :
    avg (Γ₁ × Γ₂) f = avg Γ₁ (fun z₁ => avg Γ₂ (fun z₂ => f (z₁, z₂))) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.smul_sum,
    smul_smul, mul_inv]

end Average

/-! ### Stacked maps and phase-controlled maps -/

section Stack

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
variable {κ κ' m n : Type*} [Fintype κ] [Fintype κ'] [Fintype m] [Fintype n]
  [DecidableEq κ] [DecidableEq κ'] [DecidableEq m] [DecidableEq n]

/-- The map `x ↦ |Γ|^{-1/2} ∑_{z ∈ Γ} |z⟩ ⊗ Y(z) x` from `ℓ₂(n)` to `ℓ₂(Γ) ⊗ ℓ₂(κ)` of a family
`Y : Γ → Matrix κ n ℂ`. -/
noncomputable def stack (Y : Γ → Matrix κ n ℂ) : Matrix (Γ × κ) n ℂ :=
  Matrix.of fun p x => ((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ)⁻¹ * Y p.1 p.2 x

theorem stack_apply (Y : Γ → Matrix κ n ℂ) (p : Γ × κ) (x : n) :
    stack Y p x = ((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ)⁻¹ * Y p.1 p.2 x := rfl

/-- The Gram matrix of stacked maps is the average of the pointwise Gram matrices. -/
theorem stack_conjTranspose_mul_stack (Y : Γ → Matrix κ m ℂ) (Y' : Γ → Matrix κ n ℂ) :
    (stack Y)ᴴ * stack Y' = avg Γ (fun z => (Y z)ᴴ * Y' z) := by
  ext x y
  simp only [mul_apply, conjTranspose_apply, stack_apply, avg, Matrix.smul_apply,
    Matrix.sum_apply, Fintype.sum_prod_type]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : (0 : ℝ) ≤ Fintype.card Γ := Nat.cast_nonneg _
  have key : star (((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ)⁻¹) *
      ((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ)⁻¹ = (((Fintype.card Γ : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hs, Complex.ofReal_inv]
  rw [star_mul, Complex.real_smul, ← key]
  ring

theorem stack_sub (Y Y' : Γ → Matrix κ n ℂ) :
    stack (fun z => Y z - Y' z) = stack Y - stack Y' := by
  ext p x
  simp [stack_apply, mul_sub]

theorem stack_add (Y Y' : Γ → Matrix κ n ℂ) :
    stack (fun z => Y z + Y' z) = stack Y + stack Y' := by
  ext p x
  simp [stack_apply, mul_add]

theorem stack_mul_right (Y : Γ → Matrix κ m ℂ) (A : Matrix m n ℂ) :
    stack Y * A = stack (fun z => Y z * A) := by
  ext p x
  simp only [mul_apply, stack_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- The norm of a stacked map is at most the largest pointwise norm. -/
theorem norm_stack_le (Y : Γ → Matrix κ n ℂ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ z, ‖Y z‖ ≤ c) :
    ‖stack Y‖ ≤ c := by
  rw [norm_le_iff_conjTranspose_mul_self_le _ hc, stack_conjTranspose_mul_stack]
  rcases isEmpty_or_nonempty Γ with hΓ | hΓ
  · simp only [avg]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, smul_zero]
    exact smul_nonneg (sq_nonneg c) zero_le_one
  refine avg_le_const fun z => ?_
  refine (conjTranspose_mul_self_le_norm_sq (Y z)).trans ?_
  have : ‖Y z‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h z) 2
  exact smul_le_smul_of_nonneg_right this zero_le_one

/-- The phase-controlled map `∑_{z} |z⟩⟨z| ⊗ F(z)`. -/
def ctrl (F : Γ → Matrix κ κ' ℂ) : Matrix (Γ × κ) (Γ × κ') ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0

theorem ctrl_apply (F : Γ → Matrix κ κ' ℂ) (p : Γ × κ) (q : Γ × κ') :
    ctrl F p q = if p.1 = q.1 then F p.1 p.2 q.2 else 0 := rfl

theorem ctrl_mul_stack (F : Γ → Matrix κ κ' ℂ) (Y : Γ → Matrix κ' n ℂ) :
    ctrl F * stack Y = stack (fun z => F z * Y z) := by
  ext p x
  simp only [mul_apply, ctrl_apply, stack_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp only [ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

theorem ctrl_conjTranspose (F : Γ → Matrix κ κ' ℂ) :
    (ctrl F)ᴴ = ctrl (fun z => (F z)ᴴ) := by
  ext p q
  simp only [conjTranspose_apply, ctrl_apply]
  by_cases h : p.1 = q.1
  · simp [h]
  · simp [h, Ne.symm h]

theorem ctrl_mul_ctrl {κ'' : Type*} [Fintype κ''] (F : Γ → Matrix κ κ' ℂ)
    (G : Γ → Matrix κ' κ'' ℂ) : ctrl F * ctrl G = ctrl (fun z => F z * G z) := by
  ext p q
  simp only [mul_apply, ctrl_apply, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single p.1]
  · by_cases h : p.1 = q.1
    · simp [h]
    · simp [h]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

theorem ctrl_one : ctrl (fun _ : Γ => (1 : Matrix κ κ ℂ)) = 1 := by
  ext p q
  simp only [ctrl_apply, one_apply, Prod.ext_iff]
  by_cases h : p.1 = q.1 <;> simp [h]

theorem ctrl_mem_unitaryGroup {F : Γ → Matrix κ κ ℂ} (hF : ∀ z, F z ∈ unitaryGroup κ ℂ) :
    ctrl F ∈ unitaryGroup (Γ × κ) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ctrl_conjTranspose, ctrl_mul_ctrl]
  have : ∀ z, F z * (F z)ᴴ = 1 := fun z => by
    simpa [star_eq_conjTranspose] using (hF z).2
  simp_rw [this]
  exact ctrl_one

end Stack

end LinearQuerySynthesis
