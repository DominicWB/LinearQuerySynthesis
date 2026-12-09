/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.Impl

/-!
# Elementary circuits on part of a register

A register `Y ≃ S × Y'` is encoded on the wires `A ⊕ B`: `S` on `A`, `Y'` on `B` (`Enc.prod`).

* `norm_submatrix_le`, `norm_kron_isometry_left`, `norm_kron_isometry_right`: norms of
  submatrices along injections and of Kronecker products with an isometry.
* **`Impl.prod_right`**: a circuit on the wires `B` implementing `G` on `Y'` implements, relabelled,
  `G` controlled trivially by `S` (the gates of `WCirc.lift`); **`Impl.prod_left`**: the same on the
  wires `A` for `G` on `S` with the identity on `Y'`.
* `EOp.map`, `LensEnc.prod_right`, **`WImpl.lift`**: an implementation of a word circuit on `Y'`
  is, relabelled into `B`, an implementation of its lift to `Y`, with the same error.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Elem

open Matrix

/-! ### Norms -/

section Norms

variable {m n p q : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

theorem norm_basisEmb_le {e : m → n} (he : Function.Injective e) : ‖(basisEmb e : Matrix n m ℂ)‖ ≤ 1 := by
  rw [norm_le_iff_conjTranspose_mul_self_le _ zero_le_one, basisEmb_isometry he]
  simp

/-- A submatrix along injections has at most the norm of the matrix. -/
theorem norm_submatrix_le (M : Matrix n q ℂ) {e₁ : m → n} {e₂ : p → q} (h₁ : Function.Injective e₁)
    (h₂ : Function.Injective e₂) : ‖M.submatrix e₁ e₂‖ ≤ ‖M‖ := by
  have h : M.submatrix e₁ e₂ = (basisEmb e₁)ᴴ * M * basisEmb e₂ := by
    ext i j
    simp only [submatrix_apply, mul_apply, conjTranspose_apply, basisEmb, Matrix.of_apply]
    rw [Finset.sum_eq_single (e₂ j)]
    · rw [Finset.sum_eq_single (e₁ i)]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [h]
  calc ‖(basisEmb e₁)ᴴ * M * basisEmb e₂‖ ≤ ‖(basisEmb e₁)ᴴ‖ * ‖M‖ * ‖(basisEmb e₂ : Matrix q p ℂ)‖ :=
        (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _))
    _ ≤ 1 * ‖M‖ * 1 := by
        rw [norm_conjTranspose']
        gcongr
        · exact norm_basisEmb_le h₁
        · exact norm_basisEmb_le h₂
    _ = ‖M‖ := by ring

theorem kron_sub_right (A : Matrix m p ℂ) (B C : Matrix n q ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j; simp [kroneckerMap_apply, mul_sub]

theorem kron_sub_left (A B : Matrix m p ℂ) (C : Matrix n q ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext i j; simp [kroneckerMap_apply, sub_mul]

theorem submatrix_sub' (A B : Matrix m p ℂ) (r : n → m) (c : q → p) :
    (A - B).submatrix r c = A.submatrix r c - B.submatrix r c := by
  ext i j; rfl

theorem norm_one_kron_le (Z : Matrix n n ℂ) : ‖(1 : Matrix m m ℂ) ⊗ₖ Z‖ ≤ ‖Z‖ := by
  have : (1 : Matrix m m ℂ) ⊗ₖ Z = ctrl fun _ => Z := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [kroneckerMap_apply, one_apply, ctrl_apply]
    by_cases h : a = a' <;> simp [h]
  rw [this]; exact norm_ctrl_le (norm_nonneg _) fun _ => le_rfl

theorem norm_kron_one_le (Z : Matrix n n ℂ) : ‖Z ⊗ₖ (1 : Matrix m m ℂ)‖ ≤ ‖Z‖ := by
  have : Z ⊗ₖ (1 : Matrix m m ℂ) = ((1 : Matrix m m ℂ) ⊗ₖ Z).submatrix Prod.swap Prod.swap := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [kroneckerMap_apply, mul_comm]
  rw [this]
  exact (norm_submatrix_le _ Prod.swap_injective Prod.swap_injective).trans (norm_one_kron_le Z)

/-- **A Kronecker product with an isometry on the left** has at most the norm of the other factor. -/
theorem norm_kron_isometry_left {A : Matrix m p ℂ} (hA : Aᴴ * A = 1) (X : Matrix n q ℂ) :
    ‖A ⊗ₖ X‖ ≤ ‖X‖ := by
  have h : (A ⊗ₖ X)ᴴ * (A ⊗ₖ X) = (1 : Matrix p p ℂ) ⊗ₖ (Xᴴ * X) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hA]
  have h1 := norm_conjTranspose_mul_self' (A ⊗ₖ X)
  have h2 := norm_conjTranspose_mul_self' X
  rw [h] at h1
  have h3 : ‖A ⊗ₖ X‖ ^ 2 ≤ ‖X‖ ^ 2 := by rw [← h1, ← h2]; exact norm_one_kron_le _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

/-- **A Kronecker product with an isometry on the right.** -/
theorem norm_kron_isometry_right {A : Matrix m p ℂ} (hA : Aᴴ * A = 1) (X : Matrix n q ℂ) :
    ‖X ⊗ₖ A‖ ≤ ‖X‖ := by
  have h : (X ⊗ₖ A)ᴴ * (X ⊗ₖ A) = (Xᴴ * X) ⊗ₖ (1 : Matrix p p ℂ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hA]
  have h1 := norm_conjTranspose_mul_self' (X ⊗ₖ A)
  have h2 := norm_conjTranspose_mul_self' X
  rw [h] at h1
  have h3 : ‖X ⊗ₖ A‖ ^ 2 ≤ ‖X‖ ^ 2 := by rw [← h1, ← h2]; exact norm_kron_one_le _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

end Norms

/-! ### Encodings of products -/

variable {A B : Type*} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]
variable {Y S Y' : Type*} [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S]
  [Fintype Y'] [DecidableEq Y']

/-- **The encoding of `Y ≃ S × Y'`** on the wires `A ⊕ B`. -/
def Enc.prod (e : Y ≃ S × Y') (ES : Enc S A) (EY : Enc Y' B) : Enc Y (A ⊕ B) where
  enc y := (sumSt A B).symm (ES.enc (e y).1, EY.enc (e y).2)
  dec x := e.symm (ES.dec (sumSt A B x).1, EY.dec (sumSt A B x).2)
  dec_enc y := by simp [Enc.dec_enc]

theorem Enc.prod_emb (e : Y ≃ S × Y') (ES : Enc S A) (EY : Enc Y' B) :
    (Enc.prod e ES EY).emb = (ES.emb ⊗ₖ EY.emb).submatrix (sumSt A B) e := by
  ext x y
  simp only [Enc.emb, basisEmb, Enc.prod, submatrix_apply, kroneckerMap_apply, Matrix.of_apply]
  have : (x = (sumSt A B).symm (ES.enc (e y).1, EY.enc (e y).2)) ↔
      (x ∘ Sum.inl = ES.enc (e y).1 ∧ x ∘ Sum.inr = EY.enc (e y).2) := by
    rw [Equiv.eq_symm_apply, Prod.ext_iff]; rfl
  by_cases h1 : x ∘ Sum.inl = ES.enc (e y).1 <;> by_cases h2 : x ∘ Sum.inr = EY.enc (e y).2 <;>
    simp_all

theorem Enc.emb_isometry' (E : Enc Y A) : E.embᴴ * E.emb = 1 := E.emb_isometry

/-- **A circuit on the right wires** implements its gate controlled trivially by `S`. -/
theorem Impl.prod_right (e : Y ≃ S × Y') (ES : Enc S A) {EY : Enc Y' B}
    {M : Matrix (St B) (St B) ℂ} {G : Matrix Y' Y' ℂ} {ε : ℝ} (h : Impl EY M G ε) :
    Impl (Enc.prod e ES EY) (((1 : Matrix (St A) (St A) ℂ) ⊗ₖ M).submatrix (sumSt A B) (sumSt A B))
      ((ctrl fun _ : S => G).submatrix e e) ε := by
  unfold Impl
  have hc : (ctrl fun _ : S => G) = (1 : Matrix S S ℂ) ⊗ₖ G := by
    ext ⟨a, b⟩ ⟨a', b'⟩; simp only [kroneckerMap_apply, one_apply, ctrl_apply]
    by_cases hab : a = a' <;> simp [hab]
  rw [Enc.prod_emb, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv _ _ _ e, hc,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    ← submatrix_sub', ← kron_sub_right]
  exact (norm_submatrix_le _ (sumSt A B).injective e.injective).trans
    ((norm_kron_isometry_left ES.emb_isometry _).trans h)

/-- **A circuit on the left wires** implements its gate with the identity on `Y'`. -/
theorem Impl.prod_left (e : Y ≃ S × Y') {ES : Enc S A} (EY : Enc Y' B)
    {M : Matrix (St A) (St A) ℂ} {G : Matrix S S ℂ} {ε : ℝ} (h : Impl ES M G ε) :
    Impl (Enc.prod e ES EY) ((M ⊗ₖ (1 : Matrix (St B) (St B) ℂ)).submatrix (sumSt A B) (sumSt A B))
      ((G ⊗ₖ (1 : Matrix Y' Y' ℂ)).submatrix e e) ε := by
  unfold Impl
  rw [Enc.prod_emb, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv _ _ _ e,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    ← submatrix_sub', ← kron_sub_left]
  exact (norm_submatrix_le _ (sumSt A B).injective e.injective).trans
    ((norm_kron_isometry_right EY.emb_isometry _).trans h)

/-! ### Lifting elementary word circuits -/

variable {T : Type*} {K : ℕ}

/-- Relabel the wires of an elementary operation along an embedding. -/
def EOp.map {W W' : Type*} (f : W ↪ W') : EOp T K W → EOp T K W'
  | .g e => .g (e.map f)
  | .look t tgt => .look t (tgt.trans f)

/-- The embedding of the right wires. -/
def inrEmb : B ↪ A ⊕ B := ⟨Sum.inr, Sum.inr_injective⟩

theorem EOps.map_ofCirc (c : ECirc B) :
    (EOps.ofCirc c : List (EOp T K B)).map (EOp.map (inrEmb (A := A))) =
      EOps.ofCirc (c.map Sum.inr) := by
  simp only [EOps.ofCirc, ECirc.map, List.map_map]
  rfl

theorem LensEnc.prod_right (e : Y ≃ S × Y') (ES : Enc S A) {EY : Enc Y' B} {L : BitLens Y' K}
    {tgt : Fin K ↪ B} (h : LensEnc EY L tgt) :
    LensEnc (Enc.prod e ES EY) (L.lift e) (tgt.trans (inrEmb (A := A))) where
  get_enc y := by
    funext k
    simp only [wireLens_get, Function.Embedding.trans_apply, inrEmb, Function.Embedding.coeFn_mk,
      Enc.prod, BitLens.lift]
    rw [← h.get_enc]; rfl
  enc_set y v := by
    funext w
    rcases w with a | b
    · simp only [Enc.prod, BitLens.lift, Equiv.apply_symm_apply]
      rw [wireLens_set_of_not (fun k hk => by simp [inrEmb] at hk)]
      rfl
    · simp only [Enc.prod, BitLens.lift, Equiv.apply_symm_apply, h.enc_set]
      by_cases hb : ∃ k, tgt k = b
      · obtain ⟨k, rfl⟩ := hb
        have h3 := wireLens_set_tgt (tgt.trans (inrEmb (A := A)))
          ((sumSt A B).symm (ES.enc (e y).1, EY.enc (e y).2)) v k
        exact (wireLens_set_tgt tgt _ v k).trans h3.symm
      · push Not at hb
        have h1 := wireLens_set_of_not hb (EY.enc (e y).2) v
        have h2 := wireLens_set_of_not (w := (Sum.inr b : A ⊕ B)) (tgt := tgt.trans (inrEmb (A := A)))
          (fun k hk => hb k (by simpa [inrEmb] using hk))
          ((sumSt A B).symm (ES.enc (e y).1, EY.enc (e y).2)) v
        show (wireLens tgt).set (EY.enc (e y).2) v b = _
        rw [h1, h2]; rfl

/-- **Lifting an implementation**: relabelled into the right wires, an implementation of `c` on
`Y'` implements `c` lifted to `Y ≃ S × Y'`, with the same error. -/
theorem WImpl.lift (e : Y ≃ S × Y') (ES : Enc S A) {EY : Enc Y' B} {o : List (EOp T K B)}
    {c : WCirc T K Y'} {ε : ℝ} (h : WImpl EY o c ε) :
    WImpl (Enc.prod e ES EY) (o.map (EOp.map (inrEmb (A := A)))) (WCirc.lift e c) ε := by
  induction h with
  | @gate c G ε h =>
    rw [EOps.map_ofCirc]
    refine WImpl.gate ?_
    rw [ECirc.eval_map_inr]
    exact Impl.prod_right e ES h
  | @look t L tgt h =>
    exact WImpl.look (h.prod_right e ES)
  | seq h₁ h₂ ih₁ ih₂ =>
    rw [List.map_append]
    exact WImpl.seq ih₁ ih₂

end Elem

end LinearQuerySynthesis
