/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.DenseHad

/-!
# The interval unitary of Corollary D.2 as a product of elementary pieces

The gate `ctrl (U_w)†` of `Dense.prepG` reads the width `h`, the length `d` and the flag residue
`m` from the record word `w`. This file writes `ctrl U_w` on the register as a product of pieces
each of which is a classical permutation, a diagonal, or one-qubit gates on the offset or on the
flag:

* `ryM_eq`: `R_y(α) = (S H) R_z(α) (S H)†` in the flag bit; **`crot_eq`**: the rotation on the
  offsets `v < d` is `(S H)`, the diagonal of `R_z(α)` on `v < d`, `(S H)†`.
* `ctrl_kron_offE'`, `kron_offE_eq`: controlled gates on the offset bits.
* **`GHh_eq`**: the Hadamards on the low `h` bits are `V^{⊗q}`, the classical mask flip `xorY`,
  `V^{†⊗q}`.
* **`GCr_eq`**: the controlled flag rotation is `(S H)` on the flag, the diagonal `GDg`, `(S H)†`.
* **`ctrl_recU_eq`**: `ctrl U = X_f · A (-R₀) A† R₁ A` with `A = GCr · GHh`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix

/-! ### The flag rotation in the gate set -/

section FlagRot

theorem ω_sq : ω ^ 2 = Complex.I := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [ω_eq, sq]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]
  · simp [Complex.mul_re, Complex.mul_im]; nlinarith [hs]

theorem matT_mul_matT :
    matT * matT = diagonal fun a : ZMod 2 => if a = 0 then 1 else Complex.I := by
  rw [matT, diagonal_mul_diagonal]
  congr 1; funext a
  rcases zmod_two_cases a with rfl | rfl
  · simp [tph]
  · simp only [tph, show ZMod.val (1 : ZMod 2) = 1 from rfl, pow_one, ← sq, ω_sq]
    rfl

/-- **`R_y(α) = (S H) R_z(α) (S H)†`** in the flag bit. -/
theorem ryM_eq (α : ℝ) : ryM α =
    (matT * matT * matH * rz α * (matT * matT * matH)ᴴ).submatrix bz bz := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  rw [matT_mul_matT, conjTranspose_mul, matH_conjTranspose, diagonal_conjTranspose]
  ext f f'
  simp only [submatrix_apply, Matrix.mul_apply, sum_zmod_two, matH, rz, diagonal_apply,
    Matrix.of_apply, ryM]
  have hr := sqrt_two_inv_sq
  have e1 : Complex.exp (↑α / 2 * Complex.I) =
      Complex.cos (↑α / 2) + Complex.sin (↑α / 2) * Complex.I := Complex.exp_mul_I _
  have e2 : Complex.exp (-(↑α / 2 * Complex.I)) =
      Complex.cos (↑α / 2) - Complex.sin (↑α / 2) * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  cases f <;> cases f' <;> simp [bz, sgn] <;> rw [e1, e2]
  · linear_combination (-2 * Complex.cos (↑α / 2)) * hr
  · linear_combination (-2 * Complex.sin (↑α / 2) * Complex.I ^ 2) * hr +
      (-Complex.sin (↑α / 2)) * Complex.I_sq
  · linear_combination (2 * Complex.sin (↑α / 2) * Complex.I ^ 2) * hr +
      (Complex.sin (↑α / 2)) * Complex.I_sq
  · linear_combination (2 * Complex.cos (↑α / 2) * Complex.I ^ 2) * hr +
      (Complex.cos (↑α / 2)) * Complex.I_sq

/-- The word of `S H` (the first gate applied first). -/
def wWord : List OG := [OG.H, OG.T, OG.T]

theorem owEval_wWord : owEval wWord = matT * matT * matH := by
  simp [wWord, owEval, OG.mat]

theorem kron_one_eq_ctrl {A κ : Type*} [Fintype A] [DecidableEq A] [Fintype κ] [DecidableEq κ]
    (g : Matrix κ κ ℂ) : (1 : Matrix A A ℂ) ⊗ₖ g = ctrl (fun _ => g) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [kroneckerMap_apply, one_apply, ctrl_apply]
  by_cases h : a = a' <;> simp [h]

theorem rz_submatrix_bz (α : ℝ) : (rz α).submatrix bz bz = diagonal fun f => rz α (bz f) (bz f) := by
  rw [rz, submatrix_diagonal_equiv]
  congr 1; funext f
  rw [diagonal_apply_eq]; rfl

theorem wB_mul_conj : (owEval wWord).submatrix bz bz * ((owEval wWord)ᴴ).submatrix bz bz = 1 := by
  rw [submatrix_mul_equiv, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff.1 (owEval_mem_unitaryGroup _), submatrix_one_equiv]

/-- **The flag rotation on the offsets `v < d`**: `(S H)`, the diagonal of `R_z(α)` on `v < d`,
`(S H)†`. -/
theorem crot_eq (Q d : ℕ) (α : ℝ) : crot Q d α =
    ((1 : Matrix (Fin Q) (Fin Q) ℂ) ⊗ₖ (owEval wWord).submatrix bz bz) *
      diagonal (fun s : Fin Q × Bool => if (s.1 : ℕ) < d then rz α (bz s.2) (bz s.2) else 1) *
      ((1 : Matrix (Fin Q) (Fin Q) ℂ) ⊗ₖ ((owEval wWord)ᴴ).submatrix bz bz) := by
  rw [kron_one_eq_ctrl, kron_one_eq_ctrl, diagonal_prod_eq_ctrl, ctrl_mul_ctrl, ctrl_mul_ctrl,
    crot]
  congr 1; funext v
  by_cases hv : (v : ℕ) < d
  · simp only [hv, ite_true]
    rw [← rz_submatrix_bz, ryM_eq, owEval_wWord, submatrix_mul_equiv, submatrix_mul_equiv]
  · simp only [hv, ite_false, diagonal_one, Matrix.mul_one]
    exact wB_mul_conj.symm

end FlagRot

/-! ### The pieces of the interval unitary of Corollary D.2 -/

section Pieces

variable (D e : ℕ) [NeZero D]

open _root_.LinearQuerySynthesis.Dense

/-- The interval width read by `U` from the gate fields. -/
noncomputable def hW (c : DCtl D e) : ℕ := hFldG (Kh := Kh D e) (b := bF e) (splitR c.2.2.1)

/-- The interval length read by `U` from the record. -/
noncomputable def dW (c : DCtl D e) : ℕ := dFld (K₂ D e) (Qn D e) (Bn e) (splitL c.2.2.1)

/-- The flag residue read by `U` from the gate fields. -/
noncomputable def mW (c : DCtl D e) : ℕ := mFldG (Kh := Kh D e) (b := bF e) (splitR c.2.2.1)

/-- The flag angle `2π m/2^b`. -/
noncomputable def αW (c : DCtl D e) : ℝ := 2 * Real.pi * (mW D e c : ℝ) / 2 ^ bF e

/-- The Hadamards on the low bits, controlled by the width. -/
noncomputable def GHh : Matrix (RegG D e) (RegG D e) ℂ :=
  ctrl fun c : DCtl D e => hadAt (q D e) (hW D e c) ⊗ₖ (1 : Matrix Bool Bool ℂ)

/-- The flag rotation on the offsets below the length, controlled by the record. -/
noncomputable def GCr : Matrix (RegG D e) (RegG D e) ℂ :=
  ctrl fun c : DCtl D e => crot (Qn D e) (dW D e c) (αW D e c)

/-- The attenuated preparation `A`, controlled by the record. -/
noncomputable def GA : Matrix (RegG D e) (RegG D e) ℂ :=
  ctrl fun c : DCtl D e => adGate (q D e) (hW D e c) (dW D e c) (αW D e c)

/-- The negated reflection `-R₀` about the clean offset and flag. -/
noncomputable def GN : Matrix (RegG D e) (RegG D e) ℂ :=
  diagonal fun y : RegG D e => sgn (if y.2 = ((0 : Fin (Qn D e)), false) then 0 else 1)

/-- The reflection `R₁` about the flag `1`: `Z` on the flag. -/
noncomputable def GR₁ : Matrix (RegG D e) (RegG D e) ℂ :=
  diagonal fun y : RegG D e => sgn (bz y.2.2)

/-- The diagonal of `R_z(α)` on the flag for the offsets below the length. -/
noncomputable def GDg : Matrix (RegG D e) (RegG D e) ℂ :=
  diagonal fun y : RegG D e =>
    if (y.2.1 : ℕ) < dW D e y.1 then rz (αW D e y.1) (bz y.2.2) (bz y.2.2) else 1

/-- The flag flip of the register. -/
def flipY : Equiv.Perm (RegG D e) where
  toFun y := (y.1, (y.2.1, !y.2.2))
  invFun y := (y.1, (y.2.1, !y.2.2))
  left_inv y := by simp
  right_inv y := by simp

/-- The flip of the offset bits below the width. -/
noncomputable def xorY : Equiv.Perm (RegG D e) where
  toFun y := (y.1, (wordEquiv (q D e) ((wordEquiv (q D e)).symm y.2.1 + maskW (q D e) (hW D e y.1)),
    y.2.2))
  invFun y := (y.1, (wordEquiv (q D e) ((wordEquiv (q D e)).symm y.2.1 + maskW (q D e) (hW D e y.1)),
    y.2.2))
  left_inv y := by simp [word_add_add_self]
  right_inv y := by simp [word_add_add_self]

omit [NeZero D] in
theorem adGate_eq_mul (c : DCtl D e) :
    adGate (q D e) (hW D e c) (dW D e c) (αW D e c) =
      crot (Qn D e) (dW D e c) (αW D e c) * (hadAt (q D e) (hW D e c) ⊗ₖ (1 : Matrix Bool Bool ℂ)) :=
  rfl

omit [NeZero D] in
theorem GA_eq : GA D e = GCr D e * GHh D e := by
  rw [GA, GCr, GHh, ctrl_mul_ctrl]; rfl

omit [NeZero D] in
theorem ctrl_negR₀ : ctrl (fun _ : DCtl D e => -((1 : Matrix (Fin (Qn D e) × Bool) _ ℂ) -
    (2 : ℂ) • (ket ((0 : Fin (Qn D e)), false) * (ket ((0 : Fin (Qn D e)), false))ᴴ))) =
    GN D e := by
  have hk : ket ((0 : Fin (Qn D e)), false) =
      basisEmb (fun _ : Unit => ((0 : Fin (Qn D e)), false)) := by
    ext p u; simp [ket, basisEmb]
  rw [hk, neg_refl_eq_diagonal (fun _ _ _ => rfl) (fun s => s = ((0 : Fin (Qn D e)), false))
    (fun s => ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩), GN,
    diagonal_prod_eq_ctrl (Γ := DCtl D e) (κ := Fin (Qn D e) × Bool)]

omit [NeZero D] in
theorem ctrl_R₁ : ctrl (fun _ : DCtl D e => (1 : Matrix (Fin (Qn D e) × Bool) _ ℂ) -
    (2 : ℂ) • (flagOne (Q := Qn D e) * (flagOne (Q := Qn D e))ᴴ)) = GR₁ D e := by
  have hk : flagOne (Q := Qn D e) = basisEmb (fun v : Fin (Qn D e) => (v, true)) := by
    ext p v; simp [flagOne, basisEmb]
  have hinj : Function.Injective (fun v : Fin (Qn D e) => (v, true)) := fun a b h => by
    simpa using h
  rw [hk, refl_eq_diagonal hinj (fun s => s.2 = true)
    (fun s => ⟨fun h => ⟨s.1, by ext <;> simp [h]⟩, fun ⟨v, h⟩ => by rw [← h]⟩), GR₁,
    diagonal_prod_eq_ctrl (Γ := DCtl D e) (κ := Fin (Qn D e) × Bool)]
  congr 1

omit [NeZero D] in
theorem ctrl_flagFlip : ctrl (fun _ : DCtl D e => permMat (flagFlip (Q := Qn D e))) =
    permMat (flipY D e) := by
  ext ⟨c, v, f⟩ ⟨c', v', f'⟩
  show (if c = c' then (if (v, f) = (v', !f') then (1 : ℂ) else 0) else 0) =
    if (c, (v, f)) = (c', (v', !f')) then 1 else 0
  by_cases h : c = c' <;> simp [h]

omit [NeZero D] in
theorem recU_eq_pieces (c : DCtl D e) : recU D e c.2.2.1 =
    permMat (flagFlip (Q := Qn D e)) *
      (adGate (q D e) (hW D e c) (dW D e c) (αW D e c) *
        -((1 : Matrix (Fin (Qn D e) × Bool) _ ℂ) -
          (2 : ℂ) • (ket ((0 : Fin (Qn D e)), false) * (ket ((0 : Fin (Qn D e)), false))ᴴ)) *
        (adGate (q D e) (hW D e c) (dW D e c) (αW D e c))ᴴ *
        ((1 : Matrix (Fin (Qn D e) × Bool) _ ℂ) -
          (2 : ℂ) • (flagOne (Q := Qn D e) * (flagOne (Q := Qn D e))ᴴ)) *
        adGate (q D e) (hW D e c) (dW D e c) (αW D e c)) := by
  show permMat flagFlip * oaaRound (adGate (q D e) (hW D e c) (dW D e c) (αW D e c)) _ _ = _
  rw [oaaRound]
  simp only [Matrix.mul_neg, Matrix.neg_mul]

omit [NeZero D] in
/-- **`ctrl U = X_f · A (-R₀) A† R₁ A`.** -/
theorem ctrl_recU_eq : ctrl (fun c : DCtl D e => recU D e c.2.2.1) =
    permMat (flipY D e) * (GA D e * GN D e * (GA D e)ᴴ * GR₁ D e * GA D e) := by
  have h1 : (fun c : DCtl D e => recU D e c.2.2.1) = fun c =>
      permMat (flagFlip (Q := Qn D e)) *
      (adGate (q D e) (hW D e c) (dW D e c) (αW D e c) *
        -((1 : Matrix (Fin (Qn D e) × Bool) _ ℂ) -
          (2 : ℂ) • (ket ((0 : Fin (Qn D e)), false) * (ket ((0 : Fin (Qn D e)), false))ᴴ)) *
        (adGate (q D e) (hW D e c) (dW D e c) (αW D e c))ᴴ *
        ((1 : Matrix (Fin (Qn D e) × Bool) _ ℂ) -
          (2 : ℂ) • (flagOne (Q := Qn D e) * (flagOne (Q := Qn D e))ᴴ)) *
        adGate (q D e) (hW D e c) (dW D e c) (αW D e c)) := funext (recU_eq_pieces D e)
  rw [h1, ← ctrl_flagFlip, ← ctrl_negR₀, ← ctrl_R₁, GA, ctrl_conjTranspose, ctrl_mul_ctrl,
    ctrl_mul_ctrl, ctrl_mul_ctrl, ctrl_mul_ctrl, ctrl_mul_ctrl]

/-! ### The Hadamards on the low bits -/

variable {D e}

/-- The controlled gates on the offset as gates on the bits, controlled by the rest. -/
def offE' : RegG D e ≃ (DCtl D e × Bool) × (Fin (q D e) → ZMod 2) :=
  (offE D e).trans (Equiv.prodComm _ _)

omit [NeZero D] in
theorem ctrl_kron_offE' (F : DCtl D e → Matrix (Fin (Qn D e)) (Fin (Qn D e)) ℂ) :
    ctrl (fun c : DCtl D e => F c ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      (ctrl fun s : DCtl D e × Bool => (F s.1).submatrix (wordEquiv (q D e)) (wordEquiv (q D e))).submatrix
        (offE' (D := D) (e := e)) offE' := by
  ext ⟨c, v, f⟩ ⟨c', v', f'⟩
  simp only [ctrl_apply, kroneckerMap_apply, one_apply, submatrix_apply, offE', offE,
    Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Equiv.apply_symm_apply, Prod.mk.injEq]
  by_cases h1 : c = c' <;> by_cases h2 : f = f' <;> simp [h1, h2]

omit [NeZero D] in
theorem kron_offE_eq (A : Matrix (Fin (q D e) → ZMod 2) (Fin (q D e) → ZMod 2) ℂ) :
    (A ⊗ₖ (1 : Matrix (DCtl D e × Bool) (DCtl D e × Bool) ℂ)).submatrix (offE D e) (offE D e) =
      (ctrl fun _ : DCtl D e × Bool => A).submatrix (offE' (D := D) (e := e)) offE' := by
  ext y y'
  simp only [kroneckerMap_apply, one_apply, ctrl_apply, submatrix_apply, offE', Equiv.trans_apply,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  split_ifs <;> simp

omit [NeZero D] in
/-- The mask flip as a controlled permutation of the offset bits. -/
theorem xorY_eq : permMat (xorY D e) =
    (ctrl fun s : DCtl D e × Bool => permMat (Equiv.addRight (maskW (q D e) (hW D e s.1)))).submatrix
      (offE' (D := D) (e := e)) offE' := by
  ext ⟨c, v, f⟩ ⟨c', v', f'⟩
  simp only [ctrl_apply, permMat, Matrix.of_apply, submatrix_apply, offE', offE, xorY,
    Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Equiv.coe_addRight, Prod.mk.injEq]
  by_cases h1 : c = c'
  · subst h1
    by_cases h2 : f = f'
    · subst h2
      simp only [and_true, true_and, ite_true]
      split_ifs with h3 h4 h4
      · exact (ite_eq_left h4).symm
      · exact absurd (by rw [h3, Equiv.symm_apply_apply]) h4
      · exact absurd (by rw [← h4, Equiv.apply_symm_apply]) h3
      · exact (ite_eq_right h4).symm
    · simp [h2]
  · simp [h1]

omit [NeZero D] in
/-- **The Hadamards on the low `h` bits**: `V^{⊗q}`, the mask flip, `V^{†⊗q}`. -/
theorem GHh_eq : GHh D e =
    (tpow (fun _ : Fin (q D e) => owEval vWord) ⊗ₖ
      (1 : Matrix (DCtl D e × Bool) (DCtl D e × Bool) ℂ)).submatrix (offE D e) (offE D e) *
    permMat (xorY D e) *
    (tpow (fun _ : Fin (q D e) => owEval (owAdj vWord)) ⊗ₖ
      (1 : Matrix (DCtl D e × Bool) (DCtl D e × Bool) ℂ)).submatrix (offE D e) (offE D e) := by
  rw [GHh, ctrl_kron_offE', xorY_eq, kron_offE_eq, kron_offE_eq, submatrix_mul_equiv,
    submatrix_mul_equiv, ctrl_mul_ctrl, ctrl_mul_ctrl]
  congr 2
  funext s
  rw [hadAt_conj, owEval_adj]

/-! ### The flag rotation -/

omit [NeZero D] in
/-- **The controlled flag rotation**: `S H` on the flag, the diagonal `GDg`, `(S H)†`. -/
theorem GCr_eq : GCr D e =
    (tpow (fun _ : Fin 1 => owEval wWord) ⊗ₖ
      (1 : Matrix (DCtl D e × Fin (Qn D e)) (DCtl D e × Fin (Qn D e)) ℂ)).submatrix
        (flagE D e) (flagE D e) * GDg D e *
    (tpow (fun _ : Fin 1 => owEval (owAdj wWord)) ⊗ₖ
      (1 : Matrix (DCtl D e × Fin (Qn D e)) (DCtl D e × Fin (Qn D e)) ℂ)).submatrix
        (flagE D e) (flagE D e) := by
  rw [← ctrl_flag_kron, ← ctrl_flag_kron, GCr, GDg, diagonal_prod_eq_ctrl, ctrl_mul_ctrl,
    ctrl_mul_ctrl, owEval_adj]
  congr 1; funext c
  rw [crot_eq]

end Pieces

end Elem

end LinearQuerySynthesis
