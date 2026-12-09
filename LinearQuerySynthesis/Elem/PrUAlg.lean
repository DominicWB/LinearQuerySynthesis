/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.PrPhase

/-!
# Gate-level interval preparations in elementary gates: `U` as a product of pieces

The stored-angle interval unitary `recUF` (`PrepF.lean`), controlled by the record word, as a
product of pieces each of which is a classical permutation, a diagonal, or one-qubit gates on the
offset or the flag, for general parameters; as in `Elem/DenseUAlg.lean` (`ryM_eq`, `crot_eq`,
`wWord` are reused).

* `pHW`, `pDW`, `pMW`, `pAW`: the width, length, residue and angle read from the record word.
* `pGHh`, `pGCr`, `pGA`, `pGN`, `pGR₁`, `pGDg`, `pFlipY`, `pXorY`.
* **`pCtrl_recU_eq`**: `ctrl U = X_f · A (-R₀) A† R₁ A` with `A = GCr · GHh`.
* **`pGHh_eq`**, **`pGCr_eq`**: the Hadamards on the low bits and the controlled flag rotation in
  one-qubit gates and a classical permutation or a diagonal.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix

section Pieces

variable (Tg : Type*) [Fintype Tg] [DecidableEq Tg] (pp : PPar)

/-- The interval width read by `U` from the gate fields. -/
noncomputable def pHW (c : PCt Tg pp) : ℕ := hFldG (Kh := pp.Kh) (b := pp.b) (splitR c.2.2.1)

/-- The interval length read by `U` from the record. -/
noncomputable def pDW (c : PCt Tg pp) : ℕ := dFld pp.K₂ pp.Qn pp.Bn (splitL c.2.2.1)

/-- The flag residue read by `U` from the gate fields. -/
noncomputable def pMW (c : PCt Tg pp) : ℕ := mFldG (Kh := pp.Kh) (b := pp.b) (splitR c.2.2.1)

/-- The flag angle `2π m/2^b`. -/
noncomputable def pAW (c : PCt Tg pp) : ℝ := 2 * Real.pi * (pMW Tg pp c : ℝ) / 2 ^ pp.b

/-- The stored-angle interval unitary of a record word. -/
noncomputable abbrev pU (w : Fin pp.KW → ZMod 2) : Matrix (Fin pp.Qn × Bool) (Fin pp.Qn × Bool) ℂ :=
  recUF pp.q pp.K₂ pp.Kh pp.b pp.Bn w

/-- The Hadamards on the low bits, controlled by the width. -/
noncomputable def pGHh : Matrix (PRg Tg pp) (PRg Tg pp) ℂ :=
  ctrl fun c : PCt Tg pp => hadAt pp.q (pHW Tg pp c) ⊗ₖ (1 : Matrix Bool Bool ℂ)

/-- The flag rotation on the offsets below the length, controlled by the record. -/
noncomputable def pGCr : Matrix (PRg Tg pp) (PRg Tg pp) ℂ :=
  ctrl fun c : PCt Tg pp => crot pp.Qn (pDW Tg pp c) (pAW Tg pp c)

/-- The attenuated preparation `A`, controlled by the record. -/
noncomputable def pGA : Matrix (PRg Tg pp) (PRg Tg pp) ℂ :=
  ctrl fun c : PCt Tg pp => adGate pp.q (pHW Tg pp c) (pDW Tg pp c) (pAW Tg pp c)

/-- The negated reflection `-R₀` about the clean offset and flag. -/
noncomputable def pGN : Matrix (PRg Tg pp) (PRg Tg pp) ℂ :=
  diagonal fun y : PRg Tg pp => sgn (if y.2 = ((0 : Fin pp.Qn), false) then 0 else 1)

/-- The reflection `R₁` about the flag `1`: `Z` on the flag. -/
noncomputable def pGR₁ : Matrix (PRg Tg pp) (PRg Tg pp) ℂ :=
  diagonal fun y : PRg Tg pp => sgn (bz y.2.2)

/-- The diagonal of `R_z(α)` on the flag for the offsets below the length. -/
noncomputable def pGDg : Matrix (PRg Tg pp) (PRg Tg pp) ℂ :=
  diagonal fun y : PRg Tg pp =>
    if (y.2.1 : ℕ) < pDW Tg pp y.1 then rz (pAW Tg pp y.1) (bz y.2.2) (bz y.2.2) else 1

/-- The flag flip of the register. -/
def pFlipY : Equiv.Perm (PRg Tg pp) where
  toFun y := (y.1, (y.2.1, !y.2.2))
  invFun y := (y.1, (y.2.1, !y.2.2))
  left_inv y := by simp
  right_inv y := by simp

/-- The flip of the offset bits below the width. -/
noncomputable def pXorY : Equiv.Perm (PRg Tg pp) where
  toFun y := (y.1, (wordEquiv pp.q ((wordEquiv pp.q).symm y.2.1 + maskW pp.q (pHW Tg pp y.1)),
    y.2.2))
  invFun y := (y.1, (wordEquiv pp.q ((wordEquiv pp.q).symm y.2.1 + maskW pp.q (pHW Tg pp y.1)),
    y.2.2))
  left_inv y := by simp [word_add_add_self]
  right_inv y := by simp [word_add_add_self]

theorem pGA_eq : pGA Tg pp = pGCr Tg pp * pGHh Tg pp := by
  rw [pGA, pGCr, pGHh, ctrl_mul_ctrl]; rfl

theorem pCtrl_negR₀ : ctrl (fun _ : PCt Tg pp => -((1 : Matrix (Fin pp.Qn × Bool) _ ℂ) -
    (2 : ℂ) • (ket ((0 : Fin pp.Qn), false) * (ket ((0 : Fin pp.Qn), false))ᴴ))) =
    pGN Tg pp := by
  have hk : ket ((0 : Fin pp.Qn), false) =
      basisEmb (fun _ : Unit => ((0 : Fin pp.Qn), false)) := by
    ext p u; simp [ket, basisEmb]
  rw [hk, neg_refl_eq_diagonal (fun _ _ _ => rfl) (fun s => s = ((0 : Fin pp.Qn), false))
    (fun s => ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩), pGN,
    diagonal_prod_eq_ctrl (Γ := PCt Tg pp) (κ := Fin pp.Qn × Bool)]

theorem pCtrl_R₁ : ctrl (fun _ : PCt Tg pp => (1 : Matrix (Fin pp.Qn × Bool) _ ℂ) -
    (2 : ℂ) • (flagOne (Q := pp.Qn) * (flagOne (Q := pp.Qn))ᴴ)) = pGR₁ Tg pp := by
  have hk : flagOne (Q := pp.Qn) = basisEmb (fun v : Fin pp.Qn => (v, true)) := by
    ext p v; simp [flagOne, basisEmb]
  have hinj : Function.Injective (fun v : Fin pp.Qn => (v, true)) := fun a b h => by
    simpa using h
  rw [hk, refl_eq_diagonal hinj (fun s => s.2 = true)
    (fun s => ⟨fun h => ⟨s.1, by ext <;> simp [h]⟩, fun ⟨v, h⟩ => by rw [← h]⟩), pGR₁,
    diagonal_prod_eq_ctrl (Γ := PCt Tg pp) (κ := Fin pp.Qn × Bool)]
  congr 1

omit [Fintype Tg] in
theorem pCtrl_flagFlip : ctrl (fun _ : PCt Tg pp => permMat (flagFlip (Q := pp.Qn))) =
    permMat (pFlipY Tg pp) := by
  ext ⟨c, v, f⟩ ⟨c', v', f'⟩
  show (if c = c' then (if (v, f) = (v', !f') then (1 : ℂ) else 0) else 0) =
    if (c, (v, f)) = (c', (v', !f')) then 1 else 0
  by_cases h : c = c' <;> simp [h]

omit [Fintype Tg] [DecidableEq Tg] in
theorem pRecU_eq_pieces (c : PCt Tg pp) : pU pp c.2.2.1 =
    permMat (flagFlip (Q := pp.Qn)) *
      (adGate pp.q (pHW Tg pp c) (pDW Tg pp c) (pAW Tg pp c) *
        -((1 : Matrix (Fin pp.Qn × Bool) _ ℂ) -
          (2 : ℂ) • (ket ((0 : Fin pp.Qn), false) * (ket ((0 : Fin pp.Qn), false))ᴴ)) *
        (adGate pp.q (pHW Tg pp c) (pDW Tg pp c) (pAW Tg pp c))ᴴ *
        ((1 : Matrix (Fin pp.Qn × Bool) _ ℂ) -
          (2 : ℂ) • (flagOne (Q := pp.Qn) * (flagOne (Q := pp.Qn))ᴴ)) *
        adGate pp.q (pHW Tg pp c) (pDW Tg pp c) (pAW Tg pp c)) := by
  show permMat flagFlip * oaaRound (adGate pp.q (pHW Tg pp c) (pDW Tg pp c) (pAW Tg pp c)) _ _ = _
  rw [oaaRound]
  simp only [Matrix.mul_neg, Matrix.neg_mul]

/-- **`ctrl U = X_f · A (-R₀) A† R₁ A`.** -/
theorem pCtrl_recU_eq : ctrl (fun c : PCt Tg pp => pU pp c.2.2.1) =
    permMat (pFlipY Tg pp) * (pGA Tg pp * pGN Tg pp * (pGA Tg pp)ᴴ * pGR₁ Tg pp * pGA Tg pp) := by
  have h1 : (fun c : PCt Tg pp => pU pp c.2.2.1) = fun c =>
      permMat (flagFlip (Q := pp.Qn)) *
      (adGate pp.q (pHW Tg pp c) (pDW Tg pp c) (pAW Tg pp c) *
        -((1 : Matrix (Fin pp.Qn × Bool) _ ℂ) -
          (2 : ℂ) • (ket ((0 : Fin pp.Qn), false) * (ket ((0 : Fin pp.Qn), false))ᴴ)) *
        (adGate pp.q (pHW Tg pp c) (pDW Tg pp c) (pAW Tg pp c))ᴴ *
        ((1 : Matrix (Fin pp.Qn × Bool) _ ℂ) -
          (2 : ℂ) • (flagOne (Q := pp.Qn) * (flagOne (Q := pp.Qn))ᴴ)) *
        adGate pp.q (pHW Tg pp c) (pDW Tg pp c) (pAW Tg pp c)) := funext (pRecU_eq_pieces Tg pp)
  rw [h1, ← pCtrl_flagFlip, ← pCtrl_negR₀, ← pCtrl_R₁, pGA, ctrl_conjTranspose, ctrl_mul_ctrl,
    ctrl_mul_ctrl, ctrl_mul_ctrl, ctrl_mul_ctrl, ctrl_mul_ctrl]

/-! ### The Hadamards on the low bits -/

variable {Tg pp}

/-- The controlled gates on the offset as gates on the bits, controlled by the rest. -/
def pOffE' : PRg Tg pp ≃ (PCt Tg pp × Bool) × (Fin pp.q → ZMod 2) :=
  (pOffE Tg pp).trans (Equiv.prodComm _ _)

omit [Fintype Tg] in
theorem pCtrl_kron_offE' (F : PCt Tg pp → Matrix (Fin pp.Qn) (Fin pp.Qn) ℂ) :
    ctrl (fun c : PCt Tg pp => F c ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      (ctrl fun s : PCt Tg pp × Bool =>
        (F s.1).submatrix (wordEquiv pp.q) (wordEquiv pp.q)).submatrix
        (pOffE' (Tg := Tg) (pp := pp)) pOffE' := by
  ext ⟨c, v, f⟩ ⟨c', v', f'⟩
  simp only [ctrl_apply, kroneckerMap_apply, one_apply, submatrix_apply, pOffE', pOffE,
    Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Equiv.apply_symm_apply, Prod.mk.injEq]
  by_cases h1 : c = c' <;> by_cases h2 : f = f' <;> simp [h1, h2]

omit [Fintype Tg] in
theorem pKron_offE_eq (A : Matrix (Fin pp.q → ZMod 2) (Fin pp.q → ZMod 2) ℂ) :
    (A ⊗ₖ (1 : Matrix (PCt Tg pp × Bool) (PCt Tg pp × Bool) ℂ)).submatrix (pOffE Tg pp)
        (pOffE Tg pp) =
      (ctrl fun _ : PCt Tg pp × Bool => A).submatrix (pOffE' (Tg := Tg) (pp := pp)) pOffE' := by
  ext y y'
  simp only [kroneckerMap_apply, one_apply, ctrl_apply, submatrix_apply, pOffE', Equiv.trans_apply,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  split_ifs <;> simp

omit [Fintype Tg] in
/-- The mask flip as a controlled permutation of the offset bits. -/
theorem pXorY_eq : permMat (pXorY Tg pp) =
    (ctrl fun s : PCt Tg pp × Bool =>
      permMat (Equiv.addRight (maskW pp.q (pHW Tg pp s.1)))).submatrix
      (pOffE' (Tg := Tg) (pp := pp)) pOffE' := by
  ext ⟨c, v, f⟩ ⟨c', v', f'⟩
  simp only [ctrl_apply, permMat, Matrix.of_apply, submatrix_apply, pOffE', pOffE, pXorY,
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

/-- **The Hadamards on the low `h` bits**: `V^{⊗q}`, the mask flip, `V^{†⊗q}`. -/
theorem pGHh_eq : pGHh Tg pp =
    (tpow (fun _ : Fin pp.q => owEval vWord) ⊗ₖ
      (1 : Matrix (PCt Tg pp × Bool) (PCt Tg pp × Bool) ℂ)).submatrix (pOffE Tg pp)
        (pOffE Tg pp) *
    permMat (pXorY Tg pp) *
    (tpow (fun _ : Fin pp.q => owEval (owAdj vWord)) ⊗ₖ
      (1 : Matrix (PCt Tg pp × Bool) (PCt Tg pp × Bool) ℂ)).submatrix (pOffE Tg pp)
        (pOffE Tg pp) := by
  rw [pGHh, pCtrl_kron_offE', pXorY_eq, pKron_offE_eq, pKron_offE_eq, submatrix_mul_equiv,
    submatrix_mul_equiv, ctrl_mul_ctrl, ctrl_mul_ctrl]
  congr 2
  funext s
  rw [hadAt_conj, owEval_adj]

/-! ### The flag rotation -/

/-- **The controlled flag rotation**: `S H` on the flag, the diagonal `GDg`, `(S H)†`. -/
theorem pGCr_eq : pGCr Tg pp =
    (tpow (fun _ : Fin 1 => owEval wWord) ⊗ₖ
      (1 : Matrix (PCt Tg pp × Fin pp.Qn) (PCt Tg pp × Fin pp.Qn) ℂ)).submatrix
        (pFlagE Tg pp) (pFlagE Tg pp) * pGDg Tg pp *
    (tpow (fun _ : Fin 1 => owEval (owAdj wWord)) ⊗ₖ
      (1 : Matrix (PCt Tg pp × Fin pp.Qn) (PCt Tg pp × Fin pp.Qn) ℂ)).submatrix
        (pFlagE Tg pp) (pFlagE Tg pp) := by
  rw [← pCtrl_flag_kron, ← pCtrl_flag_kron, pGCr, pGDg, diagonal_prod_eq_ctrl, ctrl_mul_ctrl,
    ctrl_mul_ctrl, owEval_adj]
  congr 1; funext c
  rw [crot_eq]

end Pieces

end Elem

end LinearQuerySynthesis
