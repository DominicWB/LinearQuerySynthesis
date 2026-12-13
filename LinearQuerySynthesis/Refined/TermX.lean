/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.StageX
import LinearQuerySynthesis.TerminalCircuitF

/-!
# The terminal with coefficient preparations (Appendix H.2)

The flagged terminal `termCF` of the equal-register construction with the column preparation `PrepX.stdPrepS` of a
`PrepFamX`: the flag of the preparation is a flag register `F` (the flag and the rotation
workspace), and its interval unitaries and phase gates are right only approximately, on the clean
input. The uniform-row unitary `uRowGateE` and the attenuation rotation `attGateE` stay explicit
gates.

* `TWX`, `TRegX`, `eTX`, `eAX`, `eTsX`, `tw₀X`, `tPortX`, `tSwapX`: the registers with the flag
  register.
* `unampTX`, **`termCX`** (`queries_termCX`: `2(2q+1)`, `106` at `q = 26`), `isUnitary_termCX`,
  `evalW_termCX`, `termCX_tagsIn`.
* `termWordRX`: the words of the two lookups from the terminal records, with the record words of
  the `PrepFamX`.
* `colTX_err`: the clean columns of the lifted preparation are within `ε_U + ε_Φ` of the record
  states, in operator norm (the columns of different inputs are orthogonal).
* **`termCX_boundR`**: the compressed block of `termCX P t₁ t₂ 26` is within
  `L_{26} (ν + ε_U + ε_Φ)` of `U`, for terminal records within `ν`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix PrepX

section Registers

/-- The terminal work with a flag register: output index, failure flag, attenuation flag, the
scratch with the flag register. -/
abbrev TWX (d K₁ KW Q : ℕ) (F : Type*) := ((Fin d × Bool) × Bool) × ScrX K₁ KW Q F

/-- The terminal registers with a flag register: the index register, then the work. -/
abbrev TRegX (d L K₁ KW Q : ℕ) (F : Type*) := (Fin d ⊕ Fin L) × TWX d K₁ KW Q F

abbrev ExtAX (d L K₁ KW Q : ℕ) (F : Type*) := (Fin d ⊕ Fin L) × ((Fin d × Bool) × ScrX K₁ KW Q F)

abbrev ExtWX (K₁ KW Q : ℕ) (F : Type*) := (Bool × Bool) × ScrX K₁ KW Q F

variable {d L K₁ KW Q : ℕ} {F : Type*}

/-- The column preparation's sub-register: output index and failure flag, with the scratch. -/
def eTX : TRegX d L K₁ KW Q F ≃ ExtT d L × XReg (Fin d × Bool) K₁ KW Q F where
  toFun y := ((y.1, y.2.1.2), ((y.2.1.1, y.2.2.1), y.2.2.2))
  invFun p := (p.1.1, ((p.2.1.1, p.1.2), (p.2.1.2, p.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The attenuation flag. -/
def eAX : TRegX d L K₁ KW Q F ≃ ExtAX d L K₁ KW Q F × Bool where
  toFun y := ((y.1, (y.2.1.1, y.2.2)), y.2.1.2)
  invFun p := (p.1.1, ((p.1.2.1, p.2), p.1.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The output index and the index register. -/
def eTsX : TRegX d L K₁ KW Q F ≃ ExtWX K₁ KW Q F × (Fin d × (Fin d ⊕ Fin L)) where
  toFun y := (((y.2.1.1.2, y.2.1.2), y.2.2), (y.2.1.1.1, y.1))
  invFun p := (p.2.2, (((p.2.1, p.1.1.1), p.1.1.2), p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The clean terminal work. -/
def tw₀X [NeZero d] [NeZero Q] (f₀ : F) : TWX d K₁ KW Q F := (((0, false), false), scr₀X f₀)

/-- The terminal data port. -/
def tPortX [NeZero d] [NeZero Q] (f₀ : F) (j : Fin d) : TRegX d L K₁ KW Q F := (Sum.inl j, tw₀X f₀)

theorem tPortX_injective [NeZero d] [NeZero Q] (f₀ : F) :
    Function.Injective (tPortX (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) f₀) := by
  intro j j' h; simpa [tPortX] using h

/-- The exchange of the output index into the index register. -/
noncomputable def tSwapX : Equiv.Perm (TRegX d L K₁ KW Q F) :=
  eTsX.trans ((Equiv.prodCongr (Equiv.refl _) (decEquiv ⟨Sum.inl, Sum.inl_injective⟩)).trans
    eTsX.symm)

end Registers

section Circuit

variable {T : Type*} {d L K₁ KW Q B : ℕ} [NeZero d] [NeZero Q] {F : Type*} [Fintype F]
  [DecidableEq F] (P : PrepFamX KW Q B F)

/-- The fixed gates of the terminal after the column preparation: the adjoint uniform row, the
attenuation and the exchange. -/
noncomputable def tFixX : Matrix (TRegX d L K₁ KW Q F) (TRegX d L K₁ KW Q F) ℂ :=
  permMat tSwapX * (ctrl fun _ : ExtAX d L K₁ KW Q F => attGateE (termAtt d)).submatrix eAX eAX *
    liftR (uRowGateE d L)ᴴ

theorem tFixX_mem : tFixX (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) (F := F) ∈
    unitaryGroup _ ℂ := by
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (permMat_mem_unitaryGroup _)
    (WCirc.submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup fun _ => attGateE_mem _) _))
    (liftR_mem_unitaryGroup ?_)
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem (uRowGateE_mem d L)

/-- The unamplified terminal circuit with the preparation of a `PrepFamX` and the explicit
gates. -/
noncomputable def unampTX (t₁ t₂ : T) : WCirc T (K₁ + KW) (TRegX d L K₁ KW Q F) :=
  .seq (.lift eTX (stdPrepS P codeT t₁ t₂))
    (.seq (.gate (liftR (uRowGateE d L)ᴴ))
      (.seq (.gate ((ctrl fun _ : ExtAX d L K₁ KW Q F => attGateE (termAtt d)).submatrix eAX eAX))
        (.gate (permMat tSwapX))))

/-- The terminal data port as a matrix. -/
noncomputable def tPortMX : Matrix (TRegX d L K₁ KW Q F) (Fin d) ℂ := basisEmb (tPortX P.f₀)

theorem tPortMX_isometry :
    (tPortMX (d := d) (L := L) (K₁ := K₁) P)ᴴ * tPortMX (d := d) (L := L) (K₁ := K₁) P = 1 :=
  basisEmb_isometry (tPortX_injective P.f₀)

/-- **The terminal with coefficient preparations**: `q` rounds of amplification of `unampTX`. -/
noncomputable def termCX (t₁ t₂ : T) : ℕ → WCirc T (K₁ + KW) (TRegX d L K₁ KW Q F)
  | 0 => unampTX P t₁ t₂
  | q + 1 => .seq (termCX t₁ t₂ q) (.seq (.gate (1 - (2 : ℂ) •
      (tPortMX (d := d) (L := L) (K₁ := K₁) P * (tPortMX (d := d) (L := L) (K₁ := K₁) P)ᴴ)))
      (.seq (unampTX P t₁ t₂).adj (.seq (.gate (-(1 - (2 : ℂ) •
        (tPortMX (d := d) (L := L) (K₁ := K₁) P * (tPortMX (d := d) (L := L) (K₁ := K₁) P)ᴴ))))
        (unampTX P t₁ t₂))))

theorem queries_unampTX (t₁ t₂ : T) :
    (unampTX (d := d) (L := L) (K₁ := K₁) P t₁ t₂).queries = 2 := by
  simp [unampTX, stdPrepS_queries]

/-- **The terminal query count**: `2(2q+1)`, i.e. `106` at `q = 26`. -/
theorem queries_termCX (t₁ t₂ : T) (q : ℕ) :
    (termCX (d := d) (L := L) (K₁ := K₁) P t₁ t₂ q).queries = 2 * (2 * q + 1) := by
  induction q with
  | zero => exact queries_unampTX P t₁ t₂
  | succ q ih => simp [termCX, ih, queries_unampTX]; ring

theorem isUnitary_unampTX (t₁ t₂ : T) :
    (unampTX (d := d) (L := L) (K₁ := K₁) P t₁ t₂).IsUnitary := by
  refine ⟨WCirc.isUnitary_lift _ (stdPrepS_isUnitary _ _ _ _), liftR_mem_unitaryGroup ?_,
    WCirc.submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup fun _ => attGateE_mem _) _,
    permMat_mem_unitaryGroup _⟩
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem (uRowGateE_mem d L)

theorem isUnitary_termCX (t₁ t₂ : T) (q : ℕ) :
    (termCX (d := d) (L := L) (K₁ := K₁) P t₁ t₂ q).IsUnitary := by
  have hneg : -(1 - (2 : ℂ) • (tPortMX (d := d) (L := L) (K₁ := K₁) P *
      (tPortMX (d := d) (L := L) (K₁ := K₁) P)ᴴ)) ∈ unitaryGroup _ ℂ := by
    have h := reflection_mem_unitaryGroup (tPortMX_isometry (d := d) (L := L) (K₁ := K₁) P)
    rw [mem_unitaryGroup_iff] at h ⊢
    rw [star_neg, neg_mul_neg]; exact h
  induction q with
  | zero => exact isUnitary_unampTX P t₁ t₂
  | succ q ih =>
    exact ⟨ih, reflection_mem_unitaryGroup (tPortMX_isometry (d := d) (L := L) (K₁ := K₁) P),
      WCirc.isUnitary_adj (isUnitary_unampTX P t₁ t₂), hneg, isUnitary_unampTX P t₁ t₂⟩

/-- The amplified terminal is `(-G)^q W`. -/
theorem evalW_termCX (G : T → TRegX d L K₁ KW Q F → Fin (K₁ + KW) → ZMod 2) (t₁ t₂ : T)
    (q : ℕ) :
    (termCX P t₁ t₂ q).evalW G =
      (-groverIterate ((unampTX P t₁ t₂).evalW G) (tPortMX (d := d) (L := L) (K₁ := K₁) P)
        (tPortMX (d := d) (L := L) (K₁ := K₁) P)) ^ q * (unampTX P t₁ t₂).evalW G := by
  have hU := WCirc.evalW_mem_unitaryGroup G (isUnitary_unampTX (d := d) (L := L) (K₁ := K₁)
    P t₁ t₂)
  have hUU : (unampTX P t₁ t₂).evalW G * ((unampTX P t₁ t₂).evalW G)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using hU.2
  have hround : (unampTX P t₁ t₂).evalW G * (-(1 - (2 : ℂ) • (tPortMX (d := d) (L := L) (K₁ := K₁) P *
      (tPortMX (d := d) (L := L) (K₁ := K₁) P)ᴴ))) * ((unampTX P t₁ t₂).evalW G)ᴴ *
      (1 - (2 : ℂ) • (tPortMX (d := d) (L := L) (K₁ := K₁) P * (tPortMX (d := d) (L := L) (K₁ := K₁) P)ᴴ)) =
      -groverIterate ((unampTX P t₁ t₂).evalW G) (tPortMX (d := d) (L := L) (K₁ := K₁) P)
        (tPortMX (d := d) (L := L) (K₁ := K₁) P) := by
    rw [groverIterate, conjTranspose_mul]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((unampTX P t₁ t₂).evalW G) (((unampTX P t₁ t₂).evalW G)ᴴ), hUU,
      Matrix.one_mul]
    module
  induction q with
  | zero => simp [termCX]
  | succ q ih =>
    rw [termCX, WCirc.evalW, WCirc.evalW, WCirc.evalW, WCirc.evalW, WCirc.evalW_adj, ih, pow_succ',
      ← hround]
    simp only [WCirc.evalW, Matrix.mul_assoc]

theorem unampTX_tagsIn (t₁ t₂ : T) :
    (unampTX (d := d) (L := L) (K₁ := K₁) P t₁ t₂).TagsIn fun t => t = t₁ ∨ t = t₂ :=
  ⟨WCirc.tagsIn_lift _ (stdPrepS_tagsIn _ _ _ _), trivial, trivial, trivial⟩

theorem termCX_tagsIn (t₁ t₂ : T) (q : ℕ) :
    (termCX (d := d) (L := L) (K₁ := K₁) P t₁ t₂ q).TagsIn fun t => t = t₁ ∨ t = t₂ := by
  induction q with
  | zero => exact unampTX_tagsIn P t₁ t₂
  | succ q ih =>
    exact ⟨ih, trivial, WCirc.tagsIn_adj (unampTX_tagsIn P t₁ t₂), trivial,
      unampTX_tagsIn P t₁ t₂⟩

/-- The unamplified terminal is the fixed gates after the lifted preparation. -/
theorem evalW_unampTX (G : T → TRegX d L K₁ KW Q F → Fin (K₁ + KW) → ZMod 2) (t₁ t₂ : T) :
    (unampTX P t₁ t₂).evalW G =
      tFixX * (WCirc.lift eTX (stdPrepS P codeT t₁ t₂)).evalW G := by
  simp only [unampTX, tFixX, WCirc.evalW]

end Circuit

section Bound

/-- A row of `basisEmb e` applied on the left reads the row `e x`. -/
theorem basisEmb_ct_mul_apply {X Y Z : Type*} [Fintype Y] [DecidableEq Y] (e : X → Y)
    (M : Matrix Y Z ℂ) (x : X) (z : Z) : ((basisEmb e)ᴴ * M) x z = M (e x) z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e x)]
  · simp [basisEmb]
  · intro y _ hy; simp [basisEmb, hy]
  · simp

variable {T : Type*} [DecidableEq T] {d L K₁ KW Q : ℕ} [NeZero d] [NeZero Q] {B : ℕ} [NeZero B]
  {F : Type*} [Fintype F] [DecidableEq F] (P : PrepFamX KW Q B F)

/-- **The terminal words from records**, with the record words of a `PrepFamX`: the column
records `rt` at the tags `t₁, t₂`. -/
def termWordRX (rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)) (t₁ t₂ : T) (t : T)
    (y : TRegX d L K₁ KW Q F) : Fin (K₁ + KW) → ZMod 2 :=
  if t = t₁ then wordX₁ P codeT (rt y.1) lgT y.2.2.2.1
  else if t = t₂ then wordX₂ P decT (rt y.1) y.2.2.1.1
  else 0

omit [DecidableEq T] [NeZero B] in
theorem uRowGateE_adj_applyX (j : Fin d) :
    (uRowGateE d L)ᴴ (Sum.inl 0) (Sum.inl j) = ((Real.sqrt d : ℝ) : ℂ)⁻¹ := by
  rw [conjTranspose_apply, ← mul_ket_apply' (uRowGateE d L) (Sum.inl j) (Sum.inl 0),
    uRowGateE_col]
  simp only [uRow, Matrix.of_apply]
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

omit [DecidableEq T] [NeZero B] [Fintype F] [DecidableEq F] in
/-- The swap of the output index into the index register sends the clean output at index `0`
to the data port. -/
theorem tSwapX_inv (f₀ : F) (i : Fin d) :
    (tSwapX (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) (F := F))⁻¹ (tPortX f₀ i) =
      ((Sum.inl 0, (((i, false), false), scr₀X f₀)) : TRegX d L K₁ KW Q F) := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  have h1 : eTsX ((Sum.inl 0, (((i, false), false), scr₀X f₀)) : TRegX d L K₁ KW Q F) =
      (((false, false), scr₀X f₀), (i, Sum.inl 0)) := rfl
  have h2 : (decEquiv ⟨Sum.inl, Sum.inl_injective⟩) (i, (Sum.inl 0 : Fin d ⊕ Fin L)) =
      (0, Sum.inl i) := decFun_code ⟨Sum.inl, Sum.inl_injective⟩ i 0
  rw [tSwapX, Equiv.trans_apply, Equiv.trans_apply, h1, Equiv.prodCongr_apply, Prod.map_apply, h2]
  rfl

omit [DecidableEq T] [NeZero B] in
/-- The row functional of the fixed gates after the column preparation. -/
theorem tRowX_apply (f₀ : F) (i : Fin d) (r : TRegX d L K₁ KW Q F) :
    (tFixX : Matrix (TRegX d L K₁ KW Q F) (TRegX d L K₁ KW Q F) ℂ) (tPortX f₀ i) r =
      if r.2.1.1 = (i, false) ∧ r.2.2 = scr₀X f₀ then
        attGateE (termAtt d) false r.2.1.2 * (uRowGateE d L)ᴴ (Sum.inl 0) r.1 else 0 := by
  rw [tFixX, Matrix.mul_assoc, permMat_mul_apply, tSwapX_inv, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_eq_single (Sum.inl 0)]
  · rw [Finset.sum_eq_single r.2]
    · obtain ⟨r1, ⟨⟨o, at'⟩, sc⟩⟩ := r
      simp only [liftR, Matrix.of_apply, Matrix.submatrix_apply, ctrl_apply, eAX, Equiv.coe_fn_mk,
        ite_true, Prod.mk.injEq, true_and]
      by_cases h : o = (i, false) ∧ sc = scr₀X f₀
      · obtain ⟨rfl, rfl⟩ := h; simp
      · rw [ite_eq_right h, ite_eq_right]
        · simp
        · rintro ⟨h1, h2⟩; exact h ⟨h1.symm, h2.symm⟩
    · intro m2 _ hm2; simp [liftR, hm2]
    · simp
  · intro m1 _ hm1
    refine Finset.sum_eq_zero fun m2 _ => ?_
    simp only [liftR, Matrix.of_apply, Matrix.submatrix_apply, ctrl_apply, eAX, Equiv.coe_fn_mk,
      Prod.mk.injEq]
    rw [ite_eq_right, zero_mul]
    rintro ⟨h1, -⟩; exact hm1 h1.symm
  · simp

/-- The ideal clean columns of the lifted preparation: the record state of the column `j`. -/
noncomputable def colIdX (rt : Fin d → Recs (Fin d ⊕ Unit)) :
    Matrix (TRegX d L K₁ KW Q F) (Fin d) ℂ :=
  Matrix.of fun p j => (ketC ((Sum.inl j, false) : ExtT d L)
    (∑ x, recAmp Q B (rt j) x • ket (xClean (K₁ := K₁) (K₂ := KW) (Q := Q) P.f₀ (lgT x))))
    (eTX p) ()

/-- The ideal clean columns, entry by entry. -/
theorem colIdX_apply (rt : Fin d → Recs (Fin d ⊕ Unit)) (p : TRegX d L K₁ KW Q F) (j : Fin d) :
    colIdX P rt p j =
      ∑ x, recAmp Q B (rt j) x * (if p = (Sum.inl j, ((lgT x, false), scr₀X P.f₀)) then 1 else 0) := by
  simp only [colIdX, Matrix.of_apply, ketC, Matrix.sum_apply, Matrix.smul_apply, ket,
    smul_eq_mul]
  by_cases h' : (eTX p).1 = ((Sum.inl j, false) : ExtT d L)
  · rw [ite_eq_left h']
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine if_congr ?_ rfl rfl
    obtain ⟨p1, ⟨⟨o, at'⟩, ⟨⟨lb, ⟨rc, pd⟩⟩, ⟨off, fl⟩⟩⟩⟩ := p
    simp only [eTX, Equiv.coe_fn_mk, xClean, scr₀X, Prod.mk.injEq] at h' ⊢
    tauto
  · rw [ite_eq_right h']
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact h' rfl

/-- **The ideal block of the terminal**: the fixed gates after the ideal clean columns give
`a (rowCtrl r · colCtrl b)` with the attenuation `a`, the uniform row and the record amplitudes. -/
theorem blockIdX (rt : Fin d → Recs (Fin d ⊕ Unit)) (ha0 : 0 ≤ termAtt d)
    (ha1 : termAtt d ≤ 1) :
    (tPortMX (d := d) (L := L) (K₁ := K₁) P)ᴴ * (tFixX * colIdX (L := L) (K₁ := K₁) P rt) =
      ((termAtt d : ℝ) : ℂ) • (rowCtrl (fun (_ : Fin d) (_ : Fin d) => ((Real.sqrt d : ℝ) : ℂ)⁻¹) *
        colCtrl (fun j i => recAmp Q B (rt j) (Sum.inl i))) := by
  rw [tPortMX, rowCtrl_mul_colCtrl]
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [basisEmb_ct_mul_apply, Matrix.mul_apply]
  simp only [colIdX_apply, tRowX_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single (Sum.inl i)]
  · simp only [lgT, and_self, ite_true, attGateE_ff ha0 ha1, uRowGateE_adj_applyX]
    ring
  · intro x _ hx
    rw [ite_eq_right, zero_mul]
    rintro ⟨h, -⟩
    apply hx
    rcases x with i' | u
    · simp only [lgT, Prod.mk.injEq, and_true] at h; rw [h]
    · simp [lgT] at h
  · simp

/-- **The clean columns of the lifted preparation**: with the words of valid records, the lifted
preparation maps the data port to within `ε_U + ε_Φ` of the ideal clean columns, in operator norm
(the columns of different inputs keep their index, so they are orthogonal). -/
theorem colTX_err {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)} (hKT : 2 * d ≤ 2 ^ K₁)
    (hv : ∀ j, (rt (Sum.inl j)).Valid Q B) {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(WCirc.lift eTX (stdPrepS P codeT t₁ t₂)).evalW (termWordRX P rt t₁ t₂) *
        tPortMX (d := d) (L := L) (K₁ := K₁) P - colIdX (L := L) (K₁ := K₁) P (fun j => rt (Sum.inl j))‖ ≤
      P.εU + P.εΦ := by
  set G := termWordRX (d := d) (L := L) (K₁ := K₁) P rt t₁ t₂ with hG
  -- the preparation at the control of the input `j`
  set S : Fin d → Matrix (XReg (Fin d × Bool) K₁ KW Q F) (XReg (Fin d × Bool) K₁ KW Q F) ℂ :=
    fun j => (stdPrepS P codeT t₁ t₂).evalW
      (fun t y' => G t (eTX.symm (((Sum.inl j, false) : ExtT d L), y'))) with hS
  set D : Fin d → Matrix (XReg (Fin d × Bool) K₁ KW Q F) Unit ℂ := fun j =>
    S j * ket (xClean (K₁ := K₁) (K₂ := KW) (Q := Q) P.f₀ ((0 : Fin d), false)) -
      ∑ x, recAmp Q B (rt (Sum.inl j)) x • ket (xClean (K₁ := K₁) (K₂ := KW) (Q := Q) P.f₀ (lgT x))
    with hD
  have hDn : ∀ j, ‖D j‖ ≤ P.εU + P.εΦ := fun j =>
    stdPrepS_cleanR P (codeT (d := d) (K₁ := K₁)) (codeT_injective hKT) (zcode_self _) t₁ t₂ (hv j)
      lgT_injective (decT_codeT hKT) _ (fun t => by simp only [hG, termWordRX, ite_true]; rfl)
      (fun x => by simp only [hG, termWordRX, ite_eq_right ht.symm, ite_true]; rfl)
  -- the entries of the difference
  have hE : ∀ p j, ((WCirc.lift eTX (stdPrepS P codeT t₁ t₂)).evalW G *
      tPortMX (d := d) (L := L) (K₁ := K₁) P - colIdX (L := L) (K₁ := K₁) P (fun j => rt (Sum.inl j))) p j =
      ketC ((Sum.inl j, false) : ExtT d L) (D j) (eTX p) () := by
    intro p j
    rw [Matrix.sub_apply, tPortMX, Matrix.mul_apply]
    have e1 : ∑ q, (WCirc.lift eTX (stdPrepS P codeT t₁ t₂)).evalW G p q *
        basisEmb (tPortX P.f₀) q j = ((WCirc.lift eTX (stdPrepS P codeT t₁ t₂)).evalW G *
          (ket (tPortX (L := L) (K₁ := K₁) (KW := KW) P.f₀ j) :
            Matrix (TRegX d L K₁ KW Q F) Unit ℂ)) p () := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [basisEmb, ket, Matrix.of_apply]
    rw [e1, WCirc.evalW_lift, submatrix_equiv_mul_ket]
    have he : eTX (tPortX (L := L) (K₁ := K₁) (KW := KW) P.f₀ j) =
        (((Sum.inl j, false) : ExtT d L),
          xClean (K₁ := K₁) (K₂ := KW) (Q := Q) P.f₀ ((0 : Fin d), false)) := rfl
    rw [he, ket_pair, ctrl_mul_ketC, colIdX, Matrix.of_apply]
    simp only [ketC, Matrix.of_apply, hD, hS, Matrix.sub_apply]
    split_ifs <;> simp
  refine norm_le_of_orthogonal_cols (fun j j' hjj' => ?_) (by linarith [P.εU_nonneg, P.εΦ_nonneg])
    (fun j => ?_)
  · refine Finset.sum_eq_zero fun p _ => ?_
    rw [hE, hE]
    simp only [ketC, Matrix.of_apply]
    by_cases h1 : (eTX p).1 = ((Sum.inl j, false) : ExtT d L)
    · have h2 : ¬ (eTX p).1 = ((Sum.inl j', false) : ExtT d L) := by
        rw [h1]; intro h; apply hjj'; simpa using h
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, star_zero, zero_mul]
  · simp only [hE]
    have e2 : ∑ p : TRegX d L K₁ KW Q F, ‖ketC ((Sum.inl j, false) : ExtT d L) (D j) (eTX p) ()‖ ^ 2 =
        ∑ q : ExtT d L × XReg (Fin d × Bool) K₁ KW Q F, ‖ketC ((Sum.inl j, false) : ExtT d L) (D j) q ()‖ ^ 2 :=
      Equiv.sum_comp eTX (fun q => ‖ketC ((Sum.inl j, false) : ExtT d L) (D j) q ()‖ ^ 2)
    rw [e2, Fintype.sum_prod_type]
    simp only [ketC, Matrix.of_apply]
    have e3 : ∀ a : ExtT d L, ∑ y : XReg (Fin d × Bool) K₁ KW Q F,
        ‖(if a = ((Sum.inl j, false) : ExtT d L) then D j y () else 0)‖ ^ 2 =
        if a = ((Sum.inl j, false) : ExtT d L) then ∑ y, ‖D j y ()‖ ^ 2 else 0 := by
      intro a; split_ifs <;> simp
    simp only [e3, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine (sum_col_normSq_le (D j)).trans ?_
    have := hDn j
    have h0 : 0 ≤ ‖D j‖ := norm_nonneg _
    nlinarith

/-- **The terminal bound with coefficient preparations**: for terminal records within `ν` of the
columns of `U/2`, the compressed block of `termCX P t₁ t₂ 26` is within `L_{26} (ν + ε_U + ε_Φ)`
of `U`. -/
theorem termCX_boundR (hd1 : 1 ≤ d) (hd : d < 256) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (hKT : 2 * d ≤ 2 ^ K₁)
    {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)}
    (hv : ∀ j, (rt (Sum.inl j)).Valid Q B) {ν : ℝ} (hν : 0 ≤ ν)
    (hacc : ∀ j, ∑ i, ‖recAmp Q B (rt (Sum.inl j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤ ν ^ 2)
    {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMX (d := d) (L := L) (K₁ := K₁) P)ᴴ *
        (termCX P t₁ t₂ 26).evalW (termWordRX P rt t₁ t₂) *
        tPortMX (d := d) (L := L) (K₁ := K₁) P - U‖ ≤ ampLip 26 * (ν + (P.εU + P.εΦ)) := by
  obtain ⟨hq, ha0, ha1, -⟩ := terminal_q26 hd1 hd
  set G := termWordRX (d := d) (L := L) (K₁ := K₁) P rt t₁ t₂ with hG
  set ι := tPortMX (d := d) (L := L) (K₁ := K₁) P with hι
  have hιι : ιᴴ * ι = 1 := tPortMX_isometry P
  have hW := WCirc.evalW_mem_unitaryGroup G (isUnitary_unampTX (d := d) (L := L) (K₁ := K₁)
    P t₁ t₂)
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  rw [evalW_termCX, Matrix.mul_assoc, Matrix.mul_assoc]
  refine terminal_robust hW hιι hιι hUU 26 ?_
  set θ : ℝ := Real.pi / (4 * ((26 : ℕ) : ℝ) + 2) with hθ
  set Pc := (WCirc.lift eTX (stdPrepS P codeT t₁ t₂)).evalW G with hPc
  set Ψ := colIdX (L := L) (K₁ := K₁) P (fun j => rt (Sum.inl j)) with hΨ
  have hsplit : ιᴴ * (unampTX P t₁ t₂).evalW G * ι - (Real.sin θ : ℂ) • U =
      ιᴴ * tFixX * (Pc * ι - Ψ) + (ιᴴ * (tFixX * Ψ) - (Real.sin θ : ℂ) • U) := by
    rw [evalW_unampTX]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖ιᴴ * tFixX * (Pc * ι - Ψ)‖ ≤ P.εU + P.εΦ := by
    have hA : ‖ιᴴ * (tFixX : Matrix (TRegX d L K₁ KW Q F) (TRegX d L K₁ KW Q F) ℂ)‖ ≤ 1 := by
      rw [norm_mul_unitary tFixX_mem, norm_conjTranspose']
      exact norm_le_one_of_isometry hιι
    exact norm_mul_le_of_norm_le_one hA (colTX_err P hKT hv ht)
  have h2 : ‖ιᴴ * (tFixX * Ψ) - (Real.sin θ : ℂ) • U‖ ≤ ν := by
    rw [hι, hΨ, blockIdX P (fun j => rt (Sum.inl j)) ha0.le ha1]
    have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have h := terminal_block_error (θ := θ) hd1 (norm_le_one_of_mem_unitaryGroup hU) ha0.le ha1
      (b := fun j i => recAmp Q B (rt (Sum.inl j)) (Sum.inl i))
      (fun j => (sum_inl_le' (fun x => ‖recAmp Q B (rt (Sum.inl j)) x‖ ^ 2)
        fun _ => by positivity).trans (sum_norm_sq_recAmp (hv j)).le) hν hacc
      (r := fun (_ : Fin d) (_ : Fin d) => ((Real.sqrt d : ℝ) : ℂ)⁻¹)
      (fun i => by
        have e : ‖(((Real.sqrt d : ℝ) : ℂ))⁻¹‖ ^ 2 = (d : ℝ)⁻¹ := by
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            inv_pow, Real.sq_sqrt hd'.le]
        simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_inv_cancel₀ hd'.ne'])
      le_rfl (fun i => by simp) (a' := ((termAtt d : ℝ) : ℂ)) (ν₃ := 0)
      (by rw [termAtt, sub_self, norm_zero])
    simpa using h
  linarith

end Bound

end Bin

end Refined

end LinearQuerySynthesis
