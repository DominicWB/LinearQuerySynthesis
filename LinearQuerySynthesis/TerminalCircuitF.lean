/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.StageCircuitF
import LinearQuerySynthesis.TerminalCircuit
import LinearQuerySynthesis.TwoLevel

/-!
# The terminal with a flagged preparation and explicit fixed gates

The terminal circuit of `TerminalCircuit.lean` with the scratch extended by a flag (`TWF`,
`TRegF`), the flagged column preparation `stdPrepF`, the explicit uniform-row unitary
`uRowGateE` (a product of Givens rotations) and the explicit attenuation rotation `attGateE`
(`TwoLevel.lean`) in place of the Householder completions. Every gate is explicit.

* `eTF`, `eAF`, `eTsF`, `tw₀F`, `tPortF`, `unampTF`, **`termCF`** (`queries_termCF`: `106` at
  `q = 26`), `isUnitary_termCF`, `evalW_termCF`;
* `termWordRF`, `termWordF`, `colTF_ketR`, `unampTF_blockR`;
* **`termCF_boundR`**, **`termCF_bound`**: the terminal bounds of `termC_boundR`, `termC_bound`
  with the same constants.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

section Registers

/-- The terminal work: output index, failure flag, attenuation flag, flagged scratch. -/
abbrev TWF (d K₁ KW Q : ℕ) := ((Fin d × Bool) × Bool) × ScrF K₁ KW Q

/-- The terminal registers: the index register, then the work. -/
abbrev TRegF (d L K₁ KW Q : ℕ) := (Fin d ⊕ Fin L) × TWF d K₁ KW Q

abbrev ExtAF (d L K₁ KW Q : ℕ) := (Fin d ⊕ Fin L) × ((Fin d × Bool) × ScrF K₁ KW Q)

abbrev ExtWF (K₁ KW Q : ℕ) := (Bool × Bool) × ScrF K₁ KW Q

variable {d L K₁ KW Q : ℕ}

/-- The column preparation's sub-register: output index and failure flag, with the scratch. -/
def eTF : TRegF d L K₁ KW Q ≃ ExtT d L × GReg (Fin d × Bool) K₁ KW Q where
  toFun y := ((y.1, y.2.1.2), ((y.2.1.1, y.2.2.1), y.2.2.2))
  invFun p := (p.1.1, ((p.2.1.1, p.1.2), (p.2.1.2, p.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The attenuation flag. -/
def eAF : TRegF d L K₁ KW Q ≃ ExtAF d L K₁ KW Q × Bool where
  toFun y := ((y.1, (y.2.1.1, y.2.2)), y.2.1.2)
  invFun p := (p.1.1, ((p.1.2.1, p.2), p.1.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The output index and the index register. -/
def eTsF : TRegF d L K₁ KW Q ≃ ExtWF K₁ KW Q × (Fin d × (Fin d ⊕ Fin L)) where
  toFun y := (((y.2.1.1.2, y.2.1.2), y.2.2), (y.2.1.1.1, y.1))
  invFun p := (p.2.2, (((p.2.1, p.1.1.1), p.1.1.2), p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

end Registers

section Circuit

variable {T : Type*} {d L K₁ KW Q B : ℕ} [NeZero d] [NeZero Q] (F : PrepFam KW Q B)

/-- The clean terminal work. -/
def tw₀F : TWF d K₁ KW Q := (((0, false), false), scr₀F)

/-- The terminal data port. -/
def tPortF (j : Fin d) : TRegF d L K₁ KW Q := (Sum.inl j, tw₀F)

theorem tPortF_injective :
    Function.Injective (tPortF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q)) := by
  intro j j' h; simpa [tPortF] using h

/-- The exchange of the output index into the index register. -/
noncomputable def tSwapF : Equiv.Perm (TRegF d L K₁ KW Q) :=
  eTsF.trans ((Equiv.prodCongr (Equiv.refl _) (decEquiv ⟨Sum.inl, Sum.inl_injective⟩)).trans
    eTsF.symm)

/-- The unamplified terminal circuit with the flagged preparation and the explicit gates. -/
noncomputable def unampTF (t₁ t₂ : T) : WCirc T (K₁ + KW) (TRegF d L K₁ KW Q) :=
  .seq (.lift eTF (stdPrepF F codeT t₁ t₂))
    (.seq (.gate (liftR (uRowGateE d L)ᴴ))
      (.seq (.gate ((ctrl fun _ : ExtAF d L K₁ KW Q => attGateE (termAtt d)).submatrix eAF eAF))
        (.gate (permMat tSwapF))))

/-- The terminal data port as a matrix. -/
noncomputable def tPortMF : Matrix (TRegF d L K₁ KW Q) (Fin d) ℂ := basisEmb tPortF

theorem tPortMF_isometry : (tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
    tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) = 1 :=
  basisEmb_isometry tPortF_injective

/-- **The flagged terminal circuit**: `q` rounds of amplification of `unampTF`. -/
noncomputable def termCF (t₁ t₂ : T) : ℕ → WCirc T (K₁ + KW) (TRegF d L K₁ KW Q)
  | 0 => unampTF F t₁ t₂
  | q + 1 => .seq (termCF t₁ t₂ q) (.seq (.gate (1 - (2 : ℂ) • (tPortMF * tPortMFᴴ)))
      (.seq (unampTF F t₁ t₂).adj (.seq (.gate (-(1 - (2 : ℂ) • (tPortMF * tPortMFᴴ))))
        (unampTF F t₁ t₂))))

theorem queries_unampTF (t₁ t₂ : T) :
    (unampTF (d := d) (L := L) (K₁ := K₁) F t₁ t₂).queries = 2 := by
  simp [unampTF, stdPrepF_queries]

/-- **The terminal query count**: `2(2q+1)`, i.e. `106` at `q = 26`. -/
theorem queries_termCF (t₁ t₂ : T) (q : ℕ) :
    (termCF (d := d) (L := L) (K₁ := K₁) F t₁ t₂ q).queries = 2 * (2 * q + 1) := by
  induction q with
  | zero => exact queries_unampTF F t₁ t₂
  | succ q ih => simp [termCF, ih, queries_unampTF]; ring

theorem isUnitary_unampTF (t₁ t₂ : T) :
    (unampTF (d := d) (L := L) (K₁ := K₁) F t₁ t₂).IsUnitary := by
  refine ⟨WCirc.isUnitary_lift _ (stdPrepF_isUnitary _ _ _ _), liftR_mem_unitaryGroup ?_,
    WCirc.submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup fun _ => attGateE_mem _) _,
    permMat_mem_unitaryGroup _⟩
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem (uRowGateE_mem d L)

theorem isUnitary_termCF (t₁ t₂ : T) (q : ℕ) :
    (termCF (d := d) (L := L) (K₁ := K₁) F t₁ t₂ q).IsUnitary := by
  have hneg : -(1 - (2 : ℂ) • (tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) *
      tPortMFᴴ)) ∈ unitaryGroup _ ℂ := by
    have h := reflection_mem_unitaryGroup (tPortMF_isometry (d := d) (L := L) (K₁ := K₁)
      (KW := KW) (Q := Q))
    rw [mem_unitaryGroup_iff] at h ⊢
    rw [star_neg, neg_mul_neg]; exact h
  induction q with
  | zero => exact isUnitary_unampTF F t₁ t₂
  | succ q ih =>
    exact ⟨ih, reflection_mem_unitaryGroup tPortMF_isometry, WCirc.isUnitary_adj
      (isUnitary_unampTF F t₁ t₂), hneg, isUnitary_unampTF F t₁ t₂⟩

/-- The amplified terminal is `(-G)^q W`. -/
theorem evalW_termCF (G : T → TRegF d L K₁ KW Q → Fin (K₁ + KW) → ZMod 2) (t₁ t₂ : T) (q : ℕ) :
    (termCF F t₁ t₂ q).evalW G =
      (-groverIterate ((unampTF F t₁ t₂).evalW G) tPortMF tPortMF) ^ q *
        (unampTF F t₁ t₂).evalW G := by
  have hU := WCirc.evalW_mem_unitaryGroup G (isUnitary_unampTF (d := d) (L := L) (K₁ := K₁)
    F t₁ t₂)
  have hUU : (unampTF F t₁ t₂).evalW G * ((unampTF F t₁ t₂).evalW G)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using hU.2
  have hround : (unampTF F t₁ t₂).evalW G * (-(1 - (2 : ℂ) • (tPortMF * tPortMFᴴ))) *
      ((unampTF F t₁ t₂).evalW G)ᴴ * (1 - (2 : ℂ) • (tPortMF * tPortMFᴴ)) =
      -groverIterate ((unampTF F t₁ t₂).evalW G) (tPortMF (d := d) (L := L) (K₁ := K₁)
        (KW := KW) (Q := Q)) tPortMF := by
    rw [groverIterate, conjTranspose_mul]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((unampTF F t₁ t₂).evalW G) (((unampTF F t₁ t₂).evalW G)ᴴ), hUU,
      Matrix.one_mul]
    module
  induction q with
  | zero => simp [termCF]
  | succ q ih =>
    rw [termCF, WCirc.evalW, WCirc.evalW, WCirc.evalW, WCirc.evalW, WCirc.evalW_adj, ih, pow_succ',
      ← hround]
    simp only [WCirc.evalW, Matrix.mul_assoc]

end Circuit

section Bound

variable {T : Type*} [DecidableEq T] {d L K₁ KW Q : ℕ} [NeZero d] [NeZero Q] {B : ℕ} [NeZero B]
  (F : PrepFam KW Q B)

/-- **The flagged terminal words from records**: the column records `rt` at the tags `t₁, t₂`. -/
def termWordRF (rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)) (t₁ t₂ : T) (t : T)
    (y : TRegF d L K₁ KW Q) : Fin (K₁ + KW) → ZMod 2 :=
  if t = t₁ then wordF₁ F codeT (rt y.1) lgT y.2.2.2.1
  else if t = t₂ then wordF₂ F decT (rt y.1) y.2.2.1.1
  else 0

/-- **The flagged terminal words**: the column records of `U` at the tags `t₁, t₂`. -/
noncomputable def termWordF (U : Matrix (Fin d) (Fin d) ℂ) (t₁ t₂ : T) :
    T → TRegF d L K₁ KW Q → Fin (K₁ + KW) → ZMod 2 :=
  termWordRF F (fun i => discRecs Q B (tVecI U i)) t₁ t₂

theorem unampTF_tagsIn (t₁ t₂ : T) :
    (unampTF (d := d) (L := L) (K₁ := K₁) F t₁ t₂).TagsIn fun t => t = t₁ ∨ t = t₂ :=
  ⟨WCirc.tagsIn_lift _ (stdPrepF_tagsIn _ _ _ _), trivial, trivial, trivial⟩

theorem termCF_tagsIn (t₁ t₂ : T) (q : ℕ) :
    (termCF (d := d) (L := L) (K₁ := K₁) F t₁ t₂ q).TagsIn fun t => t = t₁ ∨ t = t₂ := by
  induction q with
  | zero => exact unampTF_tagsIn F t₁ t₂
  | succ q ih =>
    exact ⟨ih, trivial, WCirc.tagsIn_adj (unampTF_tagsIn F t₁ t₂), trivial, unampTF_tagsIn F t₁ t₂⟩

/-- The clean action of the lifted flagged terminal column preparation, from valid records. -/
theorem colTF_ketR (G : T → TRegF d L K₁ KW Q → Fin (K₁ + KW) → ZMod 2) (t₁ t₂ : T)
    (hKT : 2 * d ≤ 2 ^ K₁) (j : Fin d) {r : Recs (Fin d ⊕ Unit)} (hr : r.Valid Q B)
    (h₁ : ∀ t : Fin Q, G t₁ (Sum.inl j, (((0, false), false), ((0, (0, 0)), (t, false)))) =
      wordF₁ F codeT r lgT t)
    (h₂ : ∀ x : Fin d ⊕ Unit, G t₂ (Sum.inl j, (((0, false), false),
      ((codeT (d := d) (K₁ := K₁) (lgT x), (0, 0)), (0, false)))) =
      wordF₂ F decT r (codeT (d := d) (K₁ := K₁) (lgT x)))
    (p : TRegF d L K₁ KW Q) :
    ((WCirc.lift eTF (stdPrepF F codeT t₁ t₂)).evalW G * ket (tPortF j) :
      Matrix (TRegF d L K₁ KW Q) Unit ℂ) p () =
      ∑ x, recAmp Q B r x * (if p = (Sum.inl j, ((lgT x, false), scr₀F)) then 1 else 0) := by
  have hc := stdPrepF_cleanR F (codeT (d := d) (K₁ := K₁)) (codeT_injective hKT)
    (zcode_self _) t₁ t₂ hr lgT_injective (decT_codeT hKT)
    (fun t y' => G t (eTF.symm ((Sum.inl j, false), y'))) h₁ h₂
  rw [WCirc.evalW_lift, submatrix_equiv_mul_ket]
  have he : eTF (tPortF (L := L) (K₁ := K₁) (KW := KW) (Q := Q) j) =
      (((Sum.inl j, false), gClean ((0 : Fin d), false)) :
        ExtT d L × GReg (Fin d × Bool) K₁ KW Q) := rfl
  rw [he, ket_pair, ctrl_mul_ketC, hc]
  simp only [ketC, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, ket, smul_eq_mul]
  by_cases h' : (eTF p).1 = (Sum.inl j, false)
  · rw [ite_eq_left h']
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine if_congr ?_ rfl rfl
    obtain ⟨p1, ⟨⟨o, at'⟩, ⟨⟨lb, ⟨rc, pd⟩⟩, ⟨off, fl⟩⟩⟩⟩ := p
    simp only [eTF, Equiv.coe_fn_mk, gClean, scr₀F, Prod.mk.injEq] at h' ⊢
    tauto
  · rw [ite_eq_right h']
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact h' rfl

omit [DecidableEq T] [NeZero Q] [NeZero B] in
theorem uRowGateE_adj_apply (j : Fin d) :
    (uRowGateE d L)ᴴ (Sum.inl 0) (Sum.inl j) = ((Real.sqrt d : ℝ) : ℂ)⁻¹ := by
  rw [conjTranspose_apply, ← mul_ket_apply' (uRowGateE d L) (Sum.inl j) (Sum.inl 0),
    uRowGateE_col]
  simp only [uRow, Matrix.of_apply]
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

omit [DecidableEq T] [NeZero B] in
/-- The swap of the output index into the index register sends the clean output at index `0`
to the data port. -/
theorem tSwapF_inv (i : Fin d) :
    (tSwapF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))⁻¹ (tPortF i) =
      ((Sum.inl 0, (((i, false), false), scr₀F)) : TRegF d L K₁ KW Q) := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  have h1 : eTsF ((Sum.inl 0, (((i, false), false), scr₀F)) : TRegF d L K₁ KW Q) =
      (((false, false), scr₀F), (i, Sum.inl 0)) := rfl
  have h2 : (decEquiv ⟨Sum.inl, Sum.inl_injective⟩) (i, (Sum.inl 0 : Fin d ⊕ Fin L)) =
      (0, Sum.inl i) := decFun_code ⟨Sum.inl, Sum.inl_injective⟩ i 0
  rw [tSwapF, Equiv.trans_apply, Equiv.trans_apply, h1, Equiv.prodCongr_apply, Prod.map_apply, h2]
  rfl

omit [DecidableEq T] [NeZero B] in
/-- The row functional of the fixed gates after the column preparation. -/
theorem tRowF_apply (i : Fin d) (r : TRegF d L K₁ KW Q) :
    (permMat tSwapF *
        (ctrl fun _ : ExtAF d L K₁ KW Q => attGateE (termAtt d)).submatrix eAF eAF *
        liftR (uRowGateE d L)ᴴ : Matrix (TRegF d L K₁ KW Q) (TRegF d L K₁ KW Q) ℂ) (tPortF i) r =
      if r.2.1.1 = (i, false) ∧ r.2.2 = scr₀F then
        attGateE (termAtt d) false r.2.1.2 * (uRowGateE d L)ᴴ (Sum.inl 0) r.1 else 0 := by
  rw [Matrix.mul_assoc, permMat_mul_apply, tSwapF_inv, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single (Sum.inl 0)]
  · rw [Finset.sum_eq_single r.2]
    · obtain ⟨r1, ⟨⟨o, at'⟩, sc⟩⟩ := r
      simp only [liftR, Matrix.of_apply, Matrix.submatrix_apply, ctrl_apply, eAF, Equiv.coe_fn_mk,
        ite_true, Prod.mk.injEq, true_and]
      by_cases h : o = (i, false) ∧ sc = scr₀F
      · obtain ⟨rfl, rfl⟩ := h; simp
      · rw [ite_eq_right h, ite_eq_right]
        · simp
        · rintro ⟨h1, h2⟩; exact h ⟨h1.symm, h2.symm⟩
    · intro m2 _ hm2; simp [liftR, hm2]
    · simp
  · intro m1 _ hm1
    refine Finset.sum_eq_zero fun m2 _ => ?_
    simp only [liftR, Matrix.of_apply, Matrix.submatrix_apply, ctrl_apply, eAF, Equiv.coe_fn_mk,
      Prod.mk.injEq]
    rw [ite_eq_right, zero_mul]
    rintro ⟨h1, -⟩; exact hm1 h1.symm
  · simp

/-- **The flagged terminal unamplified block**, from valid records. -/
theorem unampTF_blockR (G : T → TRegF d L K₁ KW Q → Fin (K₁ + KW) → ZMod 2) (t₁ t₂ : T)
    (hKT : 2 * d ≤ 2 ^ K₁) (ha0 : 0 ≤ termAtt d) (ha1 : termAtt d ≤ 1)
    {rt : Fin d → Recs (Fin d ⊕ Unit)} (hv : ∀ j, (rt j).Valid Q B)
    (h₁ : ∀ (j : Fin d) (t : Fin Q), G t₁ (Sum.inl j, (((0, false), false),
      ((0, (0, 0)), (t, false)))) = wordF₁ F codeT (rt j) lgT t)
    (h₂ : ∀ (j : Fin d) (x : Fin d ⊕ Unit), G t₂ (Sum.inl j, (((0, false), false),
      ((codeT (d := d) (K₁ := K₁) (lgT x), (0, 0)), (0, false)))) =
      wordF₂ F decT (rt j) (codeT (d := d) (K₁ := K₁) (lgT x))) :
    (tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ * (unampTF F t₁ t₂).evalW G *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) =
      ((termAtt d : ℝ) : ℂ) • (rowCtrl (fun (_ : Fin d) (_ : Fin d) => ((Real.sqrt d : ℝ) : ℂ)⁻¹) *
        colCtrl (fun j i => recAmp Q B (rt j) (Sum.inl i))) := by
  rw [tPortMF, basisEmb_compress, rowCtrl_mul_colCtrl]
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hW : (unampTF (d := d) (L := L) (K₁ := K₁) F t₁ t₂).evalW G =
      (permMat tSwapF *
        (ctrl fun _ : ExtAF d L K₁ KW Q => attGateE (termAtt d)).submatrix eAF eAF *
        liftR (uRowGateE d L)ᴴ : Matrix (TRegF d L K₁ KW Q) (TRegF d L K₁ KW Q) ℂ) *
        (WCirc.lift eTF (stdPrepF F codeT t₁ t₂)).evalW G := by
    simp only [unampTF, WCirc.evalW]
  rw [hW]
  refine (mul_ket_apply' _ (tPortF i) (tPortF j)).symm.trans ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [colTF_ketR F G t₁ t₂ hKT j (hv j) (h₁ j) (h₂ j), tRowF_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single (Sum.inl i)]
  · simp only [lgT, and_self, ite_true, attGateE_ff ha0 ha1, uRowGateE_adj_apply]
    ring
  · intro x _ hx
    rw [ite_eq_right, zero_mul]
    rintro ⟨h, -⟩
    apply hx
    rcases x with i' | u
    · simp only [lgT, Prod.mk.injEq, and_true] at h; rw [h]
    · simp [lgT] at h
  · simp

/-- **The flagged terminal bound from records**: as `termC_boundR`. -/
theorem termCF_boundR (hd1 : 1 ≤ d) (hd : d < 256) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (hKT : 2 * d ≤ 2 ^ K₁)
    {rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)}
    (hv : ∀ j, (rt (Sum.inl j)).Valid Q B) {ν : ℝ} (hν : 0 ≤ ν)
    (hacc : ∀ j, ∑ i, ‖recAmp Q B (rt (Sum.inl j)) (Sum.inl i) - U i j / 2‖ ^ 2 ≤ ν ^ 2)
    {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
        (termCF F t₁ t₂ 26).evalW (termWordRF F rt t₁ t₂) *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤ ampLip 26 * ν := by
  obtain ⟨hq, ha0, ha1, -⟩ := terminal_q26 hd1 hd
  have hW := WCirc.evalW_mem_unitaryGroup
    (termWordRF (L := L) (K₁ := K₁) (KW := KW) (Q := Q) F rt t₁ t₂)
    (isUnitary_unampTF (d := d) (L := L) (K₁ := K₁) F t₁ t₂)
  have hB := unampTF_blockR F (termWordRF (L := L) (K₁ := K₁) (KW := KW) (Q := Q) F rt t₁ t₂)
    t₁ t₂ hKT ha0.le ha1 (rt := fun j => rt (Sum.inl j)) hv
    (fun j t => by simp only [termWordRF, ite_true])
    (fun j x => by simp only [termWordRF, ite_eq_right ht.symm, ite_true])
  rw [evalW_termCF, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (tPortMF (d := d) (L := L)
    (K₁ := K₁) (KW := KW) (Q := Q)), Matrix.mul_assoc (tPortMF (d := d) (L := L) (K₁ := K₁)
    (KW := KW) (Q := Q))ᴴ]
  have h := terminal_circuit_error (q := 26) hd1 hU hq hW tPortMF_isometry tPortMF_isometry
    (b := fun j i => recAmp Q B (rt (Sum.inl j)) (Sum.inl i)) (ν₁ := ν) (ν₂ := 0) (ν₃ := 0)
    (r := fun (_ : Fin d) (_ : Fin d) => ((Real.sqrt d : ℝ) : ℂ)⁻¹) (a' := ((termAtt d : ℝ) : ℂ))
    (fun j => (sum_inl_le' (fun x => ‖recAmp Q B (rt (Sum.inl j)) x‖ ^ 2)
      fun _ => by positivity).trans (sum_norm_sq_recAmp (hv j)).le) hν hacc
    (fun i => by
      have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have e : ‖(((Real.sqrt d : ℝ) : ℂ))⁻¹‖ ^ 2 = (d : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          inv_pow, Real.sq_sqrt hd'.le]
      simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_inv_cancel₀ hd'.ne'])
    le_rfl (fun i => by simp) (by rw [termAtt, sub_self, norm_zero]) hB
  simpa using h

/-- **The flagged terminal bound** (with the input precision of Appendix E.6): as
`termC_bound`. -/
theorem termCF_bound (hd1 : 1 ≤ d) (hd : d < 256) {U U' : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hUe : ‖U' - U‖ ≤ e)
    {δ : ℝ} (hδ : 0 < δ) (hKT : 2 * d ≤ 2 ^ K₁) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q)
    (hBB : 2 * Real.pi / δ ≤ B) {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ‖(tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q))ᴴ *
        (termCF F t₁ t₂ 26).evalW (termWordF F U' t₁ t₂) *
        tPortMF (d := d) (L := L) (K₁ := K₁) (KW := KW) (Q := Q) - U‖ ≤
      ampLip 26 * (δ + e / 2) := by
  have hX : Fintype.card (Fin d ⊕ Unit) ≤ 2 ^ K₁ := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  have g := discRecs_tVec_good (Q := Q) (B := B) hU he he1 hUe hδ (q_bound hδ hX hQ) hBB
  unfold termWordF
  exact termCF_boundR F (rt := fun i => discRecs Q B (tVecI U' i)) hd1 hd hU hKT
    (fun j => (g j).1) (by positivity) (fun j => (g j).2) ht

end Bound

end LinearQuerySynthesis
