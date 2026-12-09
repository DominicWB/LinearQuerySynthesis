/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinStageWireF
import LinearQuerySynthesis.StageCircuitF

/-!
# One binary recursion level: the child call, the permutation, the bound

The port of the grid-specific parts of `LinearQuerySynthesis.StageCircuitF` to the binary grid: one
stage of the refined route on the registers of `BinStageWireF`, with the flagged preparations
`stdPrepF` (exact first columns) and words from records. The clean scratch `scr₀F`, `wc₀F` and the
clean column lemma `colPrepF_clean_ampR` are those of the original module.

* `swapPermF`, `childCF`, `lensPF`, `permExF`, `permCF`, `portInF`, `portOutF`, **`stageCF`**
  (`queries_stageCF`: `26` plus the child's);
* `childCF_block`, `permCF_data`, `stageWordRF`, `stageWordF`;
* **`stageCF_boundR`**, **`stageCF_bound`**: the stage bound on the binary grid.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix

section Pieces

variable {T : Type*} {L nR s K₁ KW Q B : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [NeZero Q] {κ CW CWr : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW]

/-- The registers left untouched by the exchange of the selected index with the child index. -/
abbrev ExtSF (L nR s K₁ KW Q : ℕ) (κ CWr : Type*) :=
  ((κ ⊕ Fin s) ⊕ Fin L) ×
    (((BGrid L nR × Fin (L + 1)) × (WcTF K₁ KW Q × (ScrF K₁ KW Q × Bool))) × CWr)

def eSwF (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) :
    SRegF L nR s K₁ KW Q κ CW ≃ ExtSF L nR s K₁ KW Q κ CWr × (κ × (κ ⊕ Fin L)) where
  toFun y := ((y.1.1, (((y.1.2.1.1.1, y.1.2.1.1.2.1), (y.1.2.1.2, y.1.2.2)), (idxEq y.2).2)),
    (y.1.2.1.1.2.2, (idxEq y.2).1))
  invFun p := ((p.1.1, (((p.1.2.1.1.1, (p.1.2.1.1.2, p.2.1)), p.1.2.1.2.1), p.1.2.1.2.2)),
    idxEq.symm (p.2.2, p.1.2.2))
  left_inv y := by simp
  right_inv p := by simp

/-- The exchange of the selected index `a` with the child's index register. -/
noncomputable def swapPermF (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) :
    Equiv.Perm (SRegF L nR s K₁ KW Q κ CW) :=
  (eSwF idxEq).trans ((Equiv.prodCongr (Equiv.refl _)
    (decEquiv ⟨Sum.inl, Sum.inl_injective⟩)).trans (eSwF idxEq).symm)

/-- The child call: exchange, the child on its own register, exchange back. -/
noncomputable def childCF (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (child : WCirc T (K₁ + KW) CW) :
    WCirc T (K₁ + KW) (SRegF L nR s K₁ KW Q κ CW) :=
  .seq (.gate (permMat (swapPermF idxEq))) (.seq (.lift (Equiv.refl _) child)
    (.gate (permMat (swapPermF idxEq))))

/-- The lookup target of the permutation: the label and record words of the row scratch. -/
noncomputable def lensPF : BitLens (SRegF L nR s K₁ KW Q κ CW) (K₁ + KW) :=
  BitLens.lift eRowF lensLRg

/-- The exchange of the index with its code in the row label word. -/
noncomputable def permExF (codeP : TgR L s κ → Fin K₁ → ZMod 2) :
    Matrix (SRegF L nR s K₁ KW Q κ CW) (SRegF L nR s K₁ KW Q κ CW) ℂ :=
  (ctrl fun _ : ExtRF L nR K₁ KW Q κ CW =>
    (decGateg codeP : Matrix (GReg (TgR L s κ) K₁ KW Q) (GReg (TgR L s κ) K₁ KW Q) ℂ)).submatrix
      eRowF eRowF

/-- The row permutation: two lookups around an exchange. -/
noncomputable def permCF (codeP : TgR L s κ → Fin K₁ → ZMod 2) (tp₁ tp₂ : T) :
    WCirc T (K₁ + KW) (SRegF L nR s K₁ KW Q κ CW) :=
  .seq (.look tp₁ lensPF) (.seq (.gate (permExF codeP)) (.look tp₂ lensPF))

/-- The data port of the stage. -/
noncomputable def portInF (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) :
    Matrix (SRegF L nR s K₁ KW Q κ CW) (κ ⊕ Fin s) ℂ :=
  withZero (basisEmb (pt₀ (s := s) (Wr := ScrF K₁ KW Q) (tgt₀ (L := L) (nR := nR) a₀) wc₀F scr₀F))
    (childPort idxEq cwr₀ a₀)

/-- The selected output port of the encoders. -/
noncomputable def portOutF (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) :
    Matrix (SRegF L nR s K₁ KW Q κ CW) (BGrid L nR × κ) ℂ :=
  withZero (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := WcTF K₁ KW Q) (Wr := ScrF K₁ KW Q)
    (ix₀ a₀) wc₀F scr₀F)) (childPort idxEq cwr₀ a₀)

/-- **One stage with flagged preparations**: the amplified input encoder, the child call, the
adjoint amplified output encoder and the row permutation. -/
noncomputable def stageCF (F : PrepFam KW Q B) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) (tg : Fin 8 → T) (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) (child : WCirc T (K₁ + KW) CW) :
    WCirc T (K₁ + KW) (SRegF L nR s K₁ KW Q κ CW) :=
  .seq (ampC (unampInCF F codeC codeR (tg 0) (tg 1) (tg 2) (tg 3))
      (1 - (2 : ℂ) • (portOutF a₀ idxEq cwr₀ * (portOutF a₀ idxEq cwr₀)ᴴ))
      (-(1 - (2 : ℂ) • (portInF a₀ idxEq cwr₀ * (portInF a₀ idxEq cwr₀)ᴴ))))
    (.seq (childCF idxEq child)
      (.seq (ampC (unampOutCF F codeC codeR (tg 4) (tg 5) (tg 2) (tg 3))
          (1 - (2 : ℂ) • (portOutF a₀ idxEq cwr₀ * (portOutF a₀ idxEq cwr₀)ᴴ))
          (-(1 - (2 : ℂ) • (portInF a₀ idxEq cwr₀ * (portInF a₀ idxEq cwr₀)ᴴ)))).adj
        (permCF codeP (tg 6) (tg 7))))

/-- **The query count of a stage**: `26` plus the child's. -/
theorem queries_stageCF (F : PrepFam KW Q B) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) (tg : Fin 8 → T) (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) (child : WCirc T (K₁ + KW) CW)
    [Fintype CWr] [DecidableEq CWr] :
    (stageCF (nR := nR) (s := s) F codeC codeR codeP tg a₀ idxEq cwr₀ child).queries =
      child.queries + 26 := by
  simp [stageCF, queries_ampC, unampInCF, unampOutCF, encGF, queries_colPrepCF,
    queries_rowPrepCF, childCF, permCF]
  ring

end Pieces


section Semantics

variable {T : Type*} {L nR s K₁ KW Q B : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [NeZero Q] {κ CW CWr : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW] (F : PrepFam KW Q B)

/-- **The column preparation in the form of `gate₁`**. -/
theorem evalW_colPrepCF (G : T → SRegF L nR s K₁ KW Q κ CW → Fin (K₁ + KW) → ZMod 2)
    (codeC : TgC L κ → Fin K₁ → ZMod 2) (t₁ t₂ : T)
    (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (GReg (TgC L κ) K₁ KW Q) (GReg (TgC L κ) K₁ KW Q) ℂ)
    (hD : ∀ σ : ExtCF L nR s K₁ KW Q κ CW,
      (stdPrepF F codeC t₁ t₂).evalW (fun t p => G t (eColF.symm (σ, p))) = D σ.1 σ.2.1) :
    (colPrepCF (nR := nR) (s := s) (CW := CW) F codeC t₁ t₂).evalW G =
      liftR (gate₁ fun i => colDzF D i * fphF) := by
  have h1 : (colPrepCF (nR := nR) (s := s) (CW := CW) F codeC t₁ t₂).evalW G =
      (WCirc.lift eColF (stdPrepF F codeC t₁ t₂)).evalW G * liftR gate₅ := rfl
  rw [h1, WCirc.evalW_lift]
  simp only [hD]
  rw [lifted_col_eqF, gate₅_eq_regGateF, liftR_mul, regGate_mul_same]
  rfl

/-- **The row preparation in the form of `gate₃`**. -/
theorem evalW_rowPrepCF_adj (G : T → SRegF L nR s K₁ KW Q κ CW → Fin (K₁ + KW) → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (t₁ t₂ : T)
    (R : BGrid L nR × (Fin (L + 1) × κ) →
      Matrix (GReg (TgR L s κ) K₁ KW Q) (GReg (TgR L s κ) K₁ KW Q) ℂ)
    (hR : ∀ σ : ExtRF L nR K₁ KW Q κ CW,
      (stdPrepF F codeR t₁ t₂).evalW (fun t p => G t (eRowF.symm (σ, p))) = R σ.1.1) :
    (rowPrepCF (nR := nR) (CW := CW) F codeR t₁ t₂).adj.evalW G =
      liftR (gate₃ (Wc := WcTF K₁ KW Q) fun t => (R t).submatrix assocRF assocRF) := by
  rw [WCirc.evalW_adj]
  have h1 : (rowPrepCF (nR := nR) (CW := CW) F codeR t₁ t₂).evalW G =
      (WCirc.lift eRowF (stdPrepF F codeR t₁ t₂)).evalW G := rfl
  rw [h1, WCirc.evalW_lift]
  simp only [hR]
  rw [lifted_row_eqF, liftR_conjTranspose, regGate_conjTranspose]
  rfl

/-- The unamplified input encoder in the form of `encoder_registers`. -/
theorem evalW_unampInCF (G : T → SRegF L nR s K₁ KW Q κ CW → Fin (K₁ + KW) → ZMod 2)
    (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    (tc₁ tc₂ tr₁ tr₂ : T)
    (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (GReg (TgC L κ) K₁ KW Q) (GReg (TgC L κ) K₁ KW Q) ℂ)
    (hD : ∀ σ : ExtCF L nR s K₁ KW Q κ CW,
      (stdPrepF F codeC tc₁ tc₂).evalW (fun t p => G t (eColF.symm (σ, p))) = D σ.1 σ.2.1)
    (R : BGrid L nR × (Fin (L + 1) × κ) →
      Matrix (GReg (TgR L s κ) K₁ KW Q) (GReg (TgR L s κ) K₁ KW Q) ℂ)
    (hR : ∀ σ : ExtRF L nR K₁ KW Q κ CW,
      (stdPrepF F codeR tr₁ tr₂).evalW (fun t p => G t (eRowF.symm (σ, p))) = R σ.1.1) :
    (unampInCF (nR := nR) (s := s) (CW := CW) F codeC codeR tc₁ tc₂ tr₁ tr₂).evalW G =
      liftR (gate₅ * gate₄ * gate₃ (fun t => (R t).submatrix assocRF assocRF) * gate₂ *
        gate₁ fun i => colDzF D i * fphF) := by
  have h1 : (unampInCF (nR := nR) (s := s) (CW := CW) F codeC codeR tc₁ tc₂ tr₁ tr₂).evalW G =
      liftR gate₅ * liftR gate₄ * (rowPrepCF (nR := nR) (CW := CW) F codeR tr₁ tr₂).adj.evalW G *
        liftR gate₂ * (colPrepCF (nR := nR) (s := s) (CW := CW) F codeC tc₁ tc₂).evalW G := by
    simp only [unampInCF, encGF, WCirc.evalW, Matrix.mul_assoc]
  rw [h1, evalW_colPrepCF F G codeC tc₁ tc₂ D hD, evalW_rowPrepCF_adj F G codeR tr₁ tr₂ R hR]
  simp only [liftR_mul]

/-- The unamplified output encoder in the form of `encoder_registers_out`. -/
theorem evalW_unampOutCF (G : T → SRegF L nR s K₁ KW Q κ CW → Fin (K₁ + KW) → ZMod 2)
    (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    (tc₁ tc₂ tr₁ tr₂ : T)
    (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (GReg (TgC L κ) K₁ KW Q) (GReg (TgC L κ) K₁ KW Q) ℂ)
    (hD : ∀ σ : ExtCF L nR s K₁ KW Q κ CW,
      (stdPrepF F codeC tc₁ tc₂).evalW (fun t p => G t (eColF.symm (σ, p))) = D σ.1 σ.2.1)
    (R : BGrid L nR × (Fin (L + 1) × κ) →
      Matrix (GReg (TgR L s κ) K₁ KW Q) (GReg (TgR L s κ) K₁ KW Q) ℂ)
    (hR : ∀ σ : ExtRF L nR K₁ KW Q κ CW,
      (stdPrepF F codeR tr₁ tr₂).evalW (fun t p => G t (eRowF.symm (σ, p))) = R σ.1.1) :
    (unampOutCF (nR := nR) (s := s) (CW := CW) F codeC codeR tc₁ tc₂ tr₁ tr₂).evalW G =
      liftR (gate₆ * (gate₅ * gate₄ * gate₃ (fun t => (R t).submatrix assocRF assocRF) * gate₂ *
        gate₁ fun i => colDzF D i * fphF)) := by
  have h1 : (unampOutCF (nR := nR) (s := s) (CW := CW) F codeC codeR tc₁ tc₂ tr₁ tr₂).evalW G =
      liftR gate₆ * (liftR gate₅ * liftR gate₄ *
        (rowPrepCF (nR := nR) (CW := CW) F codeR tr₁ tr₂).adj.evalW G *
        liftR gate₂ * (colPrepCF (nR := nR) (s := s) (CW := CW) F codeC tc₁ tc₂).evalW G) := by
    simp only [unampOutCF, encGF, WCirc.evalW, Matrix.mul_assoc]
  rw [h1, evalW_colPrepCF F G codeC tc₁ tc₂ D hD, evalW_rowPrepCF_adj F G codeR tr₁ tr₂ R hR]
  simp only [liftR_mul]

end Semantics


section ChildPerm

variable {T : Type*} {L nR s K₁ KW Q : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [NeZero Q] {κ CW CWr : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW]

theorem swapPermF_invol (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (y : SRegF L nR s K₁ KW Q κ CW) :
    swapPermF idxEq (swapPermF idxEq y) = y := by
  simp only [swapPermF, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl]
  rw [prodMap_invol _ (fun p => decFun_decFun _ p), Equiv.symm_apply_apply]

theorem swapPermF_inv (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) :
    (swapPermF (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) idxEq)⁻¹ = swapPermF idxEq := by
  ext y : 1
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, swapPermF_invol]

theorem swapPermF_out (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) (a₀ : κ) (z : BGrid L nR)
    (a : κ) :
    swapPermF (s := s) (K₁ := K₁) (KW := KW) (Q := Q) idxEq
        (pt₄ (Wc := WcTF K₁ KW Q) (Wr := ScrF K₁ KW Q) (ix₀ a₀) wc₀F scr₀F (z, a),
          childPort idxEq cwr₀ a₀) =
      (pt₄ (ix₀ a₀) wc₀F scr₀F (z, a₀), childPort idxEq cwr₀ a) := by
  simp only [swapPermF, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl]
  have h1 : eSwF idxEq (pt₄ (Wc := WcTF K₁ KW Q) (Wr := ScrF K₁ KW Q) (s := s) (ix₀ a₀) wc₀F
      scr₀F (z, a), childPort idxEq cwr₀ a₀) =
      ((ix₀ a₀, (((z, 0), (wc₀F, (scr₀F, false))), cwr₀)), (a, Sum.inl a₀)) := by
    simp [eSwF, pt₄, childPort]
  have h2 : (decEquiv ⟨Sum.inl, Sum.inl_injective⟩) (a, (Sum.inl a₀ : κ ⊕ Fin L)) =
      (a₀, Sum.inl a) := decFun_code ⟨Sum.inl, Sum.inl_injective⟩ a a₀
  rw [h1, Prod.map_apply, h2]
  simp [eSwF, pt₄, childPort]

/-- **The child's block between the selected output ports**. -/
theorem childCF_block (G : T → SRegF L nR s K₁ KW Q κ CW → Fin (K₁ + KW) → ZMod 2)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) (a₀ : κ) (child : WCirc T (K₁ + KW) CW)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2)
    (hG : ∀ e : EncReg L nR s κ (WcTF K₁ KW Q) (ScrF K₁ KW Q),
      child.evalW (fun t y' => G t (e, y')) = child.evalW (Gch e.2.1.1.1)) :
    (portOutF a₀ idxEq cwr₀)ᴴ * (childCF idxEq child).evalW G * portOutF a₀ idxEq cwr₀ =
      ctrl fun z => Matrix.of fun a a' =>
        child.evalW (Gch z) (childPort idxEq cwr₀ a) (childPort idxEq cwr₀ a') := by
  have h1 : (childCF (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) idxEq child).evalW G =
      permMat (swapPermF idxEq) * (ctrl fun e => child.evalW (Gch e.2.1.1.1)) *
        permMat (swapPermF idxEq) := by
    simp only [childCF, WCirc.evalW, WCirc.evalW_lift, Equiv.refl_symm, Equiv.refl_apply, hG,
      Matrix.mul_assoc]
    rfl
  rw [h1, portOutF, withZero_basisEmb]
  set f := fun p : BGrid L nR × κ => (pt₄ (Wc := WcTF K₁ KW Q) (Wr := ScrF K₁ KW Q) (s := s)
    (ix₀ a₀) wc₀F scr₀F p, childPort idxEq cwr₀ a₀) with hf
  have hL : ∀ X : Matrix (SRegF L nR s K₁ KW Q κ CW) (BGrid L nR × κ) ℂ,
      (basisEmb f)ᴴ * (permMat (swapPermF idxEq) * X) =
        (basisEmb fun p => swapPermF idxEq (f p))ᴴ * X := by
    intro X
    rw [← Matrix.mul_assoc, ← conjTranspose_conjTranspose (permMat (swapPermF idxEq)),
      ← conjTranspose_mul, permMat_conjTranspose, swapPermF_inv, permMat_mul_basisEmb]
  simp only [Matrix.mul_assoc]
  rw [hL, permMat_mul_basisEmb, ← Matrix.mul_assoc, basisEmb_compress]
  ext ⟨z, a⟩ ⟨z', a'⟩
  simp only [Matrix.of_apply, hf, swapPermF_out, ctrl_apply]
  by_cases hz : z = z'
  · subst hz; simp [pt₄]
  · have : ¬ pt₄ (Wc := WcTF K₁ KW Q) (Wr := ScrF K₁ KW Q) (s := s) (ix₀ a₀) wc₀F scr₀F
        (z, a₀) = pt₄ (ix₀ a₀) wc₀F scr₀F (z', a₀) := by
      intro h; apply hz; simpa [pt₄] using h
    rw [ite_eq_right this, ite_eq_right hz]

/-- **The row permutation on the data port**. -/
theorem permCF_data (G : T → SRegF L nR s K₁ KW Q κ CW → Fin (K₁ + KW) → ZMod 2)
    (codeP : TgR L s κ → Fin K₁ → ZMod 2) (hinj : Function.Injective codeP) (tp₁ tp₂ : T)
    (π : Equiv.Perm (κ ⊕ Fin s)) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr)
    (hG₁ : ∀ y : SRegF L nR s K₁ KW Q κ CW,
      G tp₁ y = Fin.append (codeP (Equiv.sumCongr π (Equiv.refl (Fin L)) y.1.1)) 0)
    (hG₂ : ∀ y : SRegF L nR s K₁ KW Q κ CW,
      G tp₂ y = Fin.append (codeP ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm y.1.1)) 0) :
    (portInF a₀ idxEq cwr₀)ᴴ * (permCF codeP tp₁ tp₂).evalW G =
      permMat π * (portInF a₀ idxEq cwr₀)ᴴ := by
  set ρ : Equiv.Perm (SRegF L nR s K₁ KW Q κ CW) := eRowF.trans ((Equiv.prodCongr (Equiv.refl _)
    (decPermg ⟨codeP, hinj⟩)).trans eRowF.symm) with hρ
  have hEx : permExF (nR := nR) (Q := Q) (KW := KW) (CW := CW) codeP = permMat ρ := by
    rw [permExF, decGateg_eq codeP hinj]
    refine (WCirc.permMat_eq_ctrl_submatrix eRowF ρ (fun _ => decPermg ⟨codeP, hinj⟩)
      fun y => ?_).symm
    simp only [hρ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply]
    rfl
  have h1 : (permCF (nR := nR) (s := s) (CW := CW) codeP tp₁ tp₂).evalW G =
      permMat (lensPF.xorEquiv (G tp₂) * ρ * lensPF.xorEquiv (G tp₁)) := by
    simp only [permCF, WCirc.evalW, hEx, permMat_mul]
  rw [h1, portInF, withZero_basisEmb]
  refine basisEmb_conjTranspose_mul_permMat _ (fun x x' h => ?_) _ π fun x => ?_
  · simpa [pt₀] using h
  · simp only [Equiv.Perm.mul_apply]
    have hc : ∀ t t' : TgR L s κ, decFun ⟨codeP, hinj⟩ (t, codeP t') = (t', codeP t) :=
      fun t t' => decFun_code ⟨codeP, hinj⟩ t t'
    simp [BitLens.xorEquiv, BitLens.xorFun, lensPF, BitLens.lift, lensLRg, eRowF, hG₁, hG₂, hρ,
      pt₀, scr₀F, wc₀F, tgt₀, decPermg, decPermFung, hc, word_add_self]

end ChildPerm


section Words

variable {T : Type*} [DecidableEq T] {L nR s K₁ KW Q B : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
  (K : Code 𝔽 s nR) [NeZero Q]
  [NeZero B] {κ CW : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ]
  (F : PrepFam KW Q B)

/-- **The words of one flagged stage from records**: as `stageWordR`, with the record words of
`F` and the offset read from the flagged scratch. -/
def stageWordRF (tg : Fin 8 → T) (a₀ : κ)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ))
    (π : Equiv.Perm (κ ⊕ Fin s)) (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) (t : T)
    (y : SRegF L nR s K₁ KW Q κ CW) : Fin (K₁ + KW) → ZMod 2 :=
  if t = tg 0 then wordF₁ F (codeCol a₀) (rcIn y.1.1 y.1.2.1.1.1) (lgC a₀) y.1.2.1.2.2.2.1
  else if t = tg 1 then wordF₂ F (decCol a₀) (rcIn y.1.1 y.1.2.1.1.1) y.1.2.1.2.2.1.1
  else if t = tg 2 then wordF₁ F (codeRow a₀) (rr y.1.2.1.1) id y.1.2.2.1.2.1
  else if t = tg 3 then wordF₂ F (decRow a₀) (rr y.1.2.1.1) y.1.2.2.1.1.1
  else if t = tg 4 then wordF₁ F (codeCol a₀) (rcOut y.1.1 y.1.2.1.1.1) (lgC a₀)
    y.1.2.1.2.2.2.1
  else if t = tg 5 then wordF₂ F (decCol a₀) (rcOut y.1.1 y.1.2.1.1.1) y.1.2.1.2.2.1.1
  else if t = tg 6 then Fin.append (codePerm (Equiv.sumCongr π (Equiv.refl (Fin L)) y.1.1)) 0
  else if t = tg 7 then
    Fin.append (codePerm ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm y.1.1)) 0
  else Gch y.1.2.1.1.1 t y.2

/-- **The words of one flagged stage** for a matrix `V`: the records of Corollary D.2. -/
noncomputable def stageWordF (tg : Fin 8 → T) (a₀ : κ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)
    (π : Equiv.Perm (κ ⊕ Fin s)) (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) :
    T → SRegF L nR s K₁ KW Q κ CW → Fin (K₁ + KW) → ZMod 2 :=
  stageWordRF F tg a₀ (fun i z => discRecs Q B (colVecI K V i z))
    (fun i z => discRecs Q B (colVecI K Vᴴ i z)) (fun t => discRecs Q B (rowState (s := s) K t)) π
    Gch

variable {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (π : Equiv.Perm (κ ⊕ Fin s))
  (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2)
include htg

variable (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
  (rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ))

theorem stageWordRF_tg (k : Fin 8) :
    stageWordRF F tg a₀ rcIn rcOut rr π Gch (tg k) = fun y =>
      if k = 0 then wordF₁ F (codeCol a₀) (rcIn y.1.1 y.1.2.1.1.1) (lgC a₀) y.1.2.1.2.2.2.1
      else if k = 1 then wordF₂ F (decCol a₀) (rcIn y.1.1 y.1.2.1.1.1) y.1.2.1.2.2.1.1
      else if k = 2 then wordF₁ F (codeRow a₀) (rr y.1.2.1.1) id y.1.2.2.1.2.1
      else if k = 3 then wordF₂ F (decRow a₀) (rr y.1.2.1.1) y.1.2.2.1.1.1
      else if k = 4 then wordF₁ F (codeCol a₀) (rcOut y.1.1 y.1.2.1.1.1) (lgC a₀)
        y.1.2.1.2.2.2.1
      else if k = 5 then wordF₂ F (decCol a₀) (rcOut y.1.1 y.1.2.1.1.1) y.1.2.1.2.2.1.1
      else if k = 6 then Fin.append (codePerm (Equiv.sumCongr π (Equiv.refl (Fin L)) y.1.1)) 0
      else Fin.append (codePerm ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm y.1.1)) 0 := by
  funext y
  simp only [stageWordRF, htg.eq_iff]
  fin_cases k <;> simp

theorem stageWordRF_child {t : T} (ht : t ∉ Set.range tg) :
    stageWordRF F tg a₀ rcIn rcOut rr π Gch t = fun y => Gch y.1.2.1.1.1 t y.2 := by
  funext y
  have : ∀ k, t ≠ tg k := fun k h => ht ⟨k, h.symm⟩
  simp only [stageWordRF, this, ite_false]

end Words


section Unitary

variable {T : Type*} {L nR s K₁ KW Q B : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [NeZero Q] {κ CW CWr : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW] (F : PrepFam KW Q B)

theorem gate₂_memF :
    gate₂ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := WcTF K₁ KW Q) (Wr := ScrF K₁ KW Q) ∈
      unitaryGroup _ ℂ := by
  refine regGate_mem_unitaryGroup _ fun _ => ?_
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem fourierMat_mem_unitaryGroup

theorem gate₄_memF :
    gate₄ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := WcTF K₁ KW Q) (Wr := ScrF K₁ KW Q) ∈
      unitaryGroup _ ℂ := regGate_mem_unitaryGroup _ fun _ => permMat_mem_unitaryGroup _

theorem gate₅_memF :
    gate₅ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := WcTF K₁ KW Q) (Wr := ScrF K₁ KW Q) ∈
      unitaryGroup _ ℂ := regGate_mem_unitaryGroup _ fun _ => fourierMat_mem_unitaryGroup

theorem gate₆_memF :
    gate₆ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := WcTF K₁ KW Q) (Wr := ScrF K₁ KW Q) ∈
      unitaryGroup _ ℂ := regGate_mem_unitaryGroup _ fun _ => permMat_mem_unitaryGroup _

theorem isUnitary_colPrepCF (codeC : TgC L κ → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (colPrepCF (nR := nR) (s := s) (CW := CW) F codeC t₁ t₂).IsUnitary :=
  ⟨liftR_mem_unitaryGroup gate₅_memF, WCirc.isUnitary_lift _ (stdPrepF_isUnitary _ _ _ _)⟩

theorem isUnitary_rowPrepCF (codeR : TgR L s κ → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (rowPrepCF (nR := nR) (CW := CW) F codeR t₁ t₂).IsUnitary :=
  WCirc.isUnitary_lift _ (stdPrepF_isUnitary _ _ _ _)

theorem isUnitary_unampInCF (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (tc₁ tc₂ tr₁ tr₂ : T) :
    (unampInCF (nR := nR) (s := s) (CW := CW) F codeC codeR tc₁ tc₂ tr₁ tr₂).IsUnitary :=
  ⟨isUnitary_colPrepCF F _ _ _, liftR_mem_unitaryGroup gate₂_memF,
    WCirc.isUnitary_adj (isUnitary_rowPrepCF F _ _ _), liftR_mem_unitaryGroup gate₄_memF,
    liftR_mem_unitaryGroup gate₅_memF⟩

theorem isUnitary_unampOutCF (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (tc₁ tc₂ tr₁ tr₂ : T) :
    (unampOutCF (nR := nR) (s := s) (CW := CW) F codeC codeR tc₁ tc₂ tr₁ tr₂).IsUnitary :=
  ⟨isUnitary_colPrepCF F _ _ _, liftR_mem_unitaryGroup gate₂_memF,
    WCirc.isUnitary_adj (isUnitary_rowPrepCF F _ _ _), liftR_mem_unitaryGroup gate₄_memF,
    liftR_mem_unitaryGroup gate₅_memF, liftR_mem_unitaryGroup gate₆_memF⟩

theorem portInF_isometry (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) :
    (portInF (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) a₀ idxEq cwr₀)ᴴ *
      portInF (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) a₀ idxEq cwr₀ = 1 :=
  withZero_isometry (basisEmb_isometry (pt₀_injective _ _ _)) _

theorem portOutF_isometry (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) :
    (portOutF (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) a₀ idxEq cwr₀)ᴴ *
      portOutF (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) a₀ idxEq cwr₀ = 1 :=
  withZero_isometry (basisEmb_isometry (pt₄_injective _ _ _)) _

theorem isUnitary_stageCF (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) (tg : Fin 8 → T) (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) {child : WCirc T (K₁ + KW) CW}
    (hch : child.IsUnitary) :
    (stageCF (nR := nR) (s := s) F codeC codeR codeP tg a₀ idxEq cwr₀ child).IsUnitary := by
  refine ⟨isUnitary_ampC (isUnitary_unampInCF F _ _ _ _ _ _) (portInF_isometry _ _ _)
      (portOutF_isometry _ _ _), ⟨permMat_mem_unitaryGroup _, WCirc.isUnitary_lift _ hch,
      permMat_mem_unitaryGroup _⟩, WCirc.isUnitary_adj (isUnitary_ampC
        (isUnitary_unampOutCF F _ _ _ _ _ _) (portInF_isometry _ _ _) (portOutF_isometry _ _ _)),
      trivial, WCirc.submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup fun _ =>
        decGateg_mem_unitaryGroup _) _, trivial⟩

end Unitary

section Bound

variable {T : Type*} [DecidableEq T] {L nR s K₁ KW Q : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
  {K : Code 𝔽 s nR} [NeZero Q]
  {κ CW CWr : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ] [Fintype CW] [DecidableEq CW]
  {B : ℕ} [NeZero B] (F : PrepFam KW Q B)

theorem colDzF_fph_clean (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (GReg (TgC L κ) K₁ KW Q) (GReg (TgC L κ) K₁ KW Q) ℂ)
    (i : (κ ⊕ Fin s) ⊕ Fin L) (t : BGrid L nR × (Fin (L + 1) × κ)) (a₀ : κ) :
    (colDzF D i * fphF : Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × WcTF K₁ KW Q)
      ((BGrid L nR × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) ℂ) (t, wc₀F) (tgt₀ a₀, wc₀F) =
      bgridNorm L nR * D i t.1 (gClean (t.2, false)) (gClean ((0, a₀), false)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((t.1, ((0 : Fin (L + 1)), a₀)), wc₀F)]
  · simp only [colDzF, fphF, Matrix.of_apply, tgt₀, fourierMat, chiB_zero_left, mul_one, and_self,
      ite_true]
    rw [mul_comm]; rfl
  · rintro ⟨⟨z, ma⟩, wc⟩ _ hu
    simp only [colDzF, fphF, Matrix.of_apply, tgt₀]
    by_cases h1 : t.1 = z
    · have : ¬ (ma = ((0 : Fin (L + 1)), a₀) ∧ wc = wc₀F) := by
        rintro ⟨rfl, rfl⟩; exact hu (by rw [h1])
      simp [this]
    · simp [h1]
  · simp

/-- **The stage bound for the flagged stage circuit with words from records**: as
`stageC_boundR`, with the same tolerances and the same conclusion. -/
theorem stageCF_boundR [CharP 𝔽 2] (hK : K.Valid)
    (hL1 : 1 ≤ L) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁) (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    {rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit)}
    {rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)}
    (hvIn : ∀ x z, (rcIn (Sum.inl x) z).Valid Q B) (hvOut : ∀ x z, (rcOut (Sum.inl x) z).Valid Q B)
    (hvR : ∀ t, (rr t).Valid Q B)
    (haIn : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp Q B (rcIn (Sum.inl x) z) (Sum.inl ma) - colVec K V x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2)
    (haOut : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp Q B (rcOut (Sum.inl x) z) (Sum.inl ma) - colVec K Vᴴ x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haR : ∀ t, ∑ y, ‖recAmp Q B (rr t) y - rowState (s := s) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) {child : WCirc T (K₁ + KW) CW} (hchU : child.IsUnitary)
    (hchT : child.TagsIn fun t => t ∉ Set.range tg)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) {α' : ℝ} (hα' : 0 ≤ α')
    (hch : ∀ z, ‖(Matrix.of fun a a' => child.evalW (Gch z) (childPort idxEq cwr₀ a)
      (childPort idxEq cwr₀ a')) - feedback V (binPhase K.coord K.α z)‖ ≤ α')
    (π : Equiv.Perm (κ ⊕ Fin s)) :
    ‖(portInF (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) a₀ idxEq cwr₀)ᴴ *
        (stageCF (nR := nR) (s := s) F (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
          child).evalW (stageWordRF F tg a₀ rcIn rcOut rr π Gch) * portInF a₀ idxEq cwr₀ -
        permMat π * V‖ ≤ α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η) := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = stageWordRF (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW)
      (Q := Q) (CW := CW) F tg a₀ rcIn rcOut rr π Gch := ⟨_, rfl⟩
  rw [← hGdef]
  set cw₀ := childPort idxEq cwr₀ a₀ with hcw₀
  -- the words of the preparations depend only on their own registers and the controls
  set DcIn : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (GReg (TgC L κ) K₁ KW Q) (GReg (TgC L κ) K₁ KW Q) ℂ := fun i z =>
    (stdPrepF F (codeCol a₀) (tg 0) (tg 1)).evalW
      (fun t p => G t (eColF.symm ((i, (z, ((scr₀F, false), cw₀))), p))) with hDcIn
  set DcOut : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (GReg (TgC L κ) K₁ KW Q) (GReg (TgC L κ) K₁ KW Q) ℂ := fun i z =>
    (stdPrepF F (codeCol a₀) (tg 4) (tg 5)).evalW
      (fun t p => G t (eColF.symm ((i, (z, ((scr₀F, false), cw₀))), p))) with hDcOut
  set Dr : BGrid L nR × (Fin (L + 1) × κ) →
      Matrix (GReg (TgR L s κ) K₁ KW Q) (GReg (TgR L s κ) K₁ KW Q) ℂ := fun t =>
    (stdPrepF F (codeRow a₀) (tg 2) (tg 3)).evalW
      (fun t' p => G t' (eRowF.symm (((t, wc₀F), (false, cw₀)), p))) with hDr
  have hDin : ∀ σ : ExtCF L nR s K₁ KW Q κ CW, (stdPrepF F (codeCol a₀) (tg 0) (tg 1)).evalW
      (fun t p => G t (eColF.symm (σ, p))) = DcIn σ.1 σ.2.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepF_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRF_tg F htg] <;> rfl
  have hDout : ∀ σ : ExtCF L nR s K₁ KW Q κ CW, (stdPrepF F (codeCol a₀) (tg 4) (tg 5)).evalW
      (fun t p => G t (eColF.symm (σ, p))) = DcOut σ.1 σ.2.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepF_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRF_tg F htg] <;> rfl
  have hDrσ : ∀ σ : ExtRF L nR K₁ KW Q κ CW, (stdPrepF F (codeRow a₀) (tg 2) (tg 3)).evalW
      (fun t p => G t (eRowF.symm (σ, p))) = Dr σ.1.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepF_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRF_tg F htg] <;> rfl
  -- the clean columns of the column preparations
  have hcolIn : ∀ (x : κ ⊕ Fin s) (z : BGrid L nR) (ma : Fin (L + 1) × κ),
      DcIn (Sum.inl x) z (gClean (ma, false)) (gClean ((0, a₀), false)) =
        recAmp Q B (rcIn (Sum.inl x) z) (Sum.inl ma) := by
    intro x z ma
    refine colPrepF_clean_ampR F (hKC := hKC) a₀ (hvIn x z) _ _ _ ?_ ?_ ma
    · intro t; simp only [hGdef, stageWordRF_tg F htg]; rfl
    · intro l; simp only [hGdef, stageWordRF_tg F htg]; rfl
  have hcolOut : ∀ (x : κ ⊕ Fin s) (z : BGrid L nR) (ma : Fin (L + 1) × κ),
      DcOut (Sum.inl x) z (gClean (ma, false)) (gClean ((0, a₀), false)) =
        recAmp Q B (rcOut (Sum.inl x) z) (Sum.inl ma) := by
    intro x z ma
    refine colPrepF_clean_ampR F (hKC := hKC) a₀ (hvOut x z) _ _ _ ?_ ?_ ma
    · intro t; simp only [hGdef, stageWordRF_tg F htg]; rfl
    · intro l; simp only [hGdef, stageWordRF_tg F htg]; rfl
  have hrow : ∀ (t : BGrid L nR × (Fin (L + 1) × κ)) (y : TgR L s κ),
      Dr t (gClean y) (gClean (ix₀ a₀)) = recAmp Q B (rr t) y := by
    intro t y
    have hc := stdPrepF_cleanR F (codeRow a₀) (codeRow_injective a₀ hKR)
      (zcode_self _) (tg 2) (tg 3) (hvR t) (lg := id) Function.injective_id
      (dec := decRow a₀) (fun x => decRow_codeRow a₀ hKR x)
      (fun t' p => G t' (eRowF.symm (((t, wc₀F), (false, cw₀)), p))) ?_ ?_
    · rw [← mul_ket_apply' (Dr t), hDr]
      simp only at hc ⊢
      rw [hc]
      exact sum_smul_ket_apply (fun l => gClean (id l)) gClean_injective _ y
    · intro t'; simp only [hGdef, stageWordRF_tg F htg]; rfl
    · intro l; simp only [hGdef, stageWordRF_tg F htg]; rfl
  -- the encoder bounds
  have hbound_col : ∀ (W : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)
      (rc : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
      (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
        Matrix (GReg (TgC L κ) K₁ KW Q) (GReg (TgC L κ) K₁ KW Q) ℂ),
      (∀ x z, ∑ ma : Fin (L + 1) × κ, ‖recAmp Q B (rc (Sum.inl x) z) (Sum.inl ma) -
        colVec K W x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2) →
      (∀ (x : κ ⊕ Fin s) (z : BGrid L nR) (ma : Fin (L + 1) × κ),
        D (Sum.inl x) z (gClean (ma, false)) (gClean ((0, a₀), false)) =
        recAmp Q B (rc (Sum.inl x) z) (Sum.inl ma)) →
      ∀ x, ∑ t, ‖(colDzF D (Sum.inl x) * fphF :
        Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × WcTF K₁ KW Q)
        ((BGrid L nR × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) ℂ) (t, wc₀F) (tgt₀ a₀, wc₀F) -
        prepCol (L := L) (nR := nR) K W x t‖ ^ 2 ≤ (η / 8) ^ 2 := by
    intro W rc D hacc hcl x
    have e : ∀ t : BGrid L nR × (Fin (L + 1) × κ),
        (colDzF D (Sum.inl x) * fphF : Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × WcTF K₁ KW Q)
          ((BGrid L nR × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) ℂ) (t, wc₀F) (tgt₀ a₀, wc₀F) -
          prepCol K W x t =
          bgridNorm L nR * (recAmp Q B (rc (Sum.inl x) t.1) (Sum.inl t.2) -
            colVec K W x t.1 (Sum.inl t.2)) := by
      intro t
      rw [colDzF_fph_clean, hcl, mul_sub]
      rfl
    simp only [e]
    exact sum_gridNorm_sq_le (f := fun z ma => recAmp Q B (rc (Sum.inl x) z) (Sum.inl ma) -
      colVec K W x z (Sum.inl ma)) fun z => hacc x z
  have hbin := hbound_col V rcIn DcIn haIn hcolIn
  have hbout := hbound_col Vᴴ rcOut DcOut haOut hcolOut
  have hψ : ∀ t, ∑ y, ‖(fun t => (Dr t).submatrix assocRF assocRF) t (y, scr₀F) (ix₀ a₀, scr₀F) -
      rowAmp (s := s) K t.1 t.2.1 t.2.2 y‖ ^ 2 ≤ (η / 8) ^ 2 := by
    intro t
    have e : ∀ y, (fun t => (Dr t).submatrix assocRF assocRF) t (y, scr₀F) (ix₀ a₀, scr₀F) =
        recAmp Q B (rr t) y := fun y => hrow t y
    simp only [e]
    exact haR t
  have hR : ∀ t, (fun t => (Dr t).submatrix assocRF assocRF) t ∈ unitaryGroup _ ℂ := fun t =>
    WCirc.submatrix_equiv_mem_unitaryGroup
      (WCirc.evalW_mem_unitaryGroup _ (stdPrepF_isUnitary _ _ _ _)) assocRF
  have hin := encoder_registers (tgt₀ a₀) wc₀F scr₀F (ix₀ a₀) (fun i => colDzF DcIn i * fphF)
    (fun t => (Dr t).submatrix assocRF assocRF) hK hV hD hη.le hR hbin hψ
  have hout := encoder_registers_out (tgt₀ a₀) wc₀F scr₀F (ix₀ a₀)
    (fun i => colDzF DcOut i * fphF)
    (fun t => (Dr t).submatrix assocRF assocRF) hK hV hD hη.le hR hbout hψ
  rw [← liftR_compress (S := CW) _ _ _ cw₀] at hin hout
  -- the semantics of the circuit
  have hUin_eq := evalW_unampInCF F G (codeCol a₀) (codeRow a₀) (tg 0) (tg 1) (tg 2) (tg 3) DcIn
    hDin Dr hDrσ
  have hUout_eq := evalW_unampOutCF F G (codeCol a₀) (codeRow a₀) (tg 4) (tg 5) (tg 2) (tg 3)
    DcOut hDout Dr hDrσ
  have hUin := WCirc.evalW_mem_unitaryGroup G (isUnitary_unampInCF (CW := CW) F (codeCol a₀)
    (codeRow a₀) (tg 0) (tg 1) (tg 2) (tg 3))
  have hUout := WCirc.evalW_mem_unitaryGroup G (isUnitary_unampOutCF (CW := CW) F (codeCol a₀)
    (codeRow a₀) (tg 4) (tg 5) (tg 2) (tg 3))
  rw [hUin_eq] at hUin
  rw [hUout_eq] at hUout
  have hCu : (childCF (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) idxEq child).IsUnitary :=
    ⟨permMat_mem_unitaryGroup _, WCirc.isUnitary_lift _ hchU, permMat_mem_unitaryGroup _⟩
  have hC := norm_le_one_of_mem_unitaryGroup (WCirc.evalW_mem_unitaryGroup G hCu)
  have hchild := childCF_block G idxEq cwr₀ a₀ child Gch fun e =>
    WCirc.evalW_congr hchT fun t ht => by
      funext y'; simp only [hGdef, stageWordRF_child F htg a₀ π Gch rcIn rcOut rr ht]
  have hmain := stage_bound_coherent K.coord K.α hV hD hL1 (portInF_isometry a₀ idxEq cwr₀)
    (portOutF_isometry a₀ idxEq cwr₀) hUin hUout hC hα' hin hout hchild hch
  have hinjP : Function.Injective (codePerm (L := L) (s := s) (κ := κ) (K₁ := K₁)) :=
    codePerm_injective hKR
  have hperm := permCF_data G codePerm hinjP (tg 6) (tg 7) π a₀ idxEq cwr₀
    (fun y => by simp only [hGdef, stageWordRF_tg F htg]; rfl)
    (fun y => by simp only [hGdef, stageWordRF_tg F htg]; rfl)
  have hsem : (stageCF (nR := nR) (s := s) F (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
      child).evalW G = (permCF codePerm (tg 6) (tg 7)).evalW G *
        (oaaRound (liftR (gate₆ * (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocRF assocRF) *
          gate₂ * gate₁ fun i => colDzF DcOut i * fphF))) (portInF a₀ idxEq cwr₀)
            (portOutF a₀ idxEq cwr₀))ᴴ *
        (childCF idxEq child).evalW G *
        oaaRound (liftR (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocRF assocRF) * gate₂ *
          gate₁ fun i => colDzF DcIn i * fphF)) (portInF a₀ idxEq cwr₀) (portOutF a₀ idxEq cwr₀) := by
    simp only [stageCF, WCirc.evalW, WCirc.evalW_adj]
    rw [evalW_ampC, evalW_ampC, hUin_eq, hUout_eq]
  rw [hsem]
  have e : (portInF a₀ idxEq cwr₀)ᴴ * ((permCF codePerm (tg 6) (tg 7)).evalW G *
        (oaaRound (liftR (gate₆ * (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocRF assocRF) *
          gate₂ * gate₁ fun i => colDzF DcOut i * fphF))) (portInF a₀ idxEq cwr₀)
            (portOutF a₀ idxEq cwr₀))ᴴ *
        (childCF idxEq child).evalW G *
        oaaRound (liftR (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocRF assocRF) * gate₂ *
          gate₁ fun i => colDzF DcIn i * fphF)) (portInF a₀ idxEq cwr₀) (portOutF a₀ idxEq cwr₀)) *
        portInF a₀ idxEq cwr₀ - permMat π * V =
      permMat π * ((portInF a₀ idxEq cwr₀)ᴴ * ((oaaRound (liftR (gate₆ * (gate₅ * gate₄ *
          gate₃ (fun t => (Dr t).submatrix assocRF assocRF) * gate₂ *
            gate₁ fun i => colDzF DcOut i * fphF)))
          (portInF a₀ idxEq cwr₀) (portOutF a₀ idxEq cwr₀))ᴴ * (childCF idxEq child).evalW G *
        oaaRound (liftR (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocRF assocRF) * gate₂ *
          gate₁ fun i => colDzF DcIn i * fphF)) (portInF a₀ idxEq cwr₀) (portOutF a₀ idxEq cwr₀)) *
        portInF a₀ idxEq cwr₀ - V) := by
    rw [Matrix.mul_sub]
    simp only [← Matrix.mul_assoc]
    rw [hperm]
  rw [e]
  exact norm_mul_le_of_norm_le_one (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup π))
    hmain

/-- **The stage bound for the flagged stage circuit with its words** (Appendices D and E, with the
input precision of Appendix E.6): as `stageC_bound`, for the records of Corollary D.2 of a computed
matrix `V_w` with `‖V_w - V‖ ≤ e`. -/
theorem stageCF_bound [CharP 𝔽 2] (hK : K.Valid)
    (hL1 : 1 ≤ L) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁) (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    {δ : ℝ} (hδ : 0 < δ) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q) (hBB : 2 * Real.pi / δ ≤ B)
    {Vw : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} {e : ℝ} (he : 0 ≤ e) (hVe : ‖Vw - V‖ ≤ e)
    (he3 : 2 * ((L : ℝ) + 1) ^ 2 * e ≤ 1 / 3) (hδe : δ + 2 * ((L : ℝ) + 1) ^ 2 * e ≤ η / 8)
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) {child : WCirc T (K₁ + KW) CW} (hchU : child.IsUnitary)
    (hchT : child.TagsIn fun t => t ∉ Set.range tg)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) {α' : ℝ} (hα' : 0 ≤ α')
    (hch : ∀ z, ‖(Matrix.of fun a a' => child.evalW (Gch z) (childPort idxEq cwr₀ a)
      (childPort idxEq cwr₀ a')) - feedback V (binPhase K.coord K.α z)‖ ≤ α')
    (π : Equiv.Perm (κ ⊕ Fin s)) :
    ‖(portInF (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) a₀ idxEq cwr₀)ᴴ *
        (stageCF (nR := nR) (s := s) F (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
          child).evalW (stageWordF K F tg a₀ Vw π Gch) * portInF a₀ idxEq cwr₀ - permMat π * V‖ ≤
      α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η) := by
  have hKC' : Fintype.card ((Fin (L + 1) × κ) ⊕ Unit) ≤ 2 ^ K₁ := card_colLabels.trans hKC
  have hV' : Vᴴ ∈ unitaryGroup (κ ⊕ Fin s) ℂ := conjTranspose_mem_unitaryGroup hV
  have hD' : ‖blkD Vᴴ‖ ≤ 1 / 2 := by rw [blkD_conjTranspose, norm_conjTranspose']; exact hD
  have hVe' : ‖Vwᴴ - Vᴴ‖ ≤ e := by
    rw [← Matrix.conjTranspose_sub, norm_conjTranspose']; exact hVe
  have hL0 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  have hδ8 : δ ≤ η / 8 := by nlinarith
  have gIn := discRecs_colVec_good (K := K) (nR := nR) (Q := Q) (B := B) hV hD he hVe he3 hδ hδe
    (q_bound hδ hKC' hQ) hBB
  have gOut := discRecs_colVec_good (K := K) (nR := nR) (Q := Q) (B := B) hV' hD' he hVe' he3 hδ
    hδe (q_bound hδ hKC' hQ) hBB
  have gR := discRecs_rowState_good (K := K) (L := L) (nR := nR) (s := s) (κ := κ) (Q := Q) (B := B)
    hδ hδ8 (q_bound hδ hKR hQ) hBB
  unfold stageWordF
  exact stageCF_boundR F (rcIn := fun i z => discRecs Q B (colVecI K Vw i z))
    (rcOut := fun i z => discRecs Q B (colVecI K Vwᴴ i z))
    (rr := fun t => discRecs Q B (rowState (s := s) K t))
    hK hL1 hV hD hη hKC hKR (fun x z => (gIn x z).1) (fun x z => (gOut x z).1)
    (fun t => (gR t).1) (fun x z => (gIn x z).2) (fun x z => (gOut x z).2) (fun t => (gR t).2)
    htg a₀ idxEq cwr₀ hchU hchT Gch hα' hch π

end Bound

section Level

variable {T : Type*} [DecidableEq T] {L nR s K₁ KW Q B : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
  {K : Code 𝔽 s nR} [NeZero Q] [NeZero B] {κ CW CWr : Type*} [Fintype κ] [DecidableEq κ]
  [Nonempty κ] [Enum κ] [Fintype CW] [DecidableEq CW] (F : PrepFam KW Q B)

/-- **The stage's lookups ignore the unused suffix of the history**: the words read by the eight
lookups of the stage depend only on the stage's own registers. The child's register holds the
phase registers and the work of all deeper levels; it may hold any value, nonzero ones included
(as it does when the circuit is reversed). -/
theorem stageWordRF_suffix {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)) (π : Equiv.Perm (κ ⊕ Fin s))
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) (k : Fin 8)
    (y : SRegF L nR s K₁ KW Q κ CW) (c : CW) :
    stageWordRF F tg a₀ rcIn rcOut rr π Gch (tg k) (y.1, c) =
      stageWordRF F tg a₀ rcIn rcOut rr π Gch (tg k) y := by
  simp only [stageWordRF_tg F htg]

/-- **One binary recursion level** (Appendix H, with the record accuracy as a hypothesis). The
stage circuit reads the column records (four lookups in each amplified encoder) and the erasure
records (two lookups, shared by both encoders), calls the child once, coherently: the child's
words are read at the stage's own phase register, which is a history wire of the address and is
not copied. It then undoes the row permutation (two lookups). It makes `26` queries besides the
child's; its own lookups ignore the child's register whatever it holds; and if the records
prepare the column and erasure states within `η/8` and the child's blocks are within `α'` of
`F(Z(z))`, its selected block is within `α' + 16(4^{-L} + η)` of `P_π V`. -/
theorem one_level [CharP 𝔽 2] (hK : K.Valid) (hL1 : 1 ≤ L) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁) (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    {rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit)}
    {rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ)}
    (hvIn : ∀ x z, (rcIn (Sum.inl x) z).Valid Q B) (hvOut : ∀ x z, (rcOut (Sum.inl x) z).Valid Q B)
    (hvR : ∀ t, (rr t).Valid Q B)
    (haIn : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp Q B (rcIn (Sum.inl x) z) (Sum.inl ma) - colVec K V x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2)
    (haOut : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp Q B (rcOut (Sum.inl x) z) (Sum.inl ma) - colVec K Vᴴ x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haR : ∀ t, ∑ y, ‖recAmp Q B (rr t) y - rowState (s := s) K t y‖ ^ 2 ≤ (η / 8) ^ 2)
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) [Fintype CWr] [DecidableEq CWr]
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) {child : WCirc T (K₁ + KW) CW}
    (hchU : child.IsUnitary) (hchT : child.TagsIn fun t => t ∉ Set.range tg)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) {α' : ℝ} (hα' : 0 ≤ α')
    (hch : ∀ z, ‖(Matrix.of fun a a' => child.evalW (Gch z) (childPort idxEq cwr₀ a)
      (childPort idxEq cwr₀ a')) - feedback V (binPhase K.coord K.α z)‖ ≤ α')
    (π : Equiv.Perm (κ ⊕ Fin s)) :
    (stageCF (nR := nR) (s := s) F (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
        child).queries = child.queries + 26 ∧
    (∀ (k : Fin 8) (y : SRegF L nR s K₁ KW Q κ CW) (c : CW),
      stageWordRF F tg a₀ rcIn rcOut rr π Gch (tg k) (y.1, c) =
        stageWordRF F tg a₀ rcIn rcOut rr π Gch (tg k) y) ∧
    (∀ t, t ∉ Set.range tg → ∀ y : SRegF L nR s K₁ KW Q κ CW,
      stageWordRF F tg a₀ rcIn rcOut rr π Gch t y = Gch y.1.2.1.1.1 t y.2) ∧
    ‖(portInF (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) a₀ idxEq cwr₀)ᴴ *
        (stageCF (nR := nR) (s := s) F (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
          child).evalW (stageWordRF F tg a₀ rcIn rcOut rr π Gch) * portInF a₀ idxEq cwr₀ -
        permMat π * V‖ ≤ α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η) :=
  ⟨queries_stageCF F _ _ _ tg a₀ idxEq cwr₀ child,
    stageWordRF_suffix F htg a₀ rcIn rcOut rr π Gch,
    fun _ ht y => by rw [stageWordRF_child F htg a₀ π Gch rcIn rcOut rr ht],
    stageCF_boundR F hK hL1 hV hD hη hKC hKR hvIn hvOut hvR haIn haOut haR htg a₀ idxEq cwr₀ hchU
      hchT Gch hα' hch π⟩

end Level


end Bin

end Refined

end LinearQuerySynthesis
