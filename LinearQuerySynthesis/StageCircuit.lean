/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.StageWire

/-!
# One stage as a word-lookup circuit: the child call, the row permutation and the stage bound

* `swapPerm`, `childC`: the child, run on its own register, between two exchanges of the selected
  index `a` with the child's index register. `childC_block`: between the selected output ports its
  block is `⊕_z A_z`, where `A_z` is the child's own compressed block with the words read at the
  phase `z`. No property of the child off its data port is used.
* `permC`: lookup `π(i)` into the row scratch, exchange it with the index,
  lookup `π⁻¹` to erase. `permC_data`: on the data port it is the permutation of the indices.
* `colVec`, `rowState`: the unit vectors supplied by the oracle (eq. (D.3) with its failure
  amplitude, and the row states); `stageWord`: the tagged words of one stage.
* `colAmp_perturb`: with exact phases the column amplitudes of a supplied matrix `V'`
  with `‖V' - V‖ ≤ e` move by at most `2(L+1)² e` in `ℓ²`; `colAmp_norm_le_one`, `colVec_norm'`:
  they keep norm at most one, so the column states stay unit vectors; `disc_colVec_err`: the
  discretisation and input errors add.
* **`stageC_bound`**: for the stage circuit with the stage words of a supplied matrix `V'` with
  `‖V' - V‖ ≤ e` and of `π`, if `δ + 2(L+1)² e ≤ η/8` and the child's compressed blocks are within
  `α'` of `F_V(Z(z))`, the compressed block of the stage is within `α' + 16(4^{-L} + η)` of `P_π V`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

section Pieces

variable {T : Type*} {M L s K₁ K₂ Q : ℕ} [NeZero M] [NeZero Q] {κ CW CWr : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW]

/-- The registers left untouched by the exchange of the selected index with the child index. -/
abbrev ExtS (M L s K₁ K₂ Q : ℕ) (κ CWr : Type*) :=
  ((κ ⊕ Fin s) ⊕ Fin L) × (((Grid M L × Fin (L + 1)) × (WcT K₁ K₂ Q × (Scr K₁ K₂ Q × Bool))) × CWr)

def eSw (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) :
    SReg M L s K₁ K₂ Q κ CW ≃ ExtS M L s K₁ K₂ Q κ CWr × (κ × (κ ⊕ Fin L)) where
  toFun y := ((y.1.1, (((y.1.2.1.1.1, y.1.2.1.1.2.1), (y.1.2.1.2, y.1.2.2)), (idxEq y.2).2)),
    (y.1.2.1.1.2.2, (idxEq y.2).1))
  invFun p := ((p.1.1, (((p.1.2.1.1.1, (p.1.2.1.1.2, p.2.1)), p.1.2.1.2.1), p.1.2.1.2.2)),
    idxEq.symm (p.2.2, p.1.2.2))
  left_inv y := by simp
  right_inv p := by simp

/-- The exchange of the selected index `a` with the child's index register. -/
noncomputable def swapPerm (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) :
    Equiv.Perm (SReg M L s K₁ K₂ Q κ CW) :=
  (eSw idxEq).trans ((Equiv.prodCongr (Equiv.refl _)
    (decEquiv ⟨Sum.inl, Sum.inl_injective⟩)).trans (eSw idxEq).symm)

/-- The child call: exchange, the child on its own register, exchange back. -/
noncomputable def childC (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (child : WCirc T (K₁ + K₂) CW) :
    WCirc T (K₁ + K₂) (SReg M L s K₁ K₂ Q κ CW) :=
  .seq (.gate (permMat (swapPerm idxEq))) (.seq (.lift (Equiv.refl _) child)
    (.gate (permMat (swapPerm idxEq))))

/-- The lookup target of the permutation: the label and record words of the row scratch. -/
noncomputable def lensP : BitLens (SReg M L s K₁ K₂ Q κ CW) (K₁ + K₂) := BitLens.lift eRow lensLR

/-- The exchange of the index with its code in the row label word. -/
noncomputable def permEx (codeP : TgR L s κ → Fin K₁ → ZMod 2) :
    Matrix (SReg M L s K₁ K₂ Q κ CW) (SReg M L s K₁ K₂ Q κ CW) ℂ :=
  (ctrl fun _ : ExtR M L K₁ K₂ Q κ CW =>
    (decGate codeP : Matrix (PReg (TgR L s κ) K₁ K₂ Q) (PReg (TgR L s κ) K₁ K₂ Q) ℂ)).submatrix
      eRow eRow

/-- The row permutation: two lookups around an exchange. -/
noncomputable def permC (codeP : TgR L s κ → Fin K₁ → ZMod 2) (tp₁ tp₂ : T) :
    WCirc T (K₁ + K₂) (SReg M L s K₁ K₂ Q κ CW) :=
  .seq (.look tp₁ lensP) (.seq (.gate (permEx codeP)) (.look tp₂ lensP))

/-- The clean scratch. -/
def scr₀ : Scr K₁ K₂ Q := ((0, (0, 0)), 0)

/-- The clean column work. -/
def wc₀ : WcT K₁ K₂ Q := (false, scr₀)

/-- The clean target registers of the encoders. -/
def tgt₀ (a₀ : κ) : Grid M L × (Fin (L + 1) × κ) := (0, (0, a₀))

/-- The clean row-erasure output. -/
def ix₀ (a₀ : κ) : (κ ⊕ Fin s) ⊕ Fin L := Sum.inl (Sum.inl a₀)

/-- The child's data port and its clean register. -/
def childPort (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) (a : κ) : CW := idxEq.symm (Sum.inl a, cwr₀)

/-- The data port of the stage. -/
noncomputable def portIn (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) :
    Matrix (SReg M L s K₁ K₂ Q κ CW) (κ ⊕ Fin s) ℂ :=
  withZero (basisEmb (pt₀ (s := s) (Wr := Scr K₁ K₂ Q) (tgt₀ (M := M) (L := L) a₀) wc₀ scr₀))
    (childPort idxEq cwr₀ a₀)

/-- The selected output port of the encoders. -/
noncomputable def portOut (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) :
    Matrix (SReg M L s K₁ K₂ Q κ CW) (Grid M L × κ) ℂ :=
  withZero (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := WcT K₁ K₂ Q) (Wr := Scr K₁ K₂ Q)
    (ix₀ a₀) wc₀ scr₀)) (childPort idxEq cwr₀ a₀)

variable (B : ℕ) [NeZero B]

/-- **One stage**: the amplified input encoder, the child call, the adjoint amplified output
encoder and the row permutation. -/
noncomputable def stageC (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2)
    (tg : Fin 8 → T) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr)
    (child : WCirc T (K₁ + K₂) CW) : WCirc T (K₁ + K₂) (SReg M L s K₁ K₂ Q κ CW) :=
  .seq (ampC (unampInC B codeC codeR (tg 0) (tg 1) (tg 2) (tg 3))
      (1 - (2 : ℂ) • (portOut a₀ idxEq cwr₀ * (portOut a₀ idxEq cwr₀)ᴴ))
      (-(1 - (2 : ℂ) • (portIn a₀ idxEq cwr₀ * (portIn a₀ idxEq cwr₀)ᴴ))))
    (.seq (childC idxEq child)
      (.seq (ampC (unampOutC B codeC codeR (tg 4) (tg 5) (tg 2) (tg 3))
          (1 - (2 : ℂ) • (portOut a₀ idxEq cwr₀ * (portOut a₀ idxEq cwr₀)ᴴ))
          (-(1 - (2 : ℂ) • (portIn a₀ idxEq cwr₀ * (portIn a₀ idxEq cwr₀)ᴴ)))).adj
        (permC codeP (tg 6) (tg 7))))

/-- **The query count of a stage**: `26` plus the child's. -/
theorem queries_stageC (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2)
    (tg : Fin 8 → T) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr)
    (child : WCirc T (K₁ + K₂) CW) [Fintype CWr] [DecidableEq CWr] :
    (stageC (M := M) (s := s) (Q := Q) B codeC codeR codeP tg a₀ idxEq cwr₀ child).queries =
      child.queries + 26 := by
  simp [stageC, queries_ampC, unampInC, unampOutC, encG, queries_colPrepC, queries_rowPrepC,
    childC, permC]
  ring

end Pieces


section Semantics

variable {T : Type*} {M L s K₁ K₂ Q : ℕ} [NeZero M] [NeZero Q] {κ CW CWr : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW] (B : ℕ) [NeZero B]

/-- **The column preparation in the form of `gate₁`** (when its words read only the index, the
phase and its own registers). -/
theorem evalW_colPrepC (G : T → SReg M L s K₁ K₂ Q κ CW → Fin (K₁ + K₂) → ZMod 2)
    (codeC : TgC L κ → Fin K₁ → ZMod 2) (t₁ t₂ : T)
    (D : ((κ ⊕ Fin s) ⊕ Fin L) → Grid M L →
      Matrix (PReg (TgC L κ) K₁ K₂ Q) (PReg (TgC L κ) K₁ K₂ Q) ℂ)
    (hD : ∀ σ : ExtC M L s K₁ K₂ Q κ CW,
      (stdPrep K₁ K₂ Q B codeC t₁ t₂).evalW (fun t p => G t (eCol.symm (σ, p))) = D σ.1 σ.2.1) :
    (colPrepC (M := M) (s := s) (CW := CW) B codeC t₁ t₂).evalW G =
      liftR (gate₁ fun i => colDz D i * fph) := by
  have h1 : (colPrepC (M := M) (s := s) (CW := CW) B codeC t₁ t₂).evalW G =
      (WCirc.lift eCol (stdPrep K₁ K₂ Q B codeC t₁ t₂)).evalW G * liftR gate₅ := rfl
  rw [h1, WCirc.evalW_lift]
  simp only [hD]
  rw [lifted_col_eq, gate₅_eq_regGate, liftR_mul, regGate_mul_same]
  rfl

/-- **The row preparation in the form of `gate₃`** (when its words read only the frequency,
degree and selected index, and its own registers). -/
theorem evalW_rowPrepC_adj (G : T → SReg M L s K₁ K₂ Q κ CW → Fin (K₁ + K₂) → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (t₁ t₂ : T)
    (R : Grid M L × (Fin (L + 1) × κ) →
      Matrix (PReg (TgR L s κ) K₁ K₂ Q) (PReg (TgR L s κ) K₁ K₂ Q) ℂ)
    (hR : ∀ σ : ExtR M L K₁ K₂ Q κ CW,
      (stdPrep K₁ K₂ Q B codeR t₁ t₂).evalW (fun t p => G t (eRow.symm (σ, p))) = R σ.1.1) :
    (rowPrepC (M := M) (CW := CW) B codeR t₁ t₂).adj.evalW G =
      liftR (gate₃ (Wc := WcT K₁ K₂ Q) fun t => (R t).submatrix assocR assocR) := by
  rw [WCirc.evalW_adj]
  have h1 : (rowPrepC (M := M) (CW := CW) B codeR t₁ t₂).evalW G =
      (WCirc.lift eRow (stdPrep K₁ K₂ Q B codeR t₁ t₂)).evalW G := rfl
  rw [h1, WCirc.evalW_lift]
  simp only [hR]
  rw [lifted_row_eq, liftR_conjTranspose, regGate_conjTranspose]
  rfl

/-- The unamplified input encoder in the form of `encoder_registers`. -/
theorem evalW_unampInC (G : T → SReg M L s K₁ K₂ Q κ CW → Fin (K₁ + K₂) → ZMod 2)
    (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    (tc₁ tc₂ tr₁ tr₂ : T)
    (D : ((κ ⊕ Fin s) ⊕ Fin L) → Grid M L →
      Matrix (PReg (TgC L κ) K₁ K₂ Q) (PReg (TgC L κ) K₁ K₂ Q) ℂ)
    (hD : ∀ σ : ExtC M L s K₁ K₂ Q κ CW,
      (stdPrep K₁ K₂ Q B codeC tc₁ tc₂).evalW (fun t p => G t (eCol.symm (σ, p))) = D σ.1 σ.2.1)
    (R : Grid M L × (Fin (L + 1) × κ) →
      Matrix (PReg (TgR L s κ) K₁ K₂ Q) (PReg (TgR L s κ) K₁ K₂ Q) ℂ)
    (hR : ∀ σ : ExtR M L K₁ K₂ Q κ CW,
      (stdPrep K₁ K₂ Q B codeR tr₁ tr₂).evalW (fun t p => G t (eRow.symm (σ, p))) = R σ.1.1) :
    (unampInC (M := M) (s := s) (CW := CW) B codeC codeR tc₁ tc₂ tr₁ tr₂).evalW G =
      liftR (gate₅ * gate₄ * gate₃ (fun t => (R t).submatrix assocR assocR) * gate₂ *
        gate₁ fun i => colDz D i * fph) := by
  have h1 : (unampInC (M := M) (s := s) (CW := CW) B codeC codeR tc₁ tc₂ tr₁ tr₂).evalW G =
      liftR gate₅ * liftR gate₄ * (rowPrepC (M := M) (CW := CW) B codeR tr₁ tr₂).adj.evalW G *
        liftR gate₂ * (colPrepC (M := M) (s := s) (CW := CW) B codeC tc₁ tc₂).evalW G := by
    simp only [unampInC, encG, WCirc.evalW, Matrix.mul_assoc]
  rw [h1, evalW_colPrepC B G codeC tc₁ tc₂ D hD, evalW_rowPrepC_adj B G codeR tr₁ tr₂ R hR]
  simp only [liftR_mul]

/-- The unamplified output encoder in the form of `encoder_registers_out`. -/
theorem evalW_unampOutC (G : T → SReg M L s K₁ K₂ Q κ CW → Fin (K₁ + K₂) → ZMod 2)
    (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    (tc₁ tc₂ tr₁ tr₂ : T)
    (D : ((κ ⊕ Fin s) ⊕ Fin L) → Grid M L →
      Matrix (PReg (TgC L κ) K₁ K₂ Q) (PReg (TgC L κ) K₁ K₂ Q) ℂ)
    (hD : ∀ σ : ExtC M L s K₁ K₂ Q κ CW,
      (stdPrep K₁ K₂ Q B codeC tc₁ tc₂).evalW (fun t p => G t (eCol.symm (σ, p))) = D σ.1 σ.2.1)
    (R : Grid M L × (Fin (L + 1) × κ) →
      Matrix (PReg (TgR L s κ) K₁ K₂ Q) (PReg (TgR L s κ) K₁ K₂ Q) ℂ)
    (hR : ∀ σ : ExtR M L K₁ K₂ Q κ CW,
      (stdPrep K₁ K₂ Q B codeR tr₁ tr₂).evalW (fun t p => G t (eRow.symm (σ, p))) = R σ.1.1) :
    (unampOutC (M := M) (s := s) (CW := CW) B codeC codeR tc₁ tc₂ tr₁ tr₂).evalW G =
      liftR (gate₆ * (gate₅ * gate₄ * gate₃ (fun t => (R t).submatrix assocR assocR) * gate₂ *
        gate₁ fun i => colDz D i * fph)) := by
  have h1 : (unampOutC (M := M) (s := s) (CW := CW) B codeC codeR tc₁ tc₂ tr₁ tr₂).evalW G =
      liftR gate₆ * (liftR gate₅ * liftR gate₄ *
        (rowPrepC (M := M) (CW := CW) B codeR tr₁ tr₂).adj.evalW G *
        liftR gate₂ * (colPrepC (M := M) (s := s) (CW := CW) B codeC tc₁ tc₂).evalW G) := by
    simp only [unampOutC, encG, WCirc.evalW, Matrix.mul_assoc]
  rw [h1, evalW_colPrepC B G codeC tc₁ tc₂ D hD, evalW_rowPrepC_adj B G codeR tr₁ tr₂ R hR]
  simp only [liftR_mul]

end Semantics


section ChildPerm

variable {T : Type*} {M L s K₁ K₂ Q : ℕ} [NeZero M] [NeZero Q] {κ CW CWr : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW]

theorem decFun_code {Tg Lb : Type*} [DecidableEq Lb] (code : Tg ↪ Lb) (t t' : Tg) :
    decFun code (t, code t') = (t', code t) := decEquiv_code code t t'

theorem prodMap_invol {A B : Type*} (σ : Equiv.Perm B) (hσ : ∀ b, σ (σ b) = b) (q : A × B) :
    Prod.map id σ (Prod.map id σ q) = q := by
  obtain ⟨a, b⟩ := q; simp [hσ]

theorem swapPerm_invol (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (y : SReg M L s K₁ K₂ Q κ CW) :
    swapPerm idxEq (swapPerm idxEq y) = y := by
  simp only [swapPerm, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl]
  rw [prodMap_invol _ (fun p => decFun_decFun _ p), Equiv.symm_apply_apply]

theorem swapPerm_inv (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) :
    (swapPerm (M := M) (s := s) (K₁ := K₁) (K₂ := K₂) (Q := Q) idxEq)⁻¹ = swapPerm idxEq := by
  ext y : 1
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, swapPerm_invol]

theorem swapPerm_out (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) (a₀ : κ) (z : Grid M L)
    (a : κ) :
    swapPerm (s := s) (K₁ := K₁) (K₂ := K₂) (Q := Q) idxEq
        (pt₄ (Wc := WcT K₁ K₂ Q) (Wr := Scr K₁ K₂ Q) (ix₀ a₀) wc₀ scr₀ (z, a),
          childPort idxEq cwr₀ a₀) =
      (pt₄ (ix₀ a₀) wc₀ scr₀ (z, a₀), childPort idxEq cwr₀ a) := by
  simp only [swapPerm, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl]
  have h1 : eSw idxEq (pt₄ (Wc := WcT K₁ K₂ Q) (Wr := Scr K₁ K₂ Q) (s := s) (ix₀ a₀) wc₀ scr₀ (z, a),
      childPort idxEq cwr₀ a₀) = ((ix₀ a₀, (((z, 0), (wc₀, (scr₀, false))), cwr₀)), (a, Sum.inl a₀)) := by
    simp [eSw, pt₄, childPort]
  have h2 : (decEquiv ⟨Sum.inl, Sum.inl_injective⟩) (a, (Sum.inl a₀ : κ ⊕ Fin L)) =
      (a₀, Sum.inl a) := decFun_code ⟨Sum.inl, Sum.inl_injective⟩ a a₀
  rw [h1, Prod.map_apply, h2]
  simp [eSw, pt₄, childPort]

theorem basisEmb_conjTranspose_mul_permMat {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    [DecidableEq Z] (f : X → Z) (hf : Function.Injective f) (τ : Equiv.Perm Z) (π : Equiv.Perm X)
    (h : ∀ x, τ (f x) = f (π x)) : (basisEmb f)ᴴ * permMat τ = permMat π * (basisEmb f)ᴴ := by
  have _ := hf  -- not needed by this proof; kept in the statement
  ext x y
  have e1 : ((basisEmb f)ᴴ * permMat τ) x y = if f x = τ y then 1 else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
    · simp [basisEmb, permMat, conjTranspose_apply]
    · intro q _ hq; simp [basisEmb, conjTranspose_apply, hq]
    · simp
  have e2 : (permMat π * (basisEmb f)ᴴ) x y = if y = f (π⁻¹ x) then 1 else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π⁻¹ x)]
    · simp [basisEmb, permMat, conjTranspose_apply]
    · intro b _ hb
      have : ¬ x = π b := fun h' => hb (by rw [h']; simp)
      simp [permMat, this]
    · simp
  rw [e1, e2]
  have key : (f x = τ y) ↔ (y = f (π⁻¹ x)) := by
    constructor
    · intro hxy
      have : τ (f (π⁻¹ x)) = f x := by rw [h]; simp
      exact τ.injective (by rw [← hxy, this])
    · intro hy; rw [hy, h]; simp
  exact if_congr key rfl rfl

/-- **The child's block between the selected output ports**: `⊕_z A_z` with `A_z` the
child's own compressed block, its words read at the phase `z`. -/
theorem childC_block (G : T → SReg M L s K₁ K₂ Q κ CW → Fin (K₁ + K₂) → ZMod 2)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) (a₀ : κ) (child : WCirc T (K₁ + K₂) CW)
    (Gch : Grid M L → T → CW → Fin (K₁ + K₂) → ZMod 2)
    (hG : ∀ e : EncReg M L s κ (WcT K₁ K₂ Q) (Scr K₁ K₂ Q),
      child.evalW (fun t y' => G t (e, y')) = child.evalW (Gch e.2.1.1.1)) :
    (portOut a₀ idxEq cwr₀)ᴴ * (childC idxEq child).evalW G * portOut a₀ idxEq cwr₀ =
      ctrl fun z => Matrix.of fun a a' =>
        child.evalW (Gch z) (childPort idxEq cwr₀ a) (childPort idxEq cwr₀ a') := by
  have h1 : (childC (M := M) (s := s) (K₁ := K₁) (K₂ := K₂) (Q := Q) idxEq child).evalW G =
      permMat (swapPerm idxEq) * (ctrl fun e => child.evalW (Gch e.2.1.1.1)) *
        permMat (swapPerm idxEq) := by
    simp only [childC, WCirc.evalW, WCirc.evalW_lift, Equiv.refl_symm, Equiv.refl_apply, hG,
      Matrix.mul_assoc]
    rfl
  rw [h1, portOut, withZero_basisEmb]
  set f := fun p : Grid M L × κ => (pt₄ (Wc := WcT K₁ K₂ Q) (Wr := Scr K₁ K₂ Q) (s := s) (ix₀ a₀)
    wc₀ scr₀ p, childPort idxEq cwr₀ a₀) with hf
  have hL : ∀ X : Matrix (SReg M L s K₁ K₂ Q κ CW) (Grid M L × κ) ℂ,
      (basisEmb f)ᴴ * (permMat (swapPerm idxEq) * X) =
        (basisEmb fun p => swapPerm idxEq (f p))ᴴ * X := by
    intro X
    rw [← Matrix.mul_assoc, ← conjTranspose_conjTranspose (permMat (swapPerm idxEq)),
      ← conjTranspose_mul, permMat_conjTranspose, swapPerm_inv, permMat_mul_basisEmb]
  simp only [Matrix.mul_assoc]
  rw [hL, permMat_mul_basisEmb, ← Matrix.mul_assoc, basisEmb_compress]
  ext ⟨z, a⟩ ⟨z', a'⟩
  simp only [Matrix.of_apply, hf, swapPerm_out, ctrl_apply]
  by_cases hz : z = z'
  · subst hz; simp [pt₄]
  · have : ¬ pt₄ (Wc := WcT K₁ K₂ Q) (Wr := Scr K₁ K₂ Q) (s := s) (ix₀ a₀) wc₀ scr₀ (z, a₀) =
        pt₄ (ix₀ a₀) wc₀ scr₀ (z', a₀) := by
      intro h; apply hz; simpa [pt₄] using h
    rw [ite_eq_right this, ite_eq_right hz]

/-- **The row permutation on the data port**: the two lookups and the exchange
send the data port of `x` to the data port of `π x`, so `ι_D† Π = P_π ι_D†`. -/
theorem permC_data (G : T → SReg M L s K₁ K₂ Q κ CW → Fin (K₁ + K₂) → ZMod 2)
    (codeP : TgR L s κ → Fin K₁ → ZMod 2) (hinj : Function.Injective codeP) (tp₁ tp₂ : T)
    (π : Equiv.Perm (κ ⊕ Fin s)) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr)
    (hG₁ : ∀ y : SReg M L s K₁ K₂ Q κ CW,
      G tp₁ y = Fin.append (codeP (Equiv.sumCongr π (Equiv.refl (Fin L)) y.1.1)) 0)
    (hG₂ : ∀ y : SReg M L s K₁ K₂ Q κ CW,
      G tp₂ y = Fin.append (codeP ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm y.1.1)) 0) :
    (portIn a₀ idxEq cwr₀)ᴴ * (permC codeP tp₁ tp₂).evalW G = permMat π * (portIn a₀ idxEq cwr₀)ᴴ := by
  set ρ : Equiv.Perm (SReg M L s K₁ K₂ Q κ CW) := eRow.trans ((Equiv.prodCongr (Equiv.refl _)
    (decPerm ⟨codeP, hinj⟩)).trans eRow.symm) with hρ
  have hEx : permEx (M := M) (Q := Q) (K₂ := K₂) (CW := CW) codeP = permMat ρ := by
    rw [permEx, decGate_eq codeP hinj]
    refine (WCirc.permMat_eq_ctrl_submatrix eRow ρ (fun _ => decPerm ⟨codeP, hinj⟩) fun y => ?_).symm
    simp only [hρ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply]
    rfl
  have h1 : (permC (M := M) (s := s) (CW := CW) codeP tp₁ tp₂).evalW G =
      permMat (lensP.xorEquiv (G tp₂) * ρ * lensP.xorEquiv (G tp₁)) := by
    simp only [permC, WCirc.evalW, hEx, permMat_mul]
  rw [h1, portIn, withZero_basisEmb]
  refine basisEmb_conjTranspose_mul_permMat _ (fun x x' h => ?_) _ π fun x => ?_
  · simpa [pt₀] using h
  · simp only [Equiv.Perm.mul_apply]
    have hc : ∀ t t' : TgR L s κ, decFun ⟨codeP, hinj⟩ (t, codeP t') = (t', codeP t) :=
      fun t t' => decFun_code ⟨codeP, hinj⟩ t t'
    simp [BitLens.xorEquiv, BitLens.xorFun, lensP, BitLens.lift, lensLR, eRow, hG₁, hG₂, hρ,
      pt₀, scr₀, wc₀, tgt₀, decPerm, decPermFun, hc, word_add_self]

end ChildPerm

section Data

variable (P : ℕ) {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The success amplitudes `½ √h_m u_{m,x}(z)_a` of the column state (eq. (D.3)). -/
noncomputable def colAmp (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (x : κ ⊕ Fin s) (z : Grid M L)
    (ma : Fin (L + 1) × κ) : ℂ :=
  (1 / 2 : ℂ) * ((Real.sqrt (hdeg ma.1) : ℝ) : ℂ) * inCol P V ma.1 x z ma.2

/-- The column state with its failure amplitude, a unit vector. -/
noncomputable def colVec (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (x : κ ⊕ Fin s) (z : Grid M L) :
    (Fin (L + 1) × κ) ⊕ Unit → ℂ
  | Sum.inl ma => colAmp P V x z ma
  | Sum.inr _ => ((Real.sqrt (1 - ∑ ma, ‖colAmp P V x z ma‖ ^ 2) : ℝ) : ℂ)

/-- The column state on the whole index register: a fixed default on invalid indices. -/
noncomputable def colVecI (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (i : (κ ⊕ Fin s) ⊕ Fin L)
    (z : Grid M L) : (Fin (L + 1) × κ) ⊕ Unit → ℂ :=
  match i with
  | Sum.inl x => colVec P V x z
  | Sum.inr _ => fun l => if l = Sum.inr () then 1 else 0

theorem norm_sq_ofReal_sqrt {r : ℝ} (hr : 0 ≤ r) : ‖((Real.sqrt r : ℝ) : ℂ)‖ ^ 2 = r := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]

theorem colVec_norm {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) (x : κ ⊕ Fin s) (z : Grid M L) :
    ∑ l, ‖colVec P V x z l‖ ^ 2 = 1 := by
  have h49 : ∑ ma, ‖colAmp P V x z ma‖ ^ 2 ≤ 4 / 9 := by
    rw [Fintype.sum_prod_type]; exact prep_norm_sq_le_four_ninths P V hV hD x z
  rw [Fintype.sum_sum_type]
  simp only [colVec, Finset.univ_unique, Finset.sum_singleton]
  rw [norm_sq_ofReal_sqrt (by linarith)]
  ring

theorem colVecI_norm {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) (i : (κ ⊕ Fin s) ⊕ Fin L) (z : Grid M L) :
    ∑ l, ‖colVecI P V i z l‖ ^ 2 = 1 := by
  cases i with
  | inl x => exact colVec_norm P hV hD x z
  | inr _ =>
    simp only [colVecI]
    rw [Finset.sum_eq_single (Sum.inr ())]
    · simp
    · intro l _ hl; simp [hl]
    · simp

/-- The labels of the column state in the degree, index and flag registers. -/
def lgC {L : ℕ} (a₀ : κ) : (Fin (L + 1) × κ) ⊕ Unit → TgC L κ
  | Sum.inl ma => (ma, false)
  | Sum.inr _ => ((0, a₀), true)

theorem lgC_injective {L : ℕ} (a₀ : κ) : Function.Injective (lgC (L := L) a₀) := by
  rintro (ma | u) (ma' | u') h <;> simp_all [lgC]

/-- The row states. -/
noncomputable def rowState (t : Grid M L × (Fin (L + 1) × κ)) : TgR L s κ → ℂ :=
  rowAmp (s := s) P t.1 t.2.1 t.2.2

theorem sum_norm_sq_ite {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p] (c : ℂ) :
    ∑ x, ‖if p x then c else 0‖ ^ 2 = (Finset.univ.filter p).card * ‖c‖ ^ 2 := by
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- **The row states are unit vectors**: `t` distinct visited labels and `m - t` dummies, each with
amplitude `1/√m`, or a basis vector. -/
theorem rowAmp_norm (w : Grid M L) {m : ℕ} (hm : m ≤ L) (a : κ) :
    ∑ y : (κ ⊕ Fin s) ⊕ Fin L, ‖rowAmp (s := s) P w m a y‖ ^ 2 = 1 := by
  have hind : ∑ y : (κ ⊕ Fin s) ⊕ Fin L,
      ‖(if y = Sum.inl (Sum.inl a) then (1 : ℂ) else 0)‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (Sum.inl (Sum.inl a))]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  unfold rowAmp
  split
  · rename_i μ _
    split_ifs with h
    · obtain ⟨hm0, hμc⟩ := h
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, zero_add]
      rw [sum_norm_sq_ite (fun i : Fin s => i ∈ μ), sum_norm_sq_ite (fun k : Fin L => (k : ℕ) < m - μ.toFinset.card)]
      have h1 : (Finset.univ.filter fun i : Fin s => i ∈ μ).card = μ.toFinset.card := by
        congr 1; ext i; simp
      have h2 : (Finset.univ.filter fun k : Fin L => (k : ℕ) < m - μ.toFinset.card).card =
          m - μ.toFinset.card := by
        rw [Fin.card_filter_val_lt]; omega
      have ht : μ.toFinset.card ≤ m := hμc ▸ Multiset.toFinset_card_le μ
      have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      rw [h1, h2, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hm'.le, Nat.cast_sub ht, ← add_mul, add_sub_cancel, mul_inv_cancel₀ hm'.ne']
    · exact hind
  · exact hind

theorem rowState_norm (t : Grid M L × (Fin (L + 1) × κ)) : ∑ y, ‖rowState (s := s) P t y‖ ^ 2 = 1 :=
  rowAmp_norm P t.1 (Nat.lt_succ_iff.1 t.2.1.2) t.2.2

end Data

section Words

variable {T : Type*} [DecidableEq T] (P : ℕ) {M L s K₁ K₂ Q : ℕ} [NeZero M] [NeZero Q]
  {κ CW : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ] (B : ℕ) [NeZero B]

/-- The code of the column labels (clean target `(0, a₀, ok)` at `0`): the binary word of the
index, shifted so that the clean label has code `0`. -/
def codeCol (a₀ : κ) : TgC L κ → Fin K₁ → ZMod 2 := zcode (TgC L κ) K₁ ((0, a₀), false)

/-- The code of the row labels (clean index `a₀` at `0`). -/
def codeRow (a₀ : κ) : TgR L s κ → Fin K₁ → ZMod 2 := zcode (TgR L s κ) K₁ (ix₀ a₀)

/-- The code of the indices in the permutation. -/
def codePerm : TgR L s κ → Fin K₁ → ZMod 2 := enumCode (TgR L s κ) K₁

/-- The decoder of the column label words: the label of the column state read from the word. -/
def decCol (a₀ : κ) (w : Fin K₁ → ZMod 2) : (Fin (L + 1) × κ) ⊕ Unit :=
  match zdec (TgC L κ) K₁ ((0, a₀), false) w with
  | some (ma, false) => Sum.inl ma
  | _ => Sum.inr ()

/-- The decoder of the row label words. -/
def decRow (a₀ : κ) (w : Fin K₁ → ZMod 2) : TgR L s κ :=
  (zdec (TgR L s κ) K₁ (ix₀ a₀) w).getD (ix₀ a₀)

theorem decCol_codeCol (a₀ : κ) (h : Fintype.card (TgC L κ) ≤ 2 ^ K₁)
    (l : (Fin (L + 1) × κ) ⊕ Unit) :
    decCol (L := L) (K₁ := K₁) a₀ (codeCol a₀ (lgC a₀ l)) = l := by
  have h' : Enum.card (TgC L κ) ≤ 2 ^ K₁ := by rw [← Enum.card_eq]; exact h
  rcases l with ma | u
  · simp only [decCol, codeCol, lgC, zdec_zcode h']
  · simp only [decCol, codeCol, lgC, zdec_zcode h']

theorem decRow_codeRow (a₀ : κ) (h : Fintype.card (TgR L s κ) ≤ 2 ^ K₁) (x : TgR L s κ) :
    decRow (L := L) (s := s) (K₁ := K₁) a₀ (codeRow a₀ x) = x := by
  have h' : Enum.card (TgR L s κ) ≤ 2 ^ K₁ := by rw [← Enum.card_eq]; exact h
  simp only [decRow, codeRow, zdec_zcode h', Option.getD_some]

theorem codeCol_injective (a₀ : κ) (h : Fintype.card (TgC L κ) ≤ 2 ^ K₁) :
    Function.Injective (codeCol (L := L) (K₁ := K₁) a₀) :=
  zcode_injective (α := TgC L κ) _ (by rw [← Enum.card_eq]; exact h)

theorem codeRow_injective (a₀ : κ) (h : Fintype.card (TgR L s κ) ≤ 2 ^ K₁) :
    Function.Injective (codeRow (L := L) (s := s) (K₁ := K₁) a₀) :=
  zcode_injective (α := TgR L s κ) _ (by rw [← Enum.card_eq]; exact h)

theorem codePerm_injective (h : Fintype.card (TgR L s κ) ≤ 2 ^ K₁) :
    Function.Injective (codePerm (L := L) (s := s) (κ := κ) (K₁ := K₁)) :=
  enumCode_injective (α := TgR L s κ) (by rw [← Enum.card_eq]; exact h)

/-- **The words of one stage from records**: the column records `rcIn` for `V` (tags 0, 1) and
`rcOut` for `V†` (tags 4, 5), the row records `rr` (tags 2, 3), the permutation and its inverse
(tags 6, 7), and the child's words, read at the phase register, for every other tag. The two
lookups of each preparation read the same records. -/
def stageWordR (tg : Fin 8 → T) (a₀ : κ)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → Grid M L → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (rr : Grid M L × (Fin (L + 1) × κ) → Recs (TgR L s κ))
    (π : Equiv.Perm (κ ⊕ Fin s)) (Gch : Grid M L → T → CW → Fin (K₁ + K₂) → ZMod 2) (t : T)
    (y : SReg M L s K₁ K₂ Q κ CW) : Fin (K₁ + K₂) → ZMod 2 :=
  if t = tg 0 then wordR₁ K₁ K₂ Q B (codeCol a₀) (rcIn y.1.1 y.1.2.1.1.1) (lgC a₀) y.1.2.1.2.2.2
  else if t = tg 1 then wordR₂ K₁ K₂ Q B (decCol a₀) (rcIn y.1.1 y.1.2.1.1.1) y.1.2.1.2.2.1.1
  else if t = tg 2 then wordR₁ K₁ K₂ Q B (codeRow a₀) (rr y.1.2.1.1) id y.1.2.2.1.2
  else if t = tg 3 then wordR₂ K₁ K₂ Q B (decRow a₀) (rr y.1.2.1.1) y.1.2.2.1.1.1
  else if t = tg 4 then wordR₁ K₁ K₂ Q B (codeCol a₀) (rcOut y.1.1 y.1.2.1.1.1) (lgC a₀)
    y.1.2.1.2.2.2
  else if t = tg 5 then wordR₂ K₁ K₂ Q B (decCol a₀) (rcOut y.1.1 y.1.2.1.1.1) y.1.2.1.2.2.1.1
  else if t = tg 6 then Fin.append (codePerm (Equiv.sumCongr π (Equiv.refl (Fin L)) y.1.1)) 0
  else if t = tg 7 then
    Fin.append (codePerm ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm y.1.1)) 0
  else Gch y.1.2.1.1.1 t y.2

/-- **The words of one stage** for a matrix `V`: the records of Corollary D.2 (`discRecs`) of the
column states of `V` and `V†` and of the row states. -/
noncomputable def stageWord (tg : Fin 8 → T) (a₀ : κ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)
    (π : Equiv.Perm (κ ⊕ Fin s)) (Gch : Grid M L → T → CW → Fin (K₁ + K₂) → ZMod 2) :
    T → SReg M L s K₁ K₂ Q κ CW → Fin (K₁ + K₂) → ZMod 2 :=
  stageWordR B tg a₀ (fun i z => discRecs Q B (colVecI P V i z))
    (fun i z => discRecs Q B (colVecI P Vᴴ i z)) (fun t => discRecs Q B (rowState (s := s) P t)) π
    Gch

variable {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ)
  (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (π : Equiv.Perm (κ ⊕ Fin s))
  (Gch : Grid M L → T → CW → Fin (K₁ + K₂) → ZMod 2)
include htg

variable (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → Grid M L → Recs ((Fin (L + 1) × κ) ⊕ Unit))
  (rr : Grid M L × (Fin (L + 1) × κ) → Recs (TgR L s κ))

theorem stageWordR_tg (k : Fin 8) :
    stageWordR (Q := Q) B tg a₀ rcIn rcOut rr π Gch (tg k) = fun y =>
      if k = 0 then wordR₁ K₁ K₂ Q B (codeCol a₀) (rcIn y.1.1 y.1.2.1.1.1) (lgC a₀) y.1.2.1.2.2.2
      else if k = 1 then wordR₂ K₁ K₂ Q B (decCol a₀) (rcIn y.1.1 y.1.2.1.1.1) y.1.2.1.2.2.1.1
      else if k = 2 then wordR₁ K₁ K₂ Q B (codeRow a₀) (rr y.1.2.1.1) id y.1.2.2.1.2
      else if k = 3 then wordR₂ K₁ K₂ Q B (decRow a₀) (rr y.1.2.1.1) y.1.2.2.1.1.1
      else if k = 4 then wordR₁ K₁ K₂ Q B (codeCol a₀) (rcOut y.1.1 y.1.2.1.1.1) (lgC a₀)
        y.1.2.1.2.2.2
      else if k = 5 then wordR₂ K₁ K₂ Q B (decCol a₀) (rcOut y.1.1 y.1.2.1.1.1) y.1.2.1.2.2.1.1
      else if k = 6 then Fin.append (codePerm (Equiv.sumCongr π (Equiv.refl (Fin L)) y.1.1)) 0
      else Fin.append (codePerm ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm y.1.1)) 0 := by
  funext y
  simp only [stageWordR, htg.eq_iff]
  fin_cases k <;> simp

theorem stageWordR_child {t : T} (ht : t ∉ Set.range tg) :
    stageWordR (Q := Q) B tg a₀ rcIn rcOut rr π Gch t = fun y => Gch y.1.2.1.1.1 t y.2 := by
  funext y
  have : ∀ k, t ≠ tg k := fun k h => ht ⟨k, h.symm⟩
  simp only [stageWordR, this, ite_false]

theorem stageWord_tg (k : Fin 8) :
    stageWord (Q := Q) P B tg a₀ V π Gch (tg k) = fun y =>
      if k = 0 then word₁ K₁ K₂ Q B (codeCol a₀) (colVecI P V y.1.1 y.1.2.1.1.1) (lgC a₀)
        y.1.2.1.2.2.2
      else if k = 1 then word₂ K₁ K₂ Q B (decCol a₀) (colVecI P V y.1.1 y.1.2.1.1.1)
        y.1.2.1.2.2.1.1
      else if k = 2 then word₁ K₁ K₂ Q B (codeRow a₀) (rowState (s := s) P y.1.2.1.1) id y.1.2.2.1.2
      else if k = 3 then word₂ K₁ K₂ Q B (decRow a₀) (rowState (s := s) P y.1.2.1.1) y.1.2.2.1.1.1
      else if k = 4 then word₁ K₁ K₂ Q B (codeCol a₀) (colVecI P Vᴴ y.1.1 y.1.2.1.1.1) (lgC a₀)
        y.1.2.1.2.2.2
      else if k = 5 then word₂ K₁ K₂ Q B (decCol a₀) (colVecI P Vᴴ y.1.1 y.1.2.1.1.1)
        y.1.2.1.2.2.1.1
      else if k = 6 then Fin.append (codePerm (Equiv.sumCongr π (Equiv.refl (Fin L)) y.1.1)) 0
      else Fin.append (codePerm ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm y.1.1)) 0 :=
  stageWordR_tg B htg a₀ π Gch _ _ _ k

theorem stageWord_child {t : T} (ht : t ∉ Set.range tg) :
    stageWord (Q := Q) P B tg a₀ V π Gch t = fun y => Gch y.1.2.1.1.1 t y.2 :=
  stageWordR_child B htg a₀ π Gch _ _ _ ht

end Words

section Unitary

variable {T : Type*} {M L s K₁ K₂ Q : ℕ} [NeZero M] [NeZero Q] {κ CW CWr : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW] (B : ℕ) [NeZero B]

theorem gate₂_mem :
    gate₂ (M := M) (L := L) (s := s) (κ := κ) (Wc := WcT K₁ K₂ Q) (Wr := Scr K₁ K₂ Q) ∈
      unitaryGroup _ ℂ := by
  refine regGate_mem_unitaryGroup _ fun _ => ?_
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem fourierMat_mem_unitaryGroup

theorem gate₄_mem :
    gate₄ (M := M) (L := L) (s := s) (κ := κ) (Wc := WcT K₁ K₂ Q) (Wr := Scr K₁ K₂ Q) ∈
      unitaryGroup _ ℂ := regGate_mem_unitaryGroup _ fun _ => permMat_mem_unitaryGroup _

theorem gate₅_mem :
    gate₅ (M := M) (L := L) (s := s) (κ := κ) (Wc := WcT K₁ K₂ Q) (Wr := Scr K₁ K₂ Q) ∈
      unitaryGroup _ ℂ := regGate_mem_unitaryGroup _ fun _ => fourierMat_mem_unitaryGroup

theorem gate₆_mem :
    gate₆ (M := M) (L := L) (s := s) (κ := κ) (Wc := WcT K₁ K₂ Q) (Wr := Scr K₁ K₂ Q) ∈
      unitaryGroup _ ℂ := regGate_mem_unitaryGroup _ fun _ => permMat_mem_unitaryGroup _

theorem isUnitary_colPrepC (codeC : TgC L κ → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (colPrepC (M := M) (s := s) (CW := CW) (K₂ := K₂) (Q := Q) B codeC t₁ t₂).IsUnitary :=
  ⟨liftR_mem_unitaryGroup gate₅_mem, WCirc.isUnitary_lift _ (stdPrep_isUnitary _ _ _)⟩

theorem isUnitary_rowPrepC (codeR : TgR L s κ → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (rowPrepC (M := M) (CW := CW) (K₂ := K₂) (Q := Q) B codeR t₁ t₂).IsUnitary :=
  WCirc.isUnitary_lift _ (stdPrep_isUnitary _ _ _)

theorem isUnitary_unampInC (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    (tc₁ tc₂ tr₁ tr₂ : T) :
    (unampInC (M := M) (s := s) (CW := CW) (K₂ := K₂) (Q := Q) B codeC codeR tc₁ tc₂ tr₁ tr₂).IsUnitary :=
  ⟨isUnitary_colPrepC B _ _ _, liftR_mem_unitaryGroup gate₂_mem,
    WCirc.isUnitary_adj (isUnitary_rowPrepC B _ _ _), liftR_mem_unitaryGroup gate₄_mem,
    liftR_mem_unitaryGroup gate₅_mem⟩

theorem isUnitary_unampOutC (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    (tc₁ tc₂ tr₁ tr₂ : T) :
    (unampOutC (M := M) (s := s) (CW := CW) (K₂ := K₂) (Q := Q) B codeC codeR tc₁ tc₂ tr₁ tr₂).IsUnitary :=
  ⟨isUnitary_colPrepC B _ _ _, liftR_mem_unitaryGroup gate₂_mem,
    WCirc.isUnitary_adj (isUnitary_rowPrepC B _ _ _), liftR_mem_unitaryGroup gate₄_mem,
    liftR_mem_unitaryGroup gate₅_mem, liftR_mem_unitaryGroup gate₆_mem⟩

theorem isUnitary_ampC {Y : Type*} [Fintype Y] [DecidableEq Y] {u : WCirc T (K₁ + K₂) Y}
    (hu : u.IsUnitary) {A₀ A₁ : Type*} [Fintype A₀] [DecidableEq A₀] [Fintype A₁] [DecidableEq A₁]
    {ι₀ : Matrix Y A₀ ℂ} {ι₄ : Matrix Y A₁ ℂ} (h₀ : ι₀ᴴ * ι₀ = 1) (h₄ : ι₄ᴴ * ι₄ = 1) :
    (ampC u (1 - (2 : ℂ) • (ι₄ * ι₄ᴴ)) (-(1 - (2 : ℂ) • (ι₀ * ι₀ᴴ)))).IsUnitary := by
  have hneg : -(1 - (2 : ℂ) • (ι₀ * ι₀ᴴ)) ∈ unitaryGroup Y ℂ := by
    have h := reflection_mem_unitaryGroup h₀
    rw [mem_unitaryGroup_iff] at h ⊢
    rw [star_neg, neg_mul_neg]; exact h
  exact ⟨hu, reflection_mem_unitaryGroup h₄, WCirc.isUnitary_adj hu, hneg, hu⟩

theorem portIn_isometry (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) :
    (portIn (M := M) (L := L) (s := s) (K₁ := K₁) (K₂ := K₂) (Q := Q) a₀ idxEq cwr₀)ᴴ *
      portIn (M := M) (L := L) (s := s) (K₁ := K₁) (K₂ := K₂) (Q := Q) a₀ idxEq cwr₀ = 1 :=
  withZero_isometry (basisEmb_isometry (pt₀_injective _ _ _)) _

theorem portOut_isometry (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) :
    (portOut (M := M) (L := L) (s := s) (K₁ := K₁) (K₂ := K₂) (Q := Q) a₀ idxEq cwr₀)ᴴ *
      portOut (M := M) (L := L) (s := s) (K₁ := K₁) (K₂ := K₂) (Q := Q) a₀ idxEq cwr₀ = 1 :=
  withZero_isometry (basisEmb_isometry (pt₄_injective _ _ _)) _

theorem isUnitary_stageC (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2)
    (tg : Fin 8 → T) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr)
    {child : WCirc T (K₁ + K₂) CW} (hch : child.IsUnitary) :
    (stageC (M := M) (s := s) (Q := Q) B codeC codeR codeP tg a₀ idxEq cwr₀ child).IsUnitary := by
  refine ⟨isUnitary_ampC (isUnitary_unampInC B _ _ _ _ _ _) (portIn_isometry _ _ _)
      (portOut_isometry _ _ _), ⟨permMat_mem_unitaryGroup _, WCirc.isUnitary_lift _ hch,
      permMat_mem_unitaryGroup _⟩, WCirc.isUnitary_adj (isUnitary_ampC (isUnitary_unampOutC B _ _ _ _ _ _)
      (portIn_isometry _ _ _) (portOut_isometry _ _ _)), trivial,
      WCirc.submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup fun _ =>
        decGate_mem_unitaryGroup _) _, trivial⟩

end Unitary

section Perturb

theorem norm_pow_le_one {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : ‖A‖ ≤ 1) (h : ℕ) : ‖A ^ h‖ ≤ 1 := by
  induction h with
  | zero => rw [pow_zero]; exact norm_le_one_of_isometry (by simp)
  | succ h ih => rw [pow_succ]; exact norm_mul_le_of_norm_le_one ih hA

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : ℕ}

/-- The path products `(DZ)^h C` move by at most `(h+1) e (1+e)^h` when `D` and `C` move by `e`
("with exact phases the `m` factors containing matrix data each change in norm by at
most `e_*`"). -/
theorem pow_mul_perturb {D D' Z : Matrix (Fin s) (Fin s) ℂ} {C C' : Matrix (Fin s) κ ℂ}
    (hZ : ‖Z‖ ≤ 1) (hD : ‖D‖ ≤ 1 / 2) {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1 / 2)
    (hDe : ‖D' - D‖ ≤ e) (hC : ‖C‖ ≤ 1) (hCe : ‖C' - C‖ ≤ e) (h : ℕ) :
    ‖(D' * Z) ^ h * C' - (D * Z) ^ h * C‖ ≤ (h + 1) * e * (1 + e) ^ h := by
  have hD' : ‖D'‖ ≤ 1 := by have := norm_sub_norm_le D' D; linarith
  have hC' : ‖C'‖ ≤ 1 + e := by have := norm_sub_norm_le C' C; linarith
  have hDZ' : ‖D' * Z‖ ≤ 1 := norm_mul_le_of_norm_le_one hD' hZ
  have hDZ : ‖D * Z‖ ≤ 1 := norm_mul_le_of_norm_le_one (by linarith) hZ
  induction h with
  | zero => simpa using hCe
  | succ h ih =>
    have hX' : ‖(D' * Z) ^ h * C'‖ ≤ 1 + e :=
      norm_mul_le_of_norm_le_one (norm_pow_le_one hDZ' h) hC'
    have e1 : (D' * Z) ^ (h + 1) * C' - (D * Z) ^ (h + 1) * C =
        (D' - D) * Z * ((D' * Z) ^ h * C') + D * Z * ((D' * Z) ^ h * C' - (D * Z) ^ h * C) := by
      rw [pow_succ', pow_succ']
      simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [e1]
    have t1 : ‖(D' - D) * Z * ((D' * Z) ^ h * C')‖ ≤ e * (1 + e) :=
      calc _ ≤ ‖(D' - D) * Z‖ * ‖(D' * Z) ^ h * C'‖ := norm_mul_le' _ _
        _ ≤ e * (1 + e) := mul_le_mul (norm_mul_le_of_norm_le_one_right hDe hZ) hX'
            (norm_nonneg _) he
    have t2 : ‖D * Z * ((D' * Z) ^ h * C' - (D * Z) ^ h * C)‖ ≤ (h + 1) * e * (1 + e) ^ h :=
      norm_mul_le_of_norm_le_one hDZ ih
    have h1 : (1 + e) ≤ (1 + e) ^ (h + 1) := le_self_pow₀ (by linarith) (by omega)
    have h2 : (1 + e) ^ h ≤ (1 + e) ^ (h + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hh : (0 : ℝ) ≤ (h + 1) * e := by positivity
    calc _ ≤ e * (1 + e) + (h + 1) * e * (1 + e) ^ h := (norm_add_le _ _).trans (add_le_add t1 t2)
      _ ≤ e * (1 + e) ^ (h + 1) + (h + 1) * e * (1 + e) ^ (h + 1) := by
          have := mul_le_mul_of_nonneg_left h1 he
          have := mul_le_mul_of_nonneg_left h2 hh
          linarith
      _ = ((h + 1 : ℕ) + 1) * e * (1 + e) ^ (h + 1) := by push_cast; ring

variable (P : ℕ) {M L : ℕ} [NeZero M]

theorem pathMatrix_perturb {D D' : Matrix (Fin s) (Fin s) ℂ} {C C' : Matrix (Fin s) κ ℂ}
    (hD : ‖D‖ ≤ 1 / 2) {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1 / 2)
    (hDe : ‖D' - D‖ ≤ e) (hC : ‖C‖ ≤ 1) (hCe : ‖C' - C‖ ≤ e) (h : ℕ) (z : Grid M L) :
    ‖pathMatrix P D' C' h z - pathMatrix P D C h z‖ ≤ (h + 1) * e * (1 + e) ^ h := by
  have hZ := norm_le_one_of_mem_unitaryGroup (gridPhase_mem_unitaryGroup (s := s) P z)
  have e1 : pathMatrix P D' C' h z - pathMatrix P D C h z = gridPhase P z *
      ((D' * gridPhase P z) ^ h * C' - (D * gridPhase P z) ^ h * C) := by
    simp only [pathMatrix, Matrix.mul_sub, Matrix.mul_assoc]
  rw [e1]
  exact norm_mul_le_of_norm_le_one hZ (pow_mul_perturb hZ hD he he1 hDe hC hCe h)

theorem one_add_pow_le_three {e : ℝ} (he : 0 ≤ e) {L h : ℕ} (hLe : L * e < 1) (hh : h ≤ L) :
    (1 + e) ^ h ≤ 3 :=
  calc (1 + e) ^ h ≤ (1 + e) ^ L := pow_le_pow_right₀ (by linarith) hh
    _ ≤ Real.exp e ^ L := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp e]) L
    _ = Real.exp (L * e) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 hLe.le
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

/-- **The column amplitudes move by at most `2(L+1)² e`** when `V` moves by `e`. -/
theorem colAmp_perturb {V V' : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {e : ℝ} (he : 0 ≤ e)
    (he1 : e ≤ 1 / 2) (hLe : L * e < 1) (hVe : ‖V' - V‖ ≤ e) (x : κ ⊕ Fin s) (z : Grid M L) :
    ∑ ma : Fin (L + 1) × κ, ‖colAmp P V' x z ma - colAmp P V x z ma‖ ^ 2 ≤
      (2 * ((L : ℝ) + 1) ^ 2 * e) ^ 2 := by
  cases x with
  | inl b =>
    have h0 : ∀ ma : Fin (L + 1) × κ, colAmp P V' (Sum.inl b) z ma - colAmp P V (Sum.inl b) z ma = 0 :=
      fun ma => by simp [colAmp, inCol]
    simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    positivity
  | inr i =>
    have hDe : ‖blkD V' - blkD V‖ ≤ e := by
      have : blkD V' - blkD V = (V' - V).toBlocks₂₂ := by ext a b; rfl
      rw [this]; exact (norm_toBlocks₂₂_le _).trans hVe
    have hCe : ‖blkC V' - blkC V‖ ≤ e := by
      have : blkC V' - blkC V = (V' - V).toBlocks₂₁ := by ext a b; rfl
      rw [this]; exact (norm_toBlocks₂₁_le _).trans hVe
    have hC : ‖blkC V‖ ≤ 1 :=
      (norm_toBlocks₂₁_le V).trans (norm_le_one_of_mem_unitaryGroup hV)
    have hm : ∀ m : Fin (L + 1), ∑ a : κ, ‖colAmp P V' (Sum.inr i) z (m, a) -
        colAmp P V (Sum.inr i) z (m, a)‖ ^ 2 ≤ 9 / 4 * (L : ℝ) ^ 3 * e ^ 2 := by
      intro m
      by_cases hm0 : (m : ℕ) = 0
      · have h0 : ∀ a : κ, colAmp P V' (Sum.inr i) z (m, a) - colAmp P V (Sum.inr i) z (m, a) = 0 :=
          fun a => by simp [colAmp, inCol, hm0]
        simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero]
        positivity
      · have hmL : (m : ℕ) ≤ L := Nat.lt_succ_iff.1 m.2
        have e1 : ∀ a : κ, colAmp P V' (Sum.inr i) z (m, a) - colAmp P V (Sum.inr i) z (m, a) =
            (1 / 2 : ℂ) * ((Real.sqrt (m : ℕ) : ℝ) : ℂ) *
              star ((pathMatrix P (blkD V') (blkC V') ((m : ℕ) - 1) z -
                pathMatrix P (blkD V) (blkC V) ((m : ℕ) - 1) z) i a) := fun a => by
          simp only [colAmp, inCol, hm0, ite_false, hdeg, Matrix.sub_apply, star_sub]
          ring
        simp only [e1, norm_mul, norm_star, mul_pow]
        rw [← Finset.mul_sum]
        have hrow := sum_row_normSq_le (pathMatrix P (blkD V') (blkC V') ((m : ℕ) - 1) z -
          pathMatrix P (blkD V) (blkC V) ((m : ℕ) - 1) z) i
        have hpm := pathMatrix_perturb P hD he he1 hDe hC hCe ((m : ℕ) - 1) z
        have hcast : (((m : ℕ) - 1 : ℕ) : ℝ) + 1 = (m : ℕ) := by
          have : 1 ≤ (m : ℕ) := Nat.one_le_iff_ne_zero.2 hm0
          push_cast [Nat.cast_sub this]; ring
        rw [hcast] at hpm
        have h3 := one_add_pow_le_three he hLe (h := (m : ℕ) - 1) (by omega)
        have hmR : ((m : ℕ) : ℝ) ≤ L := by exact_mod_cast hmL
        have hm0' : (0 : ℝ) ≤ (m : ℕ) := Nat.cast_nonneg _
        have hpm' : ‖pathMatrix P (blkD V') (blkC V') ((m : ℕ) - 1) z -
            pathMatrix P (blkD V) (blkC V) ((m : ℕ) - 1) z‖ ≤ 3 * L * e := by
          refine hpm.trans ?_
          calc ((m : ℕ) : ℝ) * e * (1 + e) ^ ((m : ℕ) - 1) ≤ L * e * 3 := by gcongr
            _ = 3 * L * e := by ring
        have hsq : ‖pathMatrix P (blkD V') (blkC V') ((m : ℕ) - 1) z -
            pathMatrix P (blkD V) (blkC V) ((m : ℕ) - 1) z‖ ^ 2 ≤ (3 * L * e) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hpm' 2
        have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
        have hsqrt : ‖((Real.sqrt ((m : ℕ) : ℝ) : ℝ) : ℂ)‖ ^ 2 = (m : ℕ) := by
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hm0']
        rw [hhalf, hsqrt]
        calc 1 / 4 * ((m : ℕ) : ℝ) * ∑ a, ‖(pathMatrix P (blkD V') (blkC V') ((m : ℕ) - 1) z -
              pathMatrix P (blkD V) (blkC V) ((m : ℕ) - 1) z) i a‖ ^ 2
            ≤ 1 / 4 * L * (3 * L * e) ^ 2 := by
              gcongr
              exact hrow.trans hsq
          _ = 9 / 4 * (L : ℝ) ^ 3 * e ^ 2 := by ring
    rw [Fintype.sum_prod_type]
    calc ∑ m : Fin (L + 1), ∑ a : κ, ‖colAmp P V' (Sum.inr i) z (m, a) -
          colAmp P V (Sum.inr i) z (m, a)‖ ^ 2
        ≤ ∑ _m : Fin (L + 1), 9 / 4 * (L : ℝ) ^ 3 * e ^ 2 := Finset.sum_le_sum fun m _ => hm m
      _ = ((L : ℝ) + 1) * (9 / 4 * (L : ℝ) ^ 3 * e ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ (2 * ((L : ℝ) + 1) ^ 2 * e) ^ 2 := by
          have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          have he2 : 0 ≤ e ^ 2 := sq_nonneg e
          have h1 : (L : ℝ) ^ 3 ≤ ((L : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hL0 (by linarith) 3
          have h2 : (0 : ℝ) ≤ (L : ℝ) + 1 := by linarith
          have h3 : ((L : ℝ) + 1) * (9 / 4 * L ^ 3) ≤ 4 * ((L : ℝ) + 1) ^ 4 :=
            calc ((L : ℝ) + 1) * (9 / 4 * L ^ 3) ≤ ((L : ℝ) + 1) * (9 / 4 * ((L : ℝ) + 1) ^ 3) := by
                  gcongr
              _ = 9 / 4 * ((L : ℝ) + 1) ^ 4 := by ring
              _ ≤ 4 * ((L : ℝ) + 1) ^ 4 := by nlinarith [pow_nonneg h2 4]
          calc ((L : ℝ) + 1) * (9 / 4 * (L : ℝ) ^ 3 * e ^ 2)
              = ((L : ℝ) + 1) * (9 / 4 * L ^ 3) * e ^ 2 := by ring
            _ ≤ 4 * ((L : ℝ) + 1) ^ 4 * e ^ 2 := by gcongr
            _ = (2 * ((L : ℝ) + 1) ^ 2 * e) ^ 2 := by ring


theorem colAmp_norm_le_one {V Vw : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {e : ℝ} (he : 0 ≤ e)
    (he1 : e ≤ 1 / 2) (hLe : L * e < 1) (hVe : ‖Vw - V‖ ≤ e)
    (h3 : 2 * ((L : ℝ) + 1) ^ 2 * e ≤ 1 / 3) (x : κ ⊕ Fin s) (z : Grid M L) :
    ∑ ma : Fin (L + 1) × κ, ‖colAmp P Vw x z ma‖ ^ 2 ≤ 1 := by
  have hA : ∑ ma : Fin (L + 1) × κ, ‖colAmp P V x z ma‖ ^ 2 ≤ 4 / 9 := by
    rw [Fintype.sum_prod_type]; exact prep_norm_sq_le_four_ninths P V hV hD x z
  have hB := colAmp_perturb P hV hD he he1 hLe hVe x z
  have hpt : ∀ ma, ‖colAmp P Vw x z ma‖ ≤
      ‖colAmp P V x z ma‖ + ‖colAmp P Vw x z ma - colAmp P V x z ma‖ := fun ma => by
    have := norm_add_le (colAmp P V x z ma) (colAmp P Vw x z ma - colAmp P V x z ma)
    rwa [add_sub_cancel] at this
  have hsA : Real.sqrt (∑ ma : Fin (L + 1) × κ, ‖colAmp P V x z ma‖ ^ 2) ≤ 2 / 3 := by
    rw [show (2 / 3 : ℝ) = Real.sqrt ((2 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsB : Real.sqrt (∑ ma : Fin (L + 1) × κ, ‖colAmp P Vw x z ma - colAmp P V x z ma‖ ^ 2) ≤
      1 / 3 := by
    have h0 : 0 ≤ 2 * ((L : ℝ) + 1) ^ 2 * e := by positivity
    calc _ ≤ Real.sqrt ((2 * ((L : ℝ) + 1) ^ 2 * e) ^ 2) := Real.sqrt_le_sqrt hB
      _ = 2 * ((L : ℝ) + 1) ^ 2 * e := Real.sqrt_sq h0
      _ ≤ 1 / 3 := h3
  calc ∑ ma, ‖colAmp P Vw x z ma‖ ^ 2
      ≤ ∑ ma, (‖colAmp P V x z ma‖ + ‖colAmp P Vw x z ma - colAmp P V x z ma‖) ^ 2 :=
        Finset.sum_le_sum fun ma _ => pow_le_pow_left₀ (norm_nonneg _) (hpt ma) 2
    _ ≤ (Real.sqrt (∑ ma, ‖colAmp P V x z ma‖ ^ 2) +
          Real.sqrt (∑ ma, ‖colAmp P Vw x z ma - colAmp P V x z ma‖ ^ 2)) ^ 2 :=
        sum_sq_add_le _ _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    _ ≤ (2 / 3 + 1 / 3) ^ 2 := by gcongr
    _ = 1 := by norm_num

theorem colVec_norm' {Vw : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (x : κ ⊕ Fin s) (z : Grid M L)
    (h : ∑ ma : Fin (L + 1) × κ, ‖colAmp P Vw x z ma‖ ^ 2 ≤ 1) :
    ∑ l, ‖colVec P Vw x z l‖ ^ 2 = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [colVec, Finset.univ_unique, Finset.sum_singleton]
  rw [norm_sq_ofReal_sqrt (by linarith)]
  ring

/-- The discretised column of the word matrix `V_w` against the exact column of `V`: the
discretisation error `δ` and the input error add (in `ℓ²`). -/
theorem disc_colVec_err {V Vw : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (x : κ ⊕ Fin s)
    (z : Grid M L) {Q B : ℕ} {δ ε₁ : ℝ} (hδ : 0 < δ) (hn : ∑ l, ‖colVec P Vw x z l‖ ^ 2 = 1)
    (hQ : 8 * (Fintype.card ((Fin (L + 1) × κ) ⊕ Unit) : ℝ) / δ ^ 2 ≤ Q)
    (hB : 2 * Real.pi / δ ≤ B)
    (hpert : ∑ ma : Fin (L + 1) × κ, ‖colAmp P Vw x z ma - colAmp P V x z ma‖ ^ 2 ≤ ε₁ ^ 2)
    (hε₁ : 0 ≤ ε₁) :
    ∑ ma : Fin (L + 1) × κ, ‖discAmp (colVec P Vw x z) Q B (Sum.inl ma) -
      colVec P V x z (Sum.inl ma)‖ ^ 2 ≤ (δ + ε₁) ^ 2 := by
  have h1 := discretize_error_le hn hδ hQ hB
  have h1' : ∑ ma : Fin (L + 1) × κ, ‖discAmp (colVec P Vw x z) Q B (Sum.inl ma) -
      colVec P Vw x z (Sum.inl ma)‖ ^ 2 ≤ δ ^ 2 :=
    (sum_inl_le (fun l => ‖discAmp (colVec P Vw x z) Q B l - colVec P Vw x z l‖ ^ 2)
      fun _ => by positivity).trans h1
  have hpt : ∀ ma : Fin (L + 1) × κ, ‖discAmp (colVec P Vw x z) Q B (Sum.inl ma) -
      colVec P V x z (Sum.inl ma)‖ ≤ ‖discAmp (colVec P Vw x z) Q B (Sum.inl ma) -
        colVec P Vw x z (Sum.inl ma)‖ + ‖colAmp P Vw x z ma - colAmp P V x z ma‖ := fun ma => by
    have := norm_add_le (discAmp (colVec P Vw x z) Q B (Sum.inl ma) - colVec P Vw x z (Sum.inl ma))
      (colAmp P Vw x z ma - colAmp P V x z ma)
    simp only [colVec] at this ⊢
    rwa [sub_add_sub_cancel] at this
  have hs1 : Real.sqrt (∑ ma : Fin (L + 1) × κ, ‖discAmp (colVec P Vw x z) Q B (Sum.inl ma) -
      colVec P Vw x z (Sum.inl ma)‖ ^ 2) ≤ δ :=
    (Real.sqrt_le_sqrt h1').trans (Real.sqrt_sq hδ.le).le
  have hs2 : Real.sqrt (∑ ma : Fin (L + 1) × κ, ‖colAmp P Vw x z ma - colAmp P V x z ma‖ ^ 2) ≤
      ε₁ := (Real.sqrt_le_sqrt hpert).trans (Real.sqrt_sq hε₁).le
  calc _ ≤ ∑ ma : Fin (L + 1) × κ, (‖discAmp (colVec P Vw x z) Q B (Sum.inl ma) -
          colVec P Vw x z (Sum.inl ma)‖ + ‖colAmp P Vw x z ma - colAmp P V x z ma‖) ^ 2 :=
        Finset.sum_le_sum fun ma _ => pow_le_pow_left₀ (norm_nonneg _) (hpt ma) 2
    _ ≤ _ := sum_sq_add_le _ _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    _ ≤ (δ + ε₁) ^ 2 := by gcongr

end Perturb

section Bound

variable {T : Type*} [DecidableEq T] {P M L s K₁ K₂ Q : ℕ} [NeZero M] [NeZero Q]
  {κ CW CWr : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ] [Fintype CW] [DecidableEq CW]
  {B : ℕ} [NeZero B]

theorem sum_gridNorm_sq_le {f : Grid M L → Fin (L + 1) × κ → ℂ} {δ : ℝ}
    (h : ∀ z, ∑ ma, ‖f z ma‖ ^ 2 ≤ δ ^ 2) :
    ∑ t : Grid M L × (Fin (L + 1) × κ), ‖gridNorm M L * f t.1 t.2‖ ^ 2 ≤ δ ^ 2 := by
  have hc : (0 : ℝ) < Fintype.card (Grid M L) := by exact_mod_cast Fintype.card_pos
  simp only [norm_mul, mul_pow, norm_gridNorm_sq]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  calc (Fintype.card (Grid M L) : ℝ)⁻¹ * ∑ z, ∑ ma, ‖f z ma‖ ^ 2
      ≤ (Fintype.card (Grid M L) : ℝ)⁻¹ * ∑ z : Grid M L, δ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => h z) (inv_nonneg.2 hc.le)
    _ = δ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne',
          one_mul]

theorem colDz_fph_clean (D : ((κ ⊕ Fin s) ⊕ Fin L) → Grid M L →
      Matrix (PReg (TgC L κ) K₁ K₂ Q) (PReg (TgC L κ) K₁ K₂ Q) ℂ)
    (i : (κ ⊕ Fin s) ⊕ Fin L) (t : Grid M L × (Fin (L + 1) × κ)) (a₀ : κ) :
    (colDz D i * fph : Matrix ((Grid M L × (Fin (L + 1) × κ)) × WcT K₁ K₂ Q)
      ((Grid M L × (Fin (L + 1) × κ)) × WcT K₁ K₂ Q) ℂ) (t, wc₀) (tgt₀ a₀, wc₀) =
      gridNorm M L * D i t.1 (pClean (t.2, false)) (pClean ((0, a₀), false)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((t.1, ((0 : Fin (L + 1)), a₀)), wc₀)]
  · simp only [colDz, fph, Matrix.of_apply, tgt₀, fourierMat, chi_zero_left, mul_one, and_self,
      ite_true]
    rw [mul_comm]; rfl
  · rintro ⟨⟨z, ma⟩, wc⟩ _ hu
    simp only [colDz, fph, Matrix.of_apply, tgt₀]
    by_cases h1 : t.1 = z
    · have : ¬ (ma = ((0 : Fin (L + 1)), a₀) ∧ wc = wc₀) := by
        rintro ⟨rfl, rfl⟩; exact hu (by rw [h1])
      simp [this]
    · simp [h1]
  · simp

theorem mul_ket_apply' {Z : Type*} [Fintype Z] [DecidableEq Z] (A : Matrix Z Z ℂ) (p q : Z) :
    (A * ket q) p () = A p q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · simp [ket]
  · intro b _ hb; simp [ket, hb]
  · simp

theorem stdPrep_tagsIn {Tg : Type*} [Fintype Tg] [DecidableEq Tg] (code : Tg → Fin K₁ → ZMod 2)
    (t₁ t₂ : T) :
    (stdPrep K₁ K₂ Q B code t₁ t₂).TagsIn fun t => t = t₁ ∨ t = t₂ :=
  ⟨trivial, Or.inl rfl, trivial, trivial, trivial, Or.inr rfl, trivial⟩

theorem card_colLabels : Fintype.card ((Fin (L + 1) × κ) ⊕ Unit) ≤ Fintype.card (TgC L κ) := by
  have : 0 < Fintype.card κ := Fintype.card_pos
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    Fintype.card_bool]
  nlinarith

/-- The clean column of a lifted column preparation. -/
theorem colPrep_clean_amp {hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁}
    (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (a₀ : κ) (v : (Fin (L + 1) × κ) ⊕ Unit → ℂ)
    (hv : ∑ l, ‖v l‖ ^ 2 = 1) (t₁ t₂ : T)
    (G : T → PReg (TgC L κ) K₁ K₂ Q → Fin (K₁ + K₂) → ZMod 2)
    (h₁ : ∀ t : Fin Q, G t₁ ((((0, a₀), false), (0, (0, 0))), t) =
      word₁ K₁ K₂ Q B (codeCol a₀) v (lgC a₀) t)
    (h₂ : ∀ l : (Fin (L + 1) × κ) ⊕ Unit,
      G t₂ ((((0, a₀), false), (codeCol a₀ (lgC a₀ l), (0, 0))), 0) =
      word₂ K₁ K₂ Q B (decCol a₀) v (codeCol a₀ (lgC a₀ l))) (ma : Fin (L + 1) × κ) :
    (stdPrep K₁ K₂ Q B (codeCol a₀) t₁ t₂).evalW G (pClean (ma, false)) (pClean ((0, a₀), false)) =
      discAmp v Q B (Sum.inl ma) := by
  have hc := stdPrep_clean (B := B) (codeCol a₀) (codeCol_injective a₀ hKC) (zcode_self _)
    t₁ t₂ hv (lgC_injective a₀) hrec (decCol_codeCol a₀ hKC) G h₁ h₂
  rw [← mul_ket_apply' ((stdPrep K₁ K₂ Q B (codeCol a₀) t₁ t₂).evalW G), hc]
  exact sum_smul_ket_apply (fun l => pClean (lgC a₀ l)) (pClean_injective.comp (lgC_injective a₀))
    _ (Sum.inl ma)

/-- The clean column of a lifted column preparation, from valid records. -/
theorem colPrep_clean_ampR {hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁}
    (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (a₀ : κ) {r : Recs ((Fin (L + 1) × κ) ⊕ Unit)}
    (hr : r.Valid Q B) (t₁ t₂ : T)
    (G : T → PReg (TgC L κ) K₁ K₂ Q → Fin (K₁ + K₂) → ZMod 2)
    (h₁ : ∀ t : Fin Q, G t₁ ((((0, a₀), false), (0, (0, 0))), t) =
      wordR₁ K₁ K₂ Q B (codeCol a₀) r (lgC a₀) t)
    (h₂ : ∀ l : (Fin (L + 1) × κ) ⊕ Unit,
      G t₂ ((((0, a₀), false), (codeCol a₀ (lgC a₀ l), (0, 0))), 0) =
      wordR₂ K₁ K₂ Q B (decCol a₀) r (codeCol a₀ (lgC a₀ l))) (ma : Fin (L + 1) × κ) :
    (stdPrep K₁ K₂ Q B (codeCol a₀) t₁ t₂).evalW G (pClean (ma, false)) (pClean ((0, a₀), false)) =
      recAmp Q B r (Sum.inl ma) := by
  have hc := stdPrep_cleanR (B := B) (codeCol a₀) (codeCol_injective a₀ hKC) (zcode_self _)
    t₁ t₂ hr (lgC_injective a₀) hrec (decCol_codeCol a₀ hKC) G h₁ h₂
  rw [← mul_ket_apply' ((stdPrep K₁ K₂ Q B (codeCol a₀) t₁ t₂).evalW G), hc]
  exact sum_smul_ket_apply (fun l => pClean (lgC a₀ l)) (pClean_injective.comp (lgC_injective a₀))
    _ (Sum.inl ma)

theorem q_bound {X : Type*} [Fintype X] {K₁ Q : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hX : Fintype.card X ≤ 2 ^ K₁) (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q) :
    8 * (Fintype.card X : ℝ) / δ ^ 2 ≤ Q := by
  refine le_trans ?_ hQ
  have : (Fintype.card X : ℝ) ≤ 2 ^ K₁ := by exact_mod_cast hX
  have h2 : (0 : ℝ) < δ ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right h2]; linarith

theorem sum_inl_le' {α β : Type*} [Fintype α] [Fintype β] (f : α ⊕ β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ a, f (Sum.inl a) ≤ ∑ x, f x := by
  rw [Fintype.sum_sum_type]
  have : 0 ≤ ∑ b, f (Sum.inr b) := Finset.sum_nonneg fun b _ => hf _
  linarith

/-- **The stage bound for the stage circuit with words from records** (Appendices D and E; the
circuit proof for any evaluator meeting explicit tolerances). The evaluator supplies a permutation
`π`, valid records for the column states of `V = P_π⁻¹U` and `V†` and for the row states, each
preparing its state within `η/8` in `ℓ²` (on the success labels), and child words whose compressed
blocks are within `α'` of the exact child targets `F_V(Z(z))`. Then the compressed block of the
whole stage is within `α' + 16(4^{-L} + η)` of `P_π V`. Nothing else about the records is used. -/
theorem stageC_boundR (hP : P.Prime) (hs : s < P) (hLP : L < P) (hM : L * (P - 1) < M)
    (hL1 : 1 ≤ L) (hLM : 2 * L < M) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁) (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂)
    {rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → Grid M L → Recs ((Fin (L + 1) × κ) ⊕ Unit)}
    {rr : Grid M L × (Fin (L + 1) × κ) → Recs (TgR L s κ)}
    (hvIn : ∀ x z, (rcIn (Sum.inl x) z).Valid Q B) (hvOut : ∀ x z, (rcOut (Sum.inl x) z).Valid Q B)
    (hvR : ∀ t, (rr t).Valid Q B)
    (haIn : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp Q B (rcIn (Sum.inl x) z) (Sum.inl ma) - colVec P V x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2)
    (haOut : ∀ x z, ∑ ma : Fin (L + 1) × κ,
      ‖recAmp Q B (rcOut (Sum.inl x) z) (Sum.inl ma) - colVec P Vᴴ x z (Sum.inl ma)‖ ^ 2 ≤
        (η / 8) ^ 2)
    (haR : ∀ t, ∑ y, ‖recAmp Q B (rr t) y - rowState (s := s) P t y‖ ^ 2 ≤ (η / 8) ^ 2)
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) {child : WCirc T (K₁ + K₂) CW} (hchU : child.IsUnitary)
    (hchT : child.TagsIn fun t => t ∉ Set.range tg)
    (Gch : Grid M L → T → CW → Fin (K₁ + K₂) → ZMod 2) {α' : ℝ} (hα' : 0 ≤ α')
    (hch : ∀ z, ‖(Matrix.of fun a a' => child.evalW (Gch z) (childPort idxEq cwr₀ a)
      (childPort idxEq cwr₀ a')) - feedback V (gridPhase P z)‖ ≤ α')
    (π : Equiv.Perm (κ ⊕ Fin s)) :
    ‖(portIn (M := M) (L := L) (s := s) (K₁ := K₁) (K₂ := K₂) (Q := Q) a₀ idxEq cwr₀)ᴴ *
        (stageC (M := M) (s := s) (Q := Q) B (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
          child).evalW (stageWordR B tg a₀ rcIn rcOut rr π Gch) * portIn a₀ idxEq cwr₀ -
        permMat π * V‖ ≤ α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η) := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = stageWordR (M := M) (L := L) (s := s) (K₁ := K₁) (K₂ := K₂)
      (Q := Q) (CW := CW) B tg a₀ rcIn rcOut rr π Gch := ⟨_, rfl⟩
  rw [← hGdef]
  set cw₀ := childPort idxEq cwr₀ a₀ with hcw₀
  -- the words of the preparations depend only on their own registers and the controls
  set DcIn : ((κ ⊕ Fin s) ⊕ Fin L) → Grid M L →
      Matrix (PReg (TgC L κ) K₁ K₂ Q) (PReg (TgC L κ) K₁ K₂ Q) ℂ := fun i z =>
    (stdPrep K₁ K₂ Q B (codeCol a₀) (tg 0) (tg 1)).evalW
      (fun t p => G t (eCol.symm ((i, (z, ((scr₀, false), cw₀))), p))) with hDcIn
  set DcOut : ((κ ⊕ Fin s) ⊕ Fin L) → Grid M L →
      Matrix (PReg (TgC L κ) K₁ K₂ Q) (PReg (TgC L κ) K₁ K₂ Q) ℂ := fun i z =>
    (stdPrep K₁ K₂ Q B (codeCol a₀) (tg 4) (tg 5)).evalW
      (fun t p => G t (eCol.symm ((i, (z, ((scr₀, false), cw₀))), p))) with hDcOut
  set Dr : Grid M L × (Fin (L + 1) × κ) →
      Matrix (PReg (TgR L s κ) K₁ K₂ Q) (PReg (TgR L s κ) K₁ K₂ Q) ℂ := fun t =>
    (stdPrep K₁ K₂ Q B (codeRow a₀) (tg 2) (tg 3)).evalW
      (fun t' p => G t' (eRow.symm (((t, wc₀), (false, cw₀)), p))) with hDr
  have hDin : ∀ σ : ExtC M L s K₁ K₂ Q κ CW, (stdPrep K₁ K₂ Q B (codeCol a₀) (tg 0) (tg 1)).evalW
      (fun t p => G t (eCol.symm (σ, p))) = DcIn σ.1 σ.2.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrep_tagsIn _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordR_tg B htg] <;> rfl
  have hDout : ∀ σ : ExtC M L s K₁ K₂ Q κ CW, (stdPrep K₁ K₂ Q B (codeCol a₀) (tg 4) (tg 5)).evalW
      (fun t p => G t (eCol.symm (σ, p))) = DcOut σ.1 σ.2.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrep_tagsIn _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordR_tg B htg] <;> rfl
  have hDrσ : ∀ σ : ExtR M L K₁ K₂ Q κ CW, (stdPrep K₁ K₂ Q B (codeRow a₀) (tg 2) (tg 3)).evalW
      (fun t p => G t (eRow.symm (σ, p))) = Dr σ.1.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrep_tagsIn _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordR_tg B htg] <;> rfl
  -- the clean columns of the column preparations
  have hcolIn : ∀ (x : κ ⊕ Fin s) (z : Grid M L) (ma : Fin (L + 1) × κ),
      DcIn (Sum.inl x) z (pClean (ma, false)) (pClean ((0, a₀), false)) =
        recAmp Q B (rcIn (Sum.inl x) z) (Sum.inl ma) := by
    intro x z ma
    refine colPrep_clean_ampR (hKC := hKC) hrec a₀ (hvIn x z) _ _ _ ?_ ?_ ma
    · intro t; simp only [hGdef, stageWordR_tg B htg]; rfl
    · intro l; simp only [hGdef, stageWordR_tg B htg]; rfl
  have hcolOut : ∀ (x : κ ⊕ Fin s) (z : Grid M L) (ma : Fin (L + 1) × κ),
      DcOut (Sum.inl x) z (pClean (ma, false)) (pClean ((0, a₀), false)) =
        recAmp Q B (rcOut (Sum.inl x) z) (Sum.inl ma) := by
    intro x z ma
    refine colPrep_clean_ampR (hKC := hKC) hrec a₀ (hvOut x z) _ _ _ ?_ ?_ ma
    · intro t; simp only [hGdef, stageWordR_tg B htg]; rfl
    · intro l; simp only [hGdef, stageWordR_tg B htg]; rfl
  have hrow : ∀ (t : Grid M L × (Fin (L + 1) × κ)) (y : TgR L s κ),
      Dr t (pClean y) (pClean (ix₀ a₀)) = recAmp Q B (rr t) y := by
    intro t y
    have hc := stdPrep_cleanR (B := B) (codeRow a₀) (codeRow_injective a₀ hKR)
      (zcode_self _) (tg 2) (tg 3) (hvR t) (lg := id) Function.injective_id hrec
      (dec := decRow a₀) (fun x => decRow_codeRow a₀ hKR x)
      (fun t' p => G t' (eRow.symm (((t, wc₀), (false, cw₀)), p))) ?_ ?_
    · rw [← mul_ket_apply' (Dr t), hDr]
      simp only at hc ⊢
      rw [hc]
      exact sum_smul_ket_apply (fun l => pClean (id l)) pClean_injective _ y
    · intro t'; simp only [hGdef, stageWordR_tg B htg]; rfl
    · intro l; simp only [hGdef, stageWordR_tg B htg]; rfl
  -- the encoder bounds
  have hbound_col : ∀ (W : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)
      (rc : (κ ⊕ Fin s) ⊕ Fin L → Grid M L → Recs ((Fin (L + 1) × κ) ⊕ Unit))
      (D : ((κ ⊕ Fin s) ⊕ Fin L) → Grid M L →
        Matrix (PReg (TgC L κ) K₁ K₂ Q) (PReg (TgC L κ) K₁ K₂ Q) ℂ),
      (∀ x z, ∑ ma : Fin (L + 1) × κ, ‖recAmp Q B (rc (Sum.inl x) z) (Sum.inl ma) -
        colVec P W x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2) →
      (∀ (x : κ ⊕ Fin s) (z : Grid M L) (ma : Fin (L + 1) × κ),
        D (Sum.inl x) z (pClean (ma, false)) (pClean ((0, a₀), false)) =
        recAmp Q B (rc (Sum.inl x) z) (Sum.inl ma)) →
      ∀ x, ∑ t, ‖(colDz D (Sum.inl x) * fph : Matrix ((Grid M L × (Fin (L + 1) × κ)) × WcT K₁ K₂ Q)
        ((Grid M L × (Fin (L + 1) × κ)) × WcT K₁ K₂ Q) ℂ) (t, wc₀) (tgt₀ a₀, wc₀) -
        prepCol (M := M) (L := L) P W x t‖ ^ 2 ≤ (η / 8) ^ 2 := by
    intro W rc D hacc hcl x
    have e : ∀ t : Grid M L × (Fin (L + 1) × κ),
        (colDz D (Sum.inl x) * fph : Matrix ((Grid M L × (Fin (L + 1) × κ)) × WcT K₁ K₂ Q)
          ((Grid M L × (Fin (L + 1) × κ)) × WcT K₁ K₂ Q) ℂ) (t, wc₀) (tgt₀ a₀, wc₀) -
          prepCol P W x t =
          gridNorm M L * (recAmp Q B (rc (Sum.inl x) t.1) (Sum.inl t.2) -
            colVec P W x t.1 (Sum.inl t.2)) := by
      intro t
      rw [colDz_fph_clean, hcl, mul_sub]
      rfl
    simp only [e]
    exact sum_gridNorm_sq_le (f := fun z ma => recAmp Q B (rc (Sum.inl x) z) (Sum.inl ma) -
      colVec P W x z (Sum.inl ma)) fun z => hacc x z
  have hbin := hbound_col V rcIn DcIn haIn hcolIn
  have hbout := hbound_col Vᴴ rcOut DcOut haOut hcolOut
  have hψ : ∀ t, ∑ y, ‖(fun t => (Dr t).submatrix assocR assocR) t (y, scr₀) (ix₀ a₀, scr₀) -
      rowAmp (s := s) P t.1 t.2.1 t.2.2 y‖ ^ 2 ≤ (η / 8) ^ 2 := by
    intro t
    have e : ∀ y, (fun t => (Dr t).submatrix assocR assocR) t (y, scr₀) (ix₀ a₀, scr₀) =
        recAmp Q B (rr t) y := fun y => hrow t y
    simp only [e]
    exact haR t
  have hR : ∀ t, (fun t => (Dr t).submatrix assocR assocR) t ∈ unitaryGroup _ ℂ := fun t =>
    WCirc.submatrix_equiv_mem_unitaryGroup (WCirc.evalW_mem_unitaryGroup _ (stdPrep_isUnitary _ _ _))
      assocR
  have hin := encoder_registers (tgt₀ a₀) wc₀ scr₀ (ix₀ a₀) (fun i => colDz DcIn i * fph)
    (fun t => (Dr t).submatrix assocR assocR) hP hs hLP hM hV hD hη.le hR hbin hψ
  have hout := encoder_registers_out (tgt₀ a₀) wc₀ scr₀ (ix₀ a₀) (fun i => colDz DcOut i * fph)
    (fun t => (Dr t).submatrix assocR assocR) hP hs hLP hM hV hD hη.le hR hbout hψ
  rw [← liftR_compress (S := CW) _ _ _ cw₀] at hin hout
  -- the semantics of the circuit
  have hUin_eq := evalW_unampInC B G (codeCol a₀) (codeRow a₀) (tg 0) (tg 1) (tg 2) (tg 3) DcIn hDin
    Dr hDrσ
  have hUout_eq := evalW_unampOutC B G (codeCol a₀) (codeRow a₀) (tg 4) (tg 5) (tg 2) (tg 3) DcOut
    hDout Dr hDrσ
  have hUin := WCirc.evalW_mem_unitaryGroup G (isUnitary_unampInC (CW := CW) B (codeCol a₀)
    (codeRow a₀) (tg 0) (tg 1) (tg 2) (tg 3))
  have hUout := WCirc.evalW_mem_unitaryGroup G (isUnitary_unampOutC (CW := CW) B (codeCol a₀)
    (codeRow a₀) (tg 4) (tg 5) (tg 2) (tg 3))
  rw [hUin_eq] at hUin
  rw [hUout_eq] at hUout
  have hCu : (childC (M := M) (s := s) (K₁ := K₁) (K₂ := K₂) (Q := Q) idxEq child).IsUnitary :=
    ⟨permMat_mem_unitaryGroup _, WCirc.isUnitary_lift _ hchU, permMat_mem_unitaryGroup _⟩
  have hC := norm_le_one_of_mem_unitaryGroup (WCirc.evalW_mem_unitaryGroup G hCu)
  have hchild := childC_block G idxEq cwr₀ a₀ child Gch fun e =>
    WCirc.evalW_congr hchT fun t ht => by
      funext y'; simp only [hGdef, stageWordR_child B htg a₀ π Gch rcIn rcOut rr ht]
  have hmain := stage_bound_coherent hV hD hL1 hLM (portIn_isometry a₀ idxEq cwr₀)
    (portOut_isometry a₀ idxEq cwr₀) hUin hUout hC hα' hin hout hchild hch
  have hinjP : Function.Injective (codePerm (L := L) (s := s) (κ := κ) (K₁ := K₁)) :=
    codePerm_injective hKR
  have hperm := permC_data G codePerm hinjP (tg 6) (tg 7) π a₀ idxEq cwr₀
    (fun y => by simp only [hGdef, stageWordR_tg B htg]; rfl)
    (fun y => by simp only [hGdef, stageWordR_tg B htg]; rfl)
  have hsem : (stageC (M := M) (s := s) (Q := Q) B (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
      child).evalW G = (permC codePerm (tg 6) (tg 7)).evalW G *
        (oaaRound (liftR (gate₆ * (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocR assocR) *
          gate₂ * gate₁ fun i => colDz DcOut i * fph))) (portIn a₀ idxEq cwr₀) (portOut a₀ idxEq cwr₀))ᴴ *
        (childC idxEq child).evalW G *
        oaaRound (liftR (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocR assocR) * gate₂ *
          gate₁ fun i => colDz DcIn i * fph)) (portIn a₀ idxEq cwr₀) (portOut a₀ idxEq cwr₀) := by
    simp only [stageC, WCirc.evalW, WCirc.evalW_adj]
    rw [evalW_ampC, evalW_ampC, hUin_eq, hUout_eq]
  rw [hsem]
  have e : (portIn a₀ idxEq cwr₀)ᴴ * ((permC codePerm (tg 6) (tg 7)).evalW G *
        (oaaRound (liftR (gate₆ * (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocR assocR) *
          gate₂ * gate₁ fun i => colDz DcOut i * fph))) (portIn a₀ idxEq cwr₀) (portOut a₀ idxEq cwr₀))ᴴ *
        (childC idxEq child).evalW G *
        oaaRound (liftR (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocR assocR) * gate₂ *
          gate₁ fun i => colDz DcIn i * fph)) (portIn a₀ idxEq cwr₀) (portOut a₀ idxEq cwr₀)) *
        portIn a₀ idxEq cwr₀ - permMat π * V =
      permMat π * ((portIn a₀ idxEq cwr₀)ᴴ * ((oaaRound (liftR (gate₆ * (gate₅ * gate₄ *
          gate₃ (fun t => (Dr t).submatrix assocR assocR) * gate₂ * gate₁ fun i => colDz DcOut i * fph)))
          (portIn a₀ idxEq cwr₀) (portOut a₀ idxEq cwr₀))ᴴ * (childC idxEq child).evalW G *
        oaaRound (liftR (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocR assocR) * gate₂ *
          gate₁ fun i => colDz DcIn i * fph)) (portIn a₀ idxEq cwr₀) (portOut a₀ idxEq cwr₀)) *
        portIn a₀ idxEq cwr₀ - V) := by
    rw [Matrix.mul_sub]
    simp only [← Matrix.mul_assoc]
    rw [hperm]
  rw [e]
  exact norm_mul_le_of_norm_le_one (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup π))
    hmain


/-- **The records of Corollary D.2 of a perturbed matrix meet the stage tolerances**:
for `‖V_w - V‖ ≤ e` with `2(L+1)² e ≤ 1/3`, `δ + 2(L+1)² e ≤ η/8` and the interval budgets
`Q ≥ 8D₀/δ²`, `B ≥ 2π/δ`, the records of the column states of `V_w` are valid and prepare the
column states of `V` within `η/8`. -/
theorem discRecs_colVec_good {V Vw : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {e : ℝ} (he : 0 ≤ e)
    (hVe : ‖Vw - V‖ ≤ e) (he3 : 2 * ((L : ℝ) + 1) ^ 2 * e ≤ 1 / 3) {δ η : ℝ} (hδ : 0 < δ)
    (hδe : δ + 2 * ((L : ℝ) + 1) ^ 2 * e ≤ η / 8)
    (hQ : 8 * (Fintype.card ((Fin (L + 1) × κ) ⊕ Unit) : ℝ) / δ ^ 2 ≤ Q)
    (hBB : 2 * Real.pi / δ ≤ B) (x : κ ⊕ Fin s) (z : Grid M L) :
    (discRecs Q B (colVecI P Vw (Sum.inl x) z)).Valid Q B ∧
      ∑ ma : Fin (L + 1) × κ, ‖recAmp Q B (discRecs Q B (colVecI P Vw (Sum.inl x) z)) (Sum.inl ma) -
        colVec P V x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2 := by
  have hL0 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  have he1 : e ≤ 1 / 2 := by nlinarith
  have hLe : (L : ℝ) * e < 1 := by
    have : (L : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    nlinarith
  have hn := colVec_norm' P x z (colAmp_norm_le_one P hV hD he he1 hLe hVe he3 x z)
  refine ⟨discRecs_valid hn Q B, ?_⟩
  have hpert := colAmp_perturb P hV hD he he1 hLe hVe x z
  have h := disc_colVec_err P x z hδ hn hQ hBB hpert (by positivity)
  simp only [recAmp_discRecs]
  exact h.trans (pow_le_pow_left₀ (by positivity) hδe 2)

/-- The records of Corollary D.2 of the row states meet the stage tolerances. -/
theorem discRecs_rowState_good {δ η : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ η / 8)
    (hQ : 8 * (Fintype.card (TgR L s κ) : ℝ) / δ ^ 2 ≤ Q) (hBB : 2 * Real.pi / δ ≤ B)
    (t : Grid M L × (Fin (L + 1) × κ)) :
    (discRecs Q B (rowState (s := s) P t)).Valid Q B ∧
      ∑ y, ‖recAmp Q B (discRecs Q B (rowState (s := s) P t)) y - rowState (s := s) P t y‖ ^ 2 ≤
        (η / 8) ^ 2 := by
  refine ⟨discRecs_valid (rowState_norm P t) Q B, ?_⟩
  simp only [recAmp_discRecs]
  exact (discretize_error_le (rowState_norm P t) hδ hQ hBB).trans (pow_le_pow_left₀ hδ.le hδ8 2)

/-- **The stage bound for the stage circuit with its words** (Appendices D and E, with the input
precision of Appendix E.6): the words are those of a computed matrix `V_w` with `‖V_w - V‖ ≤ e`.
With the interval budgets `Q ≥ 8·2^{K₁}/δ²`, `B ≥ 2π/δ`, `δ + 2(L+1)² e ≤ η/8` and codes wide
enough, if the child's compressed blocks are within `α'` of `F_V(Z(z))`, the compressed block of
the whole stage is within `α' + 16(4^{-L} + η)` of `P_π V`. This is `stageC_boundR` for the records
of Corollary D.2 of `V_w`. -/
theorem stageC_bound (hP : P.Prime) (hs : s < P) (hLP : L < P) (hM : L * (P - 1) < M)
    (hL1 : 1 ≤ L) (hLM : 2 * L < M) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 < η)
    (hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁) (hKR : Fintype.card (TgR L s κ) ≤ 2 ^ K₁)
    (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) {δ : ℝ} (hδ : 0 < δ)
    (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q) (hBB : 2 * Real.pi / δ ≤ B)
    {Vw : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} {e : ℝ} (he : 0 ≤ e) (hVe : ‖Vw - V‖ ≤ e)
    (he3 : 2 * ((L : ℝ) + 1) ^ 2 * e ≤ 1 / 3) (hδe : δ + 2 * ((L : ℝ) + 1) ^ 2 * e ≤ η / 8)
    {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr)
    (cwr₀ : CWr) {child : WCirc T (K₁ + K₂) CW} (hchU : child.IsUnitary)
    (hchT : child.TagsIn fun t => t ∉ Set.range tg)
    (Gch : Grid M L → T → CW → Fin (K₁ + K₂) → ZMod 2) {α' : ℝ} (hα' : 0 ≤ α')
    (hch : ∀ z, ‖(Matrix.of fun a a' => child.evalW (Gch z) (childPort idxEq cwr₀ a)
      (childPort idxEq cwr₀ a')) - feedback V (gridPhase P z)‖ ≤ α')
    (π : Equiv.Perm (κ ⊕ Fin s)) :
    ‖(portIn (M := M) (L := L) (s := s) (K₁ := K₁) (K₂ := K₂) (Q := Q) a₀ idxEq cwr₀)ᴴ *
        (stageC (M := M) (s := s) (Q := Q) B (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
          child).evalW (stageWord P B tg a₀ Vw π Gch) * portIn a₀ idxEq cwr₀ - permMat π * V‖ ≤
      α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η) := by
  have hKC' : Fintype.card ((Fin (L + 1) × κ) ⊕ Unit) ≤ 2 ^ K₁ := card_colLabels.trans hKC
  have hV' : Vᴴ ∈ unitaryGroup (κ ⊕ Fin s) ℂ := conjTranspose_mem_unitaryGroup hV
  have hD' : ‖blkD Vᴴ‖ ≤ 1 / 2 := by rw [blkD_conjTranspose, norm_conjTranspose']; exact hD
  have hVe' : ‖Vwᴴ - Vᴴ‖ ≤ e := by
    rw [← Matrix.conjTranspose_sub, norm_conjTranspose']; exact hVe
  have hL0 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  have hδ8 : δ ≤ η / 8 := by nlinarith
  have gIn := discRecs_colVec_good (P := P) (M := M) (Q := Q) (B := B) hV hD he hVe he3 hδ hδe
    (q_bound hδ hKC' hQ) hBB
  have gOut := discRecs_colVec_good (P := P) (M := M) (Q := Q) (B := B) hV' hD' he hVe' he3 hδ hδe
    (q_bound hδ hKC' hQ) hBB
  have gR := discRecs_rowState_good (P := P) (M := M) (L := L) (s := s) (κ := κ) (Q := Q) (B := B)
    hδ hδ8 (q_bound hδ hKR hQ) hBB
  unfold stageWord
  exact stageC_boundR (rcIn := fun i z => discRecs Q B (colVecI P Vw i z))
    (rcOut := fun i z => discRecs Q B (colVecI P Vwᴴ i z))
    (rr := fun t => discRecs Q B (rowState (s := s) P t))
    hP hs hLP hM hL1 hLM hV hD hη hKC hKR hrec (fun x z => (gIn x z).1) (fun x z => (gOut x z).1)
    (fun t => (gR t).1) (fun x z => (gIn x z).2) (fun x z => (gOut x z).2) (fun t => (gR t).2)
    htg a₀ idxEq cwr₀ hchU hchT Gch hα' hch π

end Bound

end LinearQuerySynthesis
