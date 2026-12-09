/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinStageCircuitF
import LinearQuerySynthesis.Refined.PrepScr

/-!
# One binary recursion level with approximate interval preparations (Appendix H.4)

The stage of `BinStageCircuitF` (the amplified input encoder, the child call, the adjoint amplified
output encoder, the row permutation) with the preparations `PrepX.stdPrepS` of a `PrepFamX`: the
flag of every interval preparation is replaced by a flag register `F` (the flag and the rotation
workspace), and the interval unitaries and phases are only approximately right, on the clean input,
at the record words of nonempty labels.

The stage bound reuses the encoder proof as it stands: `encoder_registers` and
`encoder_registers_out` already accept squared-error bounds on the clean first columns of the
column and row preparations (`stage_registers`). `PrepX.stdPrepS_cleanR` supplies them, the
interval and phase errors `ε_U + ε_Φ` adding to the record budget `η/8` by the triangle
inequality in `ℓ²`. The amplification rounds use the preparations forward, reversed and forward;
`stage_bound_coherent` handles the reversed use by the unitarity of the actual encoders, so only
the forward clean columns of the preparations enter. The scratch is clean in the comparison only:
the leakage left by the approximate rotations is part of the preparation errors.

* `ScrX`, `WcTX`, `SRegX`, `ExtCX`, `ExtRX`, `eColX`, `eRowX`, `assocRX`, `toPCX`, `colDzX`:
  the registers of `BinStageWireF` with the flag register.
* `colPrepCX`, `rowPrepCX`, `unampInCX`, `unampOutCX`, `childCX`, `permCX`, `portInX`, `portOutX`,
  **`stageCX`**: the stage (`queries_stageCX`: `26` plus the child's; `isUnitary_stageCX`).
* `stageWordRX`: the words of the eight lookup sites of the stage from records, with the record
  words of the `PrepFamX`.
* **`stageCX_boundR`**: the compressed block of the stage is within
  `α' + 16(4^{-L} + η + 8(ε_U + ε_Φ))` of `π V`, for records within `η/8` of the ideal column and
  row states and a child within `α'` of the feedback blocks.
* **`stageCX_boundR_adj`**: the same bound for the reversed stage against `(π V)†`.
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

section Types

/-- The scratch of one interval preparation: label, record and padding words, the offset and the
flag register. -/
abbrev ScrX (K₁ KW Q : ℕ) (F : Type*) :=
  ((Fin K₁ → ZMod 2) × ((Fin KW → ZMod 2) × (Fin K₁ → ZMod 2))) × (Fin Q × F)

/-- The column work: failure flag and scratch. -/
abbrev WcTX (K₁ KW Q : ℕ) (F : Type*) := Bool × ScrX K₁ KW Q F

/-- The registers of a stage: the encoder registers, then the child's register. -/
abbrev SRegX (L nR s K₁ KW Q : ℕ) (F κ CW : Type*) :=
  EncReg L nR s κ (WcTX K₁ KW Q F) (ScrX K₁ KW Q F) × CW

abbrev ExtCX (L nR s K₁ KW Q : ℕ) (F κ CW : Type*) :=
  ((κ ⊕ Fin s) ⊕ Fin L) × (BGrid L nR × ((ScrX K₁ KW Q F × Bool) × CW))
abbrev ExtRX (L nR K₁ KW Q : ℕ) (F κ CW : Type*) :=
  ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F) × (Bool × CW)

variable {L nR s K₁ KW Q : ℕ} {F κ CW : Type*}

instance instFintypeExtCX [Fintype F] [Fintype κ] [Fintype CW] :
    Fintype (ExtCX L nR s K₁ KW Q F κ CW) :=
  inferInstanceAs (Fintype (((κ ⊕ Fin s) ⊕ Fin L) × (BGrid L nR × ((ScrX K₁ KW Q F × Bool) × CW))))

instance instDecidableEqExtCX [DecidableEq F] [DecidableEq κ] [DecidableEq CW] :
    DecidableEq (ExtCX L nR s K₁ KW Q F κ CW) :=
  inferInstanceAs (DecidableEq
    (((κ ⊕ Fin s) ⊕ Fin L) × (BGrid L nR × ((ScrX K₁ KW Q F × Bool) × CW))))

instance instFintypeExtRX [Fintype F] [Fintype κ] [Fintype CW] :
    Fintype (ExtRX L nR K₁ KW Q F κ CW) :=
  inferInstanceAs (Fintype (((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F) × (Bool × CW)))

instance instDecidableEqExtRX [DecidableEq F] [DecidableEq κ] [DecidableEq CW] :
    DecidableEq (ExtRX L nR K₁ KW Q F κ CW) :=
  inferInstanceAs (DecidableEq
    (((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F) × (Bool × CW)))

/-- The column preparation's sub-register. -/
def eColX : SRegX L nR s K₁ KW Q F κ CW ≃ ExtCX L nR s K₁ KW Q F κ CW × XReg (TgC L κ) K₁ KW Q F where
  toFun y := ((y.1.1, (y.1.2.1.1.1, (y.1.2.2, y.2))),
    (((y.1.2.1.1.2, y.1.2.1.2.1), y.1.2.1.2.2.1), y.1.2.1.2.2.2))
  invFun p := ((p.1.1, (((p.1.2.1, p.2.1.1.1), (p.2.1.1.2, (p.2.1.2, p.2.2))), p.1.2.2.1)),
    p.1.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The row preparation's sub-register. -/
def eRowX : SRegX L nR s K₁ KW Q F κ CW ≃ ExtRX L nR K₁ KW Q F κ CW × XReg (TgR L s κ) K₁ KW Q F where
  toFun y := ((y.1.2.1, (y.1.2.2.2, y.2)), ((y.1.1, y.1.2.2.1.1), y.1.2.2.1.2))
  invFun p := ((p.2.1.1, (p.1.1, ((p.2.1.2, p.2.2), p.1.2.1))), p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The row work as the scratch of a preparation on the index register. -/
def assocRX : TgR L s κ × ScrX K₁ KW Q F ≃ XReg (TgR L s κ) K₁ KW Q F where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun p := (p.1.1, (p.1.2, p.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The column work as the scratch of a preparation on the degree, index and flag. -/
def toPCX (p : (BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F) : XReg (TgC L κ) K₁ KW Q F :=
  (((p.1.2, p.2.1), p.2.2.1), p.2.2.2)

/-- The clean scratch. -/
def scr₀X [NeZero Q] (f₀ : F) : ScrX K₁ KW Q F := ((0, (0, 0)), (0, f₀))

/-- The clean column work. -/
def wc₀X [NeZero Q] (f₀ : F) : WcTX K₁ KW Q F := (false, scr₀X f₀)

end Types

section Gates

variable {L nR s K₁ KW Q : ℕ} [NeZero Q] {F κ CW : Type*} [Fintype F] [DecidableEq F]
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW]

/-- The phase Fourier transform on the column registers. -/
noncomputable def fphX : Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F)
    ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F) ℂ :=
  Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2 = q.2 then fourierMat (L := L) (nR := nR) p.1.1 q.1.1
    else 0

/-- A preparation on the degree, index and flag, controlled by the phase. -/
noncomputable def colDzX (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
    Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ) (i : (κ ⊕ Fin s) ⊕ Fin L) :
    Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F)
      ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then D i p.1.1 (toPCX p) (toPCX q) else 0

theorem gate₅_eq_regGateX :
    gate₅ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := WcTX K₁ KW Q F) (Wr := ScrX K₁ KW Q F) =
      regGate (Equiv.refl _) fun _ => fphX := by
  ext y y'
  simp only [gate₅, regGate_apply, eqPh, Equiv.coe_fn_mk, Equiv.refl_apply, fphX, Matrix.of_apply]
  by_cases h1 : y.2.1.1.2 = y'.2.1.1.2 <;> by_cases h2 : y.2.1.2 = y'.2.1.2 <;>
    by_cases h3 : y.1 = y'.1 <;> by_cases h4 : y.2.2 = y'.2.2 <;> simp [h1, h2, h3, h4]

theorem lifted_col_eqX (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
    Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ) :
    (ctrl fun σ : ExtCX L nR s K₁ KW Q F κ CW => D σ.1 σ.2.1).submatrix eColX eColX =
      liftR (regGate (Equiv.refl _) (colDzX D)) := by
  ext ⟨⟨i, ⟨⟨z, ma⟩, wc⟩, wr⟩, cw⟩ ⟨⟨i', ⟨⟨z', ma'⟩, wc'⟩, wr'⟩, cw'⟩
  simp only [Matrix.submatrix_apply, ctrl_apply, eColX, Equiv.coe_fn_mk, liftR, Matrix.of_apply,
    regGate_apply, Equiv.refl_apply, colDzX, toPCX]
  by_cases h1 : i = i' <;> by_cases h2 : z = z' <;> by_cases h3 : wr = wr' <;>
    by_cases h4 : cw = cw' <;> simp [h1, h2, h3, h4]

theorem lifted_row_eqX (R : BGrid L nR × (Fin (L + 1) × κ) →
    Matrix (XReg (TgR L s κ) K₁ KW Q F) (XReg (TgR L s κ) K₁ KW Q F) ℂ) :
    (ctrl fun σ : ExtRX L nR K₁ KW Q F κ CW => R σ.1.1).submatrix eRowX eRowX =
      liftR (regGate eqRow fun t => (R t).submatrix assocRX assocRX) := by
  ext ⟨⟨i, ⟨t, wc⟩, wr, df⟩, cw⟩ ⟨⟨i', ⟨t', wc'⟩, wr', df'⟩, cw'⟩
  simp only [Matrix.submatrix_apply, ctrl_apply, eRowX, Equiv.coe_fn_mk, liftR, Matrix.of_apply,
    regGate_apply, eqRow, assocRX]
  by_cases h1 : t = t' <;> by_cases h2 : wc = wc' <;> by_cases h3 : df = df' <;>
    by_cases h4 : cw = cw' <;> simp [h1, h2, h3, h4]

end Gates

section Circuits

variable {T : Type*} {L nR s K₁ KW Q B : ℕ} [NeZero Q] {F κ CW CWr : Type*} [Fintype F]
  [DecidableEq F] [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW]

/-- The column preparation: uniform phase, then the interval preparation of the degree, index and
flag register (controlled, through its words, by the original index and the phase). -/
noncomputable def colPrepCX (P : PrepFamX KW Q B F) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (t₁ t₂ : T) : WCirc T (K₁ + KW) (SRegX L nR s K₁ KW Q F κ CW) :=
  .seq (.gate (liftR (gate₅ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := WcTX K₁ KW Q F)
      (Wr := ScrX K₁ KW Q F))))
    (.lift eColX (stdPrepS P codeC t₁ t₂))

/-- The row preparation (its adjoint erases the index register). -/
noncomputable def rowPrepCX (P : PrepFamX KW Q B F) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    (t₁ t₂ : T) : WCirc T (K₁ + KW) (SRegX L nR s K₁ KW Q F κ CW) :=
  .lift eRowX (stdPrepS P codeR t₁ t₂)

/-- A fixed gate of the encoder registers, with the identity on the child register. -/
noncomputable def encGX (G : Matrix (EncReg L nR s κ (WcTX K₁ KW Q F) (ScrX K₁ KW Q F))
    (EncReg L nR s κ (WcTX K₁ KW Q F) (ScrX K₁ KW Q F)) ℂ) :
    WCirc T (K₁ + KW) (SRegX L nR s K₁ KW Q F κ CW) :=
  .gate (liftR G)

/-- The unamplified input encoder. -/
noncomputable def unampInCX (P : PrepFamX KW Q B F) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (tc₁ tc₂ tr₁ tr₂ : T) :
    WCirc T (K₁ + KW) (SRegX L nR s K₁ KW Q F κ CW) :=
  .seq (colPrepCX P codeC tc₁ tc₂) (.seq (encGX gate₂) (.seq (rowPrepCX P codeR tr₁ tr₂).adj
    (.seq (encGX gate₄) (encGX gate₅))))

/-- The unamplified output encoder (for `V†`, then `z ↦ -z`). -/
noncomputable def unampOutCX (P : PrepFamX KW Q B F) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (tc₁ tc₂ tr₁ tr₂ : T) :
    WCirc T (K₁ + KW) (SRegX L nR s K₁ KW Q F κ CW) :=
  .seq (colPrepCX P codeC tc₁ tc₂) (.seq (encGX gate₂) (.seq (rowPrepCX P codeR tr₁ tr₂).adj
    (.seq (encGX gate₄) (.seq (encGX gate₅) (encGX gate₆)))))

/-- The registers left untouched by the exchange of the selected index with the child index. -/
abbrev ExtSX (L nR s K₁ KW Q : ℕ) (F κ CWr : Type*) :=
  ((κ ⊕ Fin s) ⊕ Fin L) ×
    (((BGrid L nR × Fin (L + 1)) × (WcTX K₁ KW Q F × (ScrX K₁ KW Q F × Bool))) × CWr)

def eSwX (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) :
    SRegX L nR s K₁ KW Q F κ CW ≃ ExtSX L nR s K₁ KW Q F κ CWr × (κ × (κ ⊕ Fin L)) where
  toFun y := ((y.1.1, (((y.1.2.1.1.1, y.1.2.1.1.2.1), (y.1.2.1.2, y.1.2.2)), (idxEq y.2).2)),
    (y.1.2.1.1.2.2, (idxEq y.2).1))
  invFun p := ((p.1.1, (((p.1.2.1.1.1, (p.1.2.1.1.2, p.2.1)), p.1.2.1.2.1), p.1.2.1.2.2)),
    idxEq.symm (p.2.2, p.1.2.2))
  left_inv y := by simp
  right_inv p := by simp

/-- The exchange of the selected index `a` with the child's index register. -/
noncomputable def swapPermX (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) :
    Equiv.Perm (SRegX L nR s K₁ KW Q F κ CW) :=
  (eSwX idxEq).trans ((Equiv.prodCongr (Equiv.refl _)
    (decEquiv ⟨Sum.inl, Sum.inl_injective⟩)).trans (eSwX idxEq).symm)

/-- The child call: exchange, the child on its own register, exchange back. -/
noncomputable def childCX (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (child : WCirc T (K₁ + KW) CW) :
    WCirc T (K₁ + KW) (SRegX L nR s K₁ KW Q F κ CW) :=
  .seq (.gate (permMat (swapPermX idxEq))) (.seq (.lift (Equiv.refl _) child)
    (.gate (permMat (swapPermX idxEq))))

/-- The lookup target of the permutation: the label and record words of the row scratch. -/
noncomputable def lensPX : BitLens (SRegX L nR s K₁ KW Q F κ CW) (K₁ + KW) :=
  BitLens.lift eRowX lensLRx

/-- The exchange of the index with its code in the row label word. -/
noncomputable def permExX (codeP : TgR L s κ → Fin K₁ → ZMod 2) :
    Matrix (SRegX L nR s K₁ KW Q F κ CW) (SRegX L nR s K₁ KW Q F κ CW) ℂ :=
  (ctrl fun _ : ExtRX L nR K₁ KW Q F κ CW =>
    (decGatex codeP : Matrix (XReg (TgR L s κ) K₁ KW Q F) (XReg (TgR L s κ) K₁ KW Q F) ℂ)).submatrix
      eRowX eRowX

/-- The row permutation: two lookups around an exchange. -/
noncomputable def permCX (codeP : TgR L s κ → Fin K₁ → ZMod 2) (tp₁ tp₂ : T) :
    WCirc T (K₁ + KW) (SRegX L nR s K₁ KW Q F κ CW) :=
  .seq (.look tp₁ lensPX) (.seq (.gate (permExX codeP)) (.look tp₂ lensPX))

/-- The data port of the stage. -/
noncomputable def portInX (f₀ : F) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) :
    Matrix (SRegX L nR s K₁ KW Q F κ CW) (κ ⊕ Fin s) ℂ :=
  withZero (basisEmb (pt₀ (s := s) (Wr := ScrX K₁ KW Q F) (tgt₀ (L := L) (nR := nR) a₀)
    (wc₀X f₀) (scr₀X f₀))) (childPort idxEq cwr₀ a₀)

/-- The selected output port of the encoders. -/
noncomputable def portOutX (f₀ : F) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) :
    Matrix (SRegX L nR s K₁ KW Q F κ CW) (BGrid L nR × κ) ℂ :=
  withZero (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := WcTX K₁ KW Q F)
    (Wr := ScrX K₁ KW Q F) (ix₀ a₀) (wc₀X f₀) (scr₀X f₀))) (childPort idxEq cwr₀ a₀)

/-- **One stage with approximate interval preparations**: the amplified input encoder, the child
call, the adjoint amplified output encoder and the row permutation. -/
noncomputable def stageCX (P : PrepFamX KW Q B F) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) (tg : Fin 8 → T) (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) (child : WCirc T (K₁ + KW) CW) :
    WCirc T (K₁ + KW) (SRegX L nR s K₁ KW Q F κ CW) :=
  .seq (ampC (unampInCX P codeC codeR (tg 0) (tg 1) (tg 2) (tg 3))
      (1 - (2 : ℂ) • (portOutX P.f₀ a₀ idxEq cwr₀ * (portOutX P.f₀ a₀ idxEq cwr₀)ᴴ))
      (-(1 - (2 : ℂ) • (portInX P.f₀ a₀ idxEq cwr₀ * (portInX P.f₀ a₀ idxEq cwr₀)ᴴ))))
    (.seq (childCX idxEq child)
      (.seq (ampC (unampOutCX P codeC codeR (tg 4) (tg 5) (tg 2) (tg 3))
          (1 - (2 : ℂ) • (portOutX P.f₀ a₀ idxEq cwr₀ * (portOutX P.f₀ a₀ idxEq cwr₀)ᴴ))
          (-(1 - (2 : ℂ) • (portInX P.f₀ a₀ idxEq cwr₀ * (portInX P.f₀ a₀ idxEq cwr₀)ᴴ)))).adj
        (permCX codeP (tg 6) (tg 7))))

/-- **The query count of a stage**: `26` plus the child's, in either direction. -/
theorem queries_stageCX (P : PrepFamX KW Q B F) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) (tg : Fin 8 → T) (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) (child : WCirc T (K₁ + KW) CW)
    [Fintype CWr] [DecidableEq CWr] :
    (stageCX (nR := nR) (s := s) P codeC codeR codeP tg a₀ idxEq cwr₀ child).queries =
      child.queries + 26 := by
  simp [stageCX, queries_ampC, unampInCX, unampOutCX, encGX, colPrepCX, rowPrepCX,
    stdPrepS_queries, childCX, permCX]
  ring

end Circuits

section Semantics

variable {T : Type*} {L nR s K₁ KW Q B : ℕ} [NeZero Q] {F κ CW : Type*} [Fintype F]
  [DecidableEq F] [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW] (P : PrepFamX KW Q B F)

theorem evalW_colPrepCX (G : T → SRegX L nR s K₁ KW Q F κ CW → Fin (K₁ + KW) → ZMod 2)
    (codeC : TgC L κ → Fin K₁ → ZMod 2) (t₁ t₂ : T)
    (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ)
    (hD : ∀ σ : ExtCX L nR s K₁ KW Q F κ CW,
      (stdPrepS P codeC t₁ t₂).evalW (fun t p => G t (eColX.symm (σ, p))) = D σ.1 σ.2.1) :
    (colPrepCX (nR := nR) (s := s) (CW := CW) P codeC t₁ t₂).evalW G =
      liftR (gate₁ fun i => colDzX D i * fphX) := by
  have h1 : (colPrepCX (nR := nR) (s := s) (CW := CW) P codeC t₁ t₂).evalW G =
      (WCirc.lift eColX (stdPrepS P codeC t₁ t₂)).evalW G * liftR gate₅ := rfl
  rw [h1, WCirc.evalW_lift]
  simp only [hD]
  rw [lifted_col_eqX, gate₅_eq_regGateX, liftR_mul, regGate_mul_same]
  rfl

theorem evalW_rowPrepCX_adj (G : T → SRegX L nR s K₁ KW Q F κ CW → Fin (K₁ + KW) → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (t₁ t₂ : T)
    (R : BGrid L nR × (Fin (L + 1) × κ) →
      Matrix (XReg (TgR L s κ) K₁ KW Q F) (XReg (TgR L s κ) K₁ KW Q F) ℂ)
    (hR : ∀ σ : ExtRX L nR K₁ KW Q F κ CW,
      (stdPrepS P codeR t₁ t₂).evalW (fun t p => G t (eRowX.symm (σ, p))) = R σ.1.1) :
    (rowPrepCX (nR := nR) (CW := CW) P codeR t₁ t₂).adj.evalW G =
      liftR (gate₃ (Wc := WcTX K₁ KW Q F) fun t => (R t).submatrix assocRX assocRX) := by
  rw [WCirc.evalW_adj]
  have h1 : (rowPrepCX (nR := nR) (CW := CW) P codeR t₁ t₂).evalW G =
      (WCirc.lift eRowX (stdPrepS P codeR t₁ t₂)).evalW G := rfl
  rw [h1, WCirc.evalW_lift]
  simp only [hR]
  rw [lifted_row_eqX, liftR_conjTranspose, regGate_conjTranspose]
  rfl

theorem evalW_unampInCX (G : T → SRegX L nR s K₁ KW Q F κ CW → Fin (K₁ + KW) → ZMod 2)
    (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    (tc₁ tc₂ tr₁ tr₂ : T)
    (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ)
    (hD : ∀ σ : ExtCX L nR s K₁ KW Q F κ CW,
      (stdPrepS P codeC tc₁ tc₂).evalW (fun t p => G t (eColX.symm (σ, p))) = D σ.1 σ.2.1)
    (R : BGrid L nR × (Fin (L + 1) × κ) →
      Matrix (XReg (TgR L s κ) K₁ KW Q F) (XReg (TgR L s κ) K₁ KW Q F) ℂ)
    (hR : ∀ σ : ExtRX L nR K₁ KW Q F κ CW,
      (stdPrepS P codeR tr₁ tr₂).evalW (fun t p => G t (eRowX.symm (σ, p))) = R σ.1.1) :
    (unampInCX (nR := nR) (s := s) (CW := CW) P codeC codeR tc₁ tc₂ tr₁ tr₂).evalW G =
      liftR (gate₅ * gate₄ * gate₃ (fun t => (R t).submatrix assocRX assocRX) * gate₂ *
        gate₁ fun i => colDzX D i * fphX) := by
  have h1 : (unampInCX (nR := nR) (s := s) (CW := CW) P codeC codeR tc₁ tc₂ tr₁ tr₂).evalW G =
      liftR gate₅ * liftR gate₄ * (rowPrepCX (nR := nR) (CW := CW) P codeR tr₁ tr₂).adj.evalW G *
        liftR gate₂ * (colPrepCX (nR := nR) (s := s) (CW := CW) P codeC tc₁ tc₂).evalW G := by
    simp only [unampInCX, encGX, WCirc.evalW, Matrix.mul_assoc]
  rw [h1, evalW_colPrepCX P G codeC tc₁ tc₂ D hD, evalW_rowPrepCX_adj P G codeR tr₁ tr₂ R hR]
  simp only [liftR_mul]

theorem evalW_unampOutCX (G : T → SRegX L nR s K₁ KW Q F κ CW → Fin (K₁ + KW) → ZMod 2)
    (codeC : TgC L κ → Fin K₁ → ZMod 2) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    (tc₁ tc₂ tr₁ tr₂ : T)
    (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ)
    (hD : ∀ σ : ExtCX L nR s K₁ KW Q F κ CW,
      (stdPrepS P codeC tc₁ tc₂).evalW (fun t p => G t (eColX.symm (σ, p))) = D σ.1 σ.2.1)
    (R : BGrid L nR × (Fin (L + 1) × κ) →
      Matrix (XReg (TgR L s κ) K₁ KW Q F) (XReg (TgR L s κ) K₁ KW Q F) ℂ)
    (hR : ∀ σ : ExtRX L nR K₁ KW Q F κ CW,
      (stdPrepS P codeR tr₁ tr₂).evalW (fun t p => G t (eRowX.symm (σ, p))) = R σ.1.1) :
    (unampOutCX (nR := nR) (s := s) (CW := CW) P codeC codeR tc₁ tc₂ tr₁ tr₂).evalW G =
      liftR (gate₆ * (gate₅ * gate₄ * gate₃ (fun t => (R t).submatrix assocRX assocRX) * gate₂ *
        gate₁ fun i => colDzX D i * fphX)) := by
  have h1 : (unampOutCX (nR := nR) (s := s) (CW := CW) P codeC codeR tc₁ tc₂ tr₁ tr₂).evalW G =
      liftR gate₆ * (liftR gate₅ * liftR gate₄ *
        (rowPrepCX (nR := nR) (CW := CW) P codeR tr₁ tr₂).adj.evalW G *
        liftR gate₂ * (colPrepCX (nR := nR) (s := s) (CW := CW) P codeC tc₁ tc₂).evalW G) := by
    simp only [unampOutCX, encGX, WCirc.evalW, Matrix.mul_assoc]
  rw [h1, evalW_colPrepCX P G codeC tc₁ tc₂ D hD, evalW_rowPrepCX_adj P G codeR tr₁ tr₂ R hR]
  simp only [liftR_mul]

end Semantics

section ChildPerm

variable {T : Type*} {L nR s K₁ KW Q : ℕ} [NeZero Q] {F κ CW CWr : Type*} [Fintype F]
  [DecidableEq F] [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW]

theorem swapPermX_invol (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (y : SRegX L nR s K₁ KW Q F κ CW) :
    swapPermX idxEq (swapPermX idxEq y) = y := by
  simp only [swapPermX, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl]
  rw [prodMap_invol _ (fun p => decFun_decFun _ p), Equiv.symm_apply_apply]

theorem swapPermX_inv (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) :
    (swapPermX (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) (F := F) idxEq)⁻¹ =
      swapPermX idxEq := by
  ext y : 1
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, swapPermX_invol]

theorem swapPermX_out (f₀ : F) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) (a₀ : κ)
    (z : BGrid L nR) (a : κ) :
    swapPermX (s := s) (K₁ := K₁) (KW := KW) (Q := Q) idxEq
        (pt₄ (Wc := WcTX K₁ KW Q F) (Wr := ScrX K₁ KW Q F) (ix₀ a₀) (wc₀X f₀) (scr₀X f₀) (z, a),
          childPort idxEq cwr₀ a₀) =
      (pt₄ (ix₀ a₀) (wc₀X f₀) (scr₀X f₀) (z, a₀), childPort idxEq cwr₀ a) := by
  simp only [swapPermX, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl]
  have h1 : eSwX idxEq (pt₄ (Wc := WcTX K₁ KW Q F) (Wr := ScrX K₁ KW Q F) (s := s) (ix₀ a₀)
      (wc₀X f₀) (scr₀X f₀) (z, a), childPort idxEq cwr₀ a₀) =
      ((ix₀ a₀, (((z, 0), (wc₀X f₀, (scr₀X f₀, false))), cwr₀)), (a, Sum.inl a₀)) := by
    simp [eSwX, pt₄, childPort]
  have h2 : (decEquiv ⟨Sum.inl, Sum.inl_injective⟩) (a, (Sum.inl a₀ : κ ⊕ Fin L)) =
      (a₀, Sum.inl a) := decFun_code ⟨Sum.inl, Sum.inl_injective⟩ a a₀
  rw [h1, Prod.map_apply, h2]
  simp [eSwX, pt₄, childPort]

/-- **The child's block between the selected output ports**. -/
theorem childCX_block (f₀ : F) (G : T → SRegX L nR s K₁ KW Q F κ CW → Fin (K₁ + KW) → ZMod 2)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) (a₀ : κ) (child : WCirc T (K₁ + KW) CW)
    (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2)
    (hG : ∀ e : EncReg L nR s κ (WcTX K₁ KW Q F) (ScrX K₁ KW Q F),
      child.evalW (fun t y' => G t (e, y')) = child.evalW (Gch e.2.1.1.1)) :
    (portOutX f₀ a₀ idxEq cwr₀)ᴴ * (childCX idxEq child).evalW G * portOutX f₀ a₀ idxEq cwr₀ =
      ctrl fun z => Matrix.of fun a a' =>
        child.evalW (Gch z) (childPort idxEq cwr₀ a) (childPort idxEq cwr₀ a') := by
  have h1 : (childCX (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) (F := F) idxEq
      child).evalW G =
      permMat (swapPermX idxEq) * (ctrl fun e => child.evalW (Gch e.2.1.1.1)) *
        permMat (swapPermX idxEq) := by
    simp only [childCX, WCirc.evalW, WCirc.evalW_lift, Equiv.refl_symm, Equiv.refl_apply, hG,
      Matrix.mul_assoc]
    rfl
  rw [h1, portOutX, withZero_basisEmb]
  set f := fun p : BGrid L nR × κ => (pt₄ (Wc := WcTX K₁ KW Q F) (Wr := ScrX K₁ KW Q F) (s := s)
    (ix₀ a₀) (wc₀X f₀) (scr₀X f₀) p, childPort idxEq cwr₀ a₀) with hf
  have hL : ∀ X : Matrix (SRegX L nR s K₁ KW Q F κ CW) (BGrid L nR × κ) ℂ,
      (basisEmb f)ᴴ * (permMat (swapPermX idxEq) * X) =
        (basisEmb fun p => swapPermX idxEq (f p))ᴴ * X := by
    intro X
    rw [← Matrix.mul_assoc, ← conjTranspose_conjTranspose (permMat (swapPermX idxEq)),
      ← conjTranspose_mul, permMat_conjTranspose, swapPermX_inv, permMat_mul_basisEmb]
  simp only [Matrix.mul_assoc]
  rw [hL, permMat_mul_basisEmb, ← Matrix.mul_assoc, basisEmb_compress]
  ext ⟨z, a⟩ ⟨z', a'⟩
  simp only [Matrix.of_apply, hf, swapPermX_out, ctrl_apply]
  by_cases hz : z = z'
  · subst hz; simp [pt₄]
  · have : ¬ pt₄ (Wc := WcTX K₁ KW Q F) (Wr := ScrX K₁ KW Q F) (s := s) (ix₀ a₀) (wc₀X f₀)
        (scr₀X f₀) (z, a₀) = pt₄ (ix₀ a₀) (wc₀X f₀) (scr₀X f₀) (z', a₀) := by
      intro h; apply hz; simpa [pt₄] using h
    rw [ite_eq_right this, ite_eq_right hz]

/-- **The row permutation on the data port**. -/
theorem permCX_data (f₀ : F) (G : T → SRegX L nR s K₁ KW Q F κ CW → Fin (K₁ + KW) → ZMod 2)
    (codeP : TgR L s κ → Fin K₁ → ZMod 2) (hinj : Function.Injective codeP) (tp₁ tp₂ : T)
    (π : Equiv.Perm (κ ⊕ Fin s)) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr)
    (hG₁ : ∀ y : SRegX L nR s K₁ KW Q F κ CW,
      G tp₁ y = Fin.append (codeP (Equiv.sumCongr π (Equiv.refl (Fin L)) y.1.1)) 0)
    (hG₂ : ∀ y : SRegX L nR s K₁ KW Q F κ CW,
      G tp₂ y = Fin.append (codeP ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm y.1.1)) 0) :
    (portInX f₀ a₀ idxEq cwr₀)ᴴ * (permCX codeP tp₁ tp₂).evalW G =
      permMat π * (portInX f₀ a₀ idxEq cwr₀)ᴴ := by
  set ρ : Equiv.Perm (SRegX L nR s K₁ KW Q F κ CW) := eRowX.trans ((Equiv.prodCongr
    (Equiv.refl _) (decPermx ⟨codeP, hinj⟩)).trans eRowX.symm) with hρ
  have hEx : permExX (nR := nR) (Q := Q) (KW := KW) (F := F) (CW := CW) codeP = permMat ρ := by
    rw [permExX, decGatex_eq codeP hinj]
    refine (WCirc.permMat_eq_ctrl_submatrix eRowX ρ (fun _ => decPermx ⟨codeP, hinj⟩)
      fun y => ?_).symm
    simp only [hρ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply]
    rfl
  have h1 : (permCX (nR := nR) (s := s) (CW := CW) (F := F) (Q := Q) codeP tp₁ tp₂).evalW G =
      permMat (lensPX.xorEquiv (G tp₂) * ρ * lensPX.xorEquiv (G tp₁)) := by
    simp only [permCX, WCirc.evalW, hEx, permMat_mul]
  rw [h1, portInX, withZero_basisEmb]
  refine basisEmb_conjTranspose_mul_permMat _ (fun x x' h => ?_) _ π fun x => ?_
  · simpa [pt₀] using h
  · simp only [Equiv.Perm.mul_apply]
    have hc : ∀ t t' : TgR L s κ, decFun ⟨codeP, hinj⟩ (t, codeP t') = (t', codeP t) :=
      fun t t' => decFun_code ⟨codeP, hinj⟩ t t'
    simp [BitLens.xorEquiv, BitLens.xorFun, lensPX, BitLens.lift, lensLRx, eRowX, hG₁, hG₂, hρ,
      pt₀, scr₀X, wc₀X, tgt₀, decPermx, decPermFunx, hc, word_add_self]

end ChildPerm

section Words

variable {T : Type*} [DecidableEq T] {L nR s K₁ KW Q B : ℕ} [NeZero Q] [NeZero B]
  {F κ CW : Type*} [Fintype F] [DecidableEq F] [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ]
  (P : PrepFamX KW Q B F)

/-- **The words of one stage from records**: the record words of the `PrepFamX` at the six
preparation lookups, the codes of the row permutation at the last two, and the child's words at
the other sites. -/
def stageWordRX (tg : Fin 8 → T) (a₀ : κ)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ))
    (π : Equiv.Perm (κ ⊕ Fin s)) (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2) (t : T)
    (y : SRegX L nR s K₁ KW Q F κ CW) : Fin (K₁ + KW) → ZMod 2 :=
  if t = tg 0 then wordX₁ P (codeCol a₀) (rcIn y.1.1 y.1.2.1.1.1) (lgC a₀) y.1.2.1.2.2.2.1
  else if t = tg 1 then wordX₂ P (decCol a₀) (rcIn y.1.1 y.1.2.1.1.1) y.1.2.1.2.2.1.1
  else if t = tg 2 then wordX₁ P (codeRow a₀) (rr y.1.2.1.1) id y.1.2.2.1.2.1
  else if t = tg 3 then wordX₂ P (decRow a₀) (rr y.1.2.1.1) y.1.2.2.1.1.1
  else if t = tg 4 then wordX₁ P (codeCol a₀) (rcOut y.1.1 y.1.2.1.1.1) (lgC a₀)
    y.1.2.1.2.2.2.1
  else if t = tg 5 then wordX₂ P (decCol a₀) (rcOut y.1.1 y.1.2.1.1.1) y.1.2.1.2.2.1.1
  else if t = tg 6 then Fin.append (codePerm (Equiv.sumCongr π (Equiv.refl (Fin L)) y.1.1)) 0
  else if t = tg 7 then
    Fin.append (codePerm ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm y.1.1)) 0
  else Gch y.1.2.1.1.1 t y.2

variable {tg : Fin 8 → T} (htg : Function.Injective tg) (a₀ : κ) (π : Equiv.Perm (κ ⊕ Fin s))
  (Gch : BGrid L nR → T → CW → Fin (K₁ + KW) → ZMod 2)
include htg

variable (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
  (rr : BGrid L nR × (Fin (L + 1) × κ) → Recs (TgR L s κ))

theorem stageWordRX_tg (k : Fin 8) :
    stageWordRX P tg a₀ rcIn rcOut rr π Gch (tg k) = fun y =>
      if k = 0 then wordX₁ P (codeCol a₀) (rcIn y.1.1 y.1.2.1.1.1) (lgC a₀) y.1.2.1.2.2.2.1
      else if k = 1 then wordX₂ P (decCol a₀) (rcIn y.1.1 y.1.2.1.1.1) y.1.2.1.2.2.1.1
      else if k = 2 then wordX₁ P (codeRow a₀) (rr y.1.2.1.1) id y.1.2.2.1.2.1
      else if k = 3 then wordX₂ P (decRow a₀) (rr y.1.2.1.1) y.1.2.2.1.1.1
      else if k = 4 then wordX₁ P (codeCol a₀) (rcOut y.1.1 y.1.2.1.1.1) (lgC a₀)
        y.1.2.1.2.2.2.1
      else if k = 5 then wordX₂ P (decCol a₀) (rcOut y.1.1 y.1.2.1.1.1) y.1.2.1.2.2.1.1
      else if k = 6 then Fin.append (codePerm (Equiv.sumCongr π (Equiv.refl (Fin L)) y.1.1)) 0
      else Fin.append (codePerm ((Equiv.sumCongr π (Equiv.refl (Fin L))).symm y.1.1)) 0 := by
  funext y
  simp only [stageWordRX, htg.eq_iff]
  fin_cases k <;> simp

theorem stageWordRX_child {t : T} (ht : t ∉ Set.range tg) :
    stageWordRX P tg a₀ rcIn rcOut rr π Gch t = fun y => Gch y.1.2.1.1.1 t y.2 := by
  funext y
  have : ∀ k, t ≠ tg k := fun k h => ht ⟨k, h.symm⟩
  simp only [stageWordRX, this, ite_false]

end Words

section Unitary

variable {T : Type*} {L nR s K₁ KW Q B : ℕ} [NeZero Q] {F κ CW CWr : Type*} [Fintype F]
  [DecidableEq F] [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW] (P : PrepFamX KW Q B F)

theorem gate₂_memX :
    gate₂ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := WcTX K₁ KW Q F) (Wr := ScrX K₁ KW Q F) ∈
      unitaryGroup _ ℂ := by
  refine regGate_mem_unitaryGroup _ fun _ => ?_
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem fourierMat_mem_unitaryGroup

theorem gate₄_memX :
    gate₄ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := WcTX K₁ KW Q F) (Wr := ScrX K₁ KW Q F) ∈
      unitaryGroup _ ℂ := regGate_mem_unitaryGroup _ fun _ => permMat_mem_unitaryGroup _

theorem gate₅_memX :
    gate₅ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := WcTX K₁ KW Q F) (Wr := ScrX K₁ KW Q F) ∈
      unitaryGroup _ ℂ := regGate_mem_unitaryGroup _ fun _ => fourierMat_mem_unitaryGroup

theorem gate₆_memX :
    gate₆ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := WcTX K₁ KW Q F) (Wr := ScrX K₁ KW Q F) ∈
      unitaryGroup _ ℂ := regGate_mem_unitaryGroup _ fun _ => permMat_mem_unitaryGroup _

theorem isUnitary_colPrepCX (codeC : TgC L κ → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (colPrepCX (nR := nR) (s := s) (CW := CW) P codeC t₁ t₂).IsUnitary :=
  ⟨liftR_mem_unitaryGroup gate₅_memX, WCirc.isUnitary_lift _ (stdPrepS_isUnitary _ _ _ _)⟩

theorem isUnitary_rowPrepCX (codeR : TgR L s κ → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (rowPrepCX (nR := nR) (CW := CW) P codeR t₁ t₂).IsUnitary :=
  WCirc.isUnitary_lift _ (stdPrepS_isUnitary _ _ _ _)

theorem isUnitary_unampInCX (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (tc₁ tc₂ tr₁ tr₂ : T) :
    (unampInCX (nR := nR) (s := s) (CW := CW) P codeC codeR tc₁ tc₂ tr₁ tr₂).IsUnitary :=
  ⟨isUnitary_colPrepCX P _ _ _, liftR_mem_unitaryGroup gate₂_memX,
    WCirc.isUnitary_adj (isUnitary_rowPrepCX P _ _ _), liftR_mem_unitaryGroup gate₄_memX,
    liftR_mem_unitaryGroup gate₅_memX⟩

theorem isUnitary_unampOutCX (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (tc₁ tc₂ tr₁ tr₂ : T) :
    (unampOutCX (nR := nR) (s := s) (CW := CW) P codeC codeR tc₁ tc₂ tr₁ tr₂).IsUnitary :=
  ⟨isUnitary_colPrepCX P _ _ _, liftR_mem_unitaryGroup gate₂_memX,
    WCirc.isUnitary_adj (isUnitary_rowPrepCX P _ _ _), liftR_mem_unitaryGroup gate₄_memX,
    liftR_mem_unitaryGroup gate₅_memX, liftR_mem_unitaryGroup gate₆_memX⟩

theorem portInX_isometry (f₀ : F) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) :
    (portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) f₀ a₀ idxEq cwr₀)ᴴ *
      portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) f₀ a₀ idxEq cwr₀ = 1 :=
  withZero_isometry (basisEmb_isometry (pt₀_injective _ _ _)) _

theorem portOutX_isometry (f₀ : F) (a₀ : κ) (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) :
    (portOutX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) f₀ a₀ idxEq cwr₀)ᴴ *
      portOutX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) f₀ a₀ idxEq cwr₀ = 1 :=
  withZero_isometry (basisEmb_isometry (pt₄_injective _ _ _)) _

theorem isUnitary_stageCX (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) (tg : Fin 8 → T) (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) {child : WCirc T (K₁ + KW) CW}
    (hch : child.IsUnitary) :
    (stageCX (nR := nR) (s := s) P codeC codeR codeP tg a₀ idxEq cwr₀ child).IsUnitary := by
  refine ⟨isUnitary_ampC (isUnitary_unampInCX P _ _ _ _ _ _) (portInX_isometry _ _ _ _)
      (portOutX_isometry _ _ _ _), ⟨permMat_mem_unitaryGroup _, WCirc.isUnitary_lift _ hch,
      permMat_mem_unitaryGroup _⟩, WCirc.isUnitary_adj (isUnitary_ampC
        (isUnitary_unampOutCX P _ _ _ _ _ _) (portInX_isometry _ _ _ _)
          (portOutX_isometry _ _ _ _)),
      trivial, WCirc.submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup fun _ =>
        decGatex_mem_unitaryGroup _) _, trivial⟩

end Unitary

section Bound

/-- **The triangle inequality in `ℓ²`.** -/
theorem sum_norm_sq_sub_le {ι : Type*} [Fintype ι] (f g h : ι → ℂ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hfg : ∑ i, ‖f i - g i‖ ^ 2 ≤ a ^ 2) (hgh : ∑ i, ‖g i - h i‖ ^ 2 ≤ b ^ 2) :
    ∑ i, ‖f i - h i‖ ^ 2 ≤ (a + b) ^ 2 := by
  have h1 : ∑ i, ‖f i - h i‖ ^ 2 ≤ ∑ i, (‖f i - g i‖ + ‖g i - h i‖) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have : ‖f i - h i‖ ≤ ‖f i - g i‖ + ‖g i - h i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  refine h1.trans ((sum_sq_add_le Finset.univ _ _ (fun i => norm_nonneg _)
    (fun i => norm_nonneg _)).trans ?_)
  have sa : Real.sqrt (∑ i, ‖f i - g i‖ ^ 2) ≤ a := by
    rw [Real.sqrt_le_left ha]; exact hfg
  have sb : Real.sqrt (∑ i, ‖g i - h i‖ ^ 2) ≤ b := by
    rw [Real.sqrt_le_left hb]; exact hgh
  have : 0 ≤ Real.sqrt (∑ i, ‖f i - g i‖ ^ 2) + Real.sqrt (∑ i, ‖g i - h i‖ ^ 2) := by positivity
  exact pow_le_pow_left₀ this (add_le_add sa sb) 2

variable {T : Type*} [DecidableEq T] {L nR s K₁ KW Q : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
  {K : Code 𝔽 s nR} [NeZero Q] {F : Type*} [Fintype F] [DecidableEq F]
  {κ CW CWr : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ] [Fintype CW]
  [DecidableEq CW] {B : ℕ} [NeZero B] (P : PrepFamX KW Q B F)

theorem colDzX_fph_clean (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ)
    (i : (κ ⊕ Fin s) ⊕ Fin L) (t : BGrid L nR × (Fin (L + 1) × κ)) (a₀ : κ) (f₀ : F) :
    (colDzX D i * fphX : Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F)
      ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F) ℂ) (t, wc₀X f₀) (tgt₀ a₀, wc₀X f₀) =
      bgridNorm L nR * D i t.1 (xClean f₀ (t.2, false)) (xClean f₀ ((0, a₀), false)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((t.1, ((0 : Fin (L + 1)), a₀)), wc₀X f₀)]
  · simp only [colDzX, fphX, Matrix.of_apply, tgt₀, fourierMat, chiB_zero_left, mul_one, and_self,
      ite_true]
    rw [mul_comm]; rfl
  · rintro ⟨⟨z, ma⟩, wc⟩ _ hu
    simp only [colDzX, fphX, Matrix.of_apply, tgt₀]
    by_cases h1 : t.1 = z
    · have : ¬ (ma = ((0 : Fin (L + 1)), a₀) ∧ wc = wc₀X f₀) := by
        rintro ⟨rfl, rfl⟩; exact hu (by rw [h1])
      simp [this]
    · simp [h1]
  · simp

/-- **The clean column of an approximate column preparation, from valid records**: the clean
entries are within `ε_U + ε_Φ` of the record amplitudes in square sum. -/
theorem colPrepX_clean_ampR {hKC : Fintype.card (TgC L κ) ≤ 2 ^ K₁} (a₀ : κ)
    {r : Recs ((Fin (L + 1) × κ) ⊕ Unit)} (hr : r.Valid Q B) (t₁ t₂ : T)
    (G : T → XReg (TgC L κ) K₁ KW Q F → Fin (K₁ + KW) → ZMod 2)
    (h₁ : ∀ t : Fin Q, G t₁ ((((0, a₀), false), (0, (0, 0))), (t, P.f₀)) =
      wordX₁ P (codeCol a₀) r (lgC a₀) t)
    (h₂ : ∀ l : (Fin (L + 1) × κ) ⊕ Unit,
      G t₂ ((((0, a₀), false), (codeCol a₀ (lgC a₀ l), (0, 0))), (0, P.f₀)) =
      wordX₂ P (decCol a₀) r (codeCol a₀ (lgC a₀ l))) :
    ∑ ma : Fin (L + 1) × κ, ‖(stdPrepS P (codeCol a₀) t₁ t₂).evalW G
        (xClean P.f₀ (ma, false)) (xClean P.f₀ ((0, a₀), false)) - recAmp Q B r (Sum.inl ma)‖ ^ 2 ≤
      (P.εU + P.εΦ) ^ 2 := by
  have hc := stdPrepS_cleanR P (codeCol a₀) (codeCol_injective a₀ hKC) (zcode_self _)
    t₁ t₂ hr (lgC_injective a₀) (decCol_codeCol a₀ hKC) G h₁ h₂
  set v : Matrix (XReg (TgC L κ) K₁ KW Q F) Unit ℂ :=
    (stdPrepS P (codeCol a₀) t₁ t₂).evalW G * ket (xClean P.f₀ (((0 : Fin (L + 1)), a₀), false)) -
    ∑ l, recAmp Q B r l • ket (xClean P.f₀ (lgC a₀ l)) with hv
  have hsum := sum_col_normSq_le v
  have hinj : Function.Injective (fun ma : Fin (L + 1) × κ => xClean (K₁ := K₁) (K₂ := KW)
      (Q := Q) P.f₀ (lgC (L := L) a₀ (Sum.inl ma))) :=
    (xClean_injective P.f₀).comp ((lgC_injective a₀).comp Sum.inl_injective)
  have hent : ∀ ma : Fin (L + 1) × κ, v (xClean P.f₀ (ma, false)) () =
      (stdPrepS P (codeCol a₀) t₁ t₂).evalW G (xClean P.f₀ (ma, false))
        (xClean P.f₀ (((0 : Fin (L + 1)), a₀), false)) - recAmp Q B r (Sum.inl ma) := by
    intro ma
    rw [hv, Matrix.sub_apply, mul_ket_apply']
    congr 1
    exact sum_smul_ket_apply (fun l => xClean P.f₀ (lgC a₀ l))
      ((xClean_injective P.f₀).comp (lgC_injective a₀)) _ (Sum.inl ma)
  have hsub : ∑ ma : Fin (L + 1) × κ, ‖v (xClean P.f₀ (ma, false)) ()‖ ^ 2 ≤
      ∑ p, ‖v p ()‖ ^ 2 := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
      (Finset.univ.map ⟨_, hinj⟩)) (fun p _ _ => sq_nonneg ‖v p ()‖)
    rw [Finset.sum_map] at this
    exact this
  simp only [hent] at hsub
  refine hsub.trans (hsum.trans ?_)
  have h0 : 0 ≤ ‖v‖ := norm_nonneg _
  exact pow_le_pow_left₀ h0 hc 2

/-- **The stage bound with approximate interval preparations**: for records within `η/8` of the
ideal column and row states, and a child within `α'` of the feedback blocks, the stage is within
`α' + 16(4^{-L} + η + 8(ε_U + ε_Φ))` of `π V` on its data port. The interval and phase errors of
the preparations add to `η/8` in every one of the four preparation budgets; the amplification
rounds (each using an encoder forward, reversed and forward) need no further estimate. -/
theorem stageCX_boundR [CharP 𝔽 2] (hK : K.Valid)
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
    ‖(portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) P.f₀ a₀ idxEq cwr₀)ᴴ *
        (stageCX (nR := nR) (s := s) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
          child).evalW (stageWordRX P tg a₀ rcIn rcOut rr π Gch) * portInX P.f₀ a₀ idxEq cwr₀ -
        permMat π * V‖ ≤ α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * (P.εU + P.εΦ))) := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = stageWordRX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW)
      (Q := Q) (CW := CW) P tg a₀ rcIn rcOut rr π Gch := ⟨_, rfl⟩
  rw [← hGdef]
  set cw₀ := childPort idxEq cwr₀ a₀ with hcw₀
  set f₀ := P.f₀ with hf₀
  set ε := P.εU + P.εΦ with hε
  have hε0 : 0 ≤ ε := add_nonneg P.εU_nonneg P.εΦ_nonneg
  set η' := η + 8 * ε with hη'
  have hη'0 : 0 ≤ η' := by positivity
  have hη'8 : η' / 8 = η / 8 + ε := by rw [hη']; ring
  -- the words of the preparations depend only on their own registers and the controls
  set DcIn : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ := fun i z =>
    (stdPrepS P (codeCol a₀) (tg 0) (tg 1)).evalW
      (fun t p => G t (eColX.symm ((i, (z, ((scr₀X f₀, false), cw₀))), p))) with hDcIn
  set DcOut : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
      Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ := fun i z =>
    (stdPrepS P (codeCol a₀) (tg 4) (tg 5)).evalW
      (fun t p => G t (eColX.symm ((i, (z, ((scr₀X f₀, false), cw₀))), p))) with hDcOut
  set Dr : BGrid L nR × (Fin (L + 1) × κ) →
      Matrix (XReg (TgR L s κ) K₁ KW Q F) (XReg (TgR L s κ) K₁ KW Q F) ℂ := fun t =>
    (stdPrepS P (codeRow a₀) (tg 2) (tg 3)).evalW
      (fun t' p => G t' (eRowX.symm (((t, wc₀X f₀), (false, cw₀)), p))) with hDr
  have hDin : ∀ σ : ExtCX L nR s K₁ KW Q F κ CW, (stdPrepS P (codeCol a₀) (tg 0) (tg 1)).evalW
      (fun t p => G t (eColX.symm (σ, p))) = DcIn σ.1 σ.2.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepS_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRX_tg P htg] <;> rfl
  have hDout : ∀ σ : ExtCX L nR s K₁ KW Q F κ CW, (stdPrepS P (codeCol a₀) (tg 4) (tg 5)).evalW
      (fun t p => G t (eColX.symm (σ, p))) = DcOut σ.1 σ.2.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepS_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRX_tg P htg] <;> rfl
  have hDrσ : ∀ σ : ExtRX L nR K₁ KW Q F κ CW, (stdPrepS P (codeRow a₀) (tg 2) (tg 3)).evalW
      (fun t p => G t (eRowX.symm (σ, p))) = Dr σ.1.1 := by
    intro σ
    refine WCirc.evalW_congr (stdPrepS_tagsIn _ _ _ _) fun t ht => ?_
    funext p
    rcases ht with rfl | rfl <;> simp only [hGdef, stageWordRX_tg P htg] <;> rfl
  -- the clean columns of the column preparations, within `ε` of the record amplitudes
  have hcolIn : ∀ (x : κ ⊕ Fin s) (z : BGrid L nR), ∑ ma : Fin (L + 1) × κ,
      ‖DcIn (Sum.inl x) z (xClean f₀ (ma, false)) (xClean f₀ ((0, a₀), false)) -
        recAmp Q B (rcIn (Sum.inl x) z) (Sum.inl ma)‖ ^ 2 ≤ ε ^ 2 := by
    intro x z
    refine colPrepX_clean_ampR P (hKC := hKC) a₀ (hvIn x z) _ _ _ ?_ ?_
    · intro t; simp only [hGdef, stageWordRX_tg P htg]; rfl
    · intro l; simp only [hGdef, stageWordRX_tg P htg]; rfl
  have hcolOut : ∀ (x : κ ⊕ Fin s) (z : BGrid L nR), ∑ ma : Fin (L + 1) × κ,
      ‖DcOut (Sum.inl x) z (xClean f₀ (ma, false)) (xClean f₀ ((0, a₀), false)) -
        recAmp Q B (rcOut (Sum.inl x) z) (Sum.inl ma)‖ ^ 2 ≤ ε ^ 2 := by
    intro x z
    refine colPrepX_clean_ampR P (hKC := hKC) a₀ (hvOut x z) _ _ _ ?_ ?_
    · intro t; simp only [hGdef, stageWordRX_tg P htg]; rfl
    · intro l; simp only [hGdef, stageWordRX_tg P htg]; rfl
  -- the clean columns of the row preparation
  have hrow : ∀ t : BGrid L nR × (Fin (L + 1) × κ), ∑ y : TgR L s κ,
      ‖Dr t (xClean f₀ y) (xClean f₀ (ix₀ a₀)) - recAmp Q B (rr t) y‖ ^ 2 ≤ ε ^ 2 := by
    intro t
    have hc := stdPrepS_cleanR P (codeRow a₀) (codeRow_injective a₀ hKR)
      (zcode_self _) (tg 2) (tg 3) (hvR t) (lg := id) Function.injective_id
      (dec := decRow a₀) (fun x => decRow_codeRow a₀ hKR x)
      (fun t' p => G t' (eRowX.symm (((t, wc₀X f₀), (false, cw₀)), p))) ?_ ?_
    · set v := Dr t * ket (xClean f₀ (ix₀ a₀)) -
        ∑ l, recAmp Q B (rr t) l • ket (xClean f₀ (id l)) with hv
      have hcv : ‖v‖ ≤ ε := hc
      have hent : ∀ y : TgR L s κ, v (xClean f₀ y) () =
          Dr t (xClean f₀ y) (xClean f₀ (ix₀ a₀)) - recAmp Q B (rr t) y := by
        intro y
        rw [hv, Matrix.sub_apply, mul_ket_apply']
        congr 1
        exact sum_smul_ket_apply (fun l => xClean f₀ (id l)) (xClean_injective f₀) _ y
      have hsub : ∑ y : TgR L s κ, ‖v (xClean f₀ y) ()‖ ^ 2 ≤ ∑ p, ‖v p ()‖ ^ 2 := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
          (Finset.univ.map ⟨_, xClean_injective (K₁ := K₁) (K₂ := KW) (Q := Q) f₀⟩))
          (fun p _ _ => sq_nonneg ‖v p ()‖)
        rw [Finset.sum_map] at this
        exact this
      simp only [hent] at hsub
      exact hsub.trans ((sum_col_normSq_le v).trans (pow_le_pow_left₀ (norm_nonneg _) hcv 2))
    · intro t'; simp only [hGdef, stageWordRX_tg P htg]; rfl
    · intro l; simp only [hGdef, stageWordRX_tg P htg]; rfl
  -- the encoder budgets
  have hbound_col : ∀ (W : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)
      (rc : (κ ⊕ Fin s) ⊕ Fin L → BGrid L nR → Recs ((Fin (L + 1) × κ) ⊕ Unit))
      (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
        Matrix (XReg (TgC L κ) K₁ KW Q F) (XReg (TgC L κ) K₁ KW Q F) ℂ),
      (∀ x z, ∑ ma : Fin (L + 1) × κ, ‖recAmp Q B (rc (Sum.inl x) z) (Sum.inl ma) -
        colVec K W x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2) →
      (∀ (x : κ ⊕ Fin s) (z : BGrid L nR), ∑ ma : Fin (L + 1) × κ,
        ‖D (Sum.inl x) z (xClean f₀ (ma, false)) (xClean f₀ ((0, a₀), false)) -
          recAmp Q B (rc (Sum.inl x) z) (Sum.inl ma)‖ ^ 2 ≤ ε ^ 2) →
      ∀ x, ∑ t, ‖(colDzX D (Sum.inl x) * fphX :
        Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F)
        ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F) ℂ) (t, wc₀X f₀) (tgt₀ a₀, wc₀X f₀) -
        prepCol (L := L) (nR := nR) K W x t‖ ^ 2 ≤ (η' / 8) ^ 2 := by
    intro W rc D hacc hcl x
    have e : ∀ t : BGrid L nR × (Fin (L + 1) × κ),
        (colDzX D (Sum.inl x) * fphX : Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F)
          ((BGrid L nR × (Fin (L + 1) × κ)) × WcTX K₁ KW Q F) ℂ) (t, wc₀X f₀) (tgt₀ a₀, wc₀X f₀) -
          prepCol K W x t =
          bgridNorm L nR * (D (Sum.inl x) t.1 (xClean f₀ (t.2, false))
            (xClean f₀ ((0, a₀), false)) - colVec K W x t.1 (Sum.inl t.2)) := by
      intro t
      rw [colDzX_fph_clean, mul_sub]
      rfl
    simp only [e]
    refine sum_gridNorm_sq_le (f := fun z ma => D (Sum.inl x) z (xClean f₀ (ma, false))
      (xClean f₀ ((0, a₀), false)) - colVec K W x z (Sum.inl ma)) fun z => ?_
    rw [hη'8, add_comm (η / 8)]
    exact sum_norm_sq_sub_le _ (fun ma => recAmp Q B (rc (Sum.inl x) z) (Sum.inl ma)) _ hε0
      (by positivity) (hcl x z) (hacc x z)
  have hbin := hbound_col V rcIn DcIn haIn hcolIn
  have hbout := hbound_col Vᴴ rcOut DcOut haOut hcolOut
  have hψ : ∀ t, ∑ y, ‖(fun t => (Dr t).submatrix assocRX assocRX) t (y, scr₀X f₀)
      (ix₀ a₀, scr₀X f₀) - rowAmp (s := s) K t.1 t.2.1 t.2.2 y‖ ^ 2 ≤ (η' / 8) ^ 2 := by
    intro t
    have e : ∀ y, (fun t => (Dr t).submatrix assocRX assocRX) t (y, scr₀X f₀) (ix₀ a₀, scr₀X f₀) =
        Dr t (xClean f₀ y) (xClean f₀ (ix₀ a₀)) := fun y => rfl
    simp only [e]
    rw [hη'8, add_comm (η / 8)]
    exact sum_norm_sq_sub_le _ (fun y => recAmp Q B (rr t) y) _ hε0 (by positivity) (hrow t)
      (haR t)
  have hR : ∀ t, (fun t => (Dr t).submatrix assocRX assocRX) t ∈ unitaryGroup _ ℂ := fun t =>
    WCirc.submatrix_equiv_mem_unitaryGroup
      (WCirc.evalW_mem_unitaryGroup _ (stdPrepS_isUnitary _ _ _ _)) assocRX
  have hin := encoder_registers (tgt₀ a₀) (wc₀X f₀) (scr₀X f₀) (ix₀ a₀)
    (fun i => colDzX DcIn i * fphX)
    (fun t => (Dr t).submatrix assocRX assocRX) hK hV hD hη'0 hR hbin hψ
  have hout := encoder_registers_out (tgt₀ a₀) (wc₀X f₀) (scr₀X f₀) (ix₀ a₀)
    (fun i => colDzX DcOut i * fphX)
    (fun t => (Dr t).submatrix assocRX assocRX) hK hV hD hη'0 hR hbout hψ
  rw [← liftR_compress (S := CW) _ _ _ cw₀] at hin hout
  -- the semantics of the circuit
  have hUin_eq := evalW_unampInCX P G (codeCol a₀) (codeRow a₀) (tg 0) (tg 1) (tg 2) (tg 3) DcIn
    hDin Dr hDrσ
  have hUout_eq := evalW_unampOutCX P G (codeCol a₀) (codeRow a₀) (tg 4) (tg 5) (tg 2) (tg 3)
    DcOut hDout Dr hDrσ
  have hUin := WCirc.evalW_mem_unitaryGroup G (isUnitary_unampInCX (CW := CW) P (codeCol a₀)
    (codeRow a₀) (tg 0) (tg 1) (tg 2) (tg 3))
  have hUout := WCirc.evalW_mem_unitaryGroup G (isUnitary_unampOutCX (CW := CW) P (codeCol a₀)
    (codeRow a₀) (tg 4) (tg 5) (tg 2) (tg 3))
  rw [hUin_eq] at hUin
  rw [hUout_eq] at hUout
  have hCu : (childCX (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) (F := F) idxEq
      child).IsUnitary :=
    ⟨permMat_mem_unitaryGroup _, WCirc.isUnitary_lift _ hchU, permMat_mem_unitaryGroup _⟩
  have hC := norm_le_one_of_mem_unitaryGroup (WCirc.evalW_mem_unitaryGroup G hCu)
  have hchild := childCX_block f₀ G idxEq cwr₀ a₀ child Gch fun e =>
    WCirc.evalW_congr hchT fun t ht => by
      funext y'; simp only [hGdef, stageWordRX_child P htg a₀ π Gch rcIn rcOut rr ht]
  have hmain := stage_bound_coherent K.coord K.α hV hD hL1 (portInX_isometry f₀ a₀ idxEq cwr₀)
    (portOutX_isometry f₀ a₀ idxEq cwr₀) hUin hUout hC hα' hin hout hchild hch
  have hinjP : Function.Injective (codePerm (L := L) (s := s) (κ := κ) (K₁ := K₁)) :=
    codePerm_injective hKR
  have hperm := permCX_data f₀ G codePerm hinjP (tg 6) (tg 7) π a₀ idxEq cwr₀
    (fun y => by simp only [hGdef, stageWordRX_tg P htg]; rfl)
    (fun y => by simp only [hGdef, stageWordRX_tg P htg]; rfl)
  have hsem : (stageCX (nR := nR) (s := s) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
      child).evalW G = (permCX codePerm (tg 6) (tg 7)).evalW G *
        (oaaRound (liftR (gate₆ * (gate₅ * gate₄ *
          gate₃ (fun t => (Dr t).submatrix assocRX assocRX) *
          gate₂ * gate₁ fun i => colDzX DcOut i * fphX))) (portInX f₀ a₀ idxEq cwr₀)
            (portOutX f₀ a₀ idxEq cwr₀))ᴴ *
        (childCX idxEq child).evalW G *
        oaaRound (liftR (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocRX assocRX) *
          gate₂ * gate₁ fun i => colDzX DcIn i * fphX)) (portInX f₀ a₀ idxEq cwr₀)
            (portOutX f₀ a₀ idxEq cwr₀) := by
    simp only [stageCX, WCirc.evalW, WCirc.evalW_adj]
    rw [evalW_ampC, evalW_ampC, hUin_eq, hUout_eq]
  rw [hsem]
  have e : (portInX f₀ a₀ idxEq cwr₀)ᴴ * ((permCX codePerm (tg 6) (tg 7)).evalW G *
        (oaaRound (liftR (gate₆ * (gate₅ * gate₄ *
          gate₃ (fun t => (Dr t).submatrix assocRX assocRX) *
          gate₂ * gate₁ fun i => colDzX DcOut i * fphX))) (portInX f₀ a₀ idxEq cwr₀)
            (portOutX f₀ a₀ idxEq cwr₀))ᴴ *
        (childCX idxEq child).evalW G *
        oaaRound (liftR (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocRX assocRX) *
          gate₂ * gate₁ fun i => colDzX DcIn i * fphX)) (portInX f₀ a₀ idxEq cwr₀)
            (portOutX f₀ a₀ idxEq cwr₀)) * portInX f₀ a₀ idxEq cwr₀ - permMat π * V =
      permMat π * ((portInX f₀ a₀ idxEq cwr₀)ᴴ * ((oaaRound (liftR (gate₆ * (gate₅ * gate₄ *
          gate₃ (fun t => (Dr t).submatrix assocRX assocRX) * gate₂ *
            gate₁ fun i => colDzX DcOut i * fphX)))
          (portInX f₀ a₀ idxEq cwr₀) (portOutX f₀ a₀ idxEq cwr₀))ᴴ *
          (childCX idxEq child).evalW G *
        oaaRound (liftR (gate₅ * gate₄ * gate₃ (fun t => (Dr t).submatrix assocRX assocRX) *
          gate₂ * gate₁ fun i => colDzX DcIn i * fphX)) (portInX f₀ a₀ idxEq cwr₀)
            (portOutX f₀ a₀ idxEq cwr₀)) * portInX f₀ a₀ idxEq cwr₀ - V) := by
    rw [Matrix.mul_sub]
    simp only [← Matrix.mul_assoc]
    rw [hperm]
  rw [e]
  exact norm_mul_le_of_norm_le_one (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup π))
    hmain

/-- **The reversed stage**: the adjoint circuit has the same bound against `(π V)†` on the data
port. Every lookup is its own inverse, so the reversed stage makes the same `26` local queries. -/
theorem stageCX_boundR_adj [CharP 𝔽 2] (hK : K.Valid)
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
    ‖(portInX (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := KW) (Q := Q) P.f₀ a₀ idxEq cwr₀)ᴴ *
        (stageCX (nR := nR) (s := s) P (codeCol a₀) (codeRow a₀) codePerm tg a₀ idxEq cwr₀
          child).adj.evalW (stageWordRX P tg a₀ rcIn rcOut rr π Gch) * portInX P.f₀ a₀ idxEq cwr₀ -
        (permMat π * V)ᴴ‖ ≤ α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * (P.εU + P.εΦ))) := by
  have h := stageCX_boundR P hK hL1 hV hD hη hKC hKR hvIn hvOut hvR haIn haOut haR htg a₀ idxEq
    cwr₀ hchU hchT Gch hα' hch π
  have e : ∀ (A : Matrix (SRegX L nR s K₁ KW Q F κ CW) (κ ⊕ Fin s) ℂ)
      (M : Matrix (SRegX L nR s K₁ KW Q F κ CW) (SRegX L nR s K₁ KW Q F κ CW) ℂ)
      (W : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ), Aᴴ * Mᴴ * A - Wᴴ = (Aᴴ * M * A - W)ᴴ := by
    intro A M W
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [WCirc.evalW_adj, e, norm_conjTranspose']
  exact h

theorem queries_stageCX_adj (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR codeP : TgR L s κ → Fin K₁ → ZMod 2) (tg : Fin 8 → T) (a₀ : κ)
    (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (cwr₀ : CWr) (child : WCirc T (K₁ + KW) CW)
    [Fintype CWr] [DecidableEq CWr] :
    (stageCX (nR := nR) (s := s) P codeC codeR codeP tg a₀ idxEq cwr₀ child).adj.queries =
      child.queries + 26 := by
  rw [WCirc.queries_adj, queries_stageCX]

end Bound

end Bin

end Refined

end LinearQuerySynthesis
