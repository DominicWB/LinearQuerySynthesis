/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinStageData
import LinearQuerySynthesis.StageWireF

/-!
# One stage with flagged interval preparations on the binary grid: registers and encoders

The port of the grid-specific parts of `LinearQuerySynthesis.StageWireF` to the binary grid: the
stage registers `SRegF = EncReg × CW` with the phase register `BGrid L nR`, the sub-register
equivalences `eColF`, `eRowF`, `toPCF`, the gates `fphF`, `colDzF` (`lifted_col_eqF`,
`lifted_row_eqF`, `gate₅_eq_regGateF`) and the circuits `colPrepCF`, `rowPrepCF`, `encGF`,
`unampInCF`, `unampOutCF` with their query counts. The scratch types `ScrF`, `WcTF`, the row
association `assocRF` and the amplification round `ampC` are those of the original modules.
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

section Types
/-- The registers of a stage: the encoder registers, then the child's register. -/
abbrev SRegF (L nR s K₁ KW Q : ℕ) (κ CW : Type*) :=
  EncReg L nR s κ (WcTF K₁ KW Q) (ScrF K₁ KW Q) × CW

abbrev ExtCF (L nR s K₁ KW Q : ℕ) (κ CW : Type*) :=
  ((κ ⊕ Fin s) ⊕ Fin L) × (BGrid L nR × ((ScrF K₁ KW Q × Bool) × CW))
abbrev ExtRF (L nR K₁ KW Q : ℕ) (κ CW : Type*) :=
  ((BGrid L nR × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) × (Bool × CW)

variable {L nR s K₁ KW Q : ℕ} {κ CW : Type*}

instance instFintypeExtCF [Fintype κ] [Fintype CW] :
    Fintype (ExtCF L nR s K₁ KW Q κ CW) :=
  inferInstanceAs (Fintype (((κ ⊕ Fin s) ⊕ Fin L) × (BGrid L nR × ((ScrF K₁ KW Q × Bool) × CW))))

instance instDecidableEqExtCF [DecidableEq κ] [DecidableEq CW] :
    DecidableEq (ExtCF L nR s K₁ KW Q κ CW) :=
  inferInstanceAs (DecidableEq
    (((κ ⊕ Fin s) ⊕ Fin L) × (BGrid L nR × ((ScrF K₁ KW Q × Bool) × CW))))

instance instFintypeExtRF [Fintype κ] [Fintype CW] :
    Fintype (ExtRF L nR K₁ KW Q κ CW) :=
  inferInstanceAs (Fintype (((BGrid L nR × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) × (Bool × CW)))

instance instDecidableEqExtRF [DecidableEq κ] [DecidableEq CW] :
    DecidableEq (ExtRF L nR K₁ KW Q κ CW) :=
  inferInstanceAs (DecidableEq (((BGrid L nR × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) × (Bool × CW)))

/-- The column preparation's sub-register. -/
def eColF : SRegF L nR s K₁ KW Q κ CW ≃ ExtCF L nR s K₁ KW Q κ CW × GReg (TgC L κ) K₁ KW Q where
  toFun y := ((y.1.1, (y.1.2.1.1.1, (y.1.2.2, y.2))),
    (((y.1.2.1.1.2, y.1.2.1.2.1), y.1.2.1.2.2.1), y.1.2.1.2.2.2))
  invFun p := ((p.1.1, (((p.1.2.1, p.2.1.1.1), (p.2.1.1.2, (p.2.1.2, p.2.2))), p.1.2.2.1)),
    p.1.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The row preparation's sub-register. -/
def eRowF : SRegF L nR s K₁ KW Q κ CW ≃ ExtRF L nR K₁ KW Q κ CW × GReg (TgR L s κ) K₁ KW Q where
  toFun y := ((y.1.2.1, (y.1.2.2.2, y.2)), ((y.1.1, y.1.2.2.1.1), y.1.2.2.1.2))
  invFun p := ((p.2.1.1, (p.1.1, ((p.2.1.2, p.2.2), p.1.2.1))), p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The column work as the scratch of a preparation on the degree, index and flag. -/
def toPCF (p : (BGrid L nR × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) : GReg (TgC L κ) K₁ KW Q :=
  (((p.1.2, p.2.1), p.2.2.1), p.2.2.2)

end Types

section Gates

variable {L nR s K₁ KW Q : ℕ} {F : Type*} [Field F] [DecidableEq F] [NeZero Q] {κ CW : Type*} [Fintype κ] [DecidableEq κ]
  [Fintype CW] [DecidableEq CW]

/-- The phase Fourier transform on the column registers. -/
noncomputable def fphF : Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × WcTF K₁ KW Q)
    ((BGrid L nR × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) ℂ :=
  Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2 = q.2 then fourierMat (L := L) (nR := nR) p.1.1 q.1.1
    else 0

/-- A preparation on the degree, index and flag, controlled by the phase. -/
noncomputable def colDzF (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
    Matrix (GReg (TgC L κ) K₁ KW Q) (GReg (TgC L κ) K₁ KW Q) ℂ) (i : (κ ⊕ Fin s) ⊕ Fin L) :
    Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × WcTF K₁ KW Q)
      ((BGrid L nR × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then D i p.1.1 (toPCF p) (toPCF q) else 0

omit [NeZero Q] in
theorem gate₅_eq_regGateF :
    gate₅ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := WcTF K₁ KW Q) (Wr := ScrF K₁ KW Q) =
      regGate (Equiv.refl _) fun _ => fphF := by
  ext y y'
  simp only [gate₅, regGate_apply, eqPh, Equiv.coe_fn_mk, Equiv.refl_apply, fphF, Matrix.of_apply]
  by_cases h1 : y.2.1.1.2 = y'.2.1.1.2 <;> by_cases h2 : y.2.1.2 = y'.2.1.2 <;>
    by_cases h3 : y.1 = y'.1 <;> by_cases h4 : y.2.2 = y'.2.2 <;> simp [h1, h2, h3, h4]

omit [NeZero Q] [Fintype CW] in
/-- The lifted column preparation has the form of `gate₁`. -/
theorem lifted_col_eqF (D : ((κ ⊕ Fin s) ⊕ Fin L) → BGrid L nR →
    Matrix (GReg (TgC L κ) K₁ KW Q) (GReg (TgC L κ) K₁ KW Q) ℂ) :
    (ctrl fun σ : ExtCF L nR s K₁ KW Q κ CW => D σ.1 σ.2.1).submatrix eColF eColF =
      liftR (regGate (Equiv.refl _) (colDzF D)) := by
  ext ⟨⟨i, ⟨⟨z, ma⟩, wc⟩, wr⟩, cw⟩ ⟨⟨i', ⟨⟨z', ma'⟩, wc'⟩, wr'⟩, cw'⟩
  simp only [Matrix.submatrix_apply, ctrl_apply, eColF, Equiv.coe_fn_mk, liftR, Matrix.of_apply,
    regGate_apply, Equiv.refl_apply, colDzF, toPCF]
  by_cases h1 : i = i' <;> by_cases h2 : z = z' <;> by_cases h3 : wr = wr' <;>
    by_cases h4 : cw = cw' <;> simp [h1, h2, h3, h4]

omit [NeZero Q] [Fintype CW] in
/-- The lifted row preparation has the form of `gate₃`. -/
theorem lifted_row_eqF (R : BGrid L nR × (Fin (L + 1) × κ) →
    Matrix (GReg (TgR L s κ) K₁ KW Q) (GReg (TgR L s κ) K₁ KW Q) ℂ) :
    (ctrl fun σ : ExtRF L nR K₁ KW Q κ CW => R σ.1.1).submatrix eRowF eRowF =
      liftR (regGate eqRow fun t => (R t).submatrix assocRF assocRF) := by
  ext ⟨⟨i, ⟨t, wc⟩, wr, df⟩, cw⟩ ⟨⟨i', ⟨t', wc'⟩, wr', df'⟩, cw'⟩
  simp only [Matrix.submatrix_apply, ctrl_apply, eRowF, Equiv.coe_fn_mk, liftR, Matrix.of_apply,
    regGate_apply, eqRow, assocRF]
  by_cases h1 : t = t' <;> by_cases h2 : wc = wc' <;> by_cases h3 : df = df' <;>
    by_cases h4 : cw = cw' <;> simp [h1, h2, h3, h4]

end Gates

section Circuits

variable {T : Type*} {L nR s K₁ KW Q B : ℕ} {F : Type*} [Field F] [DecidableEq F] [NeZero Q] {κ CW : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW]

/-- The column preparation: uniform phase, then the flagged interval preparation of the degree,
index and flag (controlled, through its words, by the original index and the phase). -/
noncomputable def colPrepCF (F : PrepFam KW Q B) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (t₁ t₂ : T) : WCirc T (K₁ + KW) (SRegF L nR s K₁ KW Q κ CW) :=
  .seq (.gate (liftR (gate₅ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := WcTF K₁ KW Q)
      (Wr := ScrF K₁ KW Q))))
    (.lift eColF (stdPrepF F codeC t₁ t₂))

/-- The row preparation (its adjoint erases the index register). -/
noncomputable def rowPrepCF (F : PrepFam KW Q B) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    (t₁ t₂ : T) : WCirc T (K₁ + KW) (SRegF L nR s K₁ KW Q κ CW) :=
  .lift eRowF (stdPrepF F codeR t₁ t₂)

/-- A fixed gate of the encoder registers, with the identity on the child register. -/
noncomputable def encGF (G : Matrix (EncReg L nR s κ (WcTF K₁ KW Q) (ScrF K₁ KW Q))
    (EncReg L nR s κ (WcTF K₁ KW Q) (ScrF K₁ KW Q)) ℂ) :
    WCirc T (K₁ + KW) (SRegF L nR s K₁ KW Q κ CW) :=
  .gate (liftR G)

/-- The unamplified input encoder, flagged. -/
noncomputable def unampInCF (F : PrepFam KW Q B) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (tc₁ tc₂ tr₁ tr₂ : T) :
    WCirc T (K₁ + KW) (SRegF L nR s K₁ KW Q κ CW) :=
  .seq (colPrepCF F codeC tc₁ tc₂) (.seq (encGF gate₂) (.seq (rowPrepCF F codeR tr₁ tr₂).adj
    (.seq (encGF gate₄) (encGF gate₅))))

/-- The unamplified output encoder (for `V†`, then `z ↦ -z`), flagged. -/
noncomputable def unampOutCF (F : PrepFam KW Q B) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (tc₁ tc₂ tr₁ tr₂ : T) :
    WCirc T (K₁ + KW) (SRegF L nR s K₁ KW Q κ CW) :=
  .seq (colPrepCF F codeC tc₁ tc₂) (.seq (encGF gate₂) (.seq (rowPrepCF F codeR tr₁ tr₂).adj
    (.seq (encGF gate₄) (.seq (encGF gate₅) (encGF gate₆)))))

theorem queries_colPrepCF (F : PrepFam KW Q B) (codeC : TgC L κ → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (colPrepCF (nR := nR) (s := s) (CW := CW) F codeC t₁ t₂).queries = 2 := by
  simp [colPrepCF, stdPrepF_queries]

theorem queries_rowPrepCF (F : PrepFam KW Q B) (codeR : TgR L s κ → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (rowPrepCF (nR := nR) (CW := CW) F codeR t₁ t₂).queries = 2 := by
  simp [rowPrepCF, stdPrepF_queries]

end Circuits

end Bin

end Refined

end LinearQuerySynthesis
