/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.StageWire
import LinearQuerySynthesis.PrepF

/-!
# One stage with flagged interval preparations: registers and the encoder circuits

The registers and encoder circuits of `StageWire.lean`, with the scratch of every interval
preparation extended by a flag qubit next to the offset (`ScrF`), and the preparations
`stdPrepF` of `PrepF.lean` (gate-level interval unitaries on complete record words, exact first
columns) in place of `stdPrep`. The record words have `KW` bits (for complete records: the record
part and the gate fields).

* `ScrF`, `WcTF`, `SRegF`, `ExtCF`, `ExtRF`, `eColF`, `eRowF`, `assocRF`, `toPCF`;
* `fphF`, `colDzF`, `lifted_col_eqF`, `lifted_row_eqF`, `gate₅_eq_regGateF`;
* the circuits `colPrepCF`, `rowPrepCF`, `encGF`, `unampInCF`, `unampOutCF` and their query
  counts (the amplification round `ampC` of `StageWire.lean` is generic).
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

section Types

/-- The scratch of one flagged interval preparation: label, record and padding words, the offset
and the flag. -/
abbrev ScrF (K₁ KW Q : ℕ) :=
  ((Fin K₁ → ZMod 2) × ((Fin KW → ZMod 2) × (Fin K₁ → ZMod 2))) × (Fin Q × Bool)

/-- The column work: failure flag and scratch. -/
abbrev WcTF (K₁ KW Q : ℕ) := Bool × ScrF K₁ KW Q

/-- The registers of a stage: the encoder registers, then the child's register. -/
abbrev SRegF (M L s K₁ KW Q : ℕ) (κ CW : Type*) :=
  EncReg M L s κ (WcTF K₁ KW Q) (ScrF K₁ KW Q) × CW

abbrev ExtCF (M L s K₁ KW Q : ℕ) (κ CW : Type*) :=
  ((κ ⊕ Fin s) ⊕ Fin L) × (Grid M L × ((ScrF K₁ KW Q × Bool) × CW))
abbrev ExtRF (M L K₁ KW Q : ℕ) (κ CW : Type*) :=
  ((Grid M L × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) × (Bool × CW)

variable {M L s K₁ KW Q : ℕ} {κ CW : Type*}

instance instFintypeExtCF [NeZero M] [Fintype κ] [Fintype CW] :
    Fintype (ExtCF M L s K₁ KW Q κ CW) :=
  inferInstanceAs (Fintype (((κ ⊕ Fin s) ⊕ Fin L) × (Grid M L × ((ScrF K₁ KW Q × Bool) × CW))))

instance instDecidableEqExtCF [DecidableEq κ] [DecidableEq CW] :
    DecidableEq (ExtCF M L s K₁ KW Q κ CW) :=
  inferInstanceAs (DecidableEq
    (((κ ⊕ Fin s) ⊕ Fin L) × (Grid M L × ((ScrF K₁ KW Q × Bool) × CW))))

instance instFintypeExtRF [NeZero M] [Fintype κ] [Fintype CW] :
    Fintype (ExtRF M L K₁ KW Q κ CW) :=
  inferInstanceAs (Fintype (((Grid M L × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) × (Bool × CW)))

instance instDecidableEqExtRF [DecidableEq κ] [DecidableEq CW] :
    DecidableEq (ExtRF M L K₁ KW Q κ CW) :=
  inferInstanceAs (DecidableEq (((Grid M L × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) × (Bool × CW)))

/-- The column preparation's sub-register. -/
def eColF : SRegF M L s K₁ KW Q κ CW ≃ ExtCF M L s K₁ KW Q κ CW × GReg (TgC L κ) K₁ KW Q where
  toFun y := ((y.1.1, (y.1.2.1.1.1, (y.1.2.2, y.2))),
    (((y.1.2.1.1.2, y.1.2.1.2.1), y.1.2.1.2.2.1), y.1.2.1.2.2.2))
  invFun p := ((p.1.1, (((p.1.2.1, p.2.1.1.1), (p.2.1.1.2, (p.2.1.2, p.2.2))), p.1.2.2.1)),
    p.1.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The row preparation's sub-register. -/
def eRowF : SRegF M L s K₁ KW Q κ CW ≃ ExtRF M L K₁ KW Q κ CW × GReg (TgR L s κ) K₁ KW Q where
  toFun y := ((y.1.2.1, (y.1.2.2.2, y.2)), ((y.1.1, y.1.2.2.1.1), y.1.2.2.1.2))
  invFun p := ((p.2.1.1, (p.1.1, ((p.2.1.2, p.2.2), p.1.2.1))), p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The row work as the scratch of a preparation on the index register. -/
def assocRF : TgR L s κ × ScrF K₁ KW Q ≃ GReg (TgR L s κ) K₁ KW Q where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun p := (p.1.1, (p.1.2, p.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The column work as the scratch of a preparation on the degree, index and flag. -/
def toPCF (p : (Grid M L × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) : GReg (TgC L κ) K₁ KW Q :=
  (((p.1.2, p.2.1), p.2.2.1), p.2.2.2)

end Types

section Gates

variable {M L s K₁ KW Q : ℕ} [NeZero M] [NeZero Q] {κ CW : Type*} [Fintype κ] [DecidableEq κ]
  [Fintype CW] [DecidableEq CW]

/-- The phase Fourier transform on the column registers. -/
noncomputable def fphF : Matrix ((Grid M L × (Fin (L + 1) × κ)) × WcTF K₁ KW Q)
    ((Grid M L × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) ℂ :=
  Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2 = q.2 then fourierMat (M := M) (L := L) p.1.1 q.1.1
    else 0

/-- A preparation on the degree, index and flag, controlled by the phase. -/
noncomputable def colDzF (D : ((κ ⊕ Fin s) ⊕ Fin L) → Grid M L →
    Matrix (GReg (TgC L κ) K₁ KW Q) (GReg (TgC L κ) K₁ KW Q) ℂ) (i : (κ ⊕ Fin s) ⊕ Fin L) :
    Matrix ((Grid M L × (Fin (L + 1) × κ)) × WcTF K₁ KW Q)
      ((Grid M L × (Fin (L + 1) × κ)) × WcTF K₁ KW Q) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then D i p.1.1 (toPCF p) (toPCF q) else 0

omit [NeZero Q] in
theorem gate₅_eq_regGateF :
    gate₅ (M := M) (L := L) (s := s) (κ := κ) (Wc := WcTF K₁ KW Q) (Wr := ScrF K₁ KW Q) =
      regGate (Equiv.refl _) fun _ => fphF := by
  ext y y'
  simp only [gate₅, regGate_apply, eqPh, Equiv.coe_fn_mk, Equiv.refl_apply, fphF, Matrix.of_apply]
  by_cases h1 : y.2.1.1.2 = y'.2.1.1.2 <;> by_cases h2 : y.2.1.2 = y'.2.1.2 <;>
    by_cases h3 : y.1 = y'.1 <;> by_cases h4 : y.2.2 = y'.2.2 <;> simp [h1, h2, h3, h4]

omit [NeZero Q] [Fintype CW] in
/-- The lifted column preparation has the form of `gate₁`. -/
theorem lifted_col_eqF (D : ((κ ⊕ Fin s) ⊕ Fin L) → Grid M L →
    Matrix (GReg (TgC L κ) K₁ KW Q) (GReg (TgC L κ) K₁ KW Q) ℂ) :
    (ctrl fun σ : ExtCF M L s K₁ KW Q κ CW => D σ.1 σ.2.1).submatrix eColF eColF =
      liftR (regGate (Equiv.refl _) (colDzF D)) := by
  ext ⟨⟨i, ⟨⟨z, ma⟩, wc⟩, wr⟩, cw⟩ ⟨⟨i', ⟨⟨z', ma'⟩, wc'⟩, wr'⟩, cw'⟩
  simp only [Matrix.submatrix_apply, ctrl_apply, eColF, Equiv.coe_fn_mk, liftR, Matrix.of_apply,
    regGate_apply, Equiv.refl_apply, colDzF, toPCF]
  by_cases h1 : i = i' <;> by_cases h2 : z = z' <;> by_cases h3 : wr = wr' <;>
    by_cases h4 : cw = cw' <;> simp [h1, h2, h3, h4]

omit [NeZero Q] [Fintype CW] in
/-- The lifted row preparation has the form of `gate₃`. -/
theorem lifted_row_eqF (R : Grid M L × (Fin (L + 1) × κ) →
    Matrix (GReg (TgR L s κ) K₁ KW Q) (GReg (TgR L s κ) K₁ KW Q) ℂ) :
    (ctrl fun σ : ExtRF M L K₁ KW Q κ CW => R σ.1.1).submatrix eRowF eRowF =
      liftR (regGate eqRow fun t => (R t).submatrix assocRF assocRF) := by
  ext ⟨⟨i, ⟨t, wc⟩, wr, df⟩, cw⟩ ⟨⟨i', ⟨t', wc'⟩, wr', df'⟩, cw'⟩
  simp only [Matrix.submatrix_apply, ctrl_apply, eRowF, Equiv.coe_fn_mk, liftR, Matrix.of_apply,
    regGate_apply, eqRow, assocRF]
  by_cases h1 : t = t' <;> by_cases h2 : wc = wc' <;> by_cases h3 : df = df' <;>
    by_cases h4 : cw = cw' <;> simp [h1, h2, h3, h4]

end Gates

section Circuits

variable {T : Type*} {M L s K₁ KW Q B : ℕ} [NeZero M] [NeZero Q] {κ CW : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW]

/-- The column preparation: uniform phase, then the flagged interval preparation of the degree,
index and flag (controlled, through its words, by the original index and the phase). -/
noncomputable def colPrepCF (F : PrepFam KW Q B) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (t₁ t₂ : T) : WCirc T (K₁ + KW) (SRegF M L s K₁ KW Q κ CW) :=
  .seq (.gate (liftR (gate₅ (M := M) (L := L) (s := s) (κ := κ) (Wc := WcTF K₁ KW Q)
      (Wr := ScrF K₁ KW Q))))
    (.lift eColF (stdPrepF F codeC t₁ t₂))

/-- The row preparation (its adjoint erases the index register). -/
noncomputable def rowPrepCF (F : PrepFam KW Q B) (codeR : TgR L s κ → Fin K₁ → ZMod 2)
    (t₁ t₂ : T) : WCirc T (K₁ + KW) (SRegF M L s K₁ KW Q κ CW) :=
  .lift eRowF (stdPrepF F codeR t₁ t₂)

/-- A fixed gate of the encoder registers, with the identity on the child register. -/
noncomputable def encGF (G : Matrix (EncReg M L s κ (WcTF K₁ KW Q) (ScrF K₁ KW Q))
    (EncReg M L s κ (WcTF K₁ KW Q) (ScrF K₁ KW Q)) ℂ) :
    WCirc T (K₁ + KW) (SRegF M L s K₁ KW Q κ CW) :=
  .gate (liftR G)

/-- The unamplified input encoder, flagged. -/
noncomputable def unampInCF (F : PrepFam KW Q B) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (tc₁ tc₂ tr₁ tr₂ : T) :
    WCirc T (K₁ + KW) (SRegF M L s K₁ KW Q κ CW) :=
  .seq (colPrepCF F codeC tc₁ tc₂) (.seq (encGF gate₂) (.seq (rowPrepCF F codeR tr₁ tr₂).adj
    (.seq (encGF gate₄) (encGF gate₅))))

/-- The unamplified output encoder (for `V†`, then `z ↦ -z`), flagged. -/
noncomputable def unampOutCF (F : PrepFam KW Q B) (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (tc₁ tc₂ tr₁ tr₂ : T) :
    WCirc T (K₁ + KW) (SRegF M L s K₁ KW Q κ CW) :=
  .seq (colPrepCF F codeC tc₁ tc₂) (.seq (encGF gate₂) (.seq (rowPrepCF F codeR tr₁ tr₂).adj
    (.seq (encGF gate₄) (.seq (encGF gate₅) (encGF gate₆)))))

theorem queries_colPrepCF (F : PrepFam KW Q B) (codeC : TgC L κ → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (colPrepCF (M := M) (s := s) (CW := CW) F codeC t₁ t₂).queries = 2 := by
  simp [colPrepCF, stdPrepF_queries]

theorem queries_rowPrepCF (F : PrepFam KW Q B) (codeR : TgR L s κ → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (rowPrepCF (M := M) (CW := CW) F codeR t₁ t₂).queries = 2 := by
  simp [rowPrepCF, stdPrepF_queries]

end Circuits

end LinearQuerySynthesis
