/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PrepStd

/-!
# One stage as a word-lookup circuit: registers and the encoder circuits

The stage registers are those of `EncoderRegisters.lean` with concrete work registers, followed
by the child's register `CW` (`SReg = EncReg × CW`):

* the column work `WcT = Bool × Scr` (failure flag and the scratch of one interval preparation)
  and the row work `Scr`;
* `eCol`, `eRow`: the column and row preparations act on the sub-registers
  `PReg ((Fin (L+1) × κ) × Bool)` and `PReg ((κ ⊕ Fin s) ⊕ Fin L)`, controlled through their words
  by the remaining registers;
* `lifted_col_eq`, `lifted_row_eq`: the lifted preparations in the form of `gate₁` and `gate₃` of
  `EncoderRegisters.lean`;
* the circuits `colPrepC`, `rowPrepC`, `unampInC`, `unampOutC` (the unamplified encoders, four
  lookups each) and `ampC` (one round of amplification, three appearances), with their query
  counts and `evalW_ampC` (one round is `oaaRound`).

The child call, the row permutation and the whole stage are in `StageCircuit.lean`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

section Types

/-- The scratch of one interval preparation: label, record and padding words, and the offset. -/
abbrev Scr (K₁ K₂ Q : ℕ) := ((Fin K₁ → ZMod 2) × ((Fin K₂ → ZMod 2) × (Fin K₁ → ZMod 2))) × Fin Q

/-- The column work: failure flag and scratch. -/
abbrev WcT (K₁ K₂ Q : ℕ) := Bool × Scr K₁ K₂ Q

/-- The registers of a stage: the encoder registers, then the child's register. -/
abbrev SReg (M L s K₁ K₂ Q : ℕ) (κ CW : Type*) :=
  EncReg M L s κ (WcT K₁ K₂ Q) (Scr K₁ K₂ Q) × CW

abbrev TgC (L : ℕ) (κ : Type*) := (Fin (L + 1) × κ) × Bool
abbrev TgR (L s : ℕ) (κ : Type*) := (κ ⊕ Fin s) ⊕ Fin L

abbrev ExtC (M L s K₁ K₂ Q : ℕ) (κ CW : Type*) :=
  ((κ ⊕ Fin s) ⊕ Fin L) × (Grid M L × ((Scr K₁ K₂ Q × Bool) × CW))
abbrev ExtR (M L K₁ K₂ Q : ℕ) (κ CW : Type*) :=
  ((Grid M L × (Fin (L + 1) × κ)) × WcT K₁ K₂ Q) × (Bool × CW)

variable {M L s K₁ K₂ Q : ℕ} {κ CW : Type*}

instance instFintypeExtC [NeZero M] [Fintype κ] [Fintype CW] : Fintype (ExtC M L s K₁ K₂ Q κ CW) :=
  inferInstanceAs (Fintype (((κ ⊕ Fin s) ⊕ Fin L) × (Grid M L × ((Scr K₁ K₂ Q × Bool) × CW))))

instance instDecidableEqExtC [DecidableEq κ] [DecidableEq CW] :
    DecidableEq (ExtC M L s K₁ K₂ Q κ CW) :=
  inferInstanceAs (DecidableEq (((κ ⊕ Fin s) ⊕ Fin L) × (Grid M L × ((Scr K₁ K₂ Q × Bool) × CW))))

instance instFintypeExtR [NeZero M] [Fintype κ] [Fintype CW] : Fintype (ExtR M L K₁ K₂ Q κ CW) :=
  inferInstanceAs (Fintype (((Grid M L × (Fin (L + 1) × κ)) × WcT K₁ K₂ Q) × (Bool × CW)))

instance instDecidableEqExtR [DecidableEq κ] [DecidableEq CW] :
    DecidableEq (ExtR M L K₁ K₂ Q κ CW) :=
  inferInstanceAs (DecidableEq (((Grid M L × (Fin (L + 1) × κ)) × WcT K₁ K₂ Q) × (Bool × CW)))

/-- The column preparation's sub-register. -/
def eCol : SReg M L s K₁ K₂ Q κ CW ≃ ExtC M L s K₁ K₂ Q κ CW × PReg (TgC L κ) K₁ K₂ Q where
  toFun y := ((y.1.1, (y.1.2.1.1.1, (y.1.2.2, y.2))),
    (((y.1.2.1.1.2, y.1.2.1.2.1), y.1.2.1.2.2.1), y.1.2.1.2.2.2))
  invFun p := ((p.1.1, (((p.1.2.1, p.2.1.1.1), (p.2.1.1.2, (p.2.1.2, p.2.2))), p.1.2.2.1)),
    p.1.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The row preparation's sub-register. -/
def eRow : SReg M L s K₁ K₂ Q κ CW ≃ ExtR M L K₁ K₂ Q κ CW × PReg (TgR L s κ) K₁ K₂ Q where
  toFun y := ((y.1.2.1, (y.1.2.2.2, y.2)), ((y.1.1, y.1.2.2.1.1), y.1.2.2.1.2))
  invFun p := ((p.2.1.1, (p.1.1, ((p.2.1.2, p.2.2), p.1.2.1))), p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The row work as the scratch of a preparation on the index register. -/
def assocR : TgR L s κ × Scr K₁ K₂ Q ≃ PReg (TgR L s κ) K₁ K₂ Q where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun p := (p.1.1, (p.1.2, p.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The column work as the scratch of a preparation on the degree, index and flag. -/
def toPC (p : (Grid M L × (Fin (L + 1) × κ)) × WcT K₁ K₂ Q) : PReg (TgC L κ) K₁ K₂ Q :=
  (((p.1.2, p.2.1), p.2.2.1), p.2.2.2)

end Types

section Gates

variable {M L s K₁ K₂ Q : ℕ} [NeZero M] [NeZero Q] {κ CW : Type*} [Fintype κ] [DecidableEq κ]
  [Fintype CW] [DecidableEq CW]

/-- The phase Fourier transform on the column registers. -/
noncomputable def fph : Matrix ((Grid M L × (Fin (L + 1) × κ)) × WcT K₁ K₂ Q)
    ((Grid M L × (Fin (L + 1) × κ)) × WcT K₁ K₂ Q) ℂ :=
  Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2 = q.2 then fourierMat (M := M) (L := L) p.1.1 q.1.1
    else 0

/-- A preparation on the degree, index and flag, controlled by the phase. -/
noncomputable def colDz (D : ((κ ⊕ Fin s) ⊕ Fin L) → Grid M L →
    Matrix (PReg (TgC L κ) K₁ K₂ Q) (PReg (TgC L κ) K₁ K₂ Q) ℂ) (i : (κ ⊕ Fin s) ⊕ Fin L) :
    Matrix ((Grid M L × (Fin (L + 1) × κ)) × WcT K₁ K₂ Q)
      ((Grid M L × (Fin (L + 1) × κ)) × WcT K₁ K₂ Q) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then D i p.1.1 (toPC p) (toPC q) else 0

theorem regGate_mul_same {Y C Z S : Type*} [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]
    [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S] (e : Y ≃ C × (Z × S))
    (A B : C → Matrix Z Z ℂ) : regGate e A * regGate e B = regGate e fun c => A c * B c := by
  rw [regGate, regGate, regGate, Matrix.submatrix_mul_equiv, ctrl_mul_ctrl]
  simp only [liftR_mul]

theorem regGate_conjTranspose {Y C Z S : Type*} [Fintype Y] [DecidableEq Y] [Fintype C]
    [DecidableEq C] [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S] (e : Y ≃ C × (Z × S))
    (A : C → Matrix Z Z ℂ) : (regGate e A)ᴴ = regGate e fun c => (A c)ᴴ := by
  rw [regGate, regGate, conjTranspose_submatrix, ctrl_conjTranspose]
  simp only [liftR_conjTranspose]

theorem gate₅_eq_regGate :
    gate₅ (M := M) (L := L) (s := s) (κ := κ) (Wc := WcT K₁ K₂ Q) (Wr := Scr K₁ K₂ Q) =
      regGate (Equiv.refl _) fun _ => fph := by
  ext y y'
  simp only [gate₅, regGate_apply, eqPh, Equiv.coe_fn_mk, Equiv.refl_apply, fph, Matrix.of_apply]
  by_cases h1 : y.2.1.1.2 = y'.2.1.1.2 <;> by_cases h2 : y.2.1.2 = y'.2.1.2 <;>
    by_cases h3 : y.1 = y'.1 <;> by_cases h4 : y.2.2 = y'.2.2 <;> simp [h1, h2, h3, h4]

/-- The lifted column preparation has the form of `gate₁`. -/
theorem lifted_col_eq (D : ((κ ⊕ Fin s) ⊕ Fin L) → Grid M L →
    Matrix (PReg (TgC L κ) K₁ K₂ Q) (PReg (TgC L κ) K₁ K₂ Q) ℂ) :
    (ctrl fun σ : ExtC M L s K₁ K₂ Q κ CW => D σ.1 σ.2.1).submatrix eCol eCol =
      liftR (regGate (Equiv.refl _) (colDz D)) := by
  ext ⟨⟨i, ⟨⟨z, ma⟩, wc⟩, wr⟩, cw⟩ ⟨⟨i', ⟨⟨z', ma'⟩, wc'⟩, wr'⟩, cw'⟩
  simp only [Matrix.submatrix_apply, ctrl_apply, eCol, Equiv.coe_fn_mk, liftR, Matrix.of_apply,
    regGate_apply, Equiv.refl_apply, colDz, toPC]
  by_cases h1 : i = i' <;> by_cases h2 : z = z' <;> by_cases h3 : wr = wr' <;>
    by_cases h4 : cw = cw' <;> simp [h1, h2, h3, h4]

/-- The lifted row preparation has the form of `gate₃`. -/
theorem lifted_row_eq (R : Grid M L × (Fin (L + 1) × κ) →
    Matrix (PReg (TgR L s κ) K₁ K₂ Q) (PReg (TgR L s κ) K₁ K₂ Q) ℂ) :
    (ctrl fun σ : ExtR M L K₁ K₂ Q κ CW => R σ.1.1).submatrix eRow eRow =
      liftR (regGate eqRow fun t => (R t).submatrix assocR assocR) := by
  ext ⟨⟨i, ⟨t, wc⟩, wr, df⟩, cw⟩ ⟨⟨i', ⟨t', wc'⟩, wr', df'⟩, cw'⟩
  simp only [Matrix.submatrix_apply, ctrl_apply, eRow, Equiv.coe_fn_mk, liftR, Matrix.of_apply,
    regGate_apply, eqRow, assocR]
  by_cases h1 : t = t' <;> by_cases h2 : wc = wc' <;> by_cases h3 : df = df' <;>
    by_cases h4 : cw = cw' <;> simp [h1, h2, h3, h4]

end Gates

section Circuits

variable {T : Type*} {M L s K₁ K₂ Q B : ℕ} [NeZero M] [NeZero Q] [NeZero B] {κ CW : Type*}
  [Fintype κ] [DecidableEq κ] [Fintype CW] [DecidableEq CW]

/-- The column preparation: uniform phase, then the interval preparation of the degree, index
and flag (controlled, through its words, by the original index and the phase). -/
noncomputable def colPrepC (B : ℕ) [NeZero B] (codeC : TgC L κ → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    WCirc T (K₁ + K₂) (SReg M L s K₁ K₂ Q κ CW) :=
  .seq (.gate (liftR (gate₅ (M := M) (L := L) (s := s) (κ := κ) (Wc := WcT K₁ K₂ Q)
      (Wr := Scr K₁ K₂ Q))))
    (.lift eCol (stdPrep K₁ K₂ Q B codeC t₁ t₂))

/-- The row preparation (its adjoint erases the index register). -/
noncomputable def rowPrepC (B : ℕ) [NeZero B] (codeR : TgR L s κ → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    WCirc T (K₁ + K₂) (SReg M L s K₁ K₂ Q κ CW) :=
  .lift eRow (stdPrep K₁ K₂ Q B codeR t₁ t₂)

/-- A fixed gate of the encoder registers, with the identity on the child register. -/
noncomputable def encG (G : Matrix (EncReg M L s κ (WcT K₁ K₂ Q) (Scr K₁ K₂ Q))
    (EncReg M L s κ (WcT K₁ K₂ Q) (Scr K₁ K₂ Q)) ℂ) : WCirc T (K₁ + K₂) (SReg M L s K₁ K₂ Q κ CW) :=
  .gate (liftR G)

/-- The unamplified input encoder. -/
noncomputable def unampInC (B : ℕ) [NeZero B] (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (tc₁ tc₂ tr₁ tr₂ : T) :
    WCirc T (K₁ + K₂) (SReg M L s K₁ K₂ Q κ CW) :=
  .seq (colPrepC B codeC tc₁ tc₂) (.seq (encG gate₂) (.seq (rowPrepC B codeR tr₁ tr₂).adj
    (.seq (encG gate₄) (encG gate₅))))

/-- The unamplified output encoder (for `V†`, then `z ↦ -z`). -/
noncomputable def unampOutC (B : ℕ) [NeZero B] (codeC : TgC L κ → Fin K₁ → ZMod 2)
    (codeR : TgR L s κ → Fin K₁ → ZMod 2) (tc₁ tc₂ tr₁ tr₂ : T) :
    WCirc T (K₁ + K₂) (SReg M L s K₁ K₂ Q κ CW) :=
  .seq (colPrepC B codeC tc₁ tc₂) (.seq (encG gate₂) (.seq (rowPrepC B codeR tr₁ tr₂).adj
    (.seq (encG gate₄) (.seq (encG gate₅) (encG gate₆)))))

/-- One round of amplification: three appearances and two reflections. -/
noncomputable def ampC {Y : Type*} (u : WCirc T (K₁ + K₂) Y) (r₀ r₁ : Matrix Y Y ℂ) :
    WCirc T (K₁ + K₂) Y :=
  .seq u (.seq (.gate r₀) (.seq u.adj (.seq (.gate r₁) u)))

theorem queries_colPrepC (codeC : TgC L κ → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (colPrepC (M := M) (s := s) (Q := Q) (CW := CW) (K₂ := K₂) B codeC t₁ t₂).queries = 2 := by
  simp [colPrepC, stdPrep_queries]

theorem queries_rowPrepC (codeR : TgR L s κ → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (rowPrepC (M := M) (Q := Q) (CW := CW) (K₂ := K₂) B codeR t₁ t₂).queries = 2 := by
  simp [rowPrepC, stdPrep_queries]

theorem queries_ampC {Y : Type*} [Fintype Y] [DecidableEq Y] (u : WCirc T (K₁ + K₂) Y)
    (r₀ r₁ : Matrix Y Y ℂ) :
    (ampC u r₀ r₁).queries = 3 * u.queries := by
  simp [ampC]; ring

theorem evalW_ampC {Y : Type*} [Fintype Y] [DecidableEq Y] (G : T → Y → Fin (K₁ + K₂) → ZMod 2)
    (u : WCirc T (K₁ + K₂) Y) {A₀ A₁ : Type*} [Fintype A₀] [Fintype A₁] (ι₀ : Matrix Y A₀ ℂ)
    (ι₄ : Matrix Y A₁ ℂ) :
    (ampC u (1 - (2 : ℂ) • (ι₄ * ι₄ᴴ)) (-(1 - (2 : ℂ) • (ι₀ * ι₀ᴴ)))).evalW G =
      oaaRound (u.evalW G) ι₀ ι₄ := by
  simp only [ampC, WCirc.evalW, WCirc.evalW_adj, oaaRound, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc]

end Circuits

end LinearQuerySynthesis
