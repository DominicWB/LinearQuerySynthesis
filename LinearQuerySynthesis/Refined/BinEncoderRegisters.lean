/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinEncoderPhysical
import LinearQuerySynthesis.EncoderRegisters

/-!
# The encoder on registers on the binary grid

The port of the grid-specific parts of `LinearQuerySynthesis.EncoderRegisters` (sections `Layout`
and `Stage`) to the binary grid. The generic lemmas (`basisEmb`, `indMat`, `regGate`,
`prefix_of_projectors`, `sum_col_sq_le_of_unitary`, `withZero_basisEmb`, `liftR_compress`) are
those of that module.

* `EncReg`: the padded index register, the phase register `BGrid L nR`, the degree and output
  index registers with the column work, the row scratch and the degree flag; the five gates
  `gate₁` … `gate₅` and `gate₆`.
* **`encoder_registers`**, **`encoder_registers_out`**: if the clean sides of the column and row
  preparations are within `η/8` of the ideal column states and row states, the actual selected
  blocks satisfy `‖2K₀ - 𝓔_L‖ ≤ η` and `‖2K₀ - 𝓡_L‖ ≤ η` on the binary grid.
* **`stage_registers`**: the stage bound on these registers.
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

section Layout

variable {L nR s : ℕ} {F : Type*} [Field F] [DecidableEq F] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Wc Wr : Type*} [Fintype Wc] [DecidableEq Wc] [Fintype Wr] [DecidableEq Wr]

/-- The registers of one unamplified encoder at a fixed history: the padded index register; the
phase, degree and output-index registers with the column work; the row scratch and the degree
flag. -/
abbrev EncReg (L nR s : ℕ) (κ Wc Wr : Type*) :=
  ((κ ⊕ Fin s) ⊕ Fin L) × (((BGrid L nR × (Fin (L + 1) × κ)) × Wc) × (Wr × Bool))

instance instDecidableEqEncReg : DecidableEq (EncReg L nR s κ Wc Wr) :=
  inferInstanceAs (DecidableEq (((κ ⊕ Fin s) ⊕ Fin L) ×
    (((BGrid L nR × (Fin (L + 1) × κ)) × Wc) × (Wr × Bool))))

instance instFintypeEncReg : Fintype (EncReg L nR s κ Wc Wr) :=
  inferInstanceAs (Fintype (((κ ⊕ Fin s) ⊕ Fin L) ×
    (((BGrid L nR × (Fin (L + 1) × κ)) × Wc) × (Wr × Bool))))

/-- The data port: input `x` with fresh target registers `t₀` and all work at zero. -/
def pt₀ (t₀ : BGrid L nR × (Fin (L + 1) × κ)) (c₀ : Wc) (r₀ : Wr) (x : κ ⊕ Fin s) :
    EncReg L nR s κ Wc Wr := (Sum.inl x, ((t₀, c₀), (r₀, false)))

/-- After the column preparation: valid index, any target state, all work at zero. -/
def pt₁ (c₀ : Wc) (r₀ : Wr) (p : (κ ⊕ Fin s) × (BGrid L nR × (Fin (L + 1) × κ))) :
    EncReg L nR s κ Wc Wr := (Sum.inl p.1, ((p.2, c₀), (r₀, false)))

/-- After the row erasure: index register cleared to `i₀`. -/
def pt₃ (i₀ : (κ ⊕ Fin s) ⊕ Fin L) (c₀ : Wc) (r₀ : Wr) (t : BGrid L nR × (Fin (L + 1) × κ)) :
    EncReg L nR s κ Wc Wr := (i₀, ((t, c₀), (r₀, false)))

/-- After the degree erasure: degree register cleared to `0`. -/
def pt₄ (i₀ : (κ ⊕ Fin s) ⊕ Fin L) (c₀ : Wc) (r₀ : Wr) (p : BGrid L nR × κ) :
    EncReg L nR s κ Wc Wr := (i₀, (((p.1, (0, p.2)), c₀), (r₀, false)))

theorem pt₀_injective (t₀ : BGrid L nR × (Fin (L + 1) × κ)) (c₀ : Wc) (r₀ : Wr) :
    Function.Injective (pt₀ (s := s) t₀ c₀ r₀) := by
  intro x x' h; simpa [pt₀] using h

theorem pt₁_injective (c₀ : Wc) (r₀ : Wr) :
    Function.Injective (pt₁ (L := L) (nR := nR) (s := s) (κ := κ) c₀ r₀) := by
  rintro ⟨x, t⟩ ⟨x', t'⟩ h; simp only [pt₁, Prod.mk.injEq, Sum.inl.injEq] at h
  rw [h.1, h.2.1.1]

theorem pt₃_injective (i₀ : (κ ⊕ Fin s) ⊕ Fin L) (c₀ : Wc) (r₀ : Wr) :
    Function.Injective (pt₃ (L := L) (nR := nR) (κ := κ) i₀ c₀ r₀) := by
  intro t t' h; simp only [pt₃, Prod.mk.injEq] at h; exact h.2.1.1

theorem pt₄_injective (i₀ : (κ ⊕ Fin s) ⊕ Fin L) (c₀ : Wc) (r₀ : Wr) :
    Function.Injective (pt₄ (L := L) (nR := nR) (κ := κ) i₀ c₀ r₀) := by
  rintro ⟨w, a⟩ ⟨w', a'⟩ h; simp only [pt₄, Prod.mk.injEq] at h
  rw [h.2.1.1.1, h.2.1.1.2.2]

/-- The phase register, everything else untouched. -/
def eqPh : EncReg L nR s κ Wc Wr ≃
    Unit × (BGrid L nR × (((Fin (L + 1) × κ) × Wc) × (((κ ⊕ Fin s) ⊕ Fin L) × (Wr × Bool)))) where
  toFun y := ((), (y.2.1.1.1, ((y.2.1.1.2, y.2.1.2), (y.1, y.2.2))))
  invFun z := (z.2.2.2.1, (((z.2.1, z.2.2.1.1), z.2.2.1.2), z.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The row eraser: controlled by the target registers, on the index register and row scratch. -/
def eqRow : EncReg L nR s κ Wc Wr ≃
    (BGrid L nR × (Fin (L + 1) × κ)) × ((((κ ⊕ Fin s) ⊕ Fin L) × Wr) × (Wc × Bool)) where
  toFun y := (y.2.1.1, ((y.1, y.2.2.1), (y.2.1.2, y.2.2.2)))
  invFun z := (z.2.1.1, ((z.1, z.2.2.1), (z.2.1.2, z.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The degree test: on the target registers and the degree flag. -/
def eqDeg : EncReg L nR s κ Wc Wr ≃
    Unit × (((BGrid L nR × (Fin (L + 1) × κ)) × Bool) × (((κ ⊕ Fin s) ⊕ Fin L) × (Wc × Wr))) where
  toFun y := ((), ((y.2.1.1, y.2.2.2), (y.1, (y.2.1.2, y.2.2.1))))
  invFun z := (z.2.2.1, ((z.2.1.1, z.2.2.2.1), (z.2.2.2.2, z.2.1.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exact degree test: subtract `degIn w` from the degree register when it is in range, and
flip the degree flag when it is not. -/
def degPerm : Equiv.Perm ((BGrid L nR × (Fin (L + 1) × κ)) × Bool) where
  toFun p := if h : degIn p.1.1 ≤ L then
      ((p.1.1, (p.1.2.1 - ⟨degIn p.1.1, Nat.lt_succ_of_le h⟩, p.1.2.2)), p.2) else (p.1, !p.2)
  invFun p := if h : degIn p.1.1 ≤ L then
      ((p.1.1, (p.1.2.1 + ⟨degIn p.1.1, Nat.lt_succ_of_le h⟩, p.1.2.2)), p.2) else (p.1, !p.2)
  left_inv p := by
    by_cases h : degIn p.1.1 ≤ L
    · simp [h]
    · simp [h]
  right_inv p := by
    by_cases h : degIn p.1.1 ≤ L
    · simp [h]
    · simp [h]

/-- (1) The column preparation, controlled by the index register. -/
noncomputable def gate₁ (Cprep : ((κ ⊕ Fin s) ⊕ Fin L) →
    Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × Wc) ((BGrid L nR × (Fin (L + 1) × κ)) × Wc) ℂ) :
    Matrix (EncReg L nR s κ Wc Wr) (EncReg L nR s κ Wc Wr) ℂ :=
  regGate (Equiv.refl _) Cprep

/-- (2) The inverse Fourier transform on the phase register. -/
noncomputable def gate₂ : Matrix (EncReg L nR s κ Wc Wr) (EncReg L nR s κ Wc Wr) ℂ :=
  regGate eqPh fun _ => (fourierMat (L := L) (nR := nR))ᴴ

/-- (3) The inverse row preparation, controlled by `t = (w, m, a)`. -/
noncomputable def gate₃ (Rprep : BGrid L nR × (Fin (L + 1) × κ) →
    Matrix (((κ ⊕ Fin s) ⊕ Fin L) × Wr) (((κ ⊕ Fin s) ⊕ Fin L) × Wr) ℂ) :
    Matrix (EncReg L nR s κ Wc Wr) (EncReg L nR s κ Wc Wr) ℂ :=
  regGate eqRow fun t => (Rprep t)ᴴ

/-- (4) The exact degree test. -/
noncomputable def gate₄ : Matrix (EncReg L nR s κ Wc Wr) (EncReg L nR s κ Wc Wr) ℂ :=
  regGate eqDeg fun _ => permMat degPerm

/-- (5) The Fourier transform on the phase register. -/
noncomputable def gate₅ : Matrix (EncReg L nR s κ Wc Wr) (EncReg L nR s κ Wc Wr) ℂ :=
  regGate eqPh fun _ => fourierMat (L := L) (nR := nR)

variable (t₀ : BGrid L nR × (Fin (L + 1) × κ)) (c₀ : Wc) (r₀ : Wr) (i₀ : (κ ⊕ Fin s) ⊕ Fin L)
variable (Cprep : ((κ ⊕ Fin s) ⊕ Fin L) →
    Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × Wc) ((BGrid L nR × (Fin (L + 1) × κ)) × Wc) ℂ)
variable (Rprep : BGrid L nR × (Fin (L + 1) × κ) →
    Matrix (((κ ⊕ Fin s) ⊕ Fin L) × Wr) (((κ ⊕ Fin s) ⊕ Fin L) × Wr) ℂ)

/-- (1) The selected block of the column preparation is the family of clean column states. -/
theorem block_one :
    (basisEmb (pt₁ (L := L) (nR := nR) (s := s) (κ := κ) (Wr := Wr) c₀ r₀))ᴴ * gate₁ Cprep *
        basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀) =
      colCtrl fun (x : κ ⊕ Fin s) (t : BGrid L nR × (Fin (L + 1) × κ)) =>
        Cprep (Sum.inl x) (t, c₀) (t₀, c₀) := by
  rw [basisEmb_compress]
  ext ⟨x, t⟩ x'
  simp only [Matrix.of_apply, gate₁, regGate_apply, colCtrl, pt₀, pt₁, Equiv.refl_apply]
  by_cases h : x = x'
  · subst h; simp
  · simp [h]

/-- (2) The selected block of the inverse Fourier transform is `iftStep`. -/
theorem block_two :
    (basisEmb (pt₁ (L := L) (nR := nR) (s := s) (κ := κ) (Wr := Wr) c₀ r₀))ᴴ * gate₂ *
        basisEmb (pt₁ (L := L) (nR := nR) (s := s) (κ := κ) (Wr := Wr) c₀ r₀) =
      iftStep (L := L) (nR := nR) (κ := κ) (s := s) := by
  rw [basisEmb_compress]
  ext ⟨x, w, ma⟩ ⟨x', w', ma'⟩
  simp only [Matrix.of_apply, gate₂, regGate_apply, iftStep, pt₁, eqPh, Equiv.coe_fn_mk,
    conjTranspose_apply, fourierMat, star_mul', star_gridNorm]
  by_cases h1 : x = x' <;> by_cases h2 : ma = ma' <;> simp [h1, h2]

/-- (3) The selected block of the inverse row preparation is the family of row functionals
`⟨0|R_t†` restricted to the embedded valid labels. -/
theorem block_three :
    (basisEmb (pt₃ (L := L) (nR := nR) (κ := κ) (Wc := Wc) i₀ c₀ r₀))ᴴ * gate₃ Rprep *
        basisEmb (pt₁ (L := L) (nR := nR) (s := s) (κ := κ) (Wr := Wr) c₀ r₀) =
      rowCtrl fun (t : BGrid L nR × (Fin (L + 1) × κ)) (x : κ ⊕ Fin s) =>
        star (Rprep t (Sum.inl x, r₀) (i₀, r₀)) := by
  rw [basisEmb_compress]
  ext t ⟨x', t'⟩
  simp only [Matrix.of_apply, gate₃, regGate_apply, rowCtrl, pt₁, pt₃, eqRow, Equiv.coe_fn_mk,
    conjTranspose_apply]
  by_cases h : t = t'
  · subst h; simp
  · simp [h]

/-- (4) The selected block of the degree test is `eraseDegStep`, with zero rows at out-of-range
signed degrees. -/
theorem block_four :
    (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ * gate₄ *
        basisEmb (pt₃ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀) =
      eraseDegStep (L := L) (nR := nR) (κ := κ) := by
  rw [basisEmb_compress]
  ext ⟨w, a⟩ ⟨w', m', a'⟩
  simp only [Matrix.of_apply, gate₄, regGate_apply, pt₃, pt₄, eqDeg, Equiv.coe_fn_mk, and_self,
    ite_true, permMat, eraseDegStep, degPerm]
  by_cases hd : degIn w' ≤ L
  · simp only [hd, ↓reduceDIte]
    by_cases hw : w = w'
    · subst hw
      have key : ((0 : Fin (L + 1)) = m' - ⟨degIn w, Nat.lt_succ_of_le hd⟩) ↔
          ((m' : ℕ) = degIn w) := by
        rw [eq_comm, sub_eq_zero, Fin.ext_iff]
      by_cases ha : a = a' <;> simp [ha, key]
    · simp [hw]
  · simp only [hd, ↓reduceDIte]
    have : ¬ (w = w' ∧ a = a' ∧ (m' : ℕ) = degIn w) := by
      rintro ⟨rfl, -, h⟩; exact hd (h ▸ Fin.is_le m')
    simp [this]

/-- (5) The selected block of the Fourier transform is `ftStep`. -/
theorem block_five :
    (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ * gate₅ *
        basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀) =
      ftStep (L := L) (nR := nR) (κ := κ) := by
  rw [basisEmb_compress]
  ext ⟨z, a⟩ ⟨w, a'⟩
  simp only [Matrix.of_apply, gate₅, regGate_apply, ftStep, pt₄, eqPh, Equiv.coe_fn_mk, fourierMat]
  by_cases h : a = a' <;> simp [h]

/-! ### The wire facts and the prefix conditions -/

theorem range_pt₁ (y : EncReg L nR s κ Wc Wr) :
    ((y.1.isLeft = true ∧ y.2.2.1 = r₀ ∧ y.2.2.2 = false) ∧ y.2.1.2 = c₀) ↔
      ∃ p, pt₁ c₀ r₀ p = y := by
  obtain ⟨i, ⟨t, c⟩, r, g⟩ := y
  constructor
  · rintro ⟨⟨hi, h1, h2⟩, h3⟩
    simp only at h1 h2 h3
    subst h1 h2 h3
    cases i with
    | inl x => exact ⟨(x, t), rfl⟩
    | inr l => simp at hi
  · rintro ⟨⟨x, t'⟩, h⟩
    simp only [pt₁, Prod.mk.injEq] at h
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩ := h
    simp

theorem range_pt₃ (y : EncReg L nR s κ Wc Wr) :
    (y.2.2.2 = false ∧ (y.1 = i₀ ∧ y.2.1.2 = c₀ ∧ y.2.2.1 = r₀)) ↔ ∃ t, pt₃ i₀ c₀ r₀ t = y := by
  obtain ⟨i, ⟨t, c⟩, r, g⟩ := y
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    exact ⟨t, rfl⟩
  · rintro ⟨t', h⟩
    simp only [pt₃, Prod.mk.injEq] at h
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩ := h
    simp

theorem range_pt₄ (y : EncReg L nR s κ Wc Wr) :
    (y.1 = i₀ ∧ y.2.1.1.2.1 = 0 ∧ y.2.1.2 = c₀ ∧ y.2.2.1 = r₀ ∧ y.2.2.2 = false) ↔
      ∃ p, pt₄ i₀ c₀ r₀ p = y := by
  obtain ⟨i, ⟨⟨w, m, a⟩, c⟩, r, g⟩ := y
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    exact ⟨(w, a), rfl⟩
  · rintro ⟨⟨w', a'⟩, h⟩
    simp only [pt₄, Prod.mk.injEq] at h
    obtain ⟨rfl, ⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := h
    simp

/-- After the column preparation the inverse transform returns no leakage (it touches only the
phase register). -/
theorem prefix_two :
    (basisEmb (pt₁ (L := L) (nR := nR) (s := s) (κ := κ) (Wr := Wr) c₀ r₀))ᴴ * gate₂ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
        (1 - basisEmb (pt₁ (L := L) (nR := nR) (s := s) (κ := κ) (Wr := Wr) c₀ r₀) *
          (basisEmb (pt₁ (L := L) (nR := nR) (s := s) (κ := κ) (Wr := Wr) c₀ r₀))ᴴ) *
        (gate₁ (Wr := Wr) Cprep * basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)) = 0 := by
  refine prefix_of_projectors (PR := 1)
    (PQ := indMat fun y : EncReg L nR s κ Wc Wr =>
      (y.1.isLeft = true ∧ y.2.2.1 = r₀ ∧ y.2.2.2 = false) ∧ y.2.1.2 = c₀)
    (by rw [Matrix.one_mul, Matrix.mul_one]) (indMat_conjTranspose _) ?_ (Matrix.one_mul _) ?_ ?_
  · rw [basisEmb_mul_conjTranspose (pt₁_injective c₀ r₀) _ (range_pt₁ c₀ r₀), Matrix.one_mul]
  · refine indMat_commute (regGate_preserves _ _ _ fun y y' _ h2 => ?_)
    simp only [eqPh, Equiv.coe_fn_mk, Prod.mk.injEq] at h2
    obtain ⟨⟨-, hc⟩, hi, hrg⟩ := h2
    rw [hc, hi, hrg]
  · exact indMat_mul_basisEmb fun p => ⟨⟨rfl, rfl, rfl⟩, rfl⟩

/-- **The row eraser returns no leakage of the actual prefix.** The prefix keeps a valid original
index and fresh row scratch (the column preparation and the inverse transform do not touch them),
and the row eraser does not touch the column work, which is all that is left of the leakage. The
global condition fails here on dummy labels (`global_no_return_fails`). -/
theorem prefix_three :
    (basisEmb (pt₃ (L := L) (nR := nR) (κ := κ) (Wc := Wc) i₀ c₀ r₀))ᴴ * gate₃ (Wc := Wc) Rprep *
        (1 - basisEmb (pt₁ (L := L) (nR := nR) (s := s) (κ := κ) (Wr := Wr) c₀ r₀) *
          (basisEmb (pt₁ (L := L) (nR := nR) (s := s) (κ := κ) (Wr := Wr) c₀ r₀))ᴴ) *
        (gate₂ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * (gate₁ (Wr := Wr) Cprep * basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀))) = 0 := by
  refine prefix_of_projectors
    (PR := indMat fun y : EncReg L nR s κ Wc Wr =>
      y.1.isLeft = true ∧ y.2.2.1 = r₀ ∧ y.2.2.2 = false)
    (PQ := indMat fun y : EncReg L nR s κ Wc Wr => y.2.1.2 = c₀)
    (indMat_mul_comm _ _) (indMat_conjTranspose _) ?_ ?_ ?_ ?_
  · rw [indMat_mul_indMat, basisEmb_mul_conjTranspose (pt₁_injective c₀ r₀) _ (range_pt₁ c₀ r₀)]
  · refine indMat_mul_of_preserves ?_ (indMat_mul_of_preserves ?_ (indMat_mul_basisEmb ?_))
    · refine regGate_preserves _ _ _ fun y y' _ h2 => ?_
      simp only [eqPh, Equiv.coe_fn_mk, Prod.mk.injEq] at h2
      obtain ⟨-, hi, hrg⟩ := h2
      rw [hi, hrg]
    · refine regGate_preserves _ _ _ fun y y' h1 h2 => ?_
      simp only [Equiv.refl_apply] at h1 h2
      rw [h1, h2]
    · exact fun x => ⟨rfl, rfl, rfl⟩
  · refine indMat_commute (regGate_preserves _ _ _ fun y y' _ h2 => ?_)
    simp only [eqRow, Equiv.coe_fn_mk, Prod.mk.injEq] at h2
    rw [h2.1]
  · exact indMat_mul_basisEmb fun t => rfl

/-- **The degree test returns no leakage of the actual prefix.** The degree flag is fresh before
the test (no earlier step touches it), and the test does not touch the index register, the column
work or the row scratch. The global condition fails on a set degree flag at an out-of-range
degree. -/
theorem prefix_four :
    (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ * gate₄ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
        (1 - basisEmb (pt₃ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀) *
          (basisEmb (pt₃ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ) *
        (gate₃ (Wc := Wc) Rprep * (gate₂ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * (gate₁ (Wr := Wr) Cprep * basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)))) =
      0 := by
  refine prefix_of_projectors
    (PR := indMat fun y : EncReg L nR s κ Wc Wr => y.2.2.2 = false)
    (PQ := indMat fun y : EncReg L nR s κ Wc Wr => y.1 = i₀ ∧ y.2.1.2 = c₀ ∧ y.2.2.1 = r₀)
    (indMat_mul_comm _ _) (indMat_conjTranspose _) ?_ ?_ ?_ ?_
  · rw [indMat_mul_indMat, basisEmb_mul_conjTranspose (pt₃_injective i₀ c₀ r₀) _ (range_pt₃ c₀ r₀ i₀)]
  · refine indMat_mul_of_preserves ?_ (indMat_mul_of_preserves ?_
      (indMat_mul_of_preserves ?_ (indMat_mul_basisEmb ?_)))
    · refine regGate_preserves _ _ _ fun y y' _ h2 => ?_
      simp only [eqRow, Equiv.coe_fn_mk, Prod.mk.injEq] at h2
      rw [h2.2]
    · refine regGate_preserves _ _ _ fun y y' _ h2 => ?_
      simp only [eqPh, Equiv.coe_fn_mk, Prod.mk.injEq] at h2
      rw [h2.2.2]
    · refine regGate_preserves _ _ _ fun y y' _ h2 => ?_
      simp only [Equiv.refl_apply] at h2
      rw [h2]
    · exact fun x => rfl
  · refine indMat_commute (regGate_preserves _ _ _ fun y y' _ h2 => ?_)
    simp only [eqDeg, Equiv.coe_fn_mk, Prod.mk.injEq] at h2
    obtain ⟨hi, hc, hr⟩ := h2
    rw [hi, hc, hr]
  · exact indMat_mul_basisEmb fun p => ⟨rfl, rfl, rfl⟩

/-- After the degree test the Fourier transform returns no leakage (it touches only the phase). -/
theorem prefix_five :
    (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ * gate₅ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
        (1 - basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀) *
          (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ) *
        (gate₄ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * (gate₃ (Wc := Wc) Rprep * (gate₂ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * (gate₁ (Wr := Wr) Cprep *
          basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀))))) = 0 := by
  refine prefix_of_projectors (PR := 1)
    (PQ := indMat fun y : EncReg L nR s κ Wc Wr =>
      y.1 = i₀ ∧ y.2.1.1.2.1 = 0 ∧ y.2.1.2 = c₀ ∧ y.2.2.1 = r₀ ∧ y.2.2.2 = false)
    (by rw [Matrix.one_mul, Matrix.mul_one]) (indMat_conjTranspose _) ?_ (Matrix.one_mul _) ?_ ?_
  · rw [basisEmb_mul_conjTranspose (pt₄_injective i₀ c₀ r₀) _ (range_pt₄ c₀ r₀ i₀), Matrix.one_mul]
  · refine indMat_commute (regGate_preserves _ _ _ fun y y' _ h2 => ?_)
    simp only [eqPh, Equiv.coe_fn_mk, Prod.mk.injEq] at h2
    obtain ⟨⟨hma, hc⟩, hi, hrg⟩ := h2
    rw [hma, hc, hi, hrg]
  · exact indMat_mul_basisEmb fun p => ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### The encoder bound on registers -/

omit [Fintype κ] [DecidableEq κ] [Fintype Wc] [DecidableEq Wc] [Fintype Wr] [DecidableEq Wr] in
theorem fourierMat_mem_unitaryGroup : fourierMat (L := L) (nR := nR) ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact mul_eq_one_comm.1 fourierMat_isometry

/-- The five-gate encoder circuit is unitary when its two preparations are. -/
theorem encoder_registers_mem_unitaryGroup (hC : ∀ i, Cprep i ∈ unitaryGroup _ ℂ)
    (hR : ∀ t, Rprep t ∈ unitaryGroup _ ℂ) :
    gate₅ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
        gate₄ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₃ (Wc := Wc) Rprep *
        gate₂ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₁ (Wr := Wr) Cprep ∈
      unitaryGroup (EncReg L nR s κ Wc Wr) ℂ := by
  have hF := fourierMat_mem_unitaryGroup (L := L) (nR := nR)
  have hFH : (fourierMat (L := L) (nR := nR))ᴴ ∈ unitaryGroup _ ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hF
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (regGate_mem_unitaryGroup _ fun _ => hF) (regGate_mem_unitaryGroup _ fun _ =>
      permMat_mem_unitaryGroup _)) (regGate_mem_unitaryGroup _ fun t => ?_))
    (regGate_mem_unitaryGroup _ fun _ => hFH)) (regGate_mem_unitaryGroup _ hC)
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem (hR t)

/-- **The encoder on registers**. If the clean side of the column preparation is
within `η/8` of the ideal column state for every valid input, and the clean side of the row
preparation is within `η/8` of the ideal row state for every `(w, m, a)`, the actual selected block
`K₀ = ι_G† W₅W₄W₃W₂W₁ ι_D` of the five-gate circuit on these registers satisfies
`‖2K₀ - 𝓔_L‖ ≤ η`. The prefix conditions of `selected_block_five` are proved from the wires
(`prefix_two` … `prefix_five`), and the selected blocks of the steps are computed
(`block_one` … `block_five`). -/
theorem encoder_registers {K : Code F s nR} {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} [CharP F 2] (hK : K.Valid) (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 ≤ η) (hR : ∀ t, Rprep t ∈ unitaryGroup _ ℂ)
    (hb : ∀ x, ∑ t, ‖Cprep (Sum.inl x) (t, c₀) (t₀, c₀) - prepCol (L := L) (nR := nR) K V x t‖ ^ 2 ≤
      (η / 8) ^ 2)
    (hψ : ∀ t, ∑ y, ‖Rprep t (y, r₀) (i₀, r₀) - rowAmp (s := s) K t.1 t.2.1 t.2.2 y‖ ^ 2 ≤
      (η / 8) ^ 2) :
    ‖(2 : ℂ) • ((basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ *
        (gate₅ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
          gate₄ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₃ (Wc := Wc) Rprep *
          gate₂ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₁ (Wr := Wr) Cprep) *
        basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)) - binInFieldMap K.coord K.α V L‖ ≤ η := by
  rw [selected_block_five (prefix_two t₀ c₀ r₀ Cprep) (prefix_three t₀ c₀ r₀ i₀ Cprep Rprep)
    (prefix_four t₀ c₀ r₀ i₀ Cprep Rprep) (prefix_five t₀ c₀ r₀ i₀ Cprep Rprep),
    block_five, block_four, block_three, block_two, block_one]
  have hψ1 : ∀ t, ∑ y, ‖Rprep t (y, r₀) (i₀, r₀)‖ ^ 2 ≤ 1 :=
    fun t => sum_col_sq_le_of_unitary (hR t) r₀ (i₀, r₀)
  have h0 : (0 : ℝ) ≤ η / 8 := by linarith
  exact physical_in_encoder (ψ := fun t y => Rprep t (y, r₀) (i₀, r₀))
    (b := fun x t => Cprep (Sum.inl x) (t, c₀) (t₀, c₀)) hK hV hD hb norm_iftStep_le
    (by rw [sub_self, norm_zero]; exact h0) hψ1 hψ norm_ftStep_le (by rw [sub_self, norm_zero]; exact h0)

/-! ### The output encoder on registers -/

/-- (6) The relabelling `z ↦ -z` of the phase register, which ends the output encoder. -/
noncomputable def gate₆ : Matrix (EncReg L nR s κ Wc Wr) (EncReg L nR s κ Wc Wr) ℂ :=
  regGate eqPh fun _ => permMat (Equiv.neg (BGrid L nR))

theorem block_six :
    (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ * gate₆ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
        basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀) =
      negPhase (L := L) (nR := nR) (κ := κ) := by
  rw [basisEmb_compress]
  ext ⟨z, a⟩ ⟨w, a'⟩
  simp only [Matrix.of_apply, gate₆, regGate_apply, negPhase, pt₄, eqPh, Equiv.coe_fn_mk, permMat,
    Equiv.neg_apply]
  have h3 : (w = -z) ↔ (z = -w) := by
    constructor <;> intro h <;> rw [h, neg_neg]
  by_cases h1 : a = a'
  · subst h1; simp only [h3]; by_cases h2 : z = -w <;> simp [h2]
  · simp [h1, Ne.symm h1]

theorem prefix_six {Z : Type*} [Fintype Z] (F : Matrix (EncReg L nR s κ Wc Wr) Z ℂ) :
    (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ * gate₆ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
        (1 - basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀) *
          (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ) * F = 0 := by
  refine prefix_of_projectors (PR := 1)
    (PQ := indMat fun y : EncReg L nR s κ Wc Wr =>
      y.1 = i₀ ∧ y.2.1.1.2.1 = 0 ∧ y.2.1.2 = c₀ ∧ y.2.2.1 = r₀ ∧ y.2.2.2 = false)
    (by rw [Matrix.one_mul, Matrix.mul_one]) (indMat_conjTranspose _) ?_ (Matrix.one_mul _) ?_ ?_
  · rw [basisEmb_mul_conjTranspose (pt₄_injective i₀ c₀ r₀) _ (range_pt₄ c₀ r₀ i₀), Matrix.one_mul]
  · refine indMat_commute (regGate_preserves _ _ _ fun y y' _ h2 => ?_)
    simp only [eqPh, Equiv.coe_fn_mk, Prod.mk.injEq] at h2
    obtain ⟨⟨hma, hc⟩, hi, hrg⟩ := h2
    rw [hma, hc, hi, hrg]
  · exact indMat_mul_basisEmb fun p => ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The output encoder on registers**: the five gates built for `V†`, followed by the exact
relabelling `z ↦ -z`, have selected block with `‖2K₀ - 𝓡_L‖ ≤ η` under the same preparation
budgets. -/
theorem encoder_registers_out {K : Code F s nR} {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} [CharP F 2] (hK : K.Valid) (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 ≤ η) (hR : ∀ t, Rprep t ∈ unitaryGroup _ ℂ)
    (hb : ∀ x, ∑ t, ‖Cprep (Sum.inl x) (t, c₀) (t₀, c₀) - prepCol (L := L) (nR := nR) K Vᴴ x t‖ ^ 2 ≤
      (η / 8) ^ 2)
    (hψ : ∀ t, ∑ y, ‖Rprep t (y, r₀) (i₀, r₀) - rowAmp (s := s) K t.1 t.2.1 t.2.2 y‖ ^ 2 ≤
      (η / 8) ^ 2) :
    ‖(2 : ℂ) • ((basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ *
        (gate₆ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * (gate₅ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₄ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
          gate₃ (Wc := Wc) Rprep * gate₂ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₁ (Wr := Wr) Cprep)) *
        basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)) - binOutFieldMap K.coord K.α V L‖ ≤ η := by
  rw [Matrix.mul_assoc _ _ (basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)),
    Matrix.mul_assoc (gate₆ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr)) _ (basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)),
    compress_step (prefix_six c₀ r₀ i₀ _), block_six,
    ← Matrix.mul_assoc (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ,
    selected_block_five (prefix_two t₀ c₀ r₀ Cprep) (prefix_three t₀ c₀ r₀ i₀ Cprep Rprep)
      (prefix_four t₀ c₀ r₀ i₀ Cprep Rprep) (prefix_five t₀ c₀ r₀ i₀ Cprep Rprep),
    block_five, block_four, block_three, block_two, block_one]
  have hψ1 : ∀ t, ∑ y, ‖Rprep t (y, r₀) (i₀, r₀)‖ ^ 2 ≤ 1 :=
    fun t => sum_col_sq_le_of_unitary (hR t) r₀ (i₀, r₀)
  have h0 : (0 : ℝ) ≤ η / 8 := by linarith
  exact physical_out_encoder (ψ := fun t y => Rprep t (y, r₀) (i₀, r₀))
    (b := fun x t => Cprep (Sum.inl x) (t, c₀) (t₀, c₀)) hK hV hD hb norm_iftStep_le
    (by rw [sub_self, norm_zero]; exact h0) hψ1 hψ norm_ftStep_le (by rw [sub_self, norm_zero]; exact h0)

end Layout
section Stage

variable {L nR s : ℕ} {F : Type*} [Field F] [DecidableEq F] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Wc Wr CW : Type*} [Fintype Wc] [DecidableEq Wc] [Fintype Wr] [DecidableEq Wr]
  [Fintype CW] [DecidableEq CW]

def eqChild : EncReg L nR s κ Wc Wr × CW ≃ BGrid L nR × ((κ × CW) ×
    (((κ ⊕ Fin s) ⊕ Fin L) × ((Fin (L + 1) × Wc) × (Wr × Bool)))) where
  toFun y := (y.1.2.1.1.1, ((y.1.2.1.1.2.2, y.2), (y.1.1, ((y.1.2.1.1.2.1, y.1.2.1.2), y.1.2.2))))
  invFun z := ((z.2.2.1, (((z.1, (z.2.2.2.1.1, z.2.1.1)), z.2.2.2.1.2), z.2.2.2.2)), z.2.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The child, controlled by the phase `z`, on the retained index and its private work. -/
noncomputable def childGate (W : BGrid L nR → Matrix (κ × CW) (κ × CW) ℂ) :
    Matrix (EncReg L nR s κ Wc Wr × CW) (EncReg L nR s κ Wc Wr × CW) ℂ :=
  regGate eqChild W

/-- The child's block between the grid ports is `⊕_z A_z`, with `A_z` its own compressed block on
the retained index with zero private work. -/
theorem childGate_block (i₀ : (κ ⊕ Fin s) ⊕ Fin L) (c₀ : Wc) (r₀ : Wr) (cw₀ : CW)
    (W : BGrid L nR → Matrix (κ × CW) (κ × CW) ℂ) :
    (withZero (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀)) cw₀)ᴴ * childGate (Wc := Wc) (Wr := Wr) (s := s) W *
        withZero (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀)) cw₀ =
      ctrl fun z => Matrix.of fun a a' => W z (a, cw₀) (a', cw₀) := by
  rw [withZero_basisEmb, basisEmb_compress]
  ext ⟨z, a⟩ ⟨z', a'⟩
  simp only [Matrix.of_apply, childGate, regGate_apply, eqChild, Equiv.coe_fn_mk, pt₄, ctrl]
  by_cases h : z = z'
  · subst h; simp
  · simp [h]

variable (t₀ : BGrid L nR × (Fin (L + 1) × κ)) (c₀ : Wc) (r₀ : Wr) (i₀ : (κ ⊕ Fin s) ⊕ Fin L)
  (cw₀ : CW)

set_option maxHeartbeats 1000000 in
/-- **One stage on registers** (Appendices D.2 and E): the input encoder and the output encoder of
`encoder_registers`, lifted to the stage registers with the child's private work at zero, the
child as one circuit controlled by the phase register, and one round of amplification on each
encoder. If the clean sides of the four preparations are within `η/8` of the ideal column and row
states (for `V` and for `V†`) and the child's compressed blocks are within `α'` of `F(Z(z))`, the
compressed block of the stage is within `α' + 16(4^{-L} + η)` of `V`. -/
theorem stage_registers {K : Code F s nR} {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} [CharP F 2] (hK : K.Valid) (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) (hL1 : 1 ≤ L) {η α' : ℝ} (hη : 0 ≤ η)
    (hα' : 0 ≤ α')
    {Cin Cout : ((κ ⊕ Fin s) ⊕ Fin L) →
      Matrix ((BGrid L nR × (Fin (L + 1) × κ)) × Wc) ((BGrid L nR × (Fin (L + 1) × κ)) × Wc) ℂ}
    {Rin Rout : BGrid L nR × (Fin (L + 1) × κ) →
      Matrix (((κ ⊕ Fin s) ⊕ Fin L) × Wr) (((κ ⊕ Fin s) ⊕ Fin L) × Wr) ℂ}
    (hCin : ∀ i, Cin i ∈ unitaryGroup _ ℂ) (hCout : ∀ i, Cout i ∈ unitaryGroup _ ℂ)
    (hRin : ∀ t, Rin t ∈ unitaryGroup _ ℂ) (hRout : ∀ t, Rout t ∈ unitaryGroup _ ℂ)
    (hbin : ∀ x, ∑ t, ‖Cin (Sum.inl x) (t, c₀) (t₀, c₀) - prepCol (L := L) (nR := nR) K V x t‖ ^ 2 ≤
      (η / 8) ^ 2)
    (hbout : ∀ x, ∑ t, ‖Cout (Sum.inl x) (t, c₀) (t₀, c₀) - prepCol (L := L) (nR := nR) K Vᴴ x t‖ ^ 2 ≤
      (η / 8) ^ 2)
    (hψin : ∀ t, ∑ y, ‖Rin t (y, r₀) (i₀, r₀) - rowAmp (s := s) K t.1 t.2.1 t.2.2 y‖ ^ 2 ≤
      (η / 8) ^ 2)
    (hψout : ∀ t, ∑ y, ‖Rout t (y, r₀) (i₀, r₀) - rowAmp (s := s) K t.1 t.2.1 t.2.2 y‖ ^ 2 ≤
      (η / 8) ^ 2)
    {W : BGrid L nR → Matrix (κ × CW) (κ × CW) ℂ} (hW : ∀ z, W z ∈ unitaryGroup _ ℂ)
    (hz : ∀ z, ‖(Matrix.of fun a a' => W z (a, cw₀) (a', cw₀)) - feedback V (binPhase K.coord K.α z)‖ ≤ α') :
    ‖(withZero (basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)) cw₀)ᴴ *
        ((oaaRound (liftR (gate₆ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * (gate₅ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₄ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
            gate₃ (Wc := Wc) Rout * gate₂ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₁ (Wr := Wr) Cout)))
          (withZero (basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)) cw₀) (withZero (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀)) cw₀))ᴴ *
        childGate W *
        oaaRound (liftR (gate₅ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₄ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₃ (Wc := Wc) Rin *
            gate₂ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₁ (Wr := Wr) Cin))
          (withZero (basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)) cw₀) (withZero (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀)) cw₀)) *
        withZero (basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)) cw₀ - V‖ ≤ α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η) := by
  have hι₀ : (basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀))ᴴ * basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀) = 1 :=
    basisEmb_isometry (pt₀_injective t₀ c₀ r₀)
  have hι₄ : (basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ * basisEmb (pt₄ (L := L) (nR := nR) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀) = 1 :=
    basisEmb_isometry (pt₄_injective i₀ c₀ r₀)
  have hUin := encoder_registers_mem_unitaryGroup (Wc := Wc) Cin Rin hCin hRin
  have hUout : gate₆ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * (gate₅ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₄ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
      gate₃ (Wc := Wc) Rout * gate₂ (L := L) (nR := nR) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₁ (Wr := Wr) Cout) ∈
      unitaryGroup (EncReg L nR s κ Wc Wr) ℂ :=
    Submonoid.mul_mem _ (regGate_mem_unitaryGroup _ fun _ => permMat_mem_unitaryGroup _)
      (encoder_registers_mem_unitaryGroup (Wc := Wc) Cout Rout hCout hRout)
  have hin := encoder_registers t₀ c₀ r₀ i₀ Cin Rin hK hV hD hη hRin hbin hψin
  have hout := encoder_registers_out t₀ c₀ r₀ i₀ Cout Rout hK hV hD hη hRout hbout hψout
  rw [← liftR_compress (S := CW) _ _ _ cw₀] at hin hout
  exact stage_bound_coherent K.coord K.α hV hD hL1 (withZero_isometry hι₀ cw₀) (withZero_isometry hι₄ cw₀)
    (liftR_mem_unitaryGroup hUin) (liftR_mem_unitaryGroup hUout)
    (norm_le_one_of_mem_unitaryGroup (regGate_mem_unitaryGroup _ hW)) hα' hin hout
    (childGate_block i₀ c₀ r₀ cw₀ W) hz

end Stage

end Bin

end Refined

end LinearQuerySynthesis
