/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.OracleCircuit
import LinearQuerySynthesis.IntervalUnitary

/-!
# The encoder on a concrete register layout: register identities

The unamplified input encoder at one fixed history, on explicit registers: the padded index
register `(κ ⊕ Fin s) ⊕ Fin L`; the phase, degree and output-index registers with the column work
(failure flag and scratch, type `Wc`); the row scratch (type `Wr`) and the degree flag. Its five
gates are

1. the column preparation `Cprep i`, controlled by the index, on the phase/degree/output registers
   and the column work;
2. the inverse Fourier transform on the phase register;
3. the inverse row preparation `(Rprep t)†`, controlled by `t = (w, m, a)`, on the index register
   and the row scratch;
4. the exact degree test `degPerm`: subtract `degIn w` from the degree register when it is in
   range, flip the degree flag when it is not;
5. the Fourier transform on the phase register.

The ports are embeddings of basis states (`basisEmb`) with every work register at zero.

* `basisEmb_compress`: compressed blocks between basis embeddings are matrix elements.
* `prefix_of_projectors`: the no-return condition on the actual prefix follows from two commuting
  projectors: a reachable set `R` containing the prefix and a set `Q` preserved by the step and
  containing its clean output, whose intersection is the clean input.
* The wire facts: every step preserves the work registers it does not touch (`regGate_preserves`),
  while `prefix_two` and `prefix_three` establish the reachability arguments keeping the index valid,
  the row scratch fresh up to row erasure, and the degree flag fresh up to the degree test. Together
  these give the four prefix conditions (`prefix_two` … `prefix_five`), although the row eraser
  violates the global condition on dummy labels and the degree test on a set degree flag.
* `block_one` … `block_five`: the selected blocks of the steps are the column states, `iftStep`,
  the row functionals, `eraseDegStep` (with its zero rows at out-of-range degrees) and `ftStep`.
* **`encoder_registers`**: if the clean sides of the column and row preparations are within `η/8`
  of the ideal column states and row states, the actual selected block of the five-gate circuit
  satisfies `‖2K₀ - 𝓔_L‖ ≤ η`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

section Basis

variable {X X' Y : Type*} [Fintype X] [Fintype X'] [Fintype Y] [DecidableEq X] [DecidableEq X']
  [DecidableEq Y]

/-- The embedding of basis states `|x⟩ ↦ |e x⟩`. -/
def basisEmb (e : X → Y) : Matrix Y X ℂ := Matrix.of fun y x => if y = e x then 1 else 0

/-- Compressed blocks between basis embeddings are matrix elements. -/
theorem basisEmb_compress (e : X → Y) (e' : X' → Y) (W : Matrix Y Y ℂ) :
    (basisEmb e')ᴴ * W * basisEmb e = Matrix.of fun x' x => W (e' x') (e x) := by
  ext x' x
  simp only [Matrix.mul_apply, conjTranspose_apply, basisEmb, Matrix.of_apply]
  rw [Finset.sum_eq_single (e x)]
  · rw [Finset.sum_eq_single (e' x')]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  · intro y _ hy; simp [hy]
  · simp

theorem basisEmb_isometry {e : X → Y} (he : Function.Injective e) :
    (basisEmb e)ᴴ * basisEmb e = 1 := by
  have h := basisEmb_compress e e (1 : Matrix Y Y ℂ)
  rw [Matrix.mul_one] at h
  rw [h]; ext x' x; simp [Matrix.one_apply, he.eq_iff]

/-- The projector onto the basis states in `S`. -/
def indMat (S : Y → Prop) [DecidablePred S] : Matrix Y Y ℂ :=
  diagonal fun y => if S y then 1 else 0

theorem indMat_congr {S S' : Y → Prop} [DecidablePred S] [DecidablePred S']
    (h : ∀ y, S y ↔ S' y) : indMat S = indMat S' := by
  ext y y'
  simp only [indMat, diagonal_apply]
  by_cases hy : S y
  · simp [hy, (h y).1 hy]
  · have hy' : ¬ S' y := fun h' => hy ((h y).2 h')
    simp [hy, hy']

theorem indMat_true : indMat (fun _ : Y => True) = 1 := by
  ext y y'; simp [indMat, diagonal_apply, Matrix.one_apply]

theorem indMat_conjTranspose (S : Y → Prop) [DecidablePred S] : (indMat S)ᴴ = indMat S := by
  ext y y'
  simp only [indMat, conjTranspose_apply, diagonal_apply]
  by_cases h : y = y'
  · subst h; by_cases hS : S y <;> simp [hS]
  · simp [h, Ne.symm h]

theorem indMat_mul_indMat (S S' : Y → Prop) [DecidablePred S] [DecidablePred S'] :
    indMat S * indMat S' = indMat fun y => S y ∧ S' y := by
  rw [indMat, indMat, indMat, diagonal_mul_diagonal]
  congr 1; funext y
  by_cases h1 : S y <;> by_cases h2 : S' y <;> simp [h1, h2]

theorem indMat_mul_comm (S S' : Y → Prop) [DecidablePred S] [DecidablePred S'] :
    indMat S * indMat S' = indMat S' * indMat S := by
  rw [indMat_mul_indMat, indMat_mul_indMat]
  exact indMat_congr fun y => and_comm

theorem indMat_mul_basisEmb {S : Y → Prop} [DecidablePred S] {e : X → Y} (h : ∀ x, S (e x)) :
    indMat S * basisEmb e = basisEmb e := by
  ext y x
  rw [indMat, Matrix.diagonal_mul]
  simp only [basisEmb, Matrix.of_apply]
  by_cases hy : y = e x
  · subst hy; simp [h x]
  · simp [hy]

theorem basisEmb_mul_conjTranspose {e : X → Y} (he : Function.Injective e) (S : Y → Prop)
    [DecidablePred S] (hS : ∀ y, S y ↔ ∃ x, e x = y) :
    basisEmb e * (basisEmb e)ᴴ = indMat S := by
  ext y y'
  simp only [Matrix.mul_apply, conjTranspose_apply, basisEmb, indMat, Matrix.of_apply,
    diagonal_apply]
  by_cases hy : S y
  · obtain ⟨x, rfl⟩ := (hS _).1 hy
    rw [Finset.sum_eq_single x]
    · by_cases h : y' = e x
      · simp [h, hy]
      · simp [h, Ne.symm h]
    · intro x' _ hx'
      have : ¬ e x = e x' := fun h => hx' (he h).symm
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hy]
    · intro x _
      have : ¬ y = e x := fun h => hy ((hS y).2 ⟨x, h.symm⟩)
      simp [this]

/-- A gate preserves the set `S` if it has no matrix elements between `S` and its complement. -/
def Preserves (W : Matrix Y Y ℂ) (S : Y → Prop) : Prop := ∀ y y', W y y' ≠ 0 → (S y ↔ S y')

theorem indMat_commute {W : Matrix Y Y ℂ} {S : Y → Prop} [DecidablePred S]
    (hW : Preserves W S) : W * indMat S = indMat S * W := by
  ext y y'
  rw [indMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : W y y' = 0
  · simp [h]
  · have := hW y y' h
    by_cases hy : S y
    · simp [hy, this.1 hy]
    · have hy' : ¬ S y' := fun h' => hy (this.2 h')
      simp [hy, hy']

/-- A step preserving `S` keeps a prefix inside `S`. -/
theorem indMat_mul_of_preserves {Z : Type*} [Fintype Z] {W : Matrix Y Y ℂ} {S : Y → Prop}
    [DecidablePred S] (hW : Preserves W S) {F : Matrix Y Z ℂ} (hF : indMat S * F = F) :
    indMat S * (W * F) = W * F := by
  rw [← Matrix.mul_assoc, ← indMat_commute hW, Matrix.mul_assoc, hF]

end Basis

section Projectors

variable {Y X X' Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype X] [Fintype X'] [Fintype Z]

/-- **The no-return condition from two commuting projectors.** If the clean input projector is
`P_R P_Q`, the actual prefix lies in the range of `P_R`, the step commutes with the Hermitian
projector `P_Q`, and the clean output lies in the range of `P_Q`, then the step returns no leakage of
the prefix: `ι'† W (1 - ι ι†) F = 0`. -/
theorem prefix_of_projectors {ι : Matrix Y X ℂ} {ι' : Matrix Y X' ℂ} {W PR PQ : Matrix Y Y ℂ}
    {F : Matrix Y Z ℂ} (hRQ : PR * PQ = PQ * PR) (hQh : PQᴴ = PQ) (hι : ι * ιᴴ = PR * PQ)
    (hF : PR * F = F) (hW : W * PQ = PQ * W) (hι' : PQ * ι' = ι') :
    ι'ᴴ * W * (1 - ι * ιᴴ) * F = 0 := by
  have h1 : ι'ᴴ * PQ = ι'ᴴ := by
    have := congrArg conjTranspose hι'
    rwa [conjTranspose_mul, hQh] at this
  have h2 : ι * ιᴴ * F = PQ * F := by rw [hι, hRQ, Matrix.mul_assoc, hF]
  have e : ι'ᴴ * W * (1 - ι * ιᴴ) * F = ι'ᴴ * W * F - ι'ᴴ * W * (ι * ιᴴ * F) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [e, h2]
  have h3 : ι'ᴴ * W * (PQ * F) = ι'ᴴ * W * F := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc ι'ᴴ W PQ, hW, ← Matrix.mul_assoc, h1]
  rw [h3, sub_self]

end Projectors

section RegGate

variable {Y C Z S : Type*} [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C] [Fintype Z]
  [DecidableEq Z] [Fintype S] [DecidableEq S]

/-- A gate acting on the register `Z`, controlled by `C`, with the identity on `S`; the
equivalence `e : Y ≃ C × (Z × S)` says where these registers are. -/
noncomputable def regGate (e : Y ≃ C × (Z × S)) (U : C → Matrix Z Z ℂ) : Matrix Y Y ℂ :=
  (ctrl fun c => (liftR (U c) : Matrix (Z × S) (Z × S) ℂ)).submatrix e e

theorem regGate_apply (e : Y ≃ C × (Z × S)) (U : C → Matrix Z Z ℂ) (y y' : Y) :
    regGate e U y y' = if (e y).1 = (e y').1 ∧ (e y).2.2 = (e y').2.2 then
      U (e y).1 (e y).2.1 (e y').2.1 else 0 := by
  simp only [regGate, Matrix.submatrix_apply, ctrl, liftR, Matrix.of_apply]
  by_cases h1 : (e y).1 = (e y').1 <;> by_cases h2 : (e y).2.2 = (e y').2.2 <;> simp [h1, h2]

theorem regGate_mem_unitaryGroup (e : Y ≃ C × (Z × S)) {U : C → Matrix Z Z ℂ}
    (hU : ∀ c, U c ∈ unitaryGroup Z ℂ) : regGate e U ∈ unitaryGroup Y ℂ := by
  have h := ctrl_mem_unitaryGroup fun c => liftR_mem_unitaryGroup (R := S) (hU c)
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at h ⊢
  rw [regGate, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h,
    Matrix.submatrix_one_equiv]

/-- A register gate preserves every set that depends only on its control and its untouched
registers. -/
theorem regGate_preserves (e : Y ≃ C × (Z × S)) (U : C → Matrix Z Z ℂ) (T : Y → Prop)
    (hT : ∀ y y', (e y).1 = (e y').1 → (e y).2.2 = (e y').2.2 → (T y ↔ T y')) :
    Preserves (regGate e U) T := by
  intro y y' h
  rw [regGate_apply] at h
  by_cases hc : (e y).1 = (e y').1 ∧ (e y).2.2 = (e y').2.2
  · exact hT y y' hc.1 hc.2
  · exact absurd (by simp [hc]) h

end RegGate

section Layout

variable {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Wc Wr : Type*} [Fintype Wc] [DecidableEq Wc] [Fintype Wr] [DecidableEq Wr]

/-- The registers of one unamplified encoder at a fixed history: the padded index register; the
phase, degree and output-index registers with the column work; the row scratch and the degree
flag. -/
abbrev EncReg (M L s : ℕ) (κ Wc Wr : Type*) :=
  ((κ ⊕ Fin s) ⊕ Fin L) × (((Grid M L × (Fin (L + 1) × κ)) × Wc) × (Wr × Bool))

set_option synthInstance.maxSize 512 in
instance instDecidableEqEncReg : DecidableEq (EncReg M L s κ Wc Wr) :=
  inferInstanceAs (DecidableEq (((κ ⊕ Fin s) ⊕ Fin L) ×
    (((Grid M L × (Fin (L + 1) × κ)) × Wc) × (Wr × Bool))))

set_option synthInstance.maxSize 512 in
instance instFintypeEncReg : Fintype (EncReg M L s κ Wc Wr) :=
  inferInstanceAs (Fintype (((κ ⊕ Fin s) ⊕ Fin L) ×
    (((Grid M L × (Fin (L + 1) × κ)) × Wc) × (Wr × Bool))))

/-- The data port: input `x` with fresh target registers `t₀` and all work at zero. -/
def pt₀ (t₀ : Grid M L × (Fin (L + 1) × κ)) (c₀ : Wc) (r₀ : Wr) (x : κ ⊕ Fin s) :
    EncReg M L s κ Wc Wr := (Sum.inl x, ((t₀, c₀), (r₀, false)))

/-- After the column preparation: valid index, any target state, all work at zero. -/
def pt₁ (c₀ : Wc) (r₀ : Wr) (p : (κ ⊕ Fin s) × (Grid M L × (Fin (L + 1) × κ))) :
    EncReg M L s κ Wc Wr := (Sum.inl p.1, ((p.2, c₀), (r₀, false)))

/-- After the row erasure: index register cleared to `i₀`. -/
def pt₃ (i₀ : (κ ⊕ Fin s) ⊕ Fin L) (c₀ : Wc) (r₀ : Wr) (t : Grid M L × (Fin (L + 1) × κ)) :
    EncReg M L s κ Wc Wr := (i₀, ((t, c₀), (r₀, false)))

/-- After the degree erasure: degree register cleared to `0`. -/
def pt₄ (i₀ : (κ ⊕ Fin s) ⊕ Fin L) (c₀ : Wc) (r₀ : Wr) (p : Grid M L × κ) :
    EncReg M L s κ Wc Wr := (i₀, (((p.1, (0, p.2)), c₀), (r₀, false)))

theorem pt₀_injective (t₀ : Grid M L × (Fin (L + 1) × κ)) (c₀ : Wc) (r₀ : Wr) :
    Function.Injective (pt₀ (s := s) t₀ c₀ r₀) := by
  intro x x' h; simpa [pt₀] using h

theorem pt₁_injective (c₀ : Wc) (r₀ : Wr) :
    Function.Injective (pt₁ (M := M) (L := L) (s := s) (κ := κ) c₀ r₀) := by
  rintro ⟨x, t⟩ ⟨x', t'⟩ h; simp only [pt₁, Prod.mk.injEq, Sum.inl.injEq] at h
  rw [h.1, h.2.1.1]

theorem pt₃_injective (i₀ : (κ ⊕ Fin s) ⊕ Fin L) (c₀ : Wc) (r₀ : Wr) :
    Function.Injective (pt₃ (M := M) (L := L) (κ := κ) i₀ c₀ r₀) := by
  intro t t' h; simp only [pt₃, Prod.mk.injEq] at h; exact h.2.1.1

theorem pt₄_injective (i₀ : (κ ⊕ Fin s) ⊕ Fin L) (c₀ : Wc) (r₀ : Wr) :
    Function.Injective (pt₄ (M := M) (L := L) (κ := κ) i₀ c₀ r₀) := by
  rintro ⟨w, a⟩ ⟨w', a'⟩ h; simp only [pt₄, Prod.mk.injEq] at h
  rw [h.2.1.1.1, h.2.1.1.2.2]

/-- The phase register, everything else untouched. -/
def eqPh : EncReg M L s κ Wc Wr ≃
    Unit × (Grid M L × (((Fin (L + 1) × κ) × Wc) × (((κ ⊕ Fin s) ⊕ Fin L) × (Wr × Bool)))) where
  toFun y := ((), (y.2.1.1.1, ((y.2.1.1.2, y.2.1.2), (y.1, y.2.2))))
  invFun z := (z.2.2.2.1, (((z.2.1, z.2.2.1.1), z.2.2.1.2), z.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The row eraser: controlled by the target registers, on the index register and row scratch. -/
def eqRow : EncReg M L s κ Wc Wr ≃
    (Grid M L × (Fin (L + 1) × κ)) × ((((κ ⊕ Fin s) ⊕ Fin L) × Wr) × (Wc × Bool)) where
  toFun y := (y.2.1.1, ((y.1, y.2.2.1), (y.2.1.2, y.2.2.2)))
  invFun z := (z.2.1.1, ((z.1, z.2.2.1), (z.2.1.2, z.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The degree test: on the target registers and the degree flag. -/
def eqDeg : EncReg M L s κ Wc Wr ≃
    Unit × (((Grid M L × (Fin (L + 1) × κ)) × Bool) × (((κ ⊕ Fin s) ⊕ Fin L) × (Wc × Wr))) where
  toFun y := ((), ((y.2.1.1, y.2.2.2), (y.1, (y.2.1.2, y.2.2.1))))
  invFun z := (z.2.2.1, ((z.2.1.1, z.2.2.2.1), (z.2.2.2.2, z.2.1.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exact degree test: subtract `degIn w` from the degree register when it is in range, and
flip the degree flag when it is not. -/
def degPerm : Equiv.Perm ((Grid M L × (Fin (L + 1) × κ)) × Bool) where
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
    Matrix ((Grid M L × (Fin (L + 1) × κ)) × Wc) ((Grid M L × (Fin (L + 1) × κ)) × Wc) ℂ) :
    Matrix (EncReg M L s κ Wc Wr) (EncReg M L s κ Wc Wr) ℂ :=
  regGate (Equiv.refl _) Cprep

/-- (2) The inverse Fourier transform on the phase register. -/
noncomputable def gate₂ : Matrix (EncReg M L s κ Wc Wr) (EncReg M L s κ Wc Wr) ℂ :=
  regGate eqPh fun _ => (fourierMat (M := M) (L := L))ᴴ

/-- (3) The inverse row preparation, controlled by `t = (w, m, a)`. -/
noncomputable def gate₃ (Rprep : Grid M L × (Fin (L + 1) × κ) →
    Matrix (((κ ⊕ Fin s) ⊕ Fin L) × Wr) (((κ ⊕ Fin s) ⊕ Fin L) × Wr) ℂ) :
    Matrix (EncReg M L s κ Wc Wr) (EncReg M L s κ Wc Wr) ℂ :=
  regGate eqRow fun t => (Rprep t)ᴴ

/-- (4) The exact degree test. -/
noncomputable def gate₄ : Matrix (EncReg M L s κ Wc Wr) (EncReg M L s κ Wc Wr) ℂ :=
  regGate eqDeg fun _ => permMat degPerm

/-- (5) The Fourier transform on the phase register. -/
noncomputable def gate₅ : Matrix (EncReg M L s κ Wc Wr) (EncReg M L s κ Wc Wr) ℂ :=
  regGate eqPh fun _ => fourierMat (M := M) (L := L)

variable (t₀ : Grid M L × (Fin (L + 1) × κ)) (c₀ : Wc) (r₀ : Wr) (i₀ : (κ ⊕ Fin s) ⊕ Fin L)
variable (Cprep : ((κ ⊕ Fin s) ⊕ Fin L) →
    Matrix ((Grid M L × (Fin (L + 1) × κ)) × Wc) ((Grid M L × (Fin (L + 1) × κ)) × Wc) ℂ)
variable (Rprep : Grid M L × (Fin (L + 1) × κ) →
    Matrix (((κ ⊕ Fin s) ⊕ Fin L) × Wr) (((κ ⊕ Fin s) ⊕ Fin L) × Wr) ℂ)

/-- (1) The selected block of the column preparation is the family of clean column states. -/
theorem block_one :
    (basisEmb (pt₁ (M := M) (L := L) (s := s) (κ := κ) (Wr := Wr) c₀ r₀))ᴴ * gate₁ Cprep *
        basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀) =
      colCtrl fun (x : κ ⊕ Fin s) (t : Grid M L × (Fin (L + 1) × κ)) =>
        Cprep (Sum.inl x) (t, c₀) (t₀, c₀) := by
  rw [basisEmb_compress]
  ext ⟨x, t⟩ x'
  simp only [Matrix.of_apply, gate₁, regGate_apply, colCtrl, pt₀, pt₁, Equiv.refl_apply]
  by_cases h : x = x'
  · subst h; simp
  · simp [h]

/-- (2) The selected block of the inverse Fourier transform is `iftStep`. -/
theorem block_two :
    (basisEmb (pt₁ (M := M) (L := L) (s := s) (κ := κ) (Wr := Wr) c₀ r₀))ᴴ * gate₂ *
        basisEmb (pt₁ (M := M) (L := L) (s := s) (κ := κ) (Wr := Wr) c₀ r₀) =
      iftStep (M := M) (L := L) (κ := κ) (s := s) := by
  rw [basisEmb_compress]
  ext ⟨x, w, ma⟩ ⟨x', w', ma'⟩
  simp only [Matrix.of_apply, gate₂, regGate_apply, iftStep, pt₁, eqPh, Equiv.coe_fn_mk,
    conjTranspose_apply, fourierMat, star_mul', star_gridNorm]
  by_cases h1 : x = x' <;> by_cases h2 : ma = ma' <;> simp [h1, h2]

/-- (3) The selected block of the inverse row preparation is the family of row functionals
`⟨0|R_t†` restricted to the embedded valid labels. -/
theorem block_three :
    (basisEmb (pt₃ (M := M) (L := L) (κ := κ) (Wc := Wc) i₀ c₀ r₀))ᴴ * gate₃ Rprep *
        basisEmb (pt₁ (M := M) (L := L) (s := s) (κ := κ) (Wr := Wr) c₀ r₀) =
      rowCtrl fun (t : Grid M L × (Fin (L + 1) × κ)) (x : κ ⊕ Fin s) =>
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
    (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ * gate₄ *
        basisEmb (pt₃ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀) =
      eraseDegStep (M := M) (L := L) (κ := κ) := by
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
    (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ * gate₅ *
        basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀) =
      ftStep (M := M) (L := L) (κ := κ) := by
  rw [basisEmb_compress]
  ext ⟨z, a⟩ ⟨w, a'⟩
  simp only [Matrix.of_apply, gate₅, regGate_apply, ftStep, pt₄, eqPh, Equiv.coe_fn_mk, fourierMat]
  by_cases h : a = a' <;> simp [h]

/-! ### The wire facts and the prefix conditions -/

theorem range_pt₁ (y : EncReg M L s κ Wc Wr) :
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

theorem range_pt₃ (y : EncReg M L s κ Wc Wr) :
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

theorem range_pt₄ (y : EncReg M L s κ Wc Wr) :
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
    (basisEmb (pt₁ (M := M) (L := L) (s := s) (κ := κ) (Wr := Wr) c₀ r₀))ᴴ * gate₂ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
        (1 - basisEmb (pt₁ (M := M) (L := L) (s := s) (κ := κ) (Wr := Wr) c₀ r₀) *
          (basisEmb (pt₁ (M := M) (L := L) (s := s) (κ := κ) (Wr := Wr) c₀ r₀))ᴴ) *
        (gate₁ (Wr := Wr) Cprep * basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)) = 0 := by
  refine prefix_of_projectors (PR := 1)
    (PQ := indMat fun y : EncReg M L s κ Wc Wr =>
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
    (basisEmb (pt₃ (M := M) (L := L) (κ := κ) (Wc := Wc) i₀ c₀ r₀))ᴴ * gate₃ (Wc := Wc) Rprep *
        (1 - basisEmb (pt₁ (M := M) (L := L) (s := s) (κ := κ) (Wr := Wr) c₀ r₀) *
          (basisEmb (pt₁ (M := M) (L := L) (s := s) (κ := κ) (Wr := Wr) c₀ r₀))ᴴ) *
        (gate₂ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * (gate₁ (Wr := Wr) Cprep * basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀))) = 0 := by
  refine prefix_of_projectors
    (PR := indMat fun y : EncReg M L s κ Wc Wr =>
      y.1.isLeft = true ∧ y.2.2.1 = r₀ ∧ y.2.2.2 = false)
    (PQ := indMat fun y : EncReg M L s κ Wc Wr => y.2.1.2 = c₀)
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
    (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ * gate₄ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
        (1 - basisEmb (pt₃ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀) *
          (basisEmb (pt₃ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ) *
        (gate₃ (Wc := Wc) Rprep * (gate₂ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * (gate₁ (Wr := Wr) Cprep * basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)))) =
      0 := by
  refine prefix_of_projectors
    (PR := indMat fun y : EncReg M L s κ Wc Wr => y.2.2.2 = false)
    (PQ := indMat fun y : EncReg M L s κ Wc Wr => y.1 = i₀ ∧ y.2.1.2 = c₀ ∧ y.2.2.1 = r₀)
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
    (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ * gate₅ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
        (1 - basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀) *
          (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ) *
        (gate₄ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * (gate₃ (Wc := Wc) Rprep * (gate₂ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * (gate₁ (Wr := Wr) Cprep *
          basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀))))) = 0 := by
  refine prefix_of_projectors (PR := 1)
    (PQ := indMat fun y : EncReg M L s κ Wc Wr =>
      y.1 = i₀ ∧ y.2.1.1.2.1 = 0 ∧ y.2.1.2 = c₀ ∧ y.2.2.1 = r₀ ∧ y.2.2.2 = false)
    (by rw [Matrix.one_mul, Matrix.mul_one]) (indMat_conjTranspose _) ?_ (Matrix.one_mul _) ?_ ?_
  · rw [basisEmb_mul_conjTranspose (pt₄_injective i₀ c₀ r₀) _ (range_pt₄ c₀ r₀ i₀), Matrix.one_mul]
  · refine indMat_commute (regGate_preserves _ _ _ fun y y' _ h2 => ?_)
    simp only [eqPh, Equiv.coe_fn_mk, Prod.mk.injEq] at h2
    obtain ⟨⟨hma, hc⟩, hi, hrg⟩ := h2
    rw [hma, hc, hi, hrg]
  · exact indMat_mul_basisEmb fun p => ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### The encoder bound on registers -/

omit [NeZero M] [Fintype κ] [DecidableEq κ] [Fintype Wc] [DecidableEq Wc] in
/-- A column of a unitary restricted to one value of a register has squared norm at most `1`. -/
theorem sum_col_sq_le_of_unitary {Z S : Type*} [Fintype Z] [DecidableEq Z] [Fintype S]
    [DecidableEq S] {U : Matrix (Z × S) (Z × S) ℂ} (hU : U ∈ unitaryGroup _ ℂ) (s₀ : S)
    (q : Z × S) : ∑ z, ‖U (z, s₀) q‖ ^ 2 ≤ 1 := by
  have h1 : ∑ z, ‖U (z, s₀) q‖ ^ 2 ≤ ∑ p, ‖U p q‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun z _ => Finset.single_le_sum (f := fun s => ‖U (z, s) q‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ s₀)
  have e : ∀ p, (U * ket q) p () = U p q := fun p => by simp [ket, Matrix.mul_apply]
  have h2 : ∑ p, ‖U p q‖ ^ 2 ≤ ‖U * ket q‖ ^ 2 := by
    have := sum_col_normSq_le (U * ket q)
    simp only [e] at this
    exact this
  have h3 : ‖U * ket q‖ ≤ 1 := norm_mul_le_of_norm_le_one (norm_le_one_of_mem_unitaryGroup hU)
    (norm_le_one_of_isometry (ket_isometry q))
  nlinarith [norm_nonneg (U * ket q)]

omit [Fintype κ] [DecidableEq κ] [Fintype Wc] [DecidableEq Wc] [Fintype Wr] [DecidableEq Wr] in
theorem fourierMat_mem_unitaryGroup : fourierMat (M := M) (L := L) ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact mul_eq_one_comm.1 fourierMat_isometry

/-- The five-gate encoder circuit is unitary when its two preparations are. -/
theorem encoder_registers_mem_unitaryGroup (hC : ∀ i, Cprep i ∈ unitaryGroup _ ℂ)
    (hR : ∀ t, Rprep t ∈ unitaryGroup _ ℂ) :
    gate₅ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
        gate₄ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₃ (Wc := Wc) Rprep *
        gate₂ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₁ (Wr := Wr) Cprep ∈
      unitaryGroup (EncReg M L s κ Wc Wr) ℂ := by
  have hF := fourierMat_mem_unitaryGroup (M := M) (L := L)
  have hFH : (fourierMat (M := M) (L := L))ᴴ ∈ unitaryGroup _ ℂ := by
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
theorem encoder_registers {P : ℕ} {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hP : P.Prime)
    (hs : s < P) (hLP : L < P) (hM : L * (P - 1) < M) (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 ≤ η) (hR : ∀ t, Rprep t ∈ unitaryGroup _ ℂ)
    (hb : ∀ x, ∑ t, ‖Cprep (Sum.inl x) (t, c₀) (t₀, c₀) - prepCol (M := M) (L := L) P V x t‖ ^ 2 ≤
      (η / 8) ^ 2)
    (hψ : ∀ t, ∑ y, ‖Rprep t (y, r₀) (i₀, r₀) - rowAmp (s := s) P t.1 t.2.1 t.2.2 y‖ ^ 2 ≤
      (η / 8) ^ 2) :
    ‖(2 : ℂ) • ((basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ *
        (gate₅ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
          gate₄ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₃ (Wc := Wc) Rprep *
          gate₂ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₁ (Wr := Wr) Cprep) *
        basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)) - gridInFieldMap P V L‖ ≤ η := by
  rw [selected_block_five (prefix_two t₀ c₀ r₀ Cprep) (prefix_three t₀ c₀ r₀ i₀ Cprep Rprep)
    (prefix_four t₀ c₀ r₀ i₀ Cprep Rprep) (prefix_five t₀ c₀ r₀ i₀ Cprep Rprep),
    block_five, block_four, block_three, block_two, block_one]
  have hψ1 : ∀ t, ∑ y, ‖Rprep t (y, r₀) (i₀, r₀)‖ ^ 2 ≤ 1 :=
    fun t => sum_col_sq_le_of_unitary (hR t) r₀ (i₀, r₀)
  have h0 : (0 : ℝ) ≤ η / 8 := by linarith
  exact physical_in_encoder (ψ := fun t y => Rprep t (y, r₀) (i₀, r₀))
    (b := fun x t => Cprep (Sum.inl x) (t, c₀) (t₀, c₀)) hP hs hLP hM hV hD hb norm_iftStep_le
    (by rw [sub_self, norm_zero]; exact h0) hψ1 hψ norm_ftStep_le (by rw [sub_self, norm_zero]; exact h0)

/-! ### The output encoder on registers -/

/-- (6) The relabelling `z ↦ -z` of the phase register, which ends the output encoder. -/
noncomputable def gate₆ : Matrix (EncReg M L s κ Wc Wr) (EncReg M L s κ Wc Wr) ℂ :=
  regGate eqPh fun _ => permMat (Equiv.neg (Grid M L))

theorem block_six :
    (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ * gate₆ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
        basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀) =
      negPhase (M := M) (L := L) (κ := κ) := by
  rw [basisEmb_compress]
  ext ⟨z, a⟩ ⟨w, a'⟩
  simp only [Matrix.of_apply, gate₆, regGate_apply, negPhase, pt₄, eqPh, Equiv.coe_fn_mk, permMat,
    Equiv.neg_apply]
  have h3 : (w = -z) ↔ (z = -w) := by
    constructor <;> intro h <;> rw [h, neg_neg]
  by_cases h1 : a = a'
  · subst h1; simp only [h3]; by_cases h2 : z = -w <;> simp [h2]
  · simp [h1, Ne.symm h1]

theorem prefix_six {Z : Type*} [Fintype Z] (F : Matrix (EncReg M L s κ Wc Wr) Z ℂ) :
    (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ * gate₆ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
        (1 - basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀) *
          (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ) * F = 0 := by
  refine prefix_of_projectors (PR := 1)
    (PQ := indMat fun y : EncReg M L s κ Wc Wr =>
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
theorem encoder_registers_out {P : ℕ} {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hP : P.Prime)
    (hs : s < P) (hLP : L < P) (hM : L * (P - 1) < M) (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) {η : ℝ} (hη : 0 ≤ η) (hR : ∀ t, Rprep t ∈ unitaryGroup _ ℂ)
    (hb : ∀ x, ∑ t, ‖Cprep (Sum.inl x) (t, c₀) (t₀, c₀) - prepCol (M := M) (L := L) P Vᴴ x t‖ ^ 2 ≤
      (η / 8) ^ 2)
    (hψ : ∀ t, ∑ y, ‖Rprep t (y, r₀) (i₀, r₀) - rowAmp (s := s) P t.1 t.2.1 t.2.2 y‖ ^ 2 ≤
      (η / 8) ^ 2) :
    ‖(2 : ℂ) • ((basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ *
        (gate₆ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * (gate₅ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₄ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
          gate₃ (Wc := Wc) Rprep * gate₂ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₁ (Wr := Wr) Cprep)) *
        basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)) - gridOutFieldMap P V L‖ ≤ η := by
  rw [Matrix.mul_assoc _ _ (basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)),
    Matrix.mul_assoc (gate₆ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr)) _ (basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)),
    compress_step (prefix_six c₀ r₀ i₀ _), block_six,
    ← Matrix.mul_assoc (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ,
    selected_block_five (prefix_two t₀ c₀ r₀ Cprep) (prefix_three t₀ c₀ r₀ i₀ Cprep Rprep)
      (prefix_four t₀ c₀ r₀ i₀ Cprep Rprep) (prefix_five t₀ c₀ r₀ i₀ Cprep Rprep),
    block_five, block_four, block_three, block_two, block_one]
  have hψ1 : ∀ t, ∑ y, ‖Rprep t (y, r₀) (i₀, r₀)‖ ^ 2 ≤ 1 :=
    fun t => sum_col_sq_le_of_unitary (hR t) r₀ (i₀, r₀)
  have h0 : (0 : ℝ) ≤ η / 8 := by linarith
  exact physical_out_encoder (ψ := fun t y => Rprep t (y, r₀) (i₀, r₀))
    (b := fun x t => Cprep (Sum.inl x) (t, c₀) (t₀, c₀)) hP hs hLP hM hV hD hb norm_iftStep_le
    (by rw [sub_self, norm_zero]; exact h0) hψ1 hψ norm_ftStep_le (by rw [sub_self, norm_zero]; exact h0)

end Layout

/-! ### One stage on registers -/

section Stage

variable {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Wc Wr CW : Type*} [Fintype Wc] [DecidableEq Wc] [Fintype Wr] [DecidableEq Wr]
  [Fintype CW] [DecidableEq CW]

theorem withZero_basisEmb {X Y S : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    [DecidableEq S] (e : X → Y) (p₀ : S) :
    withZero (basisEmb e) p₀ = basisEmb fun x => (e x, p₀) := by
  ext ⟨y, p⟩ x
  simp only [withZero, basisEmb, Matrix.of_apply, Prod.mk.injEq]
  by_cases h1 : p = p₀ <;> by_cases h2 : y = e x <;> simp [h1, h2]

theorem liftR_compress {X X' Y S : Type*} [Fintype X] [Fintype X'] [Fintype Y] [DecidableEq X]
    [DecidableEq X'] [DecidableEq Y] [Fintype S] [DecidableEq S] (U : Matrix Y Y ℂ)
    (ι : Matrix Y X ℂ) (ι' : Matrix Y X' ℂ) (p₀ : S) :
    (withZero ι' p₀)ᴴ * (liftR U : Matrix (Y × S) (Y × S) ℂ) * withZero ι p₀ = ι'ᴴ * U * ι := by
  rw [Matrix.mul_assoc, liftR_mul_withZero, withZero_conjTranspose_mul, Matrix.mul_assoc]

/-- The child registers: the phase register controls, the child acts on the retained index `a`
and its own fresh work `CW`; everything else is untouched. -/
def eqChild : EncReg M L s κ Wc Wr × CW ≃ Grid M L × ((κ × CW) ×
    (((κ ⊕ Fin s) ⊕ Fin L) × ((Fin (L + 1) × Wc) × (Wr × Bool)))) where
  toFun y := (y.1.2.1.1.1, ((y.1.2.1.1.2.2, y.2), (y.1.1, ((y.1.2.1.1.2.1, y.1.2.1.2), y.1.2.2))))
  invFun z := ((z.2.2.1, (((z.1, (z.2.2.2.1.1, z.2.1.1)), z.2.2.2.1.2), z.2.2.2.2)), z.2.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The child, controlled by the phase `z`, on the retained index and its private work. -/
noncomputable def childGate (W : Grid M L → Matrix (κ × CW) (κ × CW) ℂ) :
    Matrix (EncReg M L s κ Wc Wr × CW) (EncReg M L s κ Wc Wr × CW) ℂ :=
  regGate eqChild W

/-- The child's block between the grid ports is `⊕_z A_z`, with `A_z` its own compressed block on
the retained index with zero private work. -/
theorem childGate_block (i₀ : (κ ⊕ Fin s) ⊕ Fin L) (c₀ : Wc) (r₀ : Wr) (cw₀ : CW)
    (W : Grid M L → Matrix (κ × CW) (κ × CW) ℂ) :
    (withZero (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀)) cw₀)ᴴ * childGate (Wc := Wc) (Wr := Wr) (s := s) W *
        withZero (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀)) cw₀ =
      ctrl fun z => Matrix.of fun a a' => W z (a, cw₀) (a', cw₀) := by
  rw [withZero_basisEmb, basisEmb_compress]
  ext ⟨z, a⟩ ⟨z', a'⟩
  simp only [Matrix.of_apply, childGate, regGate_apply, eqChild, Equiv.coe_fn_mk, pt₄, ctrl]
  by_cases h : z = z'
  · subst h; simp
  · simp [h]

variable (t₀ : Grid M L × (Fin (L + 1) × κ)) (c₀ : Wc) (r₀ : Wr) (i₀ : (κ ⊕ Fin s) ⊕ Fin L)
  (cw₀ : CW)

set_option maxHeartbeats 1000000 in
/-- **One stage on registers** (Appendices D.2 and E): the input encoder and the output encoder of
`encoder_registers`, lifted to the stage registers with the child's private work at zero, the
child as one circuit controlled by the phase register, and one round of amplification on each
encoder. If the clean sides of the four preparations are within `η/8` of the ideal column and row
states (for `V` and for `V†`) and the child's compressed blocks are within `α'` of `F(Z(z))`, the
compressed block of the stage is within `α' + 16(4^{-L} + η)` of `V`. -/
theorem stage_registers {P : ℕ} {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hP : P.Prime)
    (hs : s < P) (hLP : L < P) (hM : L * (P - 1) < M) (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) (hL1 : 1 ≤ L) (hLM : 2 * L < M) {η α' : ℝ} (hη : 0 ≤ η)
    (hα' : 0 ≤ α')
    {Cin Cout : ((κ ⊕ Fin s) ⊕ Fin L) →
      Matrix ((Grid M L × (Fin (L + 1) × κ)) × Wc) ((Grid M L × (Fin (L + 1) × κ)) × Wc) ℂ}
    {Rin Rout : Grid M L × (Fin (L + 1) × κ) →
      Matrix (((κ ⊕ Fin s) ⊕ Fin L) × Wr) (((κ ⊕ Fin s) ⊕ Fin L) × Wr) ℂ}
    (hCin : ∀ i, Cin i ∈ unitaryGroup _ ℂ) (hCout : ∀ i, Cout i ∈ unitaryGroup _ ℂ)
    (hRin : ∀ t, Rin t ∈ unitaryGroup _ ℂ) (hRout : ∀ t, Rout t ∈ unitaryGroup _ ℂ)
    (hbin : ∀ x, ∑ t, ‖Cin (Sum.inl x) (t, c₀) (t₀, c₀) - prepCol (M := M) (L := L) P V x t‖ ^ 2 ≤
      (η / 8) ^ 2)
    (hbout : ∀ x, ∑ t, ‖Cout (Sum.inl x) (t, c₀) (t₀, c₀) - prepCol (M := M) (L := L) P Vᴴ x t‖ ^ 2 ≤
      (η / 8) ^ 2)
    (hψin : ∀ t, ∑ y, ‖Rin t (y, r₀) (i₀, r₀) - rowAmp (s := s) P t.1 t.2.1 t.2.2 y‖ ^ 2 ≤
      (η / 8) ^ 2)
    (hψout : ∀ t, ∑ y, ‖Rout t (y, r₀) (i₀, r₀) - rowAmp (s := s) P t.1 t.2.1 t.2.2 y‖ ^ 2 ≤
      (η / 8) ^ 2)
    {W : Grid M L → Matrix (κ × CW) (κ × CW) ℂ} (hW : ∀ z, W z ∈ unitaryGroup _ ℂ)
    (hz : ∀ z, ‖(Matrix.of fun a a' => W z (a, cw₀) (a', cw₀)) - feedback V (gridPhase P z)‖ ≤ α') :
    ‖(withZero (basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)) cw₀)ᴴ *
        ((oaaRound (liftR (gate₆ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * (gate₅ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₄ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
            gate₃ (Wc := Wc) Rout * gate₂ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₁ (Wr := Wr) Cout)))
          (withZero (basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)) cw₀) (withZero (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀)) cw₀))ᴴ *
        childGate W *
        oaaRound (liftR (gate₅ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₄ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₃ (Wc := Wc) Rin *
            gate₂ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₁ (Wr := Wr) Cin))
          (withZero (basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)) cw₀) (withZero (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀)) cw₀)) *
        withZero (basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀)) cw₀ - V‖ ≤ α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η) := by
  have hι₀ : (basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀))ᴴ * basisEmb (pt₀ (s := s) (Wr := Wr) t₀ c₀ r₀) = 1 :=
    basisEmb_isometry (pt₀_injective t₀ c₀ r₀)
  have hι₄ : (basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀))ᴴ * basisEmb (pt₄ (M := M) (L := L) (κ := κ) (Wc := Wc) (Wr := Wr) i₀ c₀ r₀) = 1 :=
    basisEmb_isometry (pt₄_injective i₀ c₀ r₀)
  have hUin := encoder_registers_mem_unitaryGroup (Wc := Wc) Cin Rin hCin hRin
  have hUout : gate₆ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * (gate₅ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₄ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) *
      gate₃ (Wc := Wc) Rout * gate₂ (M := M) (L := L) (s := s) (κ := κ) (Wc := Wc) (Wr := Wr) * gate₁ (Wr := Wr) Cout) ∈
      unitaryGroup (EncReg M L s κ Wc Wr) ℂ :=
    Submonoid.mul_mem _ (regGate_mem_unitaryGroup _ fun _ => permMat_mem_unitaryGroup _)
      (encoder_registers_mem_unitaryGroup (Wc := Wc) Cout Rout hCout hRout)
  have hin := encoder_registers t₀ c₀ r₀ i₀ Cin Rin hP hs hLP hM hV hD hη hRin hbin hψin
  have hout := encoder_registers_out t₀ c₀ r₀ i₀ Cout Rout hP hs hLP hM hV hD hη hRout hbout hψout
  rw [← liftR_compress (S := CW) _ _ _ cw₀] at hin hout
  exact stage_bound_coherent hV hD hL1 hLM (withZero_isometry hι₀ cw₀) (withZero_isometry hι₄ cw₀)
    (liftR_mem_unitaryGroup hUin) (liftR_mem_unitaryGroup hUout)
    (norm_le_one_of_mem_unitaryGroup (regGate_mem_unitaryGroup _ hW)) hα' hin hout
    (childGate_block i₀ c₀ r₀ cw₀ W) hz

end Stage

end LinearQuerySynthesis
