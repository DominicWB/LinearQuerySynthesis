/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.DensePrep
import LinearQuerySynthesis.Enum

/-!
# The standard interval preparation of a unit vector (Corollary D.2)

Fixed, target-independent choices for Lemma D.1: binary codes for labels and records (the
explicit codes of `Enum.lean`; `recCode` is decoded by the gates through `recDec`), and the uniform
preparations `U_d` (`uFam`, from `exists_unitary_col`). The oracle words for a unit vector `v`
(`word₁`, `word₂`) are the interval records of Corollary D.2: integer lengths from the rounded
cumulative masses and phases rounded to `B` steps (`Discretize.lean`).

**`stdPrep_clean`**: with these words the circuit prepares the discretised vector `discAmp v` in the
logical target, with clean scratch, hence within `δ` of `v` (`discretize_error_le`).
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix

section Codes

open Classical in
/-- A map `α → β` that is injective whenever `|α| ≤ |β|`. -/
noncomputable def someEmb (α β : Type*) [Fintype α] [Fintype β] [Inhabited β] : α → β :=
  if h : Fintype.card α ≤ Fintype.card β then
    ((Classical.choice (Function.Embedding.nonempty_of_card_le h) : α ↪ β) : α → β)
  else fun _ => default

theorem someEmb_injective {α β : Type*} [Fintype α] [Fintype β] [Inhabited β]
    (h : Fintype.card α ≤ Fintype.card β) : Function.Injective (someEmb α β) := by
  classical
  unfold someEmb; rw [dite_eq_left h]
  exact (Classical.choice (Function.Embedding.nonempty_of_card_le h)).injective

theorem card_word (K : ℕ) : Fintype.card (Fin K → ZMod 2) = 2 ^ K := by
  simp [ZMod.card]

/-- A binary code sending the clean value `t₀` to `0`. -/
noncomputable def zeroCode (Tg : Type*) [Fintype Tg] [DecidableEq Tg] (K : ℕ) (t₀ : Tg) :
    Tg → Fin K → ZMod 2 :=
  fun t => Equiv.swap (someEmb Tg (Fin K → ZMod 2) t₀) 0 (someEmb Tg (Fin K → ZMod 2) t)

theorem zeroCode_self (Tg : Type*) [Fintype Tg] [DecidableEq Tg] (K : ℕ) (t₀ : Tg) :
    zeroCode Tg K t₀ t₀ = 0 := Equiv.swap_apply_left _ _

theorem zeroCode_injective {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {K : ℕ} (t₀ : Tg)
    (h : Fintype.card Tg ≤ 2 ^ K) : Function.Injective (zeroCode Tg K t₀) :=
  (Equiv.injective _).comp (someEmb_injective (by rw [card_word]; exact h))

/-- The record of a label: left endpoint, length, phase residue. -/
abbrev RecT (Q B : ℕ) := Fin (Q + 1) × Fin (Q + 1) × Fin B

/-- The binary code of a record: the `K₂`-bit word of its index (left endpoint, then length, then
phase residue, in mixed radix). -/
def recCode (K₂ Q B : ℕ) : RecT Q B → Fin K₂ → ZMod 2 := enumCode (RecT Q B) K₂

noncomputable def recDec (K₂ Q B : ℕ) [NeZero B] : (Fin K₂ → ZMod 2) → RecT Q B :=
  Function.invFun (recCode K₂ Q B)

theorem recCode_injective {K₂ Q B : ℕ} (h : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) :
    Function.Injective (recCode K₂ Q B) :=
  enumCode_injective (by
    show (Q + 1) * ((Q + 1) * B) ≤ 2 ^ K₂
    rw [← mul_assoc]; exact h)

theorem recDec_recCode {K₂ Q B : ℕ} [NeZero B] (h : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂)
    (ρ : RecT Q B) : recDec K₂ Q B (recCode K₂ Q B ρ) = ρ :=
  Function.leftInverse_invFun (recCode_injective h) ρ

/-- The fields of a record word, as decoded by the gates. -/
noncomputable def lFld (K₂ Q B : ℕ) [NeZero B] (w : Fin K₂ → ZMod 2) : ℕ := (recDec K₂ Q B w).1
noncomputable def dFld (K₂ Q B : ℕ) [NeZero B] (w : Fin K₂ → ZMod 2) : ℕ := (recDec K₂ Q B w).2.1
noncomputable def kFld (K₂ Q B : ℕ) [NeZero B] (w : Fin K₂ → ZMod 2) : ℤ :=
  ((recDec K₂ Q B w).2.2 : ℕ)

end Codes

section Uniform

variable {Q : ℕ} [NeZero Q]

open Classical in
/-- The query-free uniform-interval preparations `U_d` (`U_d|0⟩ = |u_d⟩` for `1 ≤ d ≤ Q`). -/
noncomputable def uFam (Q : ℕ) [NeZero Q] (d : ℕ) : Matrix (Fin Q) (Fin Q) ℂ :=
  if h : 0 < d ∧ d ≤ Q then
    Classical.choose (exists_unitary_col (0 : Fin Q) (uState Q d h.2) (uState_isometry h.1 h.2))
  else 1

theorem uFam_mem (d : ℕ) : uFam Q d ∈ unitaryGroup _ ℂ := by
  classical
  unfold uFam
  split_ifs with h
  · exact (Classical.choose_spec (exists_unitary_col (0 : Fin Q) (uState Q d h.2)
      (uState_isometry h.1 h.2))).1
  · exact Submonoid.one_mem _

theorem uFam_col (d : ℕ) (hd : 0 < d) (hdQ : d ≤ Q) : uFam Q d * ket (0 : Fin Q) = uState Q d hdQ := by
  classical
  have h : 0 < d ∧ d ≤ Q := ⟨hd, hdQ⟩
  unfold uFam
  rw [dite_eq_left h]
  exact (Classical.choose_spec (exists_unitary_col (0 : Fin Q) (uState Q d h.2)
    (uState_isometry h.1 h.2))).2

end Uniform

section Standard

variable {T : Type*} {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {K₁ K₂ Q B : ℕ} [NeZero Q]
  [NeZero B]

/-- The standard interval preparation with the fixed decoders and `U_d`. -/
noncomputable def stdPrep (K₁ K₂ Q B : ℕ) [NeZero Q] [NeZero B] (code : Tg → Fin K₁ → ZMod 2)
    (t₁ t₂ : T) : WCirc T (K₁ + K₂) (PReg Tg K₁ K₂ Q) :=
  prepCirc B (uFam Q) (lFld K₂ Q B) (dFld K₂ Q B) (kFld K₂ Q B) code t₁ t₂

theorem stdPrep_queries (code : Tg → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (stdPrep K₁ K₂ Q B code t₁ t₂).queries = 2 := prepCirc_queries _ _ _ _ _ _ _ _

theorem stdPrep_isUnitary (code : Tg → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (stdPrep K₁ K₂ Q B code t₁ t₂).IsUnitary := prepCirc_isUnitary _ uFam_mem _ _ _ _ _ _

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The records of a preparation**: an interval length `d_x` and a phase residue `k_x` for every
label. The words of the two lookups are computed from the records alone, so any evaluator that
supplies valid records drives the same circuit. -/
structure Recs (X : Type*) where
  /-- The interval lengths. -/
  len : X → ℕ
  /-- The phase residues. -/
  ph : X → ℕ

/-- Valid records: the lengths sum to `Q` and the residues are below `B`. -/
def Recs.Valid (Q B : ℕ) (r : Recs X) : Prop := (∑ x, r.len x = Q) ∧ ∀ x, r.ph x < B

/-- The amplitude prepared from the records, `e^{2πi k_x/B} √(d_x/Q)`. -/
noncomputable def recAmp (Q B : ℕ) (r : Recs X) (x : X) : ℂ :=
  binPhase B (r.ph x) * ((Real.sqrt ((r.len x : ℝ) / Q) : ℝ) : ℂ)

/-- The record of the label `x`: left endpoint (in the order of the enumeration of the labels),
length and phase residue. -/
def recOfR (Q B : ℕ) [NeZero B] [Enum X] (r : Recs X) (x : X) : RecT Q B :=
  (Fin.ofNat (Q + 1) (ivLeft Enum.equiv r.len (Enum.equiv x)), Fin.ofNat (Q + 1) (r.len x),
    Fin.ofNat B (r.ph x))

/-- The first lookup's word at offset `t`: the label whose interval contains `t`, and its record. -/
def wordR₁ (K₁ K₂ Q B : ℕ) [NeZero B] [Enum X] (code : Tg → Fin K₁ → ZMod 2) (r : Recs X)
    (lg : X → Tg) (t : Fin Q) : Fin (K₁ + K₂) → ZMod 2 :=
  if h : ∑ x, r.len x = Q then
    Fin.append (code (lg (ivLabel Enum.equiv r.len h t)))
      (recCode K₂ Q B (recOfR Q B r (ivLabel Enum.equiv r.len h t)))
  else 0

/-- The second lookup's word at the label word `lb`: the record of the label decoded from `lb`
(`dec` inverts the code of the labels). -/
def wordR₂ (K₁ K₂ Q B : ℕ) [NeZero B] [Enum X] (dec : (Fin K₁ → ZMod 2) → X) (r : Recs X)
    (lb : Fin K₁ → ZMod 2) : Fin (K₁ + K₂) → ZMod 2 :=
  Fin.append 0 (recCode K₂ Q B (recOfR Q B r (dec lb)))

/-- The records of Corollary D.2 for a vector `v`: lengths from the rounded cumulative masses and
phases rounded to `B` steps. -/
noncomputable def discRecs (Q B : ℕ) (v : X → ℂ) : Recs X :=
  ⟨intervalLen v Q, fun x => Int.toNat (phaseRound B (v x) % B)⟩

/-- The first lookup's word for the vector `v` (the records `discRecs`). -/
noncomputable def word₁ (K₁ K₂ Q B : ℕ) [NeZero B] [Enum X] (code : Tg → Fin K₁ → ZMod 2) (v : X → ℂ)
    (lg : X → Tg) (t : Fin Q) : Fin (K₁ + K₂) → ZMod 2 :=
  wordR₁ K₁ K₂ Q B code (discRecs Q B v) lg t

/-- The second lookup's word for the vector `v` (the records `discRecs`). -/
noncomputable def word₂ (K₁ K₂ Q B : ℕ) [NeZero B] [Enum X] (dec : (Fin K₁ → ZMod 2) → X)
    (v : X → ℂ) (lb : Fin K₁ → ZMod 2) : Fin (K₁ + K₂) → ZMod 2 :=
  wordR₂ K₁ K₂ Q B dec (discRecs Q B v) lb

theorem binPhase_toNat_emod {B : ℕ} (hB : 0 < B) (k : ℤ) :
    binPhase B ((Int.toNat (k % B) : ℕ) : ℤ) = binPhase B k := by
  have h0 : 0 ≤ k % (B : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hB.ne')
  rw [Int.toNat_of_nonneg h0, binPhase_emod hB]

/-- The records of Corollary D.2 prepare the discretised vector. -/
theorem recAmp_discRecs (Q B : ℕ) [NeZero B] (v : X → ℂ) (x : X) :
    recAmp Q B (discRecs Q B v) x = discAmp v Q B x := by
  simp only [recAmp, discRecs, discAmp]
  rw [binPhase_toNat_emod (NeZero.pos B)]

/-- The records of Corollary D.2 of a unit vector are valid. -/
theorem discRecs_valid {v : X → ℂ} (hv : ∑ x, ‖v x‖ ^ 2 = 1) (Q B : ℕ) [NeZero B] :
    (discRecs Q B v).Valid Q B := by
  refine ⟨sum_intervalLen hv Q, fun x => ?_⟩
  have hB : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
  have h0 : 0 ≤ phaseRound B (v x) % B := Int.emod_nonneg _ hB.ne'
  have h1 : phaseRound B (v x) % B < B := Int.emod_lt_of_pos _ hB
  simp only [discRecs]
  omega

/-- Valid records prepare a unit vector. -/
theorem sum_norm_sq_recAmp {r : Recs X} {Q B : ℕ} [NeZero Q] (hr : r.Valid Q B) :
    ∑ x, ‖recAmp Q B r x‖ ^ 2 = 1 := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have e : ∀ x, ‖recAmp Q B r x‖ ^ 2 = (r.len x : ℝ) / Q := fun x => by
    rw [recAmp, norm_mul, norm_binPhase, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by positivity)]
  simp only [e, ← Finset.sum_div]
  rw [← Nat.cast_sum, hr.1, div_self hQ.ne']

theorem ivLeft_le {n : ℕ} (e : X ≃ Fin n) (d : X → ℕ) (hd : ∑ x, d x = Q) (i : Fin n) :
    ivLeft e d i ≤ Q := by
  rw [← hd, ← sum_comp_symm e, ivLeft]
  calc ∑ j : Fin i, d (e.symm (Fin.castLE i.2.le j))
      = ∑ j ∈ Finset.univ.map (Fin.castLEEmb i.2.le), d (e.symm j) := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ j, d (e.symm j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _

/-- **The preparation from records**: with the words of valid records `r` at the two lookups, the
circuit maps the clean scratch to `∑_x e^{2πi k_x/B} √(d_x/Q) |lg x⟩`. -/
theorem stdPrep_cleanR [Enum X] (code : Tg → Fin K₁ → ZMod 2) (hinj : Function.Injective code) {tg₀ : Tg}
    (hc₀ : code tg₀ = 0) (t₁ t₂ : T) {r : Recs X} (hr : r.Valid Q B)
    {lg : X → Tg} (hlg : Function.Injective lg) (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂)
    {dec : (Fin K₁ → ZMod 2) → X} (hdec : ∀ x, dec (code (lg x)) = x)
    (G : T → PReg Tg K₁ K₂ Q → Fin (K₁ + K₂) → ZMod 2)
    (h₁ : ∀ t : Fin Q, G t₁ ((tg₀, (0, (0, 0))), t) = wordR₁ K₁ K₂ Q B code r lg t)
    (h₂ : ∀ x, G t₂ ((tg₀, (code (lg x), (0, 0))), 0) = wordR₂ K₁ K₂ Q B dec r (code (lg x))) :
    (stdPrep K₁ K₂ Q B code t₁ t₂).evalW G * ket (pClean tg₀) =
      ∑ x, recAmp Q B r x • ket (pClean (lg x)) := by
  have _ := hlg  -- not needed by this proof; kept in the statement
  have hd := hr.1
  have h := prepCirc_clean (T := T) (lF := lFld K₂ Q B) (dF := dFld K₂ Q B) (kF := kFld K₂ Q B)
    Enum.equiv B uFam_mem uFam_col code hinj hc₀ t₁ t₂ lg
    r.len hd (fun x => (r.ph x : ℤ))
    (fun x => recCode K₂ Q B (recOfR Q B r x)) ?_ ?_ ?_ G ?_ ?_
  · rw [stdPrep, h]; rfl
  · intro x
    rw [lFld, recDec_recCode hrec]
    simp only [recOfR, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (ivLeft_le _ _ hd _))
  · intro x
    rw [dFld, recDec_recCode hrec]
    simp only [recOfR, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (d_le_sum' _ hd x))
  · intro x
    rw [kFld, recDec_recCode hrec]
    simp only [recOfR, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (hr.2 x)]
  · intro t
    rw [h₁, wordR₁, dite_eq_left hd]
  · intro x
    rw [h₂, wordR₂, hdec]

/-- **The standard preparation of a unit vector**: with the words of `v` at the two lookups, the
circuit maps the clean scratch to `∑_x discAmp v x |lg x⟩`. -/
theorem stdPrep_clean [Enum X] (code : Tg → Fin K₁ → ZMod 2) (hinj : Function.Injective code) {tg₀ : Tg}
    (hc₀ : code tg₀ = 0) (t₁ t₂ : T) {v : X → ℂ} (hv : ∑ x, ‖v x‖ ^ 2 = 1)
    {lg : X → Tg} (hlg : Function.Injective lg) (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂)
    {dec : (Fin K₁ → ZMod 2) → X} (hdec : ∀ x, dec (code (lg x)) = x)
    (G : T → PReg Tg K₁ K₂ Q → Fin (K₁ + K₂) → ZMod 2)
    (h₁ : ∀ t : Fin Q, G t₁ ((tg₀, (0, (0, 0))), t) = word₁ K₁ K₂ Q B code v lg t)
    (h₂ : ∀ x, G t₂ ((tg₀, (code (lg x), (0, 0))), 0) = word₂ K₁ K₂ Q B dec v (code (lg x))) :
    (stdPrep K₁ K₂ Q B code t₁ t₂).evalW G * ket (pClean tg₀) =
      ∑ x, discAmp v Q B x • ket (pClean (lg x)) := by
  rw [stdPrep_cleanR code hinj hc₀ t₁ t₂ (discRecs_valid hv Q B) hlg hrec hdec G h₁ h₂]
  simp only [recAmp_discRecs]

/-- The amplitudes of a sum of distinct basis kets. -/
theorem sum_smul_ket_apply {Z : Type*} [Fintype Z] [DecidableEq Z] (f : X → Z)
    (hf : Function.Injective f) (a : X → ℂ) (x : X) :
    (∑ y, a y • ket (f y)) (f x) () = a x := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, ket, Matrix.of_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; rw [ite_eq_right]; intro h; exact hy (hf h).symm
  · simp

theorem sum_smul_ket_apply_of_not_mem {Z : Type*} [Fintype Z] [DecidableEq Z] (f : X → Z)
    (a : X → ℂ) (z : Z) (hz : ∀ x, f x ≠ z) : (∑ y, a y • ket (f y)) z () = 0 := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, ket, Matrix.of_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  exact Finset.sum_eq_zero fun y _ => by rw [ite_eq_right (Ne.symm (hz y))]

end Standard

end LinearQuerySynthesis
