/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Fourier

/-!
# Prepare in the phase basis and erase in the Fourier basis (Appendix D.1)

The encoder for the input field map `𝓔_L` acts on the registers

* `J = κ ⊕ Fin s`: the original input index `j` (retained labels `inl b`, eliminated labels
  `inr i`), extended by `L` dummy labels for the row states;
* `G`: the phase register (`z`), later the frequency register (`w`);
* `Fin (L+1)`: the degree register (`m`);
* `κ`: the retained output register (`a`).

It consists of five steps (Appendix D.1):
1. preserve `j`, prepare `z` uniformly and, controlled by `(j, z)`, prepare
   `b_j(z) = ½ ∑_{m=0}^L √h_m |m⟩ ⊗ u_{m,j}(z)` on the selected branch (eq. (D.3));
2. apply the inverse Fourier transform `|z⟩ ↦ |G|^{-1/2} ∑_w conj(χ_w(z)) |w⟩` to the phase
   register;
3. erase `j`: prepare in reverse, on the input-index register, the uniform state over the
   possible indices padded with dummy labels to `h_m` distinct entries, and project the register
   onto its clean value;
4. erase `m` by subtracting the degree recovered from `w`, and project;
5. apply the forward Fourier transform to the phase register.

`inEncoderBlock` is the product of the five steps restricted to the selected branch and clean
workspace. **`inEncoderBlock_eq`**: in exact arithmetic it equals `𝓔_L / 2`, for every input,
not only basis inputs ("This is a block identity on an arbitrary superposition of inputs").

The row states (`rowAmp`) are unit vectors (`rowAmp_norm`), so step 3 is the inverse of a state
preparation; the selected amplitudes `b_j(z)` have squared norm at most `4/9` for `‖D‖ ≤ 1/2`
(`prep_norm_sq_le_four_ninths` in `EncoderNorms.lean`, eq. (D.4)), so step 1 is a state preparation
with a failure flag.

The output encoder is obtained from the input encoder of `V†` followed by the relabelling
`z ↦ -z` of the phase register (`outEncoderBlock_eq`): `R_t(V, Z) = E_t(V†, Z†)` and
`Z(z)† = Z(-z)`. In the manuscript the output encoder is described directly, with the opposite sign
of the frequencies; the two descriptions give the same selected block.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

open Matrix

variable {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### The columns `u_{m,j}(z)` (eq. (D.1)) -/

section Columns

variable (P : ℕ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)

/-- The entry `(u_{m,x}(z))_a` of the input-encoder column of degree `m` for the input label `x`
(eq. (D.1)): degree `0` gives `e_b` for a retained label `x = inl b`; degree `m ≥ 1` gives
`C†(Z†D†)^{m-1} Z† e_i = ((Z(DZ)^{m-1}C)†) e_i` for an eliminated label `x = inr i`; absent terms
are zero. -/
noncomputable def inCol (m : ℕ) (x : κ ⊕ Fin s) (z : Grid M L) (a : κ) : ℂ :=
  match x with
  | Sum.inl b => if m = 0 then (if a = b then 1 else 0) else 0
  | Sum.inr i => if m = 0 then 0 else star (pathMatrix P (blkD V) (blkC V) (m - 1) z i a)

/-- The field `E_L(Z(z))†` is the sum of the columns of degree `0, …, L`. -/
theorem inputField_conjTranspose_apply (z : Grid M L) (a : κ) (x : κ ⊕ Fin s) :
    (inputField V L (gridPhase P z))ᴴ a x = ∑ m ∈ Finset.range (L + 1), inCol P V m x z a := by
  rw [conjTranspose_apply, inputField]
  cases x with
  | inl b =>
    rw [fromRows_apply_inl, Finset.sum_eq_single 0]
    · simp only [inCol, ite_true, one_apply]
      by_cases h : a = b
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro m _ hm; simp [inCol, hm]
    · simp
  | inr i =>
    rw [fromRows_apply_inr, Finset.sum_range_succ', Matrix.sum_apply, star_sum]
    simp only [inCol, ite_true, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
    rfl

end Columns

/-! ### The frequency support of the columns and the degree readout -/

section Support

variable (P : ℕ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)

/-- The degree read from the common coordinate of an input-encoder frequency:
`deg w = (-w₀).val` (Appendix D.1: the frequency of a degree-`m` term is `-∑ v_{i_j}`, whose
common coordinate is `-m`). -/
def degIn (w : Grid M L) : ℕ := (-w.1).val

/-- `h_0 = 1`, `h_m = m` for `m ≥ 1` (Appendix D.1). -/
def hdeg (m : ℕ) : ℕ := if m = 0 then 1 else m

theorem fourierCoeff_inCol_ne_zero {m : ℕ} {x : κ ⊕ Fin s} {a : κ} {w : Grid M L}
    (h : fourierCoeff (fun z => inCol P V m x z a) w ≠ 0) :
    (m = 0 ∧ w = 0 ∧ x = Sum.inl a) ∨
      (m ≠ 0 ∧ ∃ i μ, x = Sum.inr i ∧ Multiset.card μ = m ∧ i ∈ μ ∧ -w = multisetFreq P μ) := by
  cases x with
  | inl b =>
    by_cases hm : m = 0
    · subst hm
      simp only [inCol, ite_true] at h
      rw [fourierCoeff_const] at h
      by_cases hw : w = 0
      · by_cases hab : a = b
        · exact Or.inl ⟨rfl, hw, by rw [hab]⟩
        · simp [hw, hab] at h
      · simp [hw] at h
    · simp only [inCol, hm, ite_false] at h
      exact absurd (by simpa using fourierCoeff_const (M := M) (L := L) 0 w) h
  | inr i =>
    by_cases hm : m = 0
    · subst hm
      simp only [inCol, ite_true] at h
      exact absurd (by simpa using fourierCoeff_const (M := M) (L := L) 0 w) h
    · simp only [inCol, hm, ite_false] at h
      have hsupp := (fourierSupp_pathEntry (M := M) (L := L) P (blkD V) (blkC V) (m - 1) i a).star
      obtain ⟨μ, hμc, hiμ, hμ⟩ := hsupp w h
      refine Or.inr ⟨hm, i, μ, rfl, by rw [hμc]; omega, hiμ, hμ⟩

theorem degIn_neg_multisetFreq {μ : Multiset (Fin s)} {w : Grid M L}
    (hw : -w = multisetFreq P μ) (hμ : Multiset.card μ < M) : degIn w = Multiset.card μ := by
  rw [degIn, ← Prod.fst_neg, hw, multisetFreq_fst, ZMod.val_natCast, Nat.mod_eq_of_lt hμ]

end Support

/-! ### The row states -/

section RowStates

variable (P : ℕ)

/-- The amplitude of the row state on the input-index register `(κ ⊕ Fin s) ⊕ Fin L` (valid
labels, then `L` dummy labels), for the frequency `w`, degree `m` and retained output `a`
(Appendix D.1: "the uniform state over the possible indices padded to `h_m` distinct entries").
For `m ≥ 1` and a decodable `-w` whose multiset `μ` has size `m`, it is uniform with amplitude
`1/√m` on the distinct elements of `μ` and on `m - |supp μ|` dummy labels. For degree zero it is
the retained index `a`. Otherwise (frequencies that never occur) it is the fixed unit vector
`e_a`. -/
noncomputable def rowAmp (w : Grid M L) (m : ℕ) (a : κ) (y : (κ ⊕ Fin s) ⊕ Fin L) : ℂ :=
  match decode (M := M) (L := L) (s := s) P (-w) with
  | some μ =>
      if m ≠ 0 ∧ Multiset.card μ = m then
        match y with
        | Sum.inl (Sum.inl _) => 0
        | Sum.inl (Sum.inr i) => if i ∈ μ then ((Real.sqrt m : ℝ) : ℂ)⁻¹ else 0
        | Sum.inr k => if (k : ℕ) < m - μ.toFinset.card then ((Real.sqrt m : ℝ) : ℂ)⁻¹ else 0
      else if y = Sum.inl (Sum.inl a) then 1 else 0
  | none => if y = Sum.inl (Sum.inl a) then 1 else 0

theorem rowAmp_inl_inr {hP : P.Prime} {hs : s < P} {hLP : L < P} {hM : L * (P - 1) < M}
    {w : Grid M L} {μ : Multiset (Fin s)} {m : ℕ} (hm : m ≠ 0) (hμc : Multiset.card μ = m)
    (hmL : m ≤ L) (hw : -w = multisetFreq P μ) (a : κ) {i : Fin s} (hi : i ∈ μ) :
    rowAmp P w m a (Sum.inl (Sum.inr i)) = ((Real.sqrt m : ℝ) : ℂ)⁻¹ := by
  have hd : decode (M := M) (L := L) (s := s) P (-w) = some μ := by
    rw [hw]; exact decode_multisetFreq hP hs hLP hM (by omega)
  simp only [rowAmp, hd, hm, hμc, ne_eq, not_false_eq_true, and_self, ite_true, hi]

theorem rowAmp_zero_inl_inl (w : Grid M L) (a b : κ) :
    rowAmp (s := s) P w 0 a (Sum.inl (Sum.inl b)) = if b = a then 1 else 0 := by
  unfold rowAmp
  split <;> simp

end RowStates

/-! ### The five steps and the selected block -/

section Pipeline

variable (P : ℕ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)

/-- The normalisation `|G|^{-1/2}` of the uniform superposition and of the Fourier transforms. -/
noncomputable def gridNorm (M L : ℕ) [NeZero M] : ℂ := ((Real.sqrt (Fintype.card (Grid M L)) : ℝ) : ℂ)⁻¹

theorem gridNorm_mul_self : gridNorm M L * gridNorm M L = (Fintype.card (Grid M L) : ℂ)⁻¹ := by
  rw [gridNorm, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

/-- Step 1 on the selected branch: `|x⟩ ↦ |x⟩ ⊗ |G|^{-1/2} ∑_z |z⟩ ⊗ b_x(z)`, with
`b_x(z) = ½ ∑_m √h_m |m⟩ ⊗ u_{m,x}(z)` (eq. (D.3)). -/
noncomputable def prepBlock :
    Matrix ((κ ⊕ Fin s) × (Grid M L × (Fin (L + 1) × κ))) (κ ⊕ Fin s) ℂ :=
  Matrix.of fun p x => if p.1 = x then gridNorm M L * ((1 / 2 : ℂ) *
    ((Real.sqrt (hdeg p.2.2.1) : ℝ) : ℂ) * inCol P V p.2.2.1 x p.2.1 p.2.2.2) else 0

/-- Step 2: the inverse Fourier transform `|z⟩ ↦ |G|^{-1/2} ∑_w conj(χ_w(z)) |w⟩` on the phase
register. -/
noncomputable def iftStep :
    Matrix ((κ ⊕ Fin s) × (Grid M L × (Fin (L + 1) × κ)))
      ((κ ⊕ Fin s) × (Grid M L × (Fin (L + 1) × κ))) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2.2 = q.2.2 then gridNorm M L * star (chi p.2.1 q.2.1)
    else 0

/-- Step 3: erase the input index by preparing the row state in reverse and projecting the
input-index register onto its clean value; on valid labels this is `⟨φ_{w,m,a}|`. -/
noncomputable def eraseIdxStep :
    Matrix (Grid M L × (Fin (L + 1) × κ)) ((κ ⊕ Fin s) × (Grid M L × (Fin (L + 1) × κ))) ℂ :=
  Matrix.of fun p q => if p = q.2 then star (rowAmp (s := s) P p.1 p.2.1 p.2.2 (Sum.inl q.1))
    else 0

/-- Step 4: erase the degree by subtracting the degree recovered from `w`, and project. -/
def eraseDegStep : Matrix (Grid M L × κ) (Grid M L × (Fin (L + 1) × κ)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2.2 ∧ (q.2.1 : ℕ) = degIn p.1 then 1 else 0

/-- Step 5: the forward Fourier transform `|w⟩ ↦ |G|^{-1/2} ∑_z χ_w(z) |z⟩`. -/
noncomputable def ftStep : Matrix (Grid M L × κ) (Grid M L × κ) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then gridNorm M L * chi q.1 p.1 else 0

/-- The selected block of the input encoder before amplification (Appendix D.1). -/
noncomputable def inEncoderBlock : Matrix (Grid M L × κ) (κ ⊕ Fin s) ℂ :=
  ftStep (M := M) (L := L) (κ := κ) * eraseDegStep (M := M) (L := L) (κ := κ) *
    eraseIdxStep (M := M) (L := L) (κ := κ) (s := s) P *
    iftStep (M := M) (L := L) (κ := κ) (s := s) * prepBlock (M := M) (L := L) P V

theorem iftStep_mul_prepBlock_apply (q : (κ ⊕ Fin s) × (Grid M L × (Fin (L + 1) × κ)))
    (x : κ ⊕ Fin s) :
    (iftStep (M := M) (L := L) (κ := κ) (s := s) * prepBlock (M := M) (L := L) P V) q x =
      if q.1 = x then (1 / 2 : ℂ) *
      ((Real.sqrt (hdeg q.2.2.1) : ℝ) : ℂ) *
        fourierCoeff (fun z => inCol P V q.2.2.1 x z q.2.2.2) q.2.1 else 0 := by
  obtain ⟨x', w, m, a⟩ := q
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x']
  · rw [Fintype.sum_prod_type]
    have hz : ∀ z : Grid M L, ∑ y : Fin (L + 1) × κ,
        iftStep (M := M) (L := L) (κ := κ) (s := s) (x', w, m, a) (x', z, y) *
          prepBlock (M := M) (L := L) P V (x', z, y) x =
        iftStep (M := M) (L := L) (κ := κ) (s := s) (x', w, m, a) (x', z, (m, a)) *
          prepBlock (M := M) (L := L) P V (x', z, (m, a)) x := by
      intro z
      rw [Finset.sum_eq_single (m, a)]
      · intro y _ hy; simp [iftStep, Ne.symm hy]
      · simp
    simp_rw [hz]
    simp only [iftStep, prepBlock, of_apply, and_self, ite_true]
    by_cases hx : x' = x
    · subst hx
      simp only [ite_true, fourierCoeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← gridNorm_mul_self]; ring
    · simp [hx]
  · intro b _ hb
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [iftStep, Ne.symm hb]
  · simp

theorem eraseIdx_mul_apply (q : Grid M L × (Fin (L + 1) × κ)) (x : κ ⊕ Fin s) :
    (eraseIdxStep (M := M) (L := L) (κ := κ) (s := s) P *
      (iftStep (M := M) (L := L) (κ := κ) (s := s) * prepBlock (M := M) (L := L) P V)) q x =
      star (rowAmp (s := s) P q.1 q.2.1 q.2.2 (Sum.inl x)) * ((1 / 2 : ℂ) *
        ((Real.sqrt (hdeg q.2.1) : ℝ) : ℂ) *
          fourierCoeff (fun z => inCol P V q.2.1 x z q.2.2) q.1) := by
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [eraseIdxStep, of_apply, iftStep_mul_prepBlock_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs <;> simp_all
  · simp

theorem eraseDeg_mul_apply (q : Grid M L × κ) (x : κ ⊕ Fin s) :
    (eraseDegStep (M := M) (L := L) (κ := κ) * (eraseIdxStep (M := M) (L := L) (κ := κ) (s := s) P *
      (iftStep (M := M) (L := L) (κ := κ) (s := s) * prepBlock (M := M) (L := L) P V))) q x =
      ∑ m : Fin (L + 1), if (m : ℕ) = degIn q.1 then
        star (rowAmp (s := s) P q.1 m q.2 (Sum.inl x)) * ((1 / 2 : ℂ) *
          ((Real.sqrt (hdeg m) : ℝ) : ℂ) * fourierCoeff (fun z => inCol P V m x z q.2) q.1)
        else 0 := by
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single q.2]
    · simp only [eraseDegStep, of_apply, eraseIdx_mul_apply, true_and]
      split_ifs <;> simp
    · intro b _ hb; simp [eraseDegStep, Ne.symm hb]
    · simp
  · intro w _ hw
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [eraseDegStep, Ne.symm hw]
  · simp

/-- The key coefficient identity: for `m ≤ L`, a nonzero Fourier coefficient of a degree-`m`
column forces the degree readout `deg w = m` and the eraser factor
`conj(φ_{w,m,a}(x)) √h_m = 1` (Appendix D.1: "The overlap of this state with any admissible `|j⟩`
is `1/√h_m`"; "The factor `√m` pays in advance for erasing the original index"). -/
theorem coeff_readout {hP : P.Prime} {hs : s < P} {hLP : L < P} {hM : L * (P - 1) < M}
    {m : ℕ} (hmL : m ≤ L) {x : κ ⊕ Fin s} {a : κ} {w : Grid M L}
    (h : fourierCoeff (fun z => inCol P V m x z a) w ≠ 0) :
    degIn w = m ∧ star (rowAmp (s := s) P w m a (Sum.inl x)) *
      ((Real.sqrt (hdeg m) : ℝ) : ℂ) = 1 := by
  have hLM : L < M := by
    have : 1 ≤ P - 1 := by have := hP.two_le; omega
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right L this) hM
  rcases fourierCoeff_inCol_ne_zero P V h with ⟨rfl, rfl, rfl⟩ | ⟨hm, i, μ, rfl, hμc, hiμ, hμ⟩
  · refine ⟨by simp [degIn], ?_⟩
    rw [rowAmp_zero_inl_inl]
    simp [hdeg]
  · refine ⟨by rw [degIn_neg_multisetFreq P hμ (by omega), hμc], ?_⟩
    rw [rowAmp_inl_inr (hP := hP) (hs := hs) (hLP := hLP) (hM := hM) P hm hμc hmL hμ a hiμ]
    have hpos : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hm)
    simp only [hdeg, hm, ite_false, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [inv_mul_cancel₀ (by exact_mod_cast hpos.ne')]

/-- **The selected block of the input encoder** (Appendix D.1): in exact arithmetic,
`K₀ = 𝓔_L / 2`, where `𝓔_L` is the input field map of eq. (C.11) on the grid of eq. (C.24)–(C.25).
The hypotheses are those of the frequency decoding: `P` prime with `s < P`, `L < P`, and
`L(P - 1) < M`. -/
theorem inEncoderBlock_eq (hP : P.Prime) (hs : s < P) (hLP : L < P) (hM : L * (P - 1) < M) :
    inEncoderBlock (M := M) (L := L) P V = (1 / 2 : ℂ) • gridInFieldMap P V L := by
  ext ⟨z, a⟩ x
  have hassoc : inEncoderBlock (M := M) (L := L) P V = ftStep (M := M) (L := L) (κ := κ) *
      (eraseDegStep (M := M) (L := L) (κ := κ) * (eraseIdxStep (M := M) (L := L) (κ := κ) (s := s) P *
        (iftStep (M := M) (L := L) (κ := κ) (s := s) * prepBlock (M := M) (L := L) P V))) := by
    simp only [inEncoderBlock, Matrix.mul_assoc]
  rw [hassoc, mul_apply, Fintype.sum_prod_type]
  have hw : ∀ w : Grid M L, ∑ a' : κ, ftStep (M := M) (L := L) (κ := κ) (z, a) (w, a') *
      (eraseDegStep (M := M) (L := L) (κ := κ) * (eraseIdxStep (M := M) (L := L) (κ := κ) (s := s) P *
        (iftStep (M := M) (L := L) (κ := κ) (s := s) * prepBlock (M := M) (L := L) P V))) (w, a') x =
      gridNorm M L * chi w z * (eraseDegStep (M := M) (L := L) (κ := κ) *
        (eraseIdxStep (M := M) (L := L) (κ := κ) (s := s) P *
        (iftStep (M := M) (L := L) (κ := κ) (s := s) * prepBlock (M := M) (L := L) P V))) (w, a) x := by
    intro w
    rw [Finset.sum_eq_single a]
    · simp [ftStep]
    · intro b _ hb; simp [ftStep, Ne.symm hb]
    · simp
  simp_rw [hw, eraseDeg_mul_apply]
  -- right-hand side: Fourier inversion of each column
  rw [Matrix.smul_apply, gridInFieldMap, stack_apply, inputField_conjTranspose_apply]
  have hinv : ∑ m ∈ Finset.range (L + 1), inCol P V m x z a = ∑ m ∈ Finset.range (L + 1),
      ∑ w, fourierCoeff (fun z => inCol P V m x z a) w * chi w z :=
    Finset.sum_congr rfl fun m _ => fourier_inversion (fun z => inCol P V m x z a) z
  rw [hinv, Finset.sum_comm, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  -- for each frequency `w`, only the degree `deg w` survives
  have key : (∑ m : Fin (L + 1), if (m : ℕ) = degIn w then
      star (rowAmp (s := s) P w m a (Sum.inl x)) * ((1 / 2 : ℂ) *
        ((Real.sqrt (hdeg m) : ℝ) : ℂ) * fourierCoeff (fun z => inCol P V m x z a) w) else 0) =
      (1 / 2 : ℂ) * ∑ m ∈ Finset.range (L + 1), fourierCoeff (fun z => inCol P V m x z a) w := by
    by_cases hdL : degIn w ≤ L
    · have hfin : (∑ m : Fin (L + 1), if (m : ℕ) = degIn w then
          star (rowAmp (s := s) P w m a (Sum.inl x)) * ((1 / 2 : ℂ) *
            ((Real.sqrt (hdeg m) : ℝ) : ℂ) * fourierCoeff (fun z => inCol P V m x z a) w)
          else 0) = (1 / 2 : ℂ) * fourierCoeff (fun z => inCol P V (degIn w) x z a) w := by
        rw [Finset.sum_eq_single ⟨degIn w, by omega⟩ (fun b _ hb => by
          rw [ite_eq_right]; intro h; exact hb (Fin.ext h)) (by simp)]
        simp only [ite_true]
        by_cases h0 : fourierCoeff (fun z => inCol P V (degIn w) x z a) w = 0
        · rw [h0]; ring
        · obtain ⟨-, h1⟩ := coeff_readout (hP := hP) (hs := hs) (hLP := hLP) (hM := hM) P V
            hdL h0
          calc star (rowAmp (s := s) P w (degIn w) a (Sum.inl x)) * ((1 / 2 : ℂ) *
                ((Real.sqrt (hdeg (degIn w)) : ℝ) : ℂ) *
                  fourierCoeff (fun z => inCol P V (degIn w) x z a) w)
              = (star (rowAmp (s := s) P w (degIn w) a (Sum.inl x)) *
                  ((Real.sqrt (hdeg (degIn w)) : ℝ) : ℂ)) * ((1 / 2 : ℂ) *
                  fourierCoeff (fun z => inCol P V (degIn w) x z a) w) := by ring
            _ = _ := by rw [h1, one_mul]
      have hsum : ∑ m ∈ Finset.range (L + 1), fourierCoeff (fun z => inCol P V m x z a) w =
          fourierCoeff (fun z => inCol P V (degIn w) x z a) w := by
        rw [Finset.sum_eq_single (degIn w)]
        · intro m hm hne
          by_contra h0
          exact hne (coeff_readout (hP := hP) (hs := hs) (hLP := hLP) (hM := hM) P V
            (by have := Finset.mem_range.1 hm; omega) h0).1.symm
        · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
      rw [hfin, hsum]
    · have hfin : (∑ m : Fin (L + 1), if (m : ℕ) = degIn w then
          star (rowAmp (s := s) P w m a (Sum.inl x)) * ((1 / 2 : ℂ) *
            ((Real.sqrt (hdeg m) : ℝ) : ℂ) * fourierCoeff (fun z => inCol P V m x z a) w)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [ite_eq_right]; intro h; have := m.isLt; omega
      have hsum : ∑ m ∈ Finset.range (L + 1), fourierCoeff (fun z => inCol P V m x z a) w = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        by_contra h0
        have := (coeff_readout (hP := hP) (hs := hs) (hLP := hLP) (hM := hM) P V
          (by have := Finset.mem_range.1 hm; omega) h0).1
        have := Finset.mem_range.1 hm
        omega
      rw [hfin, hsum, mul_zero]
  rw [key, ← Finset.sum_mul, gridNorm]
  ring

end Pipeline

end LinearQuerySynthesis
