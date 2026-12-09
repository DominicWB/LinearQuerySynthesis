/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FieldMaps
import LinearQuerySynthesis.PowerSums
import Mathlib.Algebra.Field.ZMod

/-!
# The phase grid and the frequency code (Appendix C.2)

The grid is `G = (ℤ/Mℤ)^{L+1}` (eq. (C.5)). We write it as `ZMod M × (Fin L → ZMod M)`, the
common phase coordinate first; this is `(ℤ/Mℤ)^{L+1}` up to the obvious relabelling of
coordinates. The character of a frequency `w` is `χ_w(z) = exp(2πi w·z/M)`.

The eliminated coordinates are `Fin s`; the coordinate `j` carries the label `i = j + 1 ∈ [1, s]`
(Appendix C.2: "Scanning `1, …, s`"), and the frequency vector
`v_i = (1, i mod P, i² mod P, …, i^L mod P)`. The phase matrix is
`Z(z) = diag(χ_{v_1}(z), …, χ_{v_s}(z))`.

Main results:
* `gridPhase_eq_phaseFamily`: `Z(z) = ω(z₀) W(z')`, the common-phase structure on which the proof
  of Lemma C.1 rests (`LinearQuerySynthesis.FieldMaps`);
* `lemma_3_1`: Lemma C.1 for the grid of eq. (C.24)–(C.25), for `2L < M`;
* `multisetFreq_injective`: the decoding statement of Appendix C.2 — two multisets of size at most
  `L` with the same frequency coincide, when `P` is a prime with `s < P`, `L < P`, and
  `L(P-1) < M` (no wrap modulo `M`);
* `decode`: the decoder, with `decode_multisetFreq` and `decode_eq_some`;
* `multisetFreq_ne_of_card_ne`: different degrees up to `2L` have different frequencies
  ("The separate common phase makes different degrees through `2L` orthogonal").
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

open Matrix

/-- The grid `G = (ℤ/Mℤ)^{L+1}` of eq. (C.5), common coordinate first. -/
abbrev Grid (M L : ℕ) := ZMod M × (Fin L → ZMod M)

section Characters

variable {M L : ℕ} [NeZero M]

/-- The pairing `w·z = w₀ z₀ + ∑_l w_l z_l ∈ ℤ/Mℤ`. -/
def pairing (w z : Grid M L) : ZMod M := w.1 * z.1 + ∑ l, w.2 l * z.2 l

/-- The character `χ_w(z) = exp(2πi w·z / M)` (Appendix C.2). -/
noncomputable def chi (w z : Grid M L) : ℂ := ZMod.stdAddChar (pairing w z)

theorem pairing_add_left (w w' z : Grid M L) : pairing (w + w') z = pairing w z + pairing w' z := by
  simp only [pairing, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem pairing_neg_left (w z : Grid M L) : pairing (-w) z = -pairing w z := by
  simp only [pairing, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

theorem pairing_zero_left (z : Grid M L) : pairing 0 z = 0 := by simp [pairing]

theorem pairing_add_right (w z z' : Grid M L) : pairing w (z + z') = pairing w z + pairing w z' := by
  simp only [pairing, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem pairing_comm (w z : Grid M L) : pairing w z = pairing z w := by
  simp only [pairing, mul_comm]

theorem chi_add_left (w w' z : Grid M L) : chi (w + w') z = chi w z * chi w' z := by
  rw [chi, pairing_add_left, AddChar.map_add_eq_mul]; rfl

theorem chi_zero_left (z : Grid M L) : chi 0 z = 1 := by
  rw [chi, pairing_zero_left, AddChar.map_zero_eq_one]

theorem chi_neg_left (w z : Grid M L) : chi (-w) z = star (chi w z) := by
  rw [chi, chi, pairing_neg_left, AddChar.map_neg_eq_conj]; rfl

theorem norm_chi (w z : Grid M L) : ‖chi w z‖ = 1 := AddChar.norm_apply _ _

theorem star_chi_mul_self (w z : Grid M L) : star (chi w z) * chi w z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_chi]
  simp

theorem chi_sum_left {ι : Type*} (s : Finset ι) (f : ι → Grid M L) (z : Grid M L) :
    chi (∑ i ∈ s, f i) z = ∏ i ∈ s, chi (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add_left, ih]

theorem chi_multiset_sum_left (μ : Multiset (Grid M L)) (z : Grid M L) :
    chi μ.sum z = (μ.map fun w => chi w z).prod := by
  induction μ using Multiset.induction_on with
  | empty => simp [chi_zero_left]
  | cons a μ ih => rw [Multiset.sum_cons, chi_add_left, ih, Multiset.map_cons, Multiset.prod_cons]

/-- The character `z ↦ χ_w(z)` as an additive character of the grid. -/
noncomputable def chiChar (w : Grid M L) : AddChar (Grid M L) ℂ where
  toFun z := chi w z
  map_zero_eq_one' := by rw [chi, pairing_comm, pairing_zero_left, AddChar.map_zero_eq_one]
  map_add_eq_mul' z z' := by rw [chi, pairing_add_right, AddChar.map_add_eq_mul]; rfl

/-- Character orthogonality on the grid: `∑_z χ_w(z) = |G| [w = 0]`. -/
theorem sum_chi (w : Grid M L) :
    ∑ z, chi w z = if w = 0 then (Fintype.card (Grid M L) : ℂ) else 0 := by
  split_ifs with hw
  · subst hw; simp [chi_zero_left]
  · have hne : chiChar w ≠ 1 := by
      intro h1
      apply hw
      -- every coordinate of `w` vanishes
      have hcoord : ∀ c : ZMod M, ZMod.stdAddChar c = 1 → c = 0 := fun c hc => by
        rw [← (ZMod.stdAddChar (N := M)).map_zero_eq_one] at hc
        exact ZMod.injective_stdAddChar hc
      ext
      · have := congrArg (fun ψ : AddChar (Grid M L) ℂ => ψ (1, 0)) h1
        simp only [chiChar, AddChar.coe_mk, AddChar.one_apply, chi, pairing, mul_one,
          Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
        simpa using hcoord _ this
      · rename_i l
        have := congrArg (fun ψ : AddChar (Grid M L) ℂ => ψ (0, Pi.single l 1)) h1
        simp only [chiChar, AddChar.coe_mk, AddChar.one_apply, chi, pairing, mul_zero,
          zero_add] at this
        rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb])
          (by simp)] at this
        simpa using hcoord _ (by simpa using this)
    exact AddChar.sum_eq_zero_of_ne_one hne

/-- `∑_z χ_w(z) conj(χ_{w'}(z)) = |G| [w = w']`. -/
theorem sum_chi_mul_star (w w' : Grid M L) :
    ∑ z, chi w z * star (chi w' z) = if w = w' then (Fintype.card (Grid M L) : ℂ) else 0 := by
  simp_rw [← chi_neg_left, ← chi_add_left]
  rw [sum_chi]
  simp [sub_eq_zero, ← sub_eq_add_neg]

end Characters

/-! ### Frequency vectors and the phase matrix -/

section Phase

variable {M L s : ℕ} [NeZero M]

/-- The frequency vector `v_i = (1, i mod P, i² mod P, …, i^L mod P)` of the eliminated coordinate
`j : Fin s`, with label `i = j + 1` (eq. (C.24)). -/
def freqVec (P : ℕ) (j : Fin s) : Grid M L :=
  (1, fun l => ((((j : ℕ) + 1) ^ ((l : ℕ) + 1) % P : ℕ) : ZMod M))

/-- The phase matrix `Z(z) = diag(χ_{v_1}(z), …, χ_{v_s}(z))` (eq. (C.25)). -/
noncomputable def gridPhase (P : ℕ) (z : Grid M L) : Matrix (Fin s) (Fin s) ℂ :=
  diagonal fun j => chi (freqVec P j) z

/-- The phase matrix with the common coordinate removed, `W(z') = diag(χ'_{v_j}(z'))`. -/
noncomputable def restPhase (P : ℕ) (z' : Fin L → ZMod M) : Matrix (Fin s) (Fin s) ℂ :=
  diagonal fun j => ZMod.stdAddChar (∑ l, (freqVec (M := M) (L := L) P j).2 l * z' l)

theorem gridPhase_eq_phaseFamily (P : ℕ) (z : Grid M L) :
    gridPhase (s := s) P z = phaseFamily M (restPhase P) z := by
  rw [gridPhase, phaseFamily, restPhase, ← diagonal_smul]
  congr 1
  funext j
  simp only [chi, pairing, freqVec, one_mul, AddChar.map_add_eq_mul, commonPhase, Pi.smul_apply,
    smul_eq_mul]

theorem diagonal_unimodular_mem_unitaryGroup {d : Fin s → ℂ} (hd : ∀ j, ‖d j‖ = 1) :
    diagonal d ∈ unitaryGroup (Fin s) ℂ := by
  have h : ∀ j, star (d j) * d j = 1 := fun j => by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hd j]
    simp
  refine ⟨?_, ?_⟩
  · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    simp only [Pi.star_apply, h, diagonal_one]
  · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    simp only [Pi.star_apply, mul_comm (d _), h, diagonal_one]

theorem restPhase_mem_unitaryGroup (P : ℕ) (z' : Fin L → ZMod M) :
    restPhase (s := s) P z' ∈ unitaryGroup (Fin s) ℂ :=
  diagonal_unimodular_mem_unitaryGroup fun _ => AddChar.norm_apply _ _

theorem gridPhase_mem_unitaryGroup (P : ℕ) (z : Grid M L) :
    gridPhase (s := s) P z ∈ unitaryGroup (Fin s) ℂ := by
  rw [gridPhase_eq_phaseFamily]
  exact phaseFamily_mem_unitaryGroup (restPhase_mem_unitaryGroup P) z

end Phase

/-! ### Lemma C.1 for the grid of eq. (C.24)–(C.25) -/

section Lemma31

variable {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The input field map `𝓔_t` of eq. (C.11) on the grid of eq. (C.24)–(C.25). -/
noncomputable def gridInFieldMap (P : ℕ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (t : ℕ) :
    Matrix (Grid M L × κ) (κ ⊕ Fin s) ℂ :=
  stack fun z => (inputField V t (gridPhase P z))ᴴ

/-- The output field map `𝓡_t` of eq. (C.12) on the grid of eq. (C.24)–(C.25). -/
noncomputable def gridOutFieldMap (P : ℕ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (t : ℕ) :
    Matrix (Grid M L × κ) (κ ⊕ Fin s) ℂ :=
  stack fun z => (outputField V t (gridPhase P z))ᴴ

/-- The phase-controlled feedback `F̃` on the grid of eq. (C.24)–(C.25). -/
noncomputable def gridCtrlFeedback (P : ℕ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) :
    Matrix (Grid M L × κ) (Grid M L × κ) ℂ :=
  ctrl fun z => feedback V (gridPhase P z)

theorem gridInFieldMap_eq (P : ℕ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (t : ℕ) :
    gridInFieldMap (M := M) (L := L) P V t = inFieldMap M V (restPhase P) t := by
  simp only [gridInFieldMap, inFieldMap, gridPhase_eq_phaseFamily]

theorem gridOutFieldMap_eq (P : ℕ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (t : ℕ) :
    gridOutFieldMap (M := M) (L := L) P V t = outFieldMap M V (restPhase P) t := by
  simp only [gridOutFieldMap, outFieldMap, gridPhase_eq_phaseFamily]

theorem gridCtrlFeedback_eq (P : ℕ) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) :
    gridCtrlFeedback (M := M) (L := L) P V = ctrlFeedback M V (restPhase P) := by
  simp only [gridCtrlFeedback, ctrlFeedback, gridPhase_eq_phaseFamily]

/-- **Lemma C.1** (Truncation in the recovered block) for the grid of eq. (C.24)–(C.25). Let `V` be
unitary with `‖D‖ ≤ r < 1` and `2L < M`. Then for `t = L, 2L` and `T = 𝓔_t, 𝓡_t`,
`0 ≤ I - T†T` and `‖I - T†T‖ ≤ r^{2t}` (that is, `0 ⪯ I - T†T ⪯ r^{2t} I`), and
`‖𝓡_L† F̃ 𝓔_L - V‖ ≤ (3 + 2(1 + r^L)/(1 - r)) r^{2L}`. -/
theorem lemma_3_1 (P : ℕ) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) {r : ℝ} (hD : ‖blkD V‖ ≤ r) (hr : r < 1)
    (hL : 2 * L < M) :
    (∀ t ∈ ({L, 2 * L} : Finset ℕ),
      (0 ≤ (1 : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) -
          (gridInFieldMap (M := M) (L := L) P V t)ᴴ * gridInFieldMap (M := M) (L := L) P V t ∧
        ‖(1 : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) -
          (gridInFieldMap (M := M) (L := L) P V t)ᴴ * gridInFieldMap (M := M) (L := L) P V t‖ ≤
          r ^ (2 * t)) ∧
      (0 ≤ (1 : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) -
          (gridOutFieldMap (M := M) (L := L) P V t)ᴴ * gridOutFieldMap (M := M) (L := L) P V t ∧
        ‖(1 : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) -
          (gridOutFieldMap (M := M) (L := L) P V t)ᴴ * gridOutFieldMap (M := M) (L := L) P V t‖ ≤
          r ^ (2 * t))) ∧
    ‖(gridOutFieldMap (M := M) (L := L) P V L)ᴴ * gridCtrlFeedback (M := M) (L := L) P V *
        gridInFieldMap (M := M) (L := L) P V L - V‖ ≤
      (3 + 2 * (1 + r ^ L) / (1 - r)) * r ^ (2 * L) := by
  have hW := restPhase_mem_unitaryGroup (M := M) (L := L) (s := s) P
  refine ⟨fun t ht => ?_, ?_⟩
  · have htM : t < M := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> omega
    rw [gridInFieldMap_eq, gridOutFieldMap_eq]
    exact ⟨one_sub_gram_inFieldMap hV hW hD htM, one_sub_gram_outFieldMap hV hW hD htM⟩
  · rw [gridInFieldMap_eq, gridOutFieldMap_eq, gridCtrlFeedback_eq]
    exact sandwich_bound hV hW hD hr hL

end Lemma31

/-! ### The frequency code and its decoder -/

section Code

variable {M L s : ℕ} [NeZero M]

/-- The frequency `∑_{j∈μ} v_j` of a multiset of eliminated indices (Appendix C.2: "A term with
`m` phases has frequency `w = ± ∑_{j=1}^m v_{i_j}`"). -/
def multisetFreq (P : ℕ) (μ : Multiset (Fin s)) : Grid M L := (μ.map (freqVec P)).sum

theorem multisetFreq_zero (P : ℕ) : multisetFreq (M := M) (L := L) P (0 : Multiset (Fin s)) = 0 := by
  simp [multisetFreq]

theorem multisetFreq_cons (P : ℕ) (j : Fin s) (μ : Multiset (Fin s)) :
    multisetFreq (M := M) (L := L) P (j ::ₘ μ) = freqVec P j + multisetFreq P μ := by
  simp [multisetFreq]

/-- The common coordinate of a frequency is the degree (Appendix C.2: "the first coordinate gives
`m`"). -/
theorem multisetFreq_fst (P : ℕ) (μ : Multiset (Fin s)) :
    (multisetFreq (M := M) (L := L) P μ).1 = (Multiset.card μ : ZMod M) := by
  induction μ using Multiset.induction_on with
  | empty => simp [multisetFreq]
  | cons j μ ih =>
    rw [multisetFreq_cons, Prod.fst_add, ih, Multiset.card_cons]
    simp [freqVec, add_comm]

/-- The remaining coordinates of a frequency are the (unreduced) power sums of the residues. -/
theorem multisetFreq_snd (P : ℕ) (μ : Multiset (Fin s)) (l : Fin L) :
    (multisetFreq (M := M) (L := L) P μ).2 l =
      (((μ.map fun j : Fin s => (((j : ℕ) + 1) ^ ((l : ℕ) + 1) % P)).sum : ℕ) : ZMod M) := by
  induction μ using Multiset.induction_on with
  | empty => simp [multisetFreq]
  | cons j μ ih =>
    rw [multisetFreq_cons, Prod.snd_add, Pi.add_apply, ih, Multiset.map_cons, Multiset.sum_cons]
    simp [freqVec]

theorem multiset_sum_mod_le (P : ℕ) (hP : 0 < P) (μ : Multiset (Fin s)) (f : Fin s → ℕ) :
    (μ.map fun j => f j % P).sum ≤ Multiset.card μ * (P - 1) := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons j μ ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have : f j % P ≤ P - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hP)
    nlinarith

/-- **Decoding** (Appendix C.2). Let `P` be a prime with `s < P` and `L < P`, and let
`L(P - 1) < M`. Two multisets of eliminated indices of size at most `L` with the same frequency
are equal: the first coordinate gives the size, the other coordinates give the power sums of the
labels in `𝔽_P` without wrapping modulo `M`, and Newton's identities recover the multiset. -/
theorem multisetFreq_injective {P : ℕ} (hP : P.Prime) (hs : s < P) (hLP : L < P)
    (hM : L * (P - 1) < M) {μ ν : Multiset (Fin s)} (hμ : Multiset.card μ ≤ L)
    (hν : Multiset.card ν ≤ L)
    (h : multisetFreq (M := M) (L := L) P μ = multisetFreq P ν) : μ = ν := by
  have := Fact.mk hP
  have hP1 : 1 ≤ P - 1 := by have := hP.two_le; omega
  have hLM : L < M := lt_of_le_of_lt (Nat.le_mul_of_pos_right L hP1) hM
  -- equal sizes
  have hcard : Multiset.card μ = Multiset.card ν := by
    have h1 := congrArg Prod.fst h
    rw [multisetFreq_fst, multisetFreq_fst] at h1
    exact (natCast_zmod_eq_iff M (by omega) (by omega)).1 h1
  -- the residue map `j ↦ j + 1 ∈ 𝔽_P`
  set f : Fin s → ZMod P := fun j => ((j : ℕ) + 1 : ℕ)
  have hf : Function.Injective f := by
    intro a b hab
    have := (ZMod.natCast_eq_natCast_iff' _ _ P).1 hab
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext (by omega)
  -- equal power sums in `𝔽_P`
  have hpow : ∀ t : ℕ, 1 ≤ t → t ≤ Multiset.card (μ.map f) →
      ((μ.map f).map (· ^ t)).sum = ((ν.map f).map (· ^ t)).sum := by
    intro t ht1 htm
    rw [Multiset.card_map] at htm
    have htL : t - 1 < L := by omega
    have h2 := congrArg (fun w : Grid M L => w.2 ⟨t - 1, htL⟩) h
    rw [multisetFreq_snd, multisetFreq_snd] at h2
    simp only at h2
    have hb1 := multiset_sum_mod_le P hP.pos μ (fun j => ((j : ℕ) + 1) ^ (t - 1 + 1))
    have hb2 := multiset_sum_mod_le P hP.pos ν (fun j => ((j : ℕ) + 1) ^ (t - 1 + 1))
    have hμM : Multiset.card μ * (P - 1) < M :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hμ) hM
    have hνM : Multiset.card ν * (P - 1) < M :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hν) hM
    have h3 := (natCast_zmod_eq_iff M (by omega) (by omega)).1 h2
    have h4 := congrArg (fun n : ℕ => (n : ZMod P)) h3
    simp only [Nat.cast_multiset_sum, Multiset.map_map, Function.comp_def, ZMod.natCast_mod,
      Nat.cast_pow, Nat.cast_add, Nat.cast_one] at h4
    have ht : t - 1 + 1 = t := by omega
    rw [ht] at h4
    simp only [Multiset.map_map, Function.comp_def, f, Nat.cast_add, Nat.cast_one]
    exact h4
  have hchar : ∀ j : ℕ, 1 ≤ j → j ≤ Multiset.card (μ.map f) → (j : ZMod P) ≠ 0 := by
    intro j hj1 hjm
    rw [Multiset.card_map] at hjm
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have := multiset_eq_of_powerSum_eq (by rw [Multiset.card_map, Multiset.card_map, hcard])
    hchar hpow
  exact Multiset.map_injective hf this

/-- Different degrees up to `2L` give different frequencies when `2L < M` (Appendix C.2: "The
separate common phase makes different degrees through `2L` orthogonal regardless of collisions
among multisets at those larger degrees"). -/
theorem multisetFreq_ne_of_card_ne (P : ℕ) {μ ν : Multiset (Fin s)} (hL : 2 * L < M)
    (hμ : Multiset.card μ ≤ 2 * L) (hν : Multiset.card ν ≤ 2 * L)
    (hne : Multiset.card μ ≠ Multiset.card ν) :
    multisetFreq (M := M) (L := L) P μ ≠ multisetFreq P ν := by
  intro h
  have h1 := congrArg Prod.fst h
  rw [multisetFreq_fst, multisetFreq_fst] at h1
  exact hne ((natCast_zmod_eq_iff M (by omega) (by omega)).1 h1)

open Classical in
/-- The decoder of Appendix C.2: the multiset of size at most `L` whose frequency is `w`, if there
is one. Its correctness is `decode_multisetFreq` and `decode_eq_some`. (The manuscript's
polynomial-time algorithm — Newton's identities over `𝔽_P` and a scan of `1, …, s` — computes the
same function under the hypotheses of `multisetFreq_injective`; its running time is a classical
cost and is not formalized.) -/
noncomputable def decode (P : ℕ) (w : Grid M L) : Option (Multiset (Fin s)) :=
  if h : ∃ μ : Multiset (Fin s), Multiset.card μ ≤ L ∧ multisetFreq P μ = w then
    some (Classical.choose h) else none

theorem decode_eq_some {P : ℕ} {w : Grid M L} {μ : Multiset (Fin s)} (h : decode P w = some μ) :
    Multiset.card μ ≤ L ∧ multisetFreq P μ = w := by
  unfold decode at h
  split_ifs at h with hex
  · cases h; exact Classical.choose_spec hex

theorem decode_multisetFreq {P : ℕ} (hP : P.Prime) (hs : s < P) (hLP : L < P)
    (hM : L * (P - 1) < M) {μ : Multiset (Fin s)} (hμ : Multiset.card μ ≤ L) :
    decode (M := M) (L := L) P (multisetFreq P μ) = some μ := by
  have hex : ∃ ν : Multiset (Fin s), Multiset.card ν ≤ L ∧
      multisetFreq (M := M) (L := L) P ν = multisetFreq P μ := ⟨μ, hμ, rfl⟩
  have hd : decode (M := M) (L := L) P (multisetFreq P μ) = some (Classical.choose hex) := by
    unfold decode; simp only [hex, dite_true]
  rw [hd]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  rw [multisetFreq_injective hP hs hLP hM h1 hμ h2]

end Code

end LinearQuerySynthesis
