import LinearQuerySynthesis.PhaseGrid

/-!
# Lemma C.1: arbitrary frequencies with zeroth coordinate one

* `lemma_3_1_freq`: Lemma C.1 (`lem:tail`; Lemma 3.1 in the numbering of the Lean names) for any
  frequencies `ν_i` of the grid whose zeroth coordinate is one, as the manuscript states it;
  `lemma_3_1` is the instance `ν = freqVec P` (the closing `example`).
-/

/-! ## Section definitions (`freqPhase`, `freqRest`, `freqPhase_eq_phaseFamily`, `freqRest_mem_unitaryGroup`, `gridPhase_eq_freqPhase`, ...) -/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

open Matrix

section

variable {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The phase matrix `Z(z) = diag(χ_{ν_1}(z), …, χ_{ν_s}(z))` for arbitrary frequencies `ν`. -/
noncomputable def freqPhase (ν : Fin s → Grid M L) (z : Grid M L) : Matrix (Fin s) (Fin s) ℂ :=
  diagonal fun j => chi (ν j) z

/-- The phase matrix with the common coordinate removed. -/
noncomputable def freqRest (ν : Fin s → Grid M L) (z' : Fin L → ZMod M) :
    Matrix (Fin s) (Fin s) ℂ :=
  diagonal fun j => ZMod.stdAddChar (∑ l, (ν j).2 l * z' l)

theorem freqPhase_eq_phaseFamily (ν : Fin s → Grid M L) (hν : ∀ j, (ν j).1 = 1) (z : Grid M L) :
    freqPhase ν z = phaseFamily M (freqRest ν) z := by
  rw [freqPhase, phaseFamily, freqRest, ← diagonal_smul]
  congr 1
  funext j
  simp only [chi, pairing, hν j, one_mul, AddChar.map_add_eq_mul, commonPhase, Pi.smul_apply,
    smul_eq_mul]

theorem freqRest_mem_unitaryGroup (ν : Fin s → Grid M L) (z' : Fin L → ZMod M) :
    freqRest ν z' ∈ unitaryGroup (Fin s) ℂ :=
  diagonal_unimodular_mem_unitaryGroup fun _ => AddChar.norm_apply _ _

/-- The code of eq. (3.3) is an instance. -/
theorem gridPhase_eq_freqPhase (P : ℕ) (z : Grid M L) :
    gridPhase (s := s) P z = freqPhase (freqVec P) z := rfl

/-- The input field map `𝓔_t` for the frequencies `ν`. -/
noncomputable def freqInFieldMap (ν : Fin s → Grid M L) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)
    (t : ℕ) : Matrix (Grid M L × κ) (κ ⊕ Fin s) ℂ :=
  stack fun z => (inputField V t (freqPhase ν z))ᴴ

/-- The output field map `𝓡_t` for the frequencies `ν`. -/
noncomputable def freqOutFieldMap (ν : Fin s → Grid M L) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ)
    (t : ℕ) : Matrix (Grid M L × κ) (κ ⊕ Fin s) ℂ :=
  stack fun z => (outputField V t (freqPhase ν z))ᴴ

/-- The phase-controlled feedback `F̃` for the frequencies `ν`. -/
noncomputable def freqCtrlFeedback (ν : Fin s → Grid M L) (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) :
    Matrix (Grid M L × κ) (Grid M L × κ) ℂ :=
  ctrl fun z => feedback V (freqPhase ν z)

/-- **Lemma 3.1 (Lemma C.1 of the manuscript) for arbitrary frequencies with zeroth coordinate
one.** Let `V` be unitary with `‖D‖ ≤ r < 1` and `2L < M`. Then for `t = L, 2L` and
`T = 𝓔_t, 𝓡_t`, `0 ⪯ I - T†T` and `‖I - T†T‖ ≤ r^{2t}`, and
`‖𝓡_L† F̃ 𝓔_L - V‖ ≤ (3 + 2(1 + r^L)/(1 - r)) r^{2L}`. -/
theorem lemma_3_1_freq (ν : Fin s → Grid M L) (hν : ∀ j, (ν j).1 = 1)
    {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) {r : ℝ} (hD : ‖blkD V‖ ≤ r) (hr : r < 1)
    (hL : 2 * L < M) :
    (∀ t ∈ ({L, 2 * L} : Finset ℕ),
      (0 ≤ (1 : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) -
          (freqInFieldMap ν V t)ᴴ *
            freqInFieldMap ν V t ∧
        ‖(1 : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) -
          (freqInFieldMap ν V t)ᴴ *
            freqInFieldMap ν V t‖ ≤ r ^ (2 * t)) ∧
      (0 ≤ (1 : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) -
          (freqOutFieldMap ν V t)ᴴ *
            freqOutFieldMap ν V t ∧
        ‖(1 : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) -
          (freqOutFieldMap ν V t)ᴴ *
            freqOutFieldMap ν V t‖ ≤ r ^ (2 * t))) ∧
    ‖(freqOutFieldMap ν V L)ᴴ *
        freqCtrlFeedback ν V *
        freqInFieldMap ν V L - V‖ ≤
      (3 + 2 * (1 + r ^ L) / (1 - r)) * r ^ (2 * L) := by
  have hW := freqRest_mem_unitaryGroup (M := M) (L := L) (s := s) ν
  have eI : ∀ t, freqInFieldMap ν V t =
      inFieldMap M V (freqRest ν) t := fun t => by
    simp only [freqInFieldMap, inFieldMap, freqPhase_eq_phaseFamily ν hν]
  have eO : ∀ t, freqOutFieldMap ν V t =
      outFieldMap M V (freqRest ν) t := fun t => by
    simp only [freqOutFieldMap, outFieldMap, freqPhase_eq_phaseFamily ν hν]
  have eF : freqCtrlFeedback ν V =
      ctrlFeedback M V (freqRest ν) := by
    simp only [freqCtrlFeedback, ctrlFeedback, freqPhase_eq_phaseFamily ν hν]
  refine ⟨fun t ht => ?_, ?_⟩
  · have htM : t < M := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> omega
    rw [eI, eO]
    exact ⟨one_sub_gram_inFieldMap hV hW hD htM, one_sub_gram_outFieldMap hV hW hD htM⟩
  · rw [eI, eO, eF]
    exact sandwich_bound hV hW hD hr hL

/-- The existing `lemma_3_1` (code `freqVec P`) is the instance `ν = freqVec P`. -/
example (P : ℕ) {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) {r : ℝ} (hD : ‖blkD V‖ ≤ r) (hr : r < 1)
    (hL : 2 * L < M) :
    ‖(gridOutFieldMap (M := M) (L := L) P V L)ᴴ * gridCtrlFeedback (M := M) (L := L) P V *
        gridInFieldMap (M := M) (L := L) P V L - V‖ ≤
      (3 + 2 * (1 + r ^ L) / (1 - r)) * r ^ (2 * L) :=
  (lemma_3_1_freq (M := M) (L := L) (freqVec P) (fun _ => rfl) hV hD hr hL).2

end

end LinearQuerySynthesis
