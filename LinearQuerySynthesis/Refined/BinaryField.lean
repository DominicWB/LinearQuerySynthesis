/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PhaseGrid
import LinearQuerySynthesis.Refined.BinaryGrid

/-!
# Lemma C.1 on the binary grid (Appendices H.3 and C.1)

The phase matrix of the binary grid is `Z(z) = diag(χ_{ν_i}(z))`. Every frequency has degree
coordinate one, so `Z(z) = ω(z₀) W(z')` with the common phase `ω(z₀) = e^{2πi z₀/2^{e_*}}` and the
unitary diagonal `W(z')` of the products over the registers `(u, h)` (`binPhase_eq_phaseFamily`).
This is the structure on which the proof of Lemma C.1 rests (`LinearQuerySynthesis.FieldMaps`),
and `2L < 2^{e_*}`. Hence:

* **`lemma_3_1_binary`**: for a unitary `V` with `‖D‖ ≤ r < 1`, the field maps `𝓔_t`, `𝓡_t` of
  the binary grid satisfy `0 ⪯ I - T†T ⪯ r^{2t} I` for `t = L, 2L`, and
  `‖𝓡_L† F̃ 𝓔_L - V‖ ≤ (3 + 2(1 + r^L)/(1 - r)) r^{2L}` (Eq. (C.16)).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Refined

open Matrix

variable {L m s : ℕ} {F : Type*} [Field F]

/-- The registers of the binary grid other than the degree register. -/
abbrev BRegs (L m : ℕ) := (u : Fin L) → Fin m → ZMod (2 ^ eu L (u + 1))

/-- The phase of label `i` on the registers: `∏_{u,h} e^{2πi [α_i^{2u-1}]_h z_{u,h}/2^{e_u}}`. -/
noncomputable def binRest (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F) (z' : BRegs L m) :
    Matrix (Fin s) (Fin s) ℂ :=
  diagonal fun i => ∏ u, ∏ h, ZMod.stdAddChar ((freqB (L := L) coord α i).2 u h * z' u h)

/-- The phase matrix `Z(z) = diag(χ_{ν_i}(z))` of the binary grid. -/
noncomputable def binPhase (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F) (z : BGrid L m) :
    Matrix (Fin s) (Fin s) ℂ :=
  diagonal fun i => chiB (freqB coord α i) z

theorem binPhase_eq_phaseFamily (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F) (z : BGrid L m) :
    binPhase coord α z = phaseFamily (2 ^ estar L) (binRest coord α) z := by
  unfold binPhase phaseFamily binRest commonPhase
  rw [← diagonal_smul]
  congr 1
  funext i
  simp only [chiB, Pi.smul_apply, smul_eq_mul]
  congr 2
  simp [freqB]

theorem binRest_mem_unitaryGroup (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F)
    (z' : BRegs L m) : binRest coord α z' ∈ unitaryGroup (Fin s) ℂ :=
  diagonal_unimodular_mem_unitaryGroup fun _ => by
    rw [norm_prod]
    exact Finset.prod_eq_one fun u _ => by
      rw [norm_prod]
      exact Finset.prod_eq_one fun h _ => AddChar.norm_apply _ _

section Lemma31

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The input field map `𝓔_t` on the binary grid. -/
noncomputable def binInFieldMap (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F)
    (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (t : ℕ) : Matrix (BGrid L m × κ) (κ ⊕ Fin s) ℂ :=
  stack fun z => (inputField V t (binPhase coord α z))ᴴ

/-- The output field map `𝓡_t` on the binary grid. -/
noncomputable def binOutFieldMap (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F)
    (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (t : ℕ) : Matrix (BGrid L m × κ) (κ ⊕ Fin s) ℂ :=
  stack fun z => (outputField V t (binPhase coord α z))ᴴ

/-- The phase-controlled feedback `F̃` on the binary grid. -/
noncomputable def binCtrlFeedback (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F)
    (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) : Matrix (BGrid L m × κ) (BGrid L m × κ) ℂ :=
  ctrl fun z => feedback V (binPhase coord α z)

/-- **Lemma C.1 on the binary grid.** -/
theorem lemma_3_1_binary (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F)
    {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) {r : ℝ}
    (hD : ‖blkD V‖ ≤ r) (hr : r < 1) :
    (∀ t ∈ ({L, 2 * L} : Finset ℕ),
      (0 ≤ (1 : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) -
          (binInFieldMap (L := L) coord α V t)ᴴ * binInFieldMap (L := L) coord α V t ∧
        ‖(1 : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) -
          (binInFieldMap (L := L) coord α V t)ᴴ * binInFieldMap (L := L) coord α V t‖ ≤
          r ^ (2 * t)) ∧
      (0 ≤ (1 : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) -
          (binOutFieldMap (L := L) coord α V t)ᴴ * binOutFieldMap (L := L) coord α V t ∧
        ‖(1 : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) -
          (binOutFieldMap (L := L) coord α V t)ᴴ * binOutFieldMap (L := L) coord α V t‖ ≤
          r ^ (2 * t))) ∧
    ‖(binOutFieldMap (L := L) coord α V L)ᴴ * binCtrlFeedback (L := L) coord α V *
        binInFieldMap (L := L) coord α V L - V‖ ≤
      (3 + 2 * (1 + r ^ L) / (1 - r)) * r ^ (2 * L) := by
  have hW := binRest_mem_unitaryGroup (L := L) coord α
  have hL : 2 * L < 2 ^ estar L := two_mul_lt_pow_estar L
  have hIn : ∀ t, binInFieldMap (L := L) coord α V t =
      inFieldMap (2 ^ estar L) V (binRest coord α) t := fun t => by
    simp only [binInFieldMap, inFieldMap, binPhase_eq_phaseFamily]
  have hOut : ∀ t, binOutFieldMap (L := L) coord α V t =
      outFieldMap (2 ^ estar L) V (binRest coord α) t := fun t => by
    simp only [binOutFieldMap, outFieldMap, binPhase_eq_phaseFamily]
  have hCtrl : binCtrlFeedback (L := L) coord α V =
      ctrlFeedback (2 ^ estar L) V (binRest coord α) := by
    simp only [binCtrlFeedback, ctrlFeedback, binPhase_eq_phaseFamily]
  refine ⟨fun t ht => ?_, ?_⟩
  · have htM : t < 2 ^ estar L := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> omega
    rw [hIn, hOut]
    exact ⟨one_sub_gram_inFieldMap hV hW hD htM, one_sub_gram_outFieldMap hV hW hD htM⟩
  · rw [hIn, hOut, hCtrl]
    exact sandwich_bound hV hW hD hr hL

end Lemma31

end Refined

end LinearQuerySynthesis
