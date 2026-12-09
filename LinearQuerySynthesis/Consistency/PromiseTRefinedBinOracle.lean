import LinearQuerySynthesis.Consistency.PromiseWRefinedBinOracle

/-!
# Manuscript input-promise endpoints (`Refined.BinOracle`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix Exec

namespace PrmB

variable (n p : ℕ)

end PrmB

section Main

/-- `Refined.Bin.refined_synthesis_bit` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_synthesis_bit_w`. -/
theorem refined_synthesis_bit_tau (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (PrmB.width n p + 1 - n)))
      (eR : ((Fin (PrmB.width n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (PrmB.width n p + 1 - n)))
      (C : OCirc (Fin (PrmB.width n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      PrmB.width n p ≤ Prm.K₁ n p + Prm.KW n p + Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n +
        PrmB.w n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := (refined_synthesis_bit_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, (fun U => (fun Uin x8 => (x7 U) Uin (Prm.tolW_of_tauMs n p x8)))⟩)

/-- `Refined.Bin.refined_synthesis_bit` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_synthesis_bit_w`. -/
theorem refined_synthesis_bit_coord_tau (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (PrmB.width n p + 1 - n)))
      (eR : ((Fin (PrmB.width n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (PrmB.width n p + 1 - n)))
      (C : OCirc (Fin (PrmB.width n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      PrmB.width n p ≤ Prm.K₁ n p + Prm.KW n p + Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n +
        PrmB.w n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := (refined_synthesis_bit_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, (fun U => (fun Uin x8 => (x7 U) Uin (Prm.tolW_of_coord n p _ Uin x8)))⟩)

/-- `Refined.Bin.refined_synthesis_bit` (the package's statement), as a corollary: from `refined_synthesis_bit_w`. -/
theorem refined_synthesis_bit_of_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (PrmB.width n p + 1 - n)))
      (eR : ((Fin (PrmB.width n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (PrmB.width n p + 1 - n)))
      (C : OCirc (Fin (PrmB.width n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      PrmB.width n p ≤ Prm.K₁ n p + Prm.KW n p + Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n +
        PrmB.w n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := (refined_synthesis_bit_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, (fun U => (fun Uin x8 => (x7 U) Uin (Prm.tolW_of_entry n p _ Uin x8)))⟩)

/-- `Refined.Bin.refined_synthesis_bit_clean` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_synthesis_bit_clean_w`. -/
theorem refined_synthesis_bit_clean_tau (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (PrmB.width n p + 3 - n)))
      (eR : ((Fin (PrmB.width n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (PrmB.width n p + 3 - n)))
      (C : OCirc (Fin (PrmB.width n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        ‖(C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6⟩ := (refined_synthesis_bit_clean_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, (fun U => (fun Uin x7 => (x6 U) Uin (Prm.tolW_of_tauMs n p x7)))⟩)

/-- `Refined.Bin.refined_synthesis_bit_clean` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_synthesis_bit_clean_w`. -/
theorem refined_synthesis_bit_clean_coord_tau (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (PrmB.width n p + 3 - n)))
      (eR : ((Fin (PrmB.width n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (PrmB.width n p + 3 - n)))
      (C : OCirc (Fin (PrmB.width n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
        ‖(C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6⟩ := (refined_synthesis_bit_clean_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, (fun U => (fun Uin x7 => (x6 U) Uin (Prm.tolW_of_coord n p _ Uin x7)))⟩)

/-- `Refined.Bin.refined_synthesis_bit_clean` (the package's statement), as a corollary: from `refined_synthesis_bit_clean_w`. -/
theorem refined_synthesis_bit_clean_of_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (PrmB.width n p + 3 - n)))
      (eR : ((Fin (PrmB.width n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (PrmB.width n p + 3 - n)))
      (C : OCirc (Fin (PrmB.width n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (PrmB.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6⟩ := (refined_synthesis_bit_clean_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, (fun U => (fun Uin x7 => (x6 U) Uin (Prm.tolW_of_entry n p _ Uin x7)))⟩)

end Main

end Bin

end Refined

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit := @LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_of_w
example : type_of% @LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_clean := @LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_clean_of_w
