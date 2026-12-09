import LinearQuerySynthesis.Consistency.PromiseWCleanBit

/-!
# Manuscript input-promise endpoints (`CleanBit`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

section IsoExt

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

end IsoExt

section TransportW

variable {A A' W' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  [Fintype W'] [DecidableEq W']

variable {N : ℕ} {Wk Wk' : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Wk'] [DecidableEq Wk']

end TransportW

section TopClean

variable {J L K₁ K₂ : ℕ}

end TopClean

section AddrClean

variable {J K N cR : ℕ} {R : Type}

end AddrClean

section TopBitClean

variable {J L K₁ K₂ : ℕ}

end TopBitClean

section Main

/-- `oracle_synthesis_bit_clean` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `oracle_synthesis_bit_clean_w`. -/
theorem oracle_synthesis_bit_clean_tau (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.width n p + 3 - n)))
      (eR : ((Fin (Prm.width n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.width n p + 3 - n)))
      (C : OCirc (Fin (Prm.width n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.width n p + 3 ≤ 464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        ‖(C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := (oracle_synthesis_bit_clean_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, (fun U => (fun Uin x8 => (x7 U) Uin (Prm.tolW_of_tauMs n p x8)))⟩)

/-- `oracle_synthesis_bit_clean` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `oracle_synthesis_bit_clean_w`. -/
theorem oracle_synthesis_bit_clean_coord_tau (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.width n p + 3 - n)))
      (eR : ((Fin (Prm.width n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.width n p + 3 - n)))
      (C : OCirc (Fin (Prm.width n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.width n p + 3 ≤ 464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
        ‖(C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := (oracle_synthesis_bit_clean_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, (fun U => (fun Uin x8 => (x7 U) Uin (Prm.tolW_of_coord n p _ Uin x8)))⟩)

/-- `oracle_synthesis_bit_clean` (the package's statement), as a corollary: from `oracle_synthesis_bit_clean_w`. -/
theorem oracle_synthesis_bit_clean_of_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.width n p + 3 - n)))
      (eR : ((Fin (Prm.width n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.width n p + 3 - n)))
      (C : OCirc (Fin (Prm.width n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.width n p + 3 ≤ 464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := (oracle_synthesis_bit_clean_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, (fun U => (fun Uin x8 => (x7 U) Uin (Prm.tolW_of_entry n p _ Uin x8)))⟩)

end Main

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.oracle_synthesis_bit_clean := @LinearQuerySynthesis.oracle_synthesis_bit_clean_of_w
