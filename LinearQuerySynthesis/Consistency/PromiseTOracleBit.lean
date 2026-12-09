import LinearQuerySynthesis.Consistency.PromiseWOracleBit

/-!
# Manuscript input-promise endpoints (`OracleBit`)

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

section Addr

variable {J K N cR : ℕ}

variable {R : Type}

end Addr

section Oracle

variable {J K N cR : ℕ} {R : Type}

end Oracle

section TopBit

variable {J L K₁ K₂ : ℕ}

end TopBit

namespace DyC

variable {E : ℕ}

end DyC

namespace Prm

variable (n p : ℕ)

end Prm

section Main

/-- `top_rowsC_cost` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `top_rowsC_cost_w`. -/
theorem top_rowsC_cost_tau (n p : ℕ) {k s : ℕ} (e : Fin k ⊕ Fin s ≃ Fin (2 ^ n)) (hd : 256 ≤ k + s)
    (hs : s = (k + s) / 128) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU' : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) (dflt : Fin k ⊕ Fin s) :
    (Exec.execRowsC ((Prm.inQC n p Uin).submatrix e e) dflt).val =
        Exec.execRows ((Prm.inQC n p Uin).submatrix e e) dflt ∧
      (Exec.execRowsC ((Prm.inQC n p Uin).submatrix e e) dflt).cost ≤
        2 ^ 29 * (2 ^ n) ^ 4 * (n + 1) * (n + 800 * (n + p + 1) + 6) ^ 2 := by
  exact top_rowsC_cost_w (n := n) (p := p) (k := k) (s := s) (e := e) (hd := hd) (hs := hs) (U := U) (Uin := Uin) (hU' := Prm.tolW_of_tauMs n p hU') (dflt := dflt)

/-- `top_rowsC_cost` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `top_rowsC_cost_w`. -/
theorem top_rowsC_cost_coord_tau (n p : ℕ) {k s : ℕ} (e : Fin k ⊕ Fin s ≃ Fin (2 ^ n)) (hd : 256 ≤ k + s)
    (hs : s = (k + s) / 128) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU' : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) (dflt : Fin k ⊕ Fin s) :
    (Exec.execRowsC ((Prm.inQC n p Uin).submatrix e e) dflt).val =
        Exec.execRows ((Prm.inQC n p Uin).submatrix e e) dflt ∧
      (Exec.execRowsC ((Prm.inQC n p Uin).submatrix e e) dflt).cost ≤
        2 ^ 29 * (2 ^ n) ^ 4 * (n + 1) * (n + 800 * (n + p + 1) + 6) ^ 2 := by
  exact top_rowsC_cost_w (n := n) (p := p) (k := k) (s := s) (e := e) (hd := hd) (hs := hs) (U := U) (Uin := Uin) (hU' := Prm.tolW_of_coord n p _ Uin hU') (dflt := dflt)

/-- `top_rowsC_cost` (the package's statement), as a corollary: from `top_rowsC_cost_w`. -/
theorem top_rowsC_cost_of_w (n p : ℕ) {k s : ℕ} (e : Fin k ⊕ Fin s ≃ Fin (2 ^ n)) (hd : 256 ≤ k + s)
    (hs : s = (k + s) / 128) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU' : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) (dflt : Fin k ⊕ Fin s) :
    (Exec.execRowsC ((Prm.inQC n p Uin).submatrix e e) dflt).val =
        Exec.execRows ((Prm.inQC n p Uin).submatrix e e) dflt ∧
      (Exec.execRowsC ((Prm.inQC n p Uin).submatrix e e) dflt).cost ≤
        2 ^ 29 * (2 ^ n) ^ 4 * (n + 1) * (n + 800 * (n + p + 1) + 6) ^ 2 := by
  exact top_rowsC_cost_w (n := n) (p := p) (k := k) (s := s) (e := e) (hd := hd) (hs := hs) (U := U) (Uin := Uin) (hU' := Prm.tolW_of_entry n p _ Uin hU') (dflt := dflt)

end Main

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.top_rowsC_cost := @LinearQuerySynthesis.top_rowsC_cost_of_w
