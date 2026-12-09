import LinearQuerySynthesis.Consistency.PromiseWElemCountE

/-!
# Manuscript input-promise endpoints (`Elem.CountE`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section Params

variable (n p : ℕ)

end Params

section Mono

variable {pp : PPar} {Z : ℕ}

end Mono

section Widths

variable {pp : PPar} {Z : ℕ}

end Widths

section Poly

variable {Z : ℕ}

end Poly

section Final

variable (n p : ℕ)

/-- `Elem.thm11_elementary_poly` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `thm11_elementary_poly_w`. -/
theorem thm11_elementary_poly_tau {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr A : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (_ : Fintype A) (_ : DecidableEq A)
      (K : ℕ) (ops : List (EOp Unit 1 (CW Wr K A))) (cl : Fin (2 ^ n) → St (CW Wr K A))
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → (Fin K → ZMod 2) × (St A × St Wr) → ZMod 2),
      Function.Injective cl ∧ EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr K A) ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + p + 1)) ^ 6 * (Lw + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (‖U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        ‖(Matrix.of fun u' u => EOps.eval (qWord (F U')) ops (cl u') (cl u)) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16⟩ := (thm11_elementary_poly_w (n := n) (p := p) (wd := wd) (η := η) (hwd := hwd) (Lw := Lw) (hwL := hwL)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, (fun U => (fun U' x17 => (x16 U) U' (Prm.tolW_of_tauMs n p x17)))⟩)

/-- `Elem.thm11_elementary_poly` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `thm11_elementary_poly_w`. -/
theorem thm11_elementary_poly_coord_tau {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr A : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (_ : Fintype A) (_ : DecidableEq A)
      (K : ℕ) (ops : List (EOp Unit 1 (CW Wr K A))) (cl : Fin (2 ^ n) → St (CW Wr K A))
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → (Fin K → ZMod 2) × (St A × St Wr) → ZMod 2),
      Function.Injective cl ∧ EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr K A) ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + p + 1)) ^ 6 * (Lw + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (∀ i j, |(U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |(U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
        ‖(Matrix.of fun u' u => EOps.eval (qWord (F U')) ops (cl u') (cl u)) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16⟩ := (thm11_elementary_poly_w (n := n) (p := p) (wd := wd) (η := η) (hwd := hwd) (Lw := Lw) (hwL := hwL)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, (fun U => (fun U' x17 => (x16 U) U' (Prm.tolW_of_coordC n p _ U' x17)))⟩)

/-- `Elem.thm11_elementary_poly` (the package's statement), as a corollary: from `thm11_elementary_poly_w`. -/
theorem thm11_elementary_poly_of_w {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr A : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (_ : Fintype A) (_ : DecidableEq A)
      (K : ℕ) (ops : List (EOp Unit 1 (CW Wr K A))) (cl : Fin (2 ^ n) → St (CW Wr K A))
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → (Fin K → ZMod 2) × (St A × St Wr) → ZMod 2),
      Function.Injective cl ∧ EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr K A) ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + p + 1)) ^ 6 * (Lw + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (∀ i j, ‖U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun u' u => EOps.eval (qWord (F U')) ops (cl u') (cl u)) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16⟩ := (thm11_elementary_poly_w (n := n) (p := p) (wd := wd) (η := η) (hwd := hwd) (Lw := Lw) (hwL := hwL)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, (fun U => (fun U' x17 => (x16 U) U' (Prm.tolW_of_entryC n p _ U' x17)))⟩)

end Final

/-- `Elem.thm11_elementary_rz` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `thm11_elementary_rz_w`. -/
theorem thm11_elementary_rz_tau (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr A : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (_ : Fintype A) (_ : DecidableEq A)
      (K : ℕ) (ops : List (EOp Unit 1 (CW Wr K A))) (cl : Fin (2 ^ n) → St (CW Wr K A))
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → (Fin K → ZMod 2) × (St A × St Wr) → ZMod 2),
      Function.Injective cl ∧ EOps.looks ops ≤ 4680 * n + 106 ∧
      Fintype.card (CW Wr K A) ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + p + 1)) ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (‖U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        ‖(Matrix.of fun u' u => EOps.eval (qWord (F U')) ops (cl u') (cl u)) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ (p + 1) / 4 := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_rz_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, (fun U => (fun U' x23 => (x22 U) U' (Prm.tolW_of_tauMs n p x23)))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_rz` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `thm11_elementary_rz_w`. -/
theorem thm11_elementary_rz_coord_tau (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr A : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (_ : Fintype A) (_ : DecidableEq A)
      (K : ℕ) (ops : List (EOp Unit 1 (CW Wr K A))) (cl : Fin (2 ^ n) → St (CW Wr K A))
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → (Fin K → ZMod 2) × (St A × St Wr) → ZMod 2),
      Function.Injective cl ∧ EOps.looks ops ≤ 4680 * n + 106 ∧
      Fintype.card (CW Wr K A) ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + p + 1)) ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (∀ i j, |(U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |(U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
        ‖(Matrix.of fun u' u => EOps.eval (qWord (F U')) ops (cl u') (cl u)) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ (p + 1) / 4 := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_rz_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, (fun U => (fun U' x23 => (x22 U) U' (Prm.tolW_of_coordC n p _ U' x23)))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_rz` (the package's statement), as a corollary: from `thm11_elementary_rz_w`. -/
theorem thm11_elementary_rz_of_w (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr A : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (_ : Fintype A) (_ : DecidableEq A)
      (K : ℕ) (ops : List (EOp Unit 1 (CW Wr K A))) (cl : Fin (2 ^ n) → St (CW Wr K A))
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → (Fin K → ZMod 2) × (St A × St Wr) → ZMod 2),
      Function.Injective cl ∧ EOps.looks ops ≤ 4680 * n + 106 ∧
      Fintype.card (CW Wr K A) ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + p + 1)) ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (∀ i j, ‖U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun u' u => EOps.eval (qWord (F U')) ops (cl u') (cl u)) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ (p + 1) / 4 := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_rz_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, (fun U => (fun U' x23 => (x22 U) U' (Prm.tolW_of_entryC n p _ U' x23)))⟩)⟩))⟩)

end Elem

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Elem.thm11_elementary_poly := @LinearQuerySynthesis.Elem.thm11_elementary_poly_of_w
example : type_of% @LinearQuerySynthesis.Elem.thm11_elementary_rz := @LinearQuerySynthesis.Elem.thm11_elementary_rz_of_w
