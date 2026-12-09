import LinearQuerySynthesis.Consistency.PromiseWRefinedChainWord

/-!
# Manuscript input-promise endpoints (`Refined.ChainWord`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace WordB

open Exec CholE

section Bounds

variable {k s c : ℕ}

end Bounds

end WordB

namespace ChainC

open SLC XC Exec CholE

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {L m d₀ W Dτ : ℕ} {s : ℕ → ℕ}
  {Kf : (s : ℕ) → Bin.Code 𝔽 s m} {eS : ℕ → ℕ}

end ChainC

namespace Bin

namespace PrmB

open SLC XC WordB ChainC CholE Exec

variable (n p : ℕ)

/-- `Refined.Bin.PrmB.history_gates` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `history_gates_w`. -/
theorem history_gates_tau (hJ : 0 < Prm.J n) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) :
    (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
        (eS n p) (Prm.J n)).length ≤ 2 + 32 * Wh n p ^ 2 *
      (415552 * (2 ^ n) ^ 3 + 38 * 2 ^ n * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1)) := by
  exact history_gates_w (n := n) (p := p) (hJ := hJ) (U := U) (Uin := Uin) (hU := Prm.tolW_of_tauMs n p hU)

/-- `Refined.Bin.PrmB.history_gates` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `history_gates_w`. -/
theorem history_gates_coord_tau (hJ : 0 < Prm.J n) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) :
    (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
        (eS n p) (Prm.J n)).length ≤ 2 + 32 * Wh n p ^ 2 *
      (415552 * (2 ^ n) ^ 3 + 38 * 2 ^ n * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1)) := by
  exact history_gates_w (n := n) (p := p) (hJ := hJ) (U := U) (Uin := Uin) (hU := Prm.tolW_of_coord n p _ Uin hU)

/-- `Refined.Bin.PrmB.history_gates` (the package's statement), as a corollary: from `history_gates_w`. -/
theorem history_gates_of_w (hJ : 0 < Prm.J n) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
        (eS n p) (Prm.J n)).length ≤ 2 + 32 * Wh n p ^ 2 *
      (415552 * (2 ^ n) ^ 3 + 38 * 2 ^ n * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1)) := by
  exact history_gates_w (n := n) (p := p) (hJ := hJ) (U := U) (Uin := Uin) (hU := Prm.tolW_of_entry n p _ Uin hU)

/-- `Refined.Bin.PrmB.history_gates_table` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `history_gates_table_w`. -/
theorem history_gates_table_tau (hJ : 0 < Prm.J n) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) :
    (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
        (eS n p) (Prm.J n)).length ≤
      (32 * 437440 * 11182 ^ 2 + 2) * ((2 ^ n) ^ 2 * (2 ^ n + p + 1) * (n + p + 1) ^ 2) := by
  exact history_gates_table_w (n := n) (p := p) (hJ := hJ) (U := U) (Uin := Uin) (hU := Prm.tolW_of_tauMs n p hU)

/-- `Refined.Bin.PrmB.history_gates_table` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `history_gates_table_w`. -/
theorem history_gates_table_coord_tau (hJ : 0 < Prm.J n) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) :
    (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
        (eS n p) (Prm.J n)).length ≤
      (32 * 437440 * 11182 ^ 2 + 2) * ((2 ^ n) ^ 2 * (2 ^ n + p + 1) * (n + p + 1) ^ 2) := by
  exact history_gates_table_w (n := n) (p := p) (hJ := hJ) (U := U) (Uin := Uin) (hU := Prm.tolW_of_coord n p _ Uin hU)

/-- `Refined.Bin.PrmB.history_gates_table` (the package's statement), as a corollary: from `history_gates_table_w`. -/
theorem history_gates_table_of_w (hJ : 0 < Prm.J n) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
        (eS n p) (Prm.J n)).length ≤
      (32 * 437440 * 11182 ^ 2 + 2) * ((2 ^ n) ^ 2 * (2 ^ n + p + 1) * (n + p + 1) ^ 2) := by
  exact history_gates_table_w (n := n) (p := p) (hJ := hJ) (U := U) (Uin := Uin) (hU := Prm.tolW_of_entry n p _ Uin hU)

end PrmB

end Bin

end Refined

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Refined.Bin.PrmB.history_gates := @LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_of_w
example : type_of% @LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_table := @LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_table_of_w
