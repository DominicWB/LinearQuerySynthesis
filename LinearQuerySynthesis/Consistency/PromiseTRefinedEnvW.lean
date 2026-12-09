import LinearQuerySynthesis.Consistency.PromiseWRefinedEnvW

/-!
# Manuscript input-promise endpoints (`Refined.EnvW`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

namespace EnvP

variable {X K₁ q Kh r β L nR : ℕ} (h : EnvP X K₁ q Kh r β L nR)
include h

end EnvP

section Top

variable (n p r : ℕ)

/-- `Refined.RS.refined_wire_final_poly` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_wire_final_poly_w`. -/
theorem refined_wire_final_poly_tau :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧
      EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + r) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ 2 ^ 13 * (16384 * (n + p + 1) + r) ^ 5 ∧
      Function.Injective inp ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14⟩ := (refined_wire_final_poly_w (n := n) (p := p) (r := r)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, (fun U Uin x15 => x14 U Uin (Prm.tolW_of_tauMs n p x15))⟩)

/-- `Refined.RS.refined_wire_final_poly` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_wire_final_poly_w`. -/
theorem refined_wire_final_poly_coord_tau :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧
      EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + r) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ 2 ^ 13 * (16384 * (n + p + 1) + r) ^ 5 ∧
      Function.Injective inp ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14⟩ := (refined_wire_final_poly_w (n := n) (p := p) (r := r)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, (fun U Uin x15 => x14 U Uin (Prm.tolW_of_coord n p _ Uin x15))⟩)

/-- `Refined.RS.refined_wire_final_poly` (the package's statement), as a corollary: from `refined_wire_final_poly_w`. -/
theorem refined_wire_final_poly_of_w :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧
      EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + r) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ 2 ^ 13 * (16384 * (n + p + 1) + r) ^ 5 ∧
      Function.Injective inp ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14⟩ := (refined_wire_final_poly_w (n := n) (p := p) (r := r)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, (fun U Uin x15 => x14 U Uin (Prm.tolW_of_entry n p _ Uin x15))⟩)

end Top

end RS

end Refined

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Refined.RS.refined_wire_final_poly := @LinearQuerySynthesis.Refined.RS.refined_wire_final_poly_of_w
