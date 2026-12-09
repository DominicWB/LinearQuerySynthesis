import LinearQuerySynthesis.Consistency.PromiseWGenQOracleC

/-!
# Manuscript input-promise endpoints (`Gen.QOracleC`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
namespace LinearQuerySynthesis

namespace SLC

section Comp

variable (Kq nIn Wd : ℕ) (adC : List Gt) (adO : List ℕ) (X W : ℕ) (bc : List Gt)

end Comp

end SLC

namespace Elem

open SLC

end Elem

namespace Gen

open Exec SLC SLC.WExp Elem

/-- `Gen.qOracleC_spec` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `qOracleC_spec_w`. -/
theorem qOracleC_spec_tau (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) :
    (∀ q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr),
      run (qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))))
          (Kq n p + nIn * Wd) (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1
          (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.2 =
        qOracle n p Wd eIn (convGs Wd eIn cf 0) (fun j => (convOut Wd eIn cf 0).getD j 0) Uin q) ∧
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).cost ≤
      2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) +
        (100 * (nIn + 1) * (Wd + 1) ^ 2 + 2 * convG nIn Wd +
          2 * (2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13) +
          Prm.widthX n p * Prm.wJ4 n p * (Wd + Prm.widthX n p * Prm.wJ4 n p + 7) + 11) *
          cB (qZb n p Uin Wd nIn) := by
  exact qOracleC_spec_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU)

/-- `Gen.qOracleC_spec` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `qOracleC_spec_w`. -/
theorem qOracleC_spec_coord_tau (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) :
    (∀ q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr),
      run (qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))))
          (Kq n p + nIn * Wd) (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1
          (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.2 =
        qOracle n p Wd eIn (convGs Wd eIn cf 0) (fun j => (convOut Wd eIn cf 0).getD j 0) Uin q) ∧
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).cost ≤
      2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) +
        (100 * (nIn + 1) * (Wd + 1) ^ 2 + 2 * convG nIn Wd +
          2 * (2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13) +
          Prm.widthX n p * Prm.wJ4 n p * (Wd + Prm.widthX n p * Prm.wJ4 n p + 7) + 11) *
          cB (qZb n p Uin Wd nIn) := by
  exact qOracleC_spec_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU)

/-- `Gen.qOracleC_spec` (the package's statement), as a corollary: from `qOracleC_spec_w`. -/
theorem qOracleC_spec_of_w (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    (∀ q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr),
      run (qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))))
          (Kq n p + nIn * Wd) (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1
          (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.2 =
        qOracle n p Wd eIn (convGs Wd eIn cf 0) (fun j => (convOut Wd eIn cf 0).getD j 0) Uin q) ∧
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).cost ≤
      2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) +
        (100 * (nIn + 1) * (Wd + 1) ^ 2 + 2 * convG nIn Wd +
          2 * (2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13) +
          Prm.widthX n p * Prm.wJ4 n p * (Wd + Prm.widthX n p * Prm.wJ4 n p + 7) + 11) *
          cB (qZb n p Uin Wd nIn) := by
  exact qOracleC_spec_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU)

end Gen

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Gen.qOracleC_spec := @LinearQuerySynthesis.Gen.qOracleC_spec_of_w
