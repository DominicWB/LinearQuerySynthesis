import LinearQuerySynthesis.Consistency.PromiseWElementaryQueryEval

/-!
# Manuscript input-promise endpoints (`Consistency.ElementaryQueryEval`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix SLC

namespace SLC


end SLC

namespace Gen

open Exec SLC SLC.WExp Elem Refined RandomSubcubic

/-- `Gen.qOracleC_length` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `qOracleC_length_w`. -/
theorem qOracleC_length_tau (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) :
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1.length ≤
      convG nIn Wd + 1 + Prm.widthX n p * Prm.wJ4 n p + 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 := by
  exact qOracleC_length_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU)

/-- `Gen.qOracleC_length` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `qOracleC_length_w`. -/
theorem qOracleC_length_coord_tau (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) :
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1.length ≤
      convG nIn Wd + 1 + Prm.widthX n p * Prm.wJ4 n p + 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 := by
  exact qOracleC_length_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU)

/-- `Gen.qOracleC_length` (the package's statement), as a corollary: from `qOracleC_length_w`. -/
theorem qOracleC_length_of_w (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1.length ≤
      convG nIn Wd + 1 + Prm.widthX n p * Prm.wJ4 n p + 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 := by
  exact qOracleC_length_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU)

/-- `Gen.qOracleC_length_closed` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `qOracleC_length_closed_w`. -/
theorem qOracleC_length_closed_tau (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ}
    (Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p)
    (hnIn : nIn ≤ Prm.Tb n p ^ 8) (hWdT : Wd + 1 ≤ Prm.Tb n p ^ 4) :
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1.length ≤
      2 ^ 36 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 16 := by
  exact qOracleC_length_closed_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU) (hnIn := hnIn) (hWdT := hWdT)

/-- `Gen.qOracleC_length_closed` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `qOracleC_length_closed_w`. -/
theorem qOracleC_length_closed_coord_tau (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ}
    (Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n))
    (hnIn : nIn ≤ Prm.Tb n p ^ 8) (hWdT : Wd + 1 ≤ Prm.Tb n p ^ 4) :
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1.length ≤
      2 ^ 36 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 16 := by
  exact qOracleC_length_closed_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU) (hnIn := hnIn) (hWdT := hWdT)

/-- `Gen.qOracleC_length_closed` (the package's statement), as a corollary: from `qOracleC_length_closed_w`. -/
theorem qOracleC_length_closed_of_w (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ}
    (Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (hnIn : nIn ≤ Prm.Tb n p ^ 8) (hWdT : Wd + 1 ≤ Prm.Tb n p ^ 4) :
    (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1.length ≤
      2 ^ 36 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 16 := by
  exact qOracleC_length_closed_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU) (hnIn := hnIn) (hWdT := hWdT)

/-- `Gen.qEval_spec` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `qEval_spec_w`. -/
theorem qEval_spec_tau (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p)
    (q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr)) :
    WF (Kq n p + nIn * Wd) (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1 ∧
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).val =
      qOracle n p Wd eIn (convGs Wd eIn cf 0) (fun j => (convOut Wd eIn cf 0).getD j 0) Uin q ∧
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).cost ≤
      (Kq n p + nIn * Wd) *
          (2 * qEvalV n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) + 2) +
        ((qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1.length + 1) *
          (6 * qEvalV n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) + 8) := by
  exact qEval_spec_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU) (q := q)

/-- `Gen.qEval_spec` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `qEval_spec_w`. -/
theorem qEval_spec_coord_tau (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n))
    (q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr)) :
    WF (Kq n p + nIn * Wd) (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1 ∧
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).val =
      qOracle n p Wd eIn (convGs Wd eIn cf 0) (fun j => (convOut Wd eIn cf 0).getD j 0) Uin q ∧
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).cost ≤
      (Kq n p + nIn * Wd) *
          (2 * qEvalV n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) + 2) +
        ((qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1.length + 1) *
          (6 * qEvalV n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) + 8) := by
  exact qEval_spec_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU) (q := q)

/-- `Gen.qEval_spec` (the package's statement), as a corollary: from `qEval_spec_w`. -/
theorem qEval_spec_of_w (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr)) :
    WF (Kq n p + nIn * Wd) (qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1 ∧
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).val =
      qOracle n p Wd eIn (convGs Wd eIn cf 0) (fun j => (convOut Wd eIn cf 0).getD j 0) Uin q ∧
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).cost ≤
      (Kq n p + nIn * Wd) *
          (2 * qEvalV n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) + 2) +
        ((qOracleC n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ))).val.1.length + 1) *
          (6 * qEvalV n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) + 8) := by
  exact qEval_spec_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU) (q := q)

/-- `Gen.qEval_cost_le` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `qEval_cost_le_w`. -/
theorem qEval_cost_le_tau (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p)
    (hnIn : nIn ≤ Prm.Tb n p ^ 8) (hWdT : Wd + 1 ≤ Prm.Tb n p ^ 4)
    (q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr)) :
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).cost ≤
      2 ^ 44 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 17 := by
  exact qEval_cost_le_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU) (hnIn := hnIn) (hWdT := hWdT) (q := q)

/-- `Gen.qEval_cost_le` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `qEval_cost_le_w`. -/
theorem qEval_cost_le_coord_tau (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n))
    (hnIn : nIn ≤ Prm.Tb n p ^ 8) (hWdT : Wd + 1 ≤ Prm.Tb n p ^ 4)
    (q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr)) :
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).cost ≤
      2 ^ 44 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 17 := by
  exact qEval_cost_le_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU) (hnIn := hnIn) (hWdT := hWdT) (q := q)

/-- `Gen.qEval_cost_le` (the package's statement), as a corollary: from `qEval_cost_le_w`. -/
theorem qEval_cost_le_of_w (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (hnIn : nIn ≤ Prm.Tb n p ^ 8) (hWdT : Wd + 1 ≤ Prm.Tb n p ^ 4)
    (q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr)) :
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).cost ≤
      2 ^ 44 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 17 := by
  exact qEval_cost_le_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU) (hnIn := hnIn) (hWdT := hWdT) (q := q)

/-- `Gen.qEval_cost_le_adapter` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `qEval_cost_le_adapter_w`. -/
theorem qEval_cost_le_adapter_tau (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p)
    (hnIn : nIn ≤ 1000000 * (1300 * (n + p + 1)) ^ 6) (hWdq : Wd = awq n p + 1)
    (q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr)) :
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).cost ≤
      2 ^ 44 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 17 := by
  exact qEval_cost_le_adapter_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU) (hnIn := hnIn) (hWdq := hWdq) (q := q)

/-- `Gen.qEval_cost_le_adapter` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `qEval_cost_le_adapter_w`. -/
theorem qEval_cost_le_adapter_coord_tau (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n))
    (hnIn : nIn ≤ 1000000 * (1300 * (n + p + 1)) ^ 6) (hWdq : Wd = awq n p + 1)
    (q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr)) :
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).cost ≤
      2 ^ 44 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 17 := by
  exact qEval_cost_le_adapter_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU) (hnIn := hnIn) (hWdq := hWdq) (q := q)

/-- `Gen.qEval_cost_le_adapter` (the package's statement), as a corollary: from `qEval_cost_le_adapter_w`. -/
theorem qEval_cost_le_adapter_of_w (n p : ℕ) {Wr : Type*} [Fintype Wr] [DecidableEq Wr] {nIn : ℕ} (Wd : ℕ)
    (eIn : Fin nIn ≃ Aq n ⊕ Wr) (cf : Aq n ⊕ Wr → ℕ) (hWd : 2 ≤ Wd)
    (hcf : ∀ v, (cf v : ℤ) < 2 ^ (Wd - 1))
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (hnIn : nIn ≤ 1000000 * (1300 * (n + p + 1)) ^ 6) (hWdq : Wd = awq n p + 1)
    (q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr)) :
    (qEval n p Uin Wd nIn (List.ofFn fun i => (cf (eIn i) : ℤ)) fun t =>
        qIn (Kq n p) nIn Wd (qMask q.1) (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))) t).cost ≤
      2 ^ 44 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 17 := by
  exact qEval_cost_le_adapter_w (n := n) (p := p) (Wr := Wr) (nIn := nIn) (Wd := Wd) (eIn := eIn) (cf := cf) (hWd := hWd) (hcf := hcf) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU) (hnIn := hnIn) (hWdq := hWdq) (q := q)

end Gen

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Gen.qOracleC_length := @LinearQuerySynthesis.Gen.qOracleC_length_of_w
example : type_of% @LinearQuerySynthesis.Gen.qOracleC_length_closed := @LinearQuerySynthesis.Gen.qOracleC_length_closed_of_w
example : type_of% @LinearQuerySynthesis.Gen.qEval_spec := @LinearQuerySynthesis.Gen.qEval_spec_of_w
example : type_of% @LinearQuerySynthesis.Gen.qEval_cost_le := @LinearQuerySynthesis.Gen.qEval_cost_le_of_w
example : type_of% @LinearQuerySynthesis.Gen.qEval_cost_le_adapter := @LinearQuerySynthesis.Gen.qEval_cost_le_adapter_of_w
