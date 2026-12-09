import LinearQuerySynthesis.Consistency.PromiseWAddressBuffer

/-!
# Manuscript input-promise endpoints (`Consistency.AddressBuffer`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section AddrBuf

variable {W : Type*} [DecidableEq W] [Fintype W] {K nW Wd G aw : ℕ}

end AddrBuf

section Main

variable (n p : ℕ)

/-- `Elem.thm11_elementary_addr_block` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `thm11_elementary_addr_block_w`. -/
theorem thm11_elementary_addr_block_tau {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ widthA n p ∧ EOps.gates ops ≤ gatesA n p Lw ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))ᴴ *
            cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) = 1 ∧
        ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) -
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := (thm11_elementary_addr_block_w (n := n) (p := p) (wd := wd) (η := η) (hwd := hwd) (Lw := Lw) (hwL := hwL)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, (fun U => (fun Uin x13 => (x12 U) Uin (Prm.tolW_of_tauMs n p x13)))⟩)

/-- `Elem.thm11_elementary_addr_block` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `thm11_elementary_addr_block_w`. -/
theorem thm11_elementary_addr_block_coord_tau {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ widthA n p ∧ EOps.gates ops ≤ gatesA n p Lw ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))ᴴ *
            cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) = 1 ∧
        ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) -
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := (thm11_elementary_addr_block_w (n := n) (p := p) (wd := wd) (η := η) (hwd := hwd) (Lw := Lw) (hwL := hwL)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, (fun U => (fun Uin x13 => (x12 U) Uin (Prm.tolW_of_coord n p _ Uin x13)))⟩)

/-- `Elem.thm11_elementary_addr_block` (the package's statement), as a corollary: from `thm11_elementary_addr_block_w`. -/
theorem thm11_elementary_addr_block_of_w {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ widthA n p ∧ EOps.gates ops ≤ gatesA n p Lw ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))ᴴ *
            cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) = 1 ∧
        ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) -
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := (thm11_elementary_addr_block_w (n := n) (p := p) (wd := wd) (η := η) (hwd := hwd) (Lw := Lw) (hwL := hwL)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, (fun U => (fun Uin x13 => (x12 U) Uin (Prm.tolW_of_entry n p _ Uin x13)))⟩)

end Main

section Clean

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (dW : Fin n ↪ X)
  {V : Matrix (Fin (2 ^ n) × ({x : X // ∀ j, dW j ≠ x} → ZMod 2)) (Fin (2 ^ n)) ℂ}

end Clean

section Endpoints

variable (n p : ℕ)

/-- `Elem.qOracleA_compileC` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `qOracleA_compileC_w`. -/
theorem qOracleA_compileC_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ) (hU : (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p)) :
    (Gen.compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) ∧
      WF (Prm.widthX n p * Prm.wJ4 n p) (Gen.compileC n p Uin).val.1 ∧
      (Gen.compileC n p Uin).val.1.length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
      ∀ a : Fin (Kq n p + awq n p) → ZMod 2,
        run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Gen.compileC n p Uin).val.1
          (Gen.compileC n p Uin).val.2 = qOracleA n p Uin a := by
  exact qOracleA_compileC_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_tauMs n p hU)

/-- `Elem.qOracleA_compileC` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `qOracleA_compileC_w`. -/
theorem qOracleA_compileC_coord_tau (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ) (hU : (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n))) :
    (Gen.compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) ∧
      WF (Prm.widthX n p * Prm.wJ4 n p) (Gen.compileC n p Uin).val.1 ∧
      (Gen.compileC n p Uin).val.1.length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
      ∀ a : Fin (Kq n p + awq n p) → ZMod 2,
        run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Gen.compileC n p Uin).val.1
          (Gen.compileC n p Uin).val.2 = qOracleA n p Uin a := by
  exact qOracleA_compileC_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_coord n p _ Uin hU)

/-- `Elem.qOracleA_compileC` (the package's statement), as a corollary: from `qOracleA_compileC_w`. -/
theorem qOracleA_compileC_of_w (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ) (hU : InOK n p U Uin) :
    (Gen.compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) ∧
      WF (Prm.widthX n p * Prm.wJ4 n p) (Gen.compileC n p Uin).val.1 ∧
      (Gen.compileC n p Uin).val.1.length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
      ∀ a : Fin (Kq n p + awq n p) → ZMod 2,
        run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Gen.compileC n p Uin).val.1
          (Gen.compileC n p Uin).val.2 = qOracleA n p Uin a := by
  exact qOracleA_compileC_w (n := n) (p := p) (Uin := Uin) (U := U) (hU := Prm.tolW_of_entry n p _ Uin hU)

/-- `Elem.thm11_elementary_addr_bit` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `thm11_elementary_addr_bit_w`. -/
theorem thm11_elementary_addr_bit_tau {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ widthA n p ∧ EOps.gates ops ≤ gatesA n p Lw ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) → BitOK n p Uin ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (4 * ((1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η)) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := (thm11_elementary_addr_bit_w (n := n) (p := p) (wd := wd) (η := η) (hwd := hwd) (Lw := Lw) (hwL := hwL)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, (fun U Uin x13 => x12 U Uin (Prm.tolW_of_tauMs n p x13))⟩)

/-- `Elem.thm11_elementary_addr_bit` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `thm11_elementary_addr_bit_w`. -/
theorem thm11_elementary_addr_bit_coord_tau {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ widthA n p ∧ EOps.gates ops ≤ gatesA n p Lw ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) → BitOK n p Uin ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (4 * ((1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η)) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := (thm11_elementary_addr_bit_w (n := n) (p := p) (wd := wd) (η := η) (hwd := hwd) (Lw := Lw) (hwL := hwL)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, (fun U Uin x13 => x12 U Uin (Prm.tolW_of_coord n p _ Uin x13))⟩)

/-- `Elem.thm11_elementary_addr_bit` (the package's statement), as a corollary: from `thm11_elementary_addr_bit_w`. -/
theorem thm11_elementary_addr_bit_of_w {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ widthA n p ∧ EOps.gates ops ≤ gatesA n p Lw ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n p U Uin → BitOK n p Uin ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (4 * ((1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η)) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := (thm11_elementary_addr_bit_w (n := n) (p := p) (wd := wd) (η := η) (hwd := hwd) (Lw := Lw) (hwL := hwL)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, (fun U Uin x13 => x12 U Uin (Prm.tolW_of_entry n p _ Uin x13))⟩)

end Endpoints

/-- `Elem.thm11_elementary_addr_block_rz` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `thm11_elementary_addr_block_rz_w`. -/
theorem thm11_elementary_addr_block_rz_tau (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ 30 * PA n p ∧
      EOps.gates ops ≤ 20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) → BitOK n p Uin ∧
        (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))ᴴ *
            cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) = 1 ∧
        ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) -
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_addr_block_rz_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, (fun U Uin x19 => x18 U Uin (Prm.tolW_of_tauMs n p x19))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_addr_block_rz` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `thm11_elementary_addr_block_rz_w`. -/
theorem thm11_elementary_addr_block_rz_coord_tau (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ 30 * PA n p ∧
      EOps.gates ops ≤ 20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) → BitOK n p Uin ∧
        (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))ᴴ *
            cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) = 1 ∧
        ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) -
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_addr_block_rz_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, (fun U Uin x19 => x18 U Uin (Prm.tolW_of_coord n p _ Uin x19))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_addr_block_rz` (the package's statement), as a corollary: from `thm11_elementary_addr_block_rz_w`. -/
theorem thm11_elementary_addr_block_rz_of_w (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ 30 * PA n p ∧
      EOps.gates ops ≤ 20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n p U Uin → BitOK n p Uin ∧
        (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))ᴴ *
            cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) = 1 ∧
        ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops) -
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_addr_block_rz_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, (fun U Uin x19 => x18 U Uin (Prm.tolW_of_entry n p _ Uin x19))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_addr_bit_rz` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `thm11_elementary_addr_bit_rz_w`. -/
theorem thm11_elementary_addr_bit_rz_tau (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ 30 * PA n p ∧
      EOps.gates ops ≤ 20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) → BitOK n p Uin ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_addr_bit_rz_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, (fun U Uin x19 => x18 U Uin (Prm.tolW_of_tauMs n p x19))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_addr_bit_rz` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `thm11_elementary_addr_bit_rz_w`. -/
theorem thm11_elementary_addr_bit_rz_coord_tau (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ 30 * PA n p ∧
      EOps.gates ops ≤ 20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) → BitOK n p Uin ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_addr_bit_rz_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, (fun U Uin x19 => x18 U Uin (Prm.tolW_of_coord n p _ Uin x19))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_addr_bit_rz` (the package's statement), as a corollary: from `thm11_elementary_addr_bit_rz_w`. -/
theorem thm11_elementary_addr_bit_rz_of_w (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n p Wr nW) ≤ 30 * PA n p ∧
      EOps.gates ops ≤ 20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n p U Uin → BitOK n p Uin ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWordA (qOracleA n p Uin)) ops))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_addr_bit_rz_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, (fun U Uin x19 => x18 U Uin (Prm.tolW_of_entry n p _ Uin x19))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_addr_clean1` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `thm11_elementary_addr_clean1_w`. -/
theorem thm11_elementary_addr_clean1_tau (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * (2 * p) + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n (2 * p) Wr nW))) (dW : Fin n ↪ XA n (2 * p) Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n (2 * p) Wr nW) ≤ 30 * PA n (2 * p) ∧
      EOps.gates ops ≤ 20000000000 * ZE n (2 * p) ^ 6 *
        (⌈c * ((4 * n + 5 * (2 * p) + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) +
          530000 * ZE n (2 * p) * PA n (2 * p) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, (‖Exec.cm (Prm.inQC n (2 * p) Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n (2 * p)) → BitOK n (2 * p) Uin ∧
        ‖cleanV dW (EOps.eval (qWordA (qOracleA n (2 * p) Uin)) ops) -
            cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV dW (EOps.eval (qWordA (qOracleA n (2 * p) Uin)) ops)) -
            Channels.conjMap (cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_addr_clean1_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, (fun U Uin x19 => x18 U Uin (Prm.tolW_of_tauMs n (2 * p) x19))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_addr_clean1` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `thm11_elementary_addr_clean1_w`. -/
theorem thm11_elementary_addr_clean1_coord_tau (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * (2 * p) + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n (2 * p) Wr nW))) (dW : Fin n ↪ XA n (2 * p) Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n (2 * p) Wr nW) ≤ 30 * PA n (2 * p) ∧
      EOps.gates ops ≤ 20000000000 * ZE n (2 * p) ^ 6 *
        (⌈c * ((4 * n + 5 * (2 * p) + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) +
          530000 * ZE n (2 * p) * PA n (2 * p) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n (2 * p) / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n (2 * p) / (2 * 2 ^ n)) → BitOK n (2 * p) Uin ∧
        ‖cleanV dW (EOps.eval (qWordA (qOracleA n (2 * p) Uin)) ops) -
            cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV dW (EOps.eval (qWordA (qOracleA n (2 * p) Uin)) ops)) -
            Channels.conjMap (cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_addr_clean1_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, (fun U Uin x19 => x18 U Uin (Prm.tolW_of_coord n (2 * p) _ Uin x19))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_addr_clean1` (the package's statement), as a corollary: from `thm11_elementary_addr_clean1_w`. -/
theorem thm11_elementary_addr_clean1_of_w (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * (2 * p) + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n (2 * p) Wr nW))) (dW : Fin n ↪ XA n (2 * p) Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      Fintype.card (XA n (2 * p) Wr nW) ≤ 30 * PA n (2 * p) ∧
      EOps.gates ops ≤ 20000000000 * ZE n (2 * p) ^ 6 *
        (⌈c * ((4 * n + 5 * (2 * p) + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) +
          530000 * ZE n (2 * p) * PA n (2 * p) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n (2 * p) U Uin → BitOK n (2 * p) Uin ∧
        ‖cleanV dW (EOps.eval (qWordA (qOracleA n (2 * p) Uin)) ops) -
            cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV dW (EOps.eval (qWordA (qOracleA n (2 * p) Uin)) ops)) -
            Channels.conjMap (cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_addr_clean1_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, (fun U Uin x19 => x18 U Uin (Prm.tolW_of_entry n (2 * p) _ Uin x19))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_addr_amp` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `thm11_elementary_addr_amp_w`. -/
theorem thm11_elementary_addr_amp_tau (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      EOps.looks (amp3Ops dW ops) = 3 * EOps.looks ops ∧
      (∀ o ∈ amp3Ops dW ops, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      Fintype.card (XA n p Wr nW ⊕ Sc dW) ≤ 90 * PA n p + 9 ∧
      EOps.gates (amp3Ops dW ops) ≤ 3 * (20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p) +
          18240 * PA n p + 1762 ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) → BitOK n p Uin ∧
        ((Gen.compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) ∧
          ∀ a : Fin (Kq n p + awq n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Gen.compileC n p Uin).val.1
              (Gen.compileC n p Uin).val.2 = qOracleA n p Uin a) ∧
        ‖cleanV (dWA dW) (EOps.eval (fun t y => qWordA (qOracleA n p Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWordA (qOracleA n p Uin) t (y ∘ Sum.inl)) (amp3Ops dW ops))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_addr_amp_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, (fun U Uin x21 => x20 U Uin (Prm.tolW_of_tauMs n p x21))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_addr_amp` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `thm11_elementary_addr_amp_w`. -/
theorem thm11_elementary_addr_amp_coord_tau (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      EOps.looks (amp3Ops dW ops) = 3 * EOps.looks ops ∧
      (∀ o ∈ amp3Ops dW ops, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      Fintype.card (XA n p Wr nW ⊕ Sc dW) ≤ 90 * PA n p + 9 ∧
      EOps.gates (amp3Ops dW ops) ≤ 3 * (20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p) +
          18240 * PA n p + 1762 ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) → BitOK n p Uin ∧
        ((Gen.compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) ∧
          ∀ a : Fin (Kq n p + awq n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Gen.compileC n p Uin).val.1
              (Gen.compileC n p Uin).val.2 = qOracleA n p Uin a) ∧
        ‖cleanV (dWA dW) (EOps.eval (fun t y => qWordA (qOracleA n p Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWordA (qOracleA n p Uin) t (y ∘ Sum.inl)) (amp3Ops dW ops))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_addr_amp_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, (fun U Uin x21 => x20 U Uin (Prm.tolW_of_coord n p _ Uin x21))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_addr_amp` (the package's statement), as a corollary: from `thm11_elementary_addr_amp_w`. -/
theorem thm11_elementary_addr_amp_of_w (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (nW : ℕ)
      (ops : List (EOp Unit 1 (XA n p Wr nW))) (dW : Fin n ↪ XA n p Wr nW),
      EOps.looks ops ≤ 4680 * n + 106 ∧ nW = Fintype.card Wr ∧
      EOps.looks (amp3Ops dW ops) = 3 * EOps.looks ops ∧
      (∀ o ∈ amp3Ops dW ops, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      Fintype.card (XA n p Wr nW ⊕ Sc dW) ≤ 90 * PA n p + 9 ∧
      EOps.gates (amp3Ops dW ops) ≤ 3 * (20000000000 * ZE n p ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) + 530000 * ZE n p * PA n p) +
          18240 * PA n p + 1762 ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ) Uin, InOK n p U Uin → BitOK n p Uin ∧
        ((Gen.compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) ∧
          ∀ a : Fin (Kq n p + awq n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Gen.compileC n p Uin).val.1
              (Gen.compileC n p Uin).val.2 = qOracleA n p Uin a) ∧
        ‖cleanV (dWA dW) (EOps.eval (fun t y => qWordA (qOracleA n p Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWordA (qOracleA n p Uin) t (y ∘ Sum.inl)) (amp3Ops dW ops))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_addr_amp_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, (fun U Uin x21 => x20 U Uin (Prm.tolW_of_entry n p _ Uin x21))⟩)⟩))⟩)

end Elem

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Elem.thm11_elementary_addr_block := @LinearQuerySynthesis.Elem.thm11_elementary_addr_block_of_w
example : type_of% @LinearQuerySynthesis.Elem.qOracleA_compileC := @LinearQuerySynthesis.Elem.qOracleA_compileC_of_w
example : type_of% @LinearQuerySynthesis.Elem.thm11_elementary_addr_bit := @LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_of_w
example : type_of% @LinearQuerySynthesis.Elem.thm11_elementary_addr_block_rz := @LinearQuerySynthesis.Elem.thm11_elementary_addr_block_rz_of_w
example : type_of% @LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_rz := @LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_rz_of_w
example : type_of% @LinearQuerySynthesis.Elem.thm11_elementary_addr_clean1 := @LinearQuerySynthesis.Elem.thm11_elementary_addr_clean1_of_w
example : type_of% @LinearQuerySynthesis.Elem.thm11_elementary_addr_amp := @LinearQuerySynthesis.Elem.thm11_elementary_addr_amp_of_w
