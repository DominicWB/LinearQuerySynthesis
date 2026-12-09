import LinearQuerySynthesis.Consistency.PromiseWElementaryGateBound

/-!
# Manuscript input-promise endpoints (`Consistency.ElementaryGateBound`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section Final

variable (n p : ℕ)

end Final

-- the statement of the endpoint (as in `Elem/MainEG.lean`) needs the larger limits
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

/-- `Elem.thm11_elementary_bit_ms` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `thm11_elementary_bit_ms_w`. -/
theorem thm11_elementary_bit_ms_tau (n p : ℕ) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η)
    {Lw : ℕ} (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr (Kq n p) (Aq n)) ≤ widthE n p ∧
      EOps.gates ops ≤ 11000000000 *
        ((Prm.J n + 1) * ((Prm.J n + 1) * XE n p + XE n p ^ 2)) * (bE n p ^ 4 + Lw) ∧
      nIn ≤ widthE n p ∧ Wd = awq n p + 1 ∧ WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops).submatrix
              (dataSplit dW).symm (dataSplit dW).symm * basisEmb fun u : Fin (2 ^ n) =>
                (u, (0 : {x : CW Wr (Kq n p) (Aq n) // ∀ j, dW j ≠ x} → ZMod 2)))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (4 * ((1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η)) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19⟩ := (thm11_elementary_bit_ms_w (n := n) (p := p) (wd := wd) (η := η) (hwd := hwd) (Lw := Lw) (hwL := hwL)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, (fun U => (fun Uin x20 => (x19 U) Uin (Prm.tolW_of_tauMs n p x20)))⟩)

/-- `Elem.thm11_elementary_bit_ms` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `thm11_elementary_bit_ms_w`. -/
theorem thm11_elementary_bit_ms_coord_tau (n p : ℕ) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η)
    {Lw : ℕ} (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr (Kq n p) (Aq n)) ≤ widthE n p ∧
      EOps.gates ops ≤ 11000000000 *
        ((Prm.J n + 1) * ((Prm.J n + 1) * XE n p + XE n p ^ 2)) * (bE n p ^ 4 + Lw) ∧
      nIn ≤ widthE n p ∧ Wd = awq n p + 1 ∧ WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops).submatrix
              (dataSplit dW).symm (dataSplit dW).symm * basisEmb fun u : Fin (2 ^ n) =>
                (u, (0 : {x : CW Wr (Kq n p) (Aq n) // ∀ j, dW j ≠ x} → ZMod 2)))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (4 * ((1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η)) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19⟩ := (thm11_elementary_bit_ms_w (n := n) (p := p) (wd := wd) (η := η) (hwd := hwd) (Lw := Lw) (hwL := hwL)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, (fun U => (fun Uin x20 => (x19 U) Uin (Prm.tolW_of_coord n p _ Uin x20)))⟩)

/-- `Elem.thm11_elementary_bit_ms` (the package's statement), as a corollary: from `thm11_elementary_bit_ms_w`. -/
theorem thm11_elementary_bit_ms_of_w (n p : ℕ) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η)
    {Lw : ℕ} (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr (Kq n p) (Aq n)) ≤ widthE n p ∧
      EOps.gates ops ≤ 11000000000 *
        ((Prm.J n + 1) * ((Prm.J n + 1) * XE n p + XE n p ^ 2)) * (bE n p ^ 4 + Lw) ∧
      nIn ≤ widthE n p ∧ Wd = awq n p + 1 ∧ WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops).submatrix
              (dataSplit dW).symm (dataSplit dW).symm * basisEmb fun u : Fin (2 ^ n) =>
                (u, (0 : {x : CW Wr (Kq n p) (Aq n) // ∀ j, dW j ≠ x} → ZMod 2)))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (4 * ((1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η)) := by
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19⟩ := (thm11_elementary_bit_ms_w (n := n) (p := p) (wd := wd) (η := η) (hwd := hwd) (Lw := Lw) (hwL := hwL)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, (fun U => (fun Uin x20 => (x19 U) Uin (Prm.tolW_of_entry n p _ Uin x20)))⟩)

end Elem

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Elem.thm11_elementary_bit_ms := @LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_of_w
