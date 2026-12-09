import LinearQuerySynthesis.Consistency.PromiseWElemCleanEG

/-!
# Manuscript input-promise endpoints (`Elem.CleanEG`)

Provides the `_tau`, `_coord_tau`, and `_of_w` endpoint variants.
-/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section Iso

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

end Iso

/-- `Elem.thm11_elementary_clean1` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `thm11_elementary_clean1_w`. -/
theorem thm11_elementary_clean1_tau (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 10 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n (2 * p)) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n (2 * p)) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n (2 * p)) → ℕ),
      EOps.looks ops ≤ 4680 * n + 106 ∧
      Fintype.card (CW Wr (Kq n (2 * p)) (Aq n)) ≤ 1000000 * (1300 * (n + 2 * p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + 2 * p + 1)) ^ 6 *
        (⌈c * ((4 * n + 10 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      nIn ≤ 1000000 * (1300 * (n + 2 * p + 1)) ^ 6 ∧ Wd = awq n (2 * p) + 1 ∧
      WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n (2 * p))),
        (‖Exec.cm (Prm.inQC n (2 * p) Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n (2 * p)) →
        (WF (Prm.widthX n (2 * p) * Prm.wJ4 n (2 * p)) (Prm.bitCirc n (2 * p) Uin) ∧
          (Prm.bitCirc n (2 * p) Uin).length ≤
            2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n (2 * p) ^ 13 ∧
          ∀ a : Fin (Prm.widthX n (2 * p)) → ZMod 2,
            run (Prm.bitIn n (2 * p) a) (Prm.widthX n (2 * p) * Prm.wJ4 n (2 * p))
              (Prm.bitCirc n (2 * p) Uin) (Prm.bitOut n (2 * p) Uin) =
                Prm.oracleBitX n (2 * p) Uin a) ∧
        ‖cleanV dW (EOps.eval (qWord (qOracle n (2 * p) Wd eIn adC adO Uin)) ops) -
            cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV dW (EOps.eval (qWord (qOracle n (2 * p) Wd eIn adC adO Uin))
              ops)) -
            Channels.conjMap (cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_clean1_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, (fun U => (fun Uin x26 => (x25 U) Uin (Prm.tolW_of_tauMs n (2 * p) x26)))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_clean1` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `thm11_elementary_clean1_w`. -/
theorem thm11_elementary_clean1_coord_tau (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 10 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n (2 * p)) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n (2 * p)) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n (2 * p)) → ℕ),
      EOps.looks ops ≤ 4680 * n + 106 ∧
      Fintype.card (CW Wr (Kq n (2 * p)) (Aq n)) ≤ 1000000 * (1300 * (n + 2 * p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + 2 * p + 1)) ^ 6 *
        (⌈c * ((4 * n + 10 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      nIn ≤ 1000000 * (1300 * (n + 2 * p + 1)) ^ 6 ∧ Wd = awq n (2 * p) + 1 ∧
      WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n (2 * p))),
        (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n (2 * p) / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n (2 * p) / (2 * 2 ^ n)) →
        (WF (Prm.widthX n (2 * p) * Prm.wJ4 n (2 * p)) (Prm.bitCirc n (2 * p) Uin) ∧
          (Prm.bitCirc n (2 * p) Uin).length ≤
            2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n (2 * p) ^ 13 ∧
          ∀ a : Fin (Prm.widthX n (2 * p)) → ZMod 2,
            run (Prm.bitIn n (2 * p) a) (Prm.widthX n (2 * p) * Prm.wJ4 n (2 * p))
              (Prm.bitCirc n (2 * p) Uin) (Prm.bitOut n (2 * p) Uin) =
                Prm.oracleBitX n (2 * p) Uin a) ∧
        ‖cleanV dW (EOps.eval (qWord (qOracle n (2 * p) Wd eIn adC adO Uin)) ops) -
            cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV dW (EOps.eval (qWord (qOracle n (2 * p) Wd eIn adC adO Uin))
              ops)) -
            Channels.conjMap (cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_clean1_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, (fun U => (fun Uin x26 => (x25 U) Uin (Prm.tolW_of_coord n (2 * p) _ Uin x26)))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_clean1` (the package's statement), as a corollary: from `thm11_elementary_clean1_w`. -/
theorem thm11_elementary_clean1_of_w (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 10 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n (2 * p)) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n (2 * p)) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n (2 * p)) → ℕ),
      EOps.looks ops ≤ 4680 * n + 106 ∧
      Fintype.card (CW Wr (Kq n (2 * p)) (Aq n)) ≤ 1000000 * (1300 * (n + 2 * p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + 2 * p + 1)) ^ 6 *
        (⌈c * ((4 * n + 10 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      nIn ≤ 1000000 * (1300 * (n + 2 * p + 1)) ^ 6 ∧ Wd = awq n (2 * p) + 1 ∧
      WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n (2 * p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + 2 * p + 1))) →
        (WF (Prm.widthX n (2 * p) * Prm.wJ4 n (2 * p)) (Prm.bitCirc n (2 * p) Uin) ∧
          (Prm.bitCirc n (2 * p) Uin).length ≤
            2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n (2 * p) ^ 13 ∧
          ∀ a : Fin (Prm.widthX n (2 * p)) → ZMod 2,
            run (Prm.bitIn n (2 * p) a) (Prm.widthX n (2 * p) * Prm.wJ4 n (2 * p))
              (Prm.bitCirc n (2 * p) Uin) (Prm.bitOut n (2 * p) Uin) =
                Prm.oracleBitX n (2 * p) Uin a) ∧
        ‖cleanV dW (EOps.eval (qWord (qOracle n (2 * p) Wd eIn adC adO Uin)) ops) -
            cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV dW (EOps.eval (qWord (qOracle n (2 * p) Wd eIn adC adO Uin))
              ops)) -
            Channels.conjMap (cleanJ dW * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_clean1_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, (fun U => (fun Uin x26 => (x25 U) Uin (Prm.tolW_of_entry n (2 * p) _ Uin x26)))⟩)⟩))⟩)

end Elem

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Elem.thm11_elementary_clean1 := @LinearQuerySynthesis.Elem.thm11_elementary_clean1_of_w
