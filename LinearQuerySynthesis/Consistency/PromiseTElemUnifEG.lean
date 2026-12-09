import LinearQuerySynthesis.Consistency.PromiseWElemUnifEG

/-!
# Manuscript input-promise endpoints (`Elem.UnifEG`)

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

/-- `Elem.thm11_elementary_amp_gen` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `thm11_elementary_amp_gen_w`. -/
theorem thm11_elementary_amp_gen_tau (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops ≤ 4680 * n + 106 ∧
      EOps.looks (amp3Ops dW ops) = 3 * EOps.looks ops ∧
      EOps.looks (amp3Ops dW ops) ≤ 3 * (4680 * n + 106) ∧
      (∀ o ∈ amp3Ops dW ops, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      Fintype.card (CW Wr (Kq n p) (Aq n) ⊕ Sc dW) ≤ 4000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates (amp3Ops dW ops) ≤ 70000000000 * (1300 * (n + p + 1)) ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      nIn ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧ Wd = awq n p + 1 ∧
      WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      (∃ cf : Aq n ⊕ Wr → ℕ, 2 ≤ Wd ∧ (∀ v, (cf v : ℤ) < 2 ^ (Wd - 1)) ∧ adC = convGs Wd eIn cf 0 ∧
        adO = fun j : Fin (awq n p) => (convOut Wd eIn cf 0).getD j 0) ∧
      (∃ cs : List ℤ, cs.length = nIn ∧
        ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
        ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
          (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
          (∀ q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr),
            run (SLC.qIn (Kq n p) nIn Wd (qMask q.1)
                (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))))
              (Kq n p + nIn * Wd) (Gen.qOracleC n p Uin Wd nIn cs).val.1
              (Gen.qOracleC n p Uin Wd nIn cs).val.2 = qOracle n p Wd eIn adC adO Uin q) ∧
          (Gen.qOracleC n p Uin Wd nIn cs).cost ≤
            2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) +
              (100 * (nIn + 1) * (Wd + 1) ^ 2 + 2 * convG nIn Wd +
                2 * (2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13) +
                Prm.widthX n p * Prm.wJ4 n p * (Wd + Prm.widthX n p * Prm.wJ4 n p + 7) + 11) *
                Gen.cB (Gen.qZb n p Uin Wd nIn)) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (qOracle n p Wd eIn adC adO Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (qOracle n p Wd eIn adC adO Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_amp_gen_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, (by obtain ⟨x31, x32, x33⟩ := x29; exact ⟨x31, x32, (fun U => (fun Uin x34 => (x33 U) Uin (Prm.tolW_of_tauMs n p x34)))⟩), (fun U => (fun Uin x35 => (x30 U) Uin (Prm.tolW_of_tauMs n p x35)))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_amp_gen` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `thm11_elementary_amp_gen_w`. -/
theorem thm11_elementary_amp_gen_coord_tau (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops ≤ 4680 * n + 106 ∧
      EOps.looks (amp3Ops dW ops) = 3 * EOps.looks ops ∧
      EOps.looks (amp3Ops dW ops) ≤ 3 * (4680 * n + 106) ∧
      (∀ o ∈ amp3Ops dW ops, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      Fintype.card (CW Wr (Kq n p) (Aq n) ⊕ Sc dW) ≤ 4000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates (amp3Ops dW ops) ≤ 70000000000 * (1300 * (n + p + 1)) ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      nIn ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧ Wd = awq n p + 1 ∧
      WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      (∃ cf : Aq n ⊕ Wr → ℕ, 2 ≤ Wd ∧ (∀ v, (cf v : ℤ) < 2 ^ (Wd - 1)) ∧ adC = convGs Wd eIn cf 0 ∧
        adO = fun j : Fin (awq n p) => (convOut Wd eIn cf 0).getD j 0) ∧
      (∃ cs : List ℤ, cs.length = nIn ∧
        ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
        ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
          (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
          (∀ q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr),
            run (SLC.qIn (Kq n p) nIn Wd (qMask q.1)
                (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))))
              (Kq n p + nIn * Wd) (Gen.qOracleC n p Uin Wd nIn cs).val.1
              (Gen.qOracleC n p Uin Wd nIn cs).val.2 = qOracle n p Wd eIn adC adO Uin q) ∧
          (Gen.qOracleC n p Uin Wd nIn cs).cost ≤
            2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) +
              (100 * (nIn + 1) * (Wd + 1) ^ 2 + 2 * convG nIn Wd +
                2 * (2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13) +
                Prm.widthX n p * Prm.wJ4 n p * (Wd + Prm.widthX n p * Prm.wJ4 n p + 7) + 11) *
                Gen.cB (Gen.qZb n p Uin Wd nIn)) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (qOracle n p Wd eIn adC adO Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (qOracle n p Wd eIn adC adO Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_amp_gen_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, (by obtain ⟨x31, x32, x33⟩ := x29; exact ⟨x31, x32, (fun U => (fun Uin x34 => (x33 U) Uin (Prm.tolW_of_coord n p _ Uin x34)))⟩), (fun U => (fun Uin x35 => (x30 U) Uin (Prm.tolW_of_coord n p _ Uin x35)))⟩)⟩))⟩)

/-- `Elem.thm11_elementary_amp_gen` (the package's statement), as a corollary: from `thm11_elementary_amp_gen_w`. -/
theorem thm11_elementary_amp_gen_of_w (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops ≤ 4680 * n + 106 ∧
      EOps.looks (amp3Ops dW ops) = 3 * EOps.looks ops ∧
      EOps.looks (amp3Ops dW ops) ≤ 3 * (4680 * n + 106) ∧
      (∀ o ∈ amp3Ops dW ops, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ ops ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      Fintype.card (CW Wr (Kq n p) (Aq n) ⊕ Sc dW) ≤ 4000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates (amp3Ops dW ops) ≤ 70000000000 * (1300 * (n + p + 1)) ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      nIn ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧ Wd = awq n p + 1 ∧
      WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      (∃ cf : Aq n ⊕ Wr → ℕ, 2 ≤ Wd ∧ (∀ v, (cf v : ℤ) < 2 ^ (Wd - 1)) ∧ adC = convGs Wd eIn cf 0 ∧
        adO = fun j : Fin (awq n p) => (convOut Wd eIn cf 0).getD j 0) ∧
      (∃ cs : List ℤ, cs.length = nIn ∧
        ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
        ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
          (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
            (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
          (∀ q : (Fin (Kq n p) → ZMod 2) × (St (Aq n) × St Wr),
            run (SLC.qIn (Kq n p) nIn Wd (qMask q.1)
                (inBits Wd nIn (convX eIn (Sum.elim q.2.1 q.2.2))))
              (Kq n p + nIn * Wd) (Gen.qOracleC n p Uin Wd nIn cs).val.1
              (Gen.qOracleC n p Uin Wd nIn cs).val.2 = qOracle n p Wd eIn adC adO Uin q) ∧
          (Gen.qOracleC n p Uin Wd nIn cs).cost ≤
            2 ^ 101 * ((2 ^ n) ^ 4 * Prm.Tb n p ^ 23) +
              (100 * (nIn + 1) * (Wd + 1) ^ 2 + 2 * convG nIn Wd +
                2 * (2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13) +
                Prm.widthX n p * Prm.wJ4 n p * (Wd + Prm.widthX n p * Prm.wJ4 n p + 7) + 11) *
                Gen.cB (Gen.qZb n p Uin Wd nIn)) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (qOracle n p Wd eIn adC adO Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (qOracle n p Wd eIn adC adO Uin) t (y ∘ Sum.inl))
              (amp3Ops dW ops))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  exact (by obtain ⟨x1, x2, x3, x4⟩ := (thm11_elementary_amp_gen_w (hRz := hRz)); exact ⟨x1, x2, x3, (fun n p => (by obtain ⟨x5, x6, x7⟩ := (x4 n p); exact ⟨x5, x6, (by obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30⟩ := x7; exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, (by obtain ⟨x31, x32, x33⟩ := x29; exact ⟨x31, x32, (fun U => (fun Uin x34 => (x33 U) Uin (Prm.tolW_of_entry n p _ Uin x34)))⟩), (fun U => (fun Uin x35 => (x30 U) Uin (Prm.tolW_of_entry n p _ Uin x35)))⟩)⟩))⟩)

end Elem

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Elem.thm11_elementary_amp_gen := @LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_of_w
