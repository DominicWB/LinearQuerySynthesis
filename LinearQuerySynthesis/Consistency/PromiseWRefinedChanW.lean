import LinearQuerySynthesis.Consistency.PromiseBaseC
import LinearQuerySynthesis.Refined.ChanW
import LinearQuerySynthesis.Consistency.PromiseWRefinedCmpW

/-! # Input promise: `Refined.ChanW` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section Prec

variable (n p r : ℕ)

end Prec

section Fixed

end Fixed

section Channel

variable (n p : ℕ)

/--
 **The refined route: channel guarantees for the wire circuit, with one Boolean oracle.** At the
coefficient precision `rCh n p`, there are one elementary circuit `os` and `n` data wires `dW`
(the data is the binary number on `dW`; every other wire is workspace starting at `0`) such that

* one traversal: `26 J + 106 ≤ 4680 n + 106` queries, at most `2^31 V⁵` gates and `2^13 V⁵`
  qubits, `V = 16384 (n + p + 1) + rCh n p`;
* three calls `amp3Ops dW os = call ++ R₀ ++ call† ++ R₁ ++ call`: `78 J + 318` queries, each a
  lookup of `os` relabelled into its wires, at most `2^33 V⁵` gates and `2^15 V⁵` qubits;

and for every unitary `U` and every input `U_in` satisfying `‖Exec.cm (Prm.inQC n p Uin) - U‖ ≤ Prm.tolW n p` (`DyC (Prm.inExp n p)`: fractional precision `800(n+p+1)` bits, integer numerators in `ℤ`), with
every query answered by `OW.oracleBitWire n p (rCh n p) U_in` (equivalently by running the
classical circuit `WireM.oracleCircW n p (rCh n p) U_in`, which computes it at every address with
at most `Cch p · N³ (n + 1)²` Boolean gates):

* the channel of one traversal that discards the workspace is within diamond norm `2^{-p}` of
  `ρ ↦ U ρ U†`;
* the isometry of the three-call circuit on the clean data is within `2^{-p}/2` of `J U` (`J` the
  data on the data wires, every other wire `0`), and its joint channel on data and workspace is
  within diamond norm `2^{-p}` of `ρ ↦ (J U) ρ (J U)†`.
-/
theorem refined_wire_channel_w :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
        2 ^ 13 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      EOps.looks (amp3Ops dW os) = 78 * Prm.J n + 318 ∧
      EOps.looks (amp3Ops dW os) ≤ 3 * (4680 * n + 106) ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 33 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
        2 ^ 15 * (16384 * (n + p + 1) + rCh n p) ^ 5 ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
          OW.oracleBitWire n p (rCh n p) Uin a) ∧
        (WireM.oracleCircW n p (rCh n p) Uin).gates.length ≤
          Cch p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
        (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
          (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWord fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) os))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, hlk, hg, hq, -, hcode, hU⟩ :=
    refined_wire_compiled_w n p (rCh n p)
  have hgW := gatesW_le n p (rCh n p)
  have hqW := qubitsW_le n p (rCh n p)
  have hVe : WireM.V n p (rCh n p) = 16384 * (n + p + 1) + rCh n p := rfl
  rw [hVe] at hgW hqW
  have hJ := Prm.J_le n
  have hlk3 := looks_amp3Ops dW os
  have hg3 := gates_amp3Ops dW os
  have hw3 := card_ampW dW
  have hV51 : 1 ≤ (16384 * (n + p + 1) + rCh n p) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hg1 : EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + rCh n p) ^ 5 := hg.trans hgW
  have hq1 : Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
      2 ^ 13 * (16384 * (n + p + 1) + rCh n p) ^ 5 := hq.trans hqW
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, hlk, by rw [hlk]; omega, hg1, hq1,
    by rw [hlk3, hlk]; ring, by rw [hlk3, hlk]; omega, ?_, ?_, mem_amp3Ops dW os,
    fun U Uin hU' => ?_⟩
  · generalize (16384 * (n + p + 1) + rCh n p) ^ 5 = P at hV51 hg1 hq1 ⊢
    omega
  · generalize (16384 * (n + p + 1) + rCh n p) ^ 5 = P at hV51 hq1 ⊢
    omega
  -- the classical circuit of the same oracle
  have hA : AddrP.AdmW n p Uin := ⟨U, hU'⟩
  have hbit : ∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
      OW.oracleBitWire n p (rCh n p) Uin a := fun a => WireM.oracleCircW_bit_w a hA
  have hF : (fun z => (WireM.oracleCircW n p (rCh n p) Uin).eval (sel z)) =
      (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) := funext fun z => hbit (sel z)
  refine ⟨hbit, oracleCircW_gates_ch_w hA, hF, ?_⟩
  -- the clean block in the basis of the data wires
  set G := qWord (W := W) (K := OW.KM n p (rCh n p)) (A := A)
    (fun z => OW.oracleBitWire n p (rCh n p) Uin (sel z)) with hG
  have hcs : ∀ a, (dataSplit dW).symm (a, 0) = (cleanSt (inp a) : St (CW W (OW.KM n p (rCh n p)) A)) :=
    fun a => funext fun x => by rw [dataSplit_symm_zero, hcode]
  have hblk : (cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) =
      Matrix.of fun a a' => EOps.eval G os (cleanSt (inp a)) (cleanSt (inp a')) := by
    rw [cleanJ_mul_cleanV]
    ext a a'
    simp only [Matrix.of_apply, hcs]
  have hB8 : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [hblk]
    exact (hU U Uin hU').trans (err_le_ch n p (rCh n p) le_rfl)
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  -- one traversal: the channel that discards the workspace
  have hVi : (cleanV dW (EOps.eval G os))ᴴ * cleanV dW (EOps.eval G os) = 1 :=
    cleanV_isometry dW (EOps.eval_mem_unitaryGroup G os)
  have hD := channel_error_le_four_mul (cleanV dW (EOps.eval G os)) hVi 0 U
    (α := (1 / 2 : ℝ) ^ p / 4) (by rw [workspaceKraus_cleanV]; exact hB8.trans (by linarith))
  have e4 : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e4] at hD
  refine ⟨hD, ?_⟩
  -- three calls: the clean isometry
  have hcl0 := amp3_clean dW G os U.2 hB8
  have hs2 : Real.sqrt 2 ≤ 2 := sqrt_two_le_two
  have hcl : ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os)) -
      cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
    refine hcl0.trans ?_
    calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ p / 8) ≤ 2 * 2 * ((1 / 2 : ℝ) ^ p / 8) := by gcongr
      _ = (1 / 2 : ℝ) ^ p / 2 := by ring
  refine ⟨hcl, ?_⟩
  -- three calls: the joint channel
  have hV := cleanV_isometry (dWA dW) (EOps.eval_mem_unitaryGroup
    (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os))
  have hJU : (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))ᴴ *
      (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) = 1 := by
    have hUU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using U.2.1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cleanJ (dWA dW))ᴴ,
      cleanJ_isometry (dWA dW), Matrix.one_mul, hUU]
  have h := isometric_channel_error (norm_le_one_of_isometry hV) (norm_le_one_of_isometry hJU) hcl
  have e3 : 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p := by ring
  rw [e3] at h
  exact h

end Channel

end RS

end Refined

end LinearQuerySynthesis
