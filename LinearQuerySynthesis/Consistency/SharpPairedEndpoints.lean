import LinearQuerySynthesis.Consistency.OptionRA1Endpoint
import LinearQuerySynthesis.Consistency.DeterministicQuantum.QueriedGenerator
import LinearQuerySynthesis.Consistency.PromiseWDesignatedRegisters
import LinearQuerySynthesis.Consistency.ElemJ1Amp3
import LinearQuerySynthesis.Consistency.MixingBridge.MixingClosure
import LinearQuerySynthesis.Consistency.VMWPolyTimeGen

/-!
# All-`n` sharp endpoints, designated-register paired circuits, and published `amp3Ops` J.1 closure

This module exports three families of public corollaries assembled from already-proved modules
with standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`):

1. **All-`n` sharp Theorem A.2 / queried-generator endpoints** (`Refined.RS`):
   * `refined_wire_sharp_channel_addr_D_sharp_all_n`: exact sharp gate and qubit bounds
     (`2^50 B + 5484 R`, `2^32 B`, `2^52 B + 16452 R`, `2^34 B`) wired to `WireD.oracleCircD`
     for every `n, p : ℕ` (including `n = 0`).
   * `queried_generator_for_every_operator_input_all_n`: the full queried-generator bundle
     (`IBC.Writes`, `BitEval.evalBits`, `BitEval.evalA2`, `D.gates.length ≤ Ksz * IBC.SA2 n p`,
     quantum channel accuracy, operator-norm `Prm.tolW n p` and coordinate-wise `τ/(2N)` promises,
     and `Prm.CertifiedDenseInput` / `Prm.roundedInput`) for every `n, p : ℕ` (including `n = 0`).

2. **Paired logical circuits on designated registers** (`LinearQuerySynthesis`):
   * `oracle_synthesis_circuit_paired_reg`: for every pair of basis splittings `(e₀₁, e₀₃)` and
     every pair of initial work basis states `(w₁₁, w₁₃)`, constructs paired unitary circuits
     `(C₁, C₃)` with `C₃.queries = 3 * C₁.queries` satisfying both the discarded-workspace
     guarantee (for `C₁`) and the clean-isometry and joint-channel guarantees (for `C₃`) on the
     designated registers under `Prm.tolW n p`.

3. **Published-premise Theorem J.1 with explicit `Elem.amp3Ops`**
   (`RandomSubcubic.MixingBridge` and `RandomSubcubic.ElemJ1`):
   * `j1_elementary_amp3_of_published`: combines `ElemJ1.j1_elementary_amp3_closed` with
     `Published.mixingHolds_of_published`, explicitly naming the three-call circuit
     `Elem.amp3Ops dW ops` under `Cited.Boykin_Sec3`, `Published.BourgainGamburd_Theorem1`, and
     `Published.BHH_Theorem5_Item1`.
   * `j1_elementary_amp3_of_vmw_published`: discharges `Elem.RzSynth` via `Cited.VMW_PolyTimeGen`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! ## Part 1: All-`n` sharp Theorem A.2 and queried-generator endpoints -/

namespace LinearQuerySynthesis.Refined.RS

open IBC RandomSubcubic Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/-- All-`n` (including `n = 0`) sharp elementary-gate and qubit bounds (`2^50 B + 5484 R`,
`2^32 B`, `2^52 B + 16452 R`, `2^34 B`) wired directly to `WireD.oracleCircD` under the
operator-norm promise `Prm.tolW n p`, together with `D.gates.length ≤ Ksz * IBC.SA2 n p`. -/
theorem refined_wire_sharp_channel_addr_D_sharp_all_n :
    ∃ Ksz : ℕ, ∀ n p : ℕ,
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 50 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        5484 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
        2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
      EOps.looks (amp3Ops dW os) = 78 * Prm.J n + 318 ∧
      EOps.looks (amp3Ops dW os) ≤ 3 * (4680 * n + 106) ∧
      EOps.gates (amp3Ops dW os) ≤
        2 ^ 52 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
          16452 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
        2 ^ 34 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
        o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolW n p) →
        let D := WireD.oracleCircD n p (rCh n p) Uin
          (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
        (∀ a, D.eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a) ∧
        D.gates.length ≤ Ksz * IBC.SA2 n p ∧
        (fun z => D.eval (sel z)) =
          (fun z => Bin.OWA.oracleBitWireA n p (rCh n p) Uin (sel z)) ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
              (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
              (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨Ksz, _, hEval⟩ := BitEval.evalA2_bound_oracleCircD_all_n
  refine ⟨Ksz, fun n p => ?_⟩
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, aw, hlk, hg, hq, -, hcode, hsel, hresp, hlook,
    hU⟩ := refined_wire_compiled_ref_addr_wA n p (rCh n p)
  have hgW := gatesWR_lin n p (rCh n p)
  have hqW := qubitsW_lin n p (rCh n p)
  have hY := Y0_ch_le n p
  have hJ := Prm.J_le n
  have hlk3 := looks_amp3Ops dW os
  have hg3 := gates_amp3Ops dW os
  have hw3 := card_ampW dW
  obtain ⟨B, hB⟩ : ∃ B, (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) = B := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, rCh n p * Nat.clog 2 (Prm.L n p + 1) = R := ⟨_, rfl⟩
  have hYB : (Prm.J n + 1) * Y0 n p (rCh n p) ≤ 128 * B := by
    rw [← hB]
    calc (Prm.J n + 1) * Y0 n p (rCh n p)
        ≤ (Prm.J n + 1) * (128 * ((n + 1) * Prm.L n p + (n + p + 1))) :=
          Nat.mul_le_mul_left _ hY
      _ = 128 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) := by ring
  rw [hR] at hgW
  have hg1 : EOps.gates os ≤ 2 ^ 50 * B + 5484 * R := by
    have e : 2 ^ 50 * B = 2 ^ 43 * (128 * B) := by ring
    rw [e]
    calc EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * Y0 n p (rCh n p)) + 5484 * R := hg.trans hgW
      _ ≤ 2 ^ 43 * (128 * B) + 5484 * R := by gcongr
  have hq1 : Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 32 * B := by
    have e : 2 ^ 32 * B = 2 ^ 25 * (128 * B) := by ring
    rw [e]
    calc Fintype.card (CW W (OW.KM n p (rCh n p)) A)
        ≤ 2 ^ 25 * ((Prm.J n + 1) * Y0 n p (rCh n p)) := hq.trans hqW
      _ ≤ 2 ^ 25 * (128 * B) := by gcongr
  have hB1 : 1 ≤ B := by
    rw [← hB]
    exact Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hg1' := hg1
  have hq1' := hq1
  rw [← hB, ← hR] at hg1'
  rw [← hB] at hq1'
  have hg3_le : EOps.gates (amp3Ops dW os) ≤ 2 ^ 52 * B + 16452 * R := by
    have e1 : (2 : ℕ) ^ 52 = 4503599627370496 := by norm_num
    have e2 : (2 : ℕ) ^ 50 = 1125899906842624 := by norm_num
    have e3 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    rw [e1]; rw [e2] at hg1; rw [e3] at hq1; omega
  have hq3_le : Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 34 * B := by
    have e1 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
    have e3 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    rw [e1]; rw [e3] at hq1; omega
  rw [← hB, ← hR] at hg3_le
  rw [← hB] at hq3_le
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, hlk, by rw [hlk]; omega, hg1', hq1',
    by rw [hlk3, hlk]; ring, by rw [hlk3, hlk]; omega, hg3_le, hq3_le, mem_amp3Ops dW os,
    hsel, hresp, hlook, fun U Uin hU' => ?_⟩
  have hA : AddrP.AdmW n p Uin := ⟨U, hU'⟩
  have hval : ∀ a, (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p))
      (WireBA.colSlotA n p (rCh n p))).eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a :=
    fun a => WireD.circuitD_answer hA a
  have hgates : (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p))
      (WireBA.colSlotA n p (rCh n p))).gates.length ≤ Ksz * IBC.SA2 n p :=
    (hEval n p Uin hA).1
  have heqQ : (fun z => (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p))
      (WireBA.colSlotA n p (rCh n p))).eval (sel z)) =
      (fun z => Bin.OWA.oracleBitWireA n p (rCh n p) Uin (sel z)) :=
    funext fun z => hval (sel z)
  refine ⟨hval, hgates, heqQ, ?_⟩
  rw [heqQ]
  set G := qWord (W := W) (K := OW.KM n p (rCh n p)) (A := A)
    (fun z => Bin.OWA.oracleBitWireA n p (rCh n p) Uin (sel z)) with hGdef
  have hcs : ∀ a, (dataSplit dW).symm (a, 0) =
      (cleanSt (inp a) : St (CW W (OW.KM n p (rCh n p)) A)) :=
    fun a => funext fun x => by rw [dataSplit_symm_zero, hcode]
  have hblk : (cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) =
      Matrix.of fun a a' => EOps.eval G os (cleanSt (inp a)) (cleanSt (inp a')) := by
    rw [cleanJ_mul_cleanV]
    ext a a'
    simp only [Matrix.of_apply, hcs]
  have hB8 : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [hblk]
    exact (hU U Uin hU').trans (err_le_chA n p (rCh n p) le_rfl)
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  have hVi : (cleanV dW (EOps.eval G os))ᴴ * cleanV dW (EOps.eval G os) = 1 :=
    cleanV_isometry dW (EOps.eval_mem_unitaryGroup G os)
  have hD := channel_error_le_four_mul (cleanV dW (EOps.eval G os)) hVi 0 U
    (α := (1 / 2 : ℝ) ^ p / 4) (by rw [workspaceKraus_cleanV]; exact hB8.trans (by linarith))
  have e4 : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e4] at hD
  refine ⟨hD, ?_⟩
  have hcl0 := amp3_clean dW G os U.2 hB8
  have hs2 : Real.sqrt 2 ≤ 2 := sqrt_two_le_two
  have hcl : ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os)) -
      cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
    refine hcl0.trans ?_
    calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ p / 8) ≤ 2 * 2 * ((1 / 2 : ℝ) ^ p / 8) := by gcongr
      _ = (1 / 2 : ℝ) ^ p / 2 := by ring
  refine ⟨hcl, ?_⟩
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

/-- All-`n` version of `QueriedGeneratorSpec` (no `1 ≤ n` restriction; covers `n = 0` as well). -/
abbrev QueriedGeneratorSpecAllN (physicalClaim : (n p : ℕ) → IBC.UM n p → Prop → Prop) : Prop :=
    ∃ (P : IBC.Prog) (C Ksz Keval : ℕ), ∀ n p : ℕ,
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 50 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
        5484 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤
        2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
      EOps.looks (amp3Ops dW os) = 78 * Prm.J n + 318 ∧
      EOps.looks (amp3Ops dW os) ≤ 3 * (4680 * n + 106) ∧
      EOps.gates (amp3Ops dW os) ≤
        2 ^ 52 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
          16452 * (rCh n p * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤
        2 ^ 34 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
        o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ),
        let X := Prm.roundedInput n p U
        let Physical (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : Prop :=
          let D := WireD.oracleCircD n p (rCh n p) Uin
            (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
          IBC.Writes P (IBC.inU n p Uin)
            (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
            (C * (IBC.SA2 n p * IBC.vA2 n p ^ 2)) ∧
          ∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
            D.gates.length (List.ofFn a) (P.run (IBC.St.init (IBC.inU n p Uin))).val.out =
              BitEval.evalA2 D a
        let Report (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : Prop :=
          let D := WireD.oracleCircD n p (rCh n p) Uin
            (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
          physicalClaim n p Uin (Physical Uin) ∧
          (∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
            (BitEval.evalA2 D a).cost ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p)) ∧
          (∀ a, D.eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a) ∧
          D.gates.length ≤ Ksz * IBC.SA2 n p ∧
          (fun z => D.eval (sel z)) =
            (fun z => Bin.OWA.oracleBitWireA n p (rCh n p) Uin (sel z)) ∧
          Channels.HasDiscardedWorkspaceError
            (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
          ‖cleanV (dWA dW) (EOps.eval
                (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
                (amp3Ops dW os)) -
              cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
          Channels.DiamondNormLE
            (Channels.conjMap (cleanV (dWA dW) (EOps.eval
                (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
                (amp3Ops dW os))) -
              Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
            ((1 / 2 : ℝ) ^ p)
        (∀ Uin, (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolW n p) → Report Uin) ∧
        (∀ Uin, (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) → Report Uin) ∧
        (∀ (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
          (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
            (1 / 2 : ℝ) ^ (Prm.inExp n p)) →
          Prm.CertifiedDenseInput n p U Uin ∧ Physical Uin ∧ Report Uin) ∧
        Prm.CertifiedDenseInput n p U X ∧ Physical X ∧ Report X

/-- **All-`n` queried-generator endpoint** (sharp gate and qubit bounds, indexed bit-cost circuit
generation, single-bit evaluation, operator-norm `Prm.tolW n p`, coordinate-wise `τ/(2N)`, and
certified dense inputs for every `n, p : ℕ`, including `n = 0`). -/
theorem queried_generator_for_every_operator_input_all_n :
    QueriedGeneratorSpecAllN (fun _ _ _ physical => physical) := by
  obtain ⟨P, C, Wt⟩ := IBC.D11G.genA2_time_oracleCircD_all_n
  obtain ⟨Ksz1, hQ⟩ := refined_wire_sharp_channel_addr_D_sharp_all_n
  obtain ⟨Ksz2, Keval, hEv⟩ := BitEval.evalA2_bound_oracleCircD_all_n
  refine ⟨P, C, max Ksz1 Ksz2, Keval, fun n p => ?_⟩
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    c12, run⟩ := hQ n p
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    c12, fun U => ?_⟩
  have hOp : ∀ Uin, (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p) →
      let D := WireD.oracleCircD n p (rCh n p) Uin
        (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
      (IBC.Writes P (IBC.inU n p Uin)
          (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
          (C * (IBC.SA2 n p * IBC.vA2 n p ^ 2)) ∧
        ∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
          D.gates.length (List.ofFn a) (P.run (IBC.St.init (IBC.inU n p Uin))).val.out =
            BitEval.evalA2 D a) ∧
      (∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
        (BitEval.evalA2 D a).cost ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p)) ∧
      (∀ a, D.eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a) ∧
      D.gates.length ≤ max Ksz1 Ksz2 * IBC.SA2 n p ∧
      (fun z => D.eval (sel z)) =
        (fun z => Bin.OWA.oracleBitWireA n p (rCh n p) Uin (sel z)) ∧
      Channels.HasDiscardedWorkspaceError
        (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
      ‖cleanV (dWA dW) (EOps.eval
            (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
            (amp3Ops dW os)) -
          cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
      Channels.DiamondNormLE
        (Channels.conjMap (cleanV (dWA dW) (EOps.eval
            (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
            (amp3Ops dW os))) -
          Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
        ((1 / 2 : ℝ) ^ p) := by
    intro Uin hU
    have hA : AddrP.AdmW n p Uin := ⟨U, hU⟩
    have hgen := Wt n p Uin hA
    obtain ⟨hval, hlen1, hselEq, hdisc, hclean, hjoint⟩ := run U Uin hU
    obtain ⟨_, hev⟩ := hEv n p Uin hA
    refine ⟨⟨hgen, fun a => congrArg (BitEval.evalBits _ _ (List.ofFn a)) hgen.1⟩,
      hev, hval, hlen1.trans (Nat.mul_le_mul_right _ (le_max_left _ _)), hselEq, hdisc, hclean,
      hjoint⟩
  refine ⟨hOp, fun Uin hc => hOp Uin
      ((Prm.coordinate_paper_operator (U := U) (X := Uin) hc).1.trans (Prm.tauMs_le_tolW n p)),
    fun Y grid => ?_, ?_⟩
  · have cert := Prm.certify_dense_input grid
    have hy := hOp Y (cert.paper_operator.trans (Prm.tauMs_le_tolW n p))
    exact ⟨cert, hy.1, hy⟩
  · have cert := Prm.roundedInput_certified n p U
    have hy := hOp (Prm.roundedInput n p U) (cert.paper_operator.trans (Prm.tauMs_le_tolW n p))
    exact ⟨cert, hy.1, hy⟩

end LinearQuerySynthesis.Refined.RS

/-! ## Part 2: Paired logical circuits on designated registers -/

namespace LinearQuerySynthesis

section PairedReg

open Matrix SLC RegPerm

/-- **Paired deterministic logical circuits on designated data and work registers under
`Prm.tolW n p`.** For every pair of register basis splittings `(e₀₁, e₀₃)` and every pair of
initial work basis states `(w₁₁, w₁₃)`, constructs unitary oracle circuits `C₁` (one-pass,
discarded workspace) and `C₃` (three-pass, clean workspace / joint channel) sharing the exact
query ratio `C₃.queries = 3 * C₁.queries` querying the same Boolean oracle function computed by
`Prm.bitCirc`/`Prm.bitOut` (while indexed evaluation runs on the serialized gate list
`Prm.bitCircL`, appending one output-copy AND gate). -/
theorem oracle_synthesis_circuit_paired_reg (n p : ℕ)
    (e₀₁ : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
      Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
    (w₁₁ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
    (e₀₃ : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
      Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
    (w₁₃ : Fin (2 ^ (Prm.widthX n p + 3 - n))) :
    ∃ (C₁ : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit)
      (C₃ : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C₃.queries = 3 * C₁.queries ∧
      (C₁.IsUnitary ∧ C₁.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((C₁.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix e₀₁.symm e₀₁.symm *
            basisEmb fun u => (u, w₁₁))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p)) ∧
      (C₃.IsUnitary ∧ C₃.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          SelC.writeCost (Prm.bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 14 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖(C₃.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix e₀₃.symm e₀₃.symm *
              basisEmb (fun u => (u, w₁₃)) -
            basisEmb (fun u => (u, w₁₃)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C₃.eval fun a => run (Prm.bitIn n p a)
                (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
                (Prm.bitOut n p Uin)).submatrix e₀₃.symm e₀₃.symm *
              basisEmb fun u => (u, w₁₃)) -
            Channels.conjMap (basisEmb (fun u => (u, w₁₃)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p)) := by
  obtain ⟨w₀₁, eR₁, C₁, w₀₃, eR₃, C₃, hratio,
    ⟨hC₁U, hC₁q, hW₁, hC₁⟩, ⟨hC₃U, hC₃q, hW₃, hC₃⟩⟩ := oracle_synthesis_circuit_paired n p
  refine ⟨conjCirc (regPerm eR₁ e₀₁ w₀₁ w₁₁) C₁, conjCirc (regPerm eR₃ e₀₃ w₀₃ w₁₃) C₃,
    by rw [queries_conjCirc, queries_conjCirc, hratio], ?_, ?_⟩
  · refine ⟨isUnitary_conjCirc _ hC₁U, by rw [queries_conjCirc]; exact hC₁q, hW₁,
      fun U Uin hU => ?_⟩
    obtain ⟨hb, hd⟩ := hC₁ U Uin hU
    refine ⟨hb, ?_⟩
    rw [eval_conjCirc, conj_reg]
    unfold Channels.HasDiscardedWorkspaceError at hd ⊢
    rw [discard_pm_mul]
    exact hd
  · refine ⟨isUnitary_conjCirc _ hC₃U, by rw [queries_conjCirc]; exact hC₃q, hW₃,
      fun U Uin hU => ?_⟩
    obtain ⟨hb, hn, hd⟩ := hC₃ U Uin hU
    refine ⟨hb, ?_, ?_⟩
    · rw [eval_conjCirc, conj_reg, basisEmb_sw_mul w₀₃ w₁₃]
      exact (norm_pm_sub_le _ _ _).trans hn
    · rw [eval_conjCirc, conj_reg, basisEmb_sw_mul w₀₃ w₁₃]
      exact diamond_pm_mul _ _ _ hd

end PairedReg

end LinearQuerySynthesis

/-! ## Part 3: Published-premise Theorem J.1 with explicit `Elem.amp3Ops` -/

namespace LinearQuerySynthesis.RandomSubcubic.MixingBridge

noncomputable section
open Matrix Channels OracleRecords JointOutputSchedule RecursiveSchedule RecordPrecision
  RecordHistory RecursiveCircuit ElemJ1
attribute [local instance] RecursiveCircuit.nzDim

/-- **Theorem J.1 in elementary gates with explicit `Elem.amp3Ops dW ops` and published mixing
premises**: combines `ElemJ1.j1_elementary_amp3_closed` with `Published.mixingHolds_of_published`
(from `Cited.Boykin_Sec3`, `Published.BourgainGamburd_Theorem1`, and
`Published.BHH_Theorem5_Item1`). -/
theorem j1_elementary_amp3_of_published (hRz : Elem.RzSynth)
    (hB : Cited.Boykin_Sec3)
    (hBG : Published.BourgainGamburd_Theorem1)
    (hBHH5 : Published.BHH_Theorem5_Item1) : ∃ C₀ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p + 1)
    let C := final C₀ n (p + 1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p + 1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2 * C.J + 1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X))
      (e : Fin (dim C C.J) ↪ Elem.St X) (e3 : Fin (dim C C.J) ↪ Elem.St (X ⊕ Elem.Sc dW)),
      DataPort dW e ∧ DataPort (dW.trans Elem.inlEmb) e3 ∧
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p + 1) ∧
      Elem.EOps.looks (Elem.amp3Ops dW ops) = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ Elem.amp3Ops dW ops, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans Elem.inlEmb)) ∧
      Fintype.card (X ⊕ Elem.Sc dW) ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates (Elem.amp3Ops dW ops) ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        (r : ℕ) (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p + 1) + 8) D.J →
        2 ^ r * badCount C₀ n (p + 1) r (fun t =>
            usesE (fastBitE s hk (SampledCodeBank.fill
              (PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd) t) Xd Kh bF)
              aW Elem.inlEmb ops (Elem.amp3Ops dW ops) e e3 U ((1 / 2 : ℝ) ^ p)) ≤
          2 ^ (RecursiveTape.fairBits C₀ n (p + 1) r) :=
  ElemJ1.j1_elementary_amp3_closed hRz (Published.mixingHolds_of_published hB hBG hBHH5)

/-- **Theorem J.1 in elementary gates with explicit `Elem.amp3Ops dW ops`, machine-costed
rotation synthesis (`Cited.VMW_PolyTimeGen`), and published mixing premises.** -/
theorem j1_elementary_amp3_of_vmw_published (hVMW : Cited.VMW_PolyTimeGen)
    (hB : Cited.Boykin_Sec3)
    (hBG : Published.BourgainGamburd_Theorem1)
    (hBHH5 : Published.BHH_Theorem5_Item1) : ∃ C₀ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p + 1)
    let C := final C₀ n (p + 1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p + 1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2 * C.J + 1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X))
      (e : Fin (dim C C.J) ↪ Elem.St X) (e3 : Fin (dim C C.J) ↪ Elem.St (X ⊕ Elem.Sc dW)),
      DataPort dW e ∧ DataPort (dW.trans Elem.inlEmb) e3 ∧
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p + 1) ∧
      Elem.EOps.looks (Elem.amp3Ops dW ops) = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ Elem.amp3Ops dW ops, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans Elem.inlEmb)) ∧
      Fintype.card (X ⊕ Elem.Sc dW) ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates (Elem.amp3Ops dW ops) ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        (r : ℕ) (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p + 1) + 8) D.J →
        2 ^ r * badCount C₀ n (p + 1) r (fun t =>
            usesE (fastBitE s hk (SampledCodeBank.fill
              (PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd) t) Xd Kh bF)
              aW Elem.inlEmb ops (Elem.amp3Ops dW ops) e e3 U ((1 / 2 : ℝ) ^ p)) ≤
          2 ^ (RecursiveTape.fairBits C₀ n (p + 1) r) :=
  j1_elementary_amp3_of_published (Cited.rzSynth_of_vmwPolyTimeGen hVMW) hB hBG hBHH5

end

end LinearQuerySynthesis.RandomSubcubic.MixingBridge

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1

/-- Re-export of `MixingBridge.j1_elementary_amp3_of_published` in `RandomSubcubic.ElemJ1`
alongside `j1_elementary_of_published`. -/
abbrev j1_elementary_amp3_of_published :=
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.j1_elementary_amp3_of_published

/-- Re-export of `MixingBridge.j1_elementary_amp3_of_vmw_published` in `RandomSubcubic.ElemJ1`. -/
abbrev j1_elementary_amp3_of_vmw_published :=
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.j1_elementary_amp3_of_vmw_published

end LinearQuerySynthesis.RandomSubcubic.ElemJ1
