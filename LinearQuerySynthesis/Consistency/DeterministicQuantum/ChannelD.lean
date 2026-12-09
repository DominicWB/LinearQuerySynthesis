import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9h.EndsA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CircuitD
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.Statements
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.PromiseTol

open scoped Matrix Matrix.Norms.L2Operator Kronecker
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
namespace LinearQuerySynthesis.Refined.RS
open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

theorem refined_wire_sharp_channel_addr_D :
    ∃ Ksz : ℕ, ∀ n p : ℕ, 1 ≤ n →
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
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 52 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) +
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
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (∀ a, (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p))
          (WireBA.colSlotA n p (rCh n p))).eval a =
          Bin.OWA.oracleBitWireA n p (rCh n p) Uin a) ∧
        (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p))
          (WireBA.colSlotA n p (rCh n p))).gates.length ≤
          Ksz * IBC.SA2 n p ∧
        (fun z => (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p))
          (WireBA.colSlotA n p (rCh n p))).eval (sel z)) =
          (fun z => Bin.OWA.oracleBitWireA n p (rCh n p) Uin (sel z)) ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWord fun z => (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))).eval (sel z)) os))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))).eval (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))).eval (sel z)) t
                (y ∘ Sum.inl)) (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨_, hB⟩ := refined_wire_sharp_channel_addr_wA
  obtain ⟨KD, hD⟩ := WireD.circuitD_classical
  refine ⟨KD, fun n p hn => ?_⟩
  obtain ⟨W,A,iW,jW,iA,jA,os,sel,dW,aw,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,hQ⟩ := hB n p hn
  refine ⟨W,A,iW,jW,iA,jA,os,sel,dW,aw,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,?_⟩
  intro U Uin hU
  obtain ⟨_,_,_,disc,clean,diamond⟩ := hQ U Uin hU
  obtain ⟨val,size,_⟩ := hD n p Uin hn ⟨U,hU⟩
  have eqQ : (fun z => (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))).eval (sel z)) = (fun z => Bin.OWA.oracleBitWireA n p (rCh n p) Uin (sel z)) := funext fun z => val (sel z)
  exact ⟨val,size,eqQ,by rw [eqQ]; exact disc,by rw [eqQ]; exact clean,by rw [eqQ]; exact diamond⟩
end LinearQuerySynthesis.Refined.RS
