import LinearQuerySynthesis.Consistency.DeterministicQuantum.ChannelD
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CertifiedInput
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Generator

open scoped Matrix Matrix.Norms.L2Operator Kronecker
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
namespace LinearQuerySynthesis.Refined.RS
open IBC RandomSubcubic Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

abbrev QueriedGeneratorSpec (physicalClaim : (n p : ℕ) → IBC.UM n p → Prop → Prop) : Prop :=
    ∃ (P : IBC.Prog) (C Ksz Keval : ℕ), ∀ n p : ℕ, 1 ≤ n →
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
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ),
        let X := Prm.roundedInput n p U
        let Physical (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : Prop :=
          let D := WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
          IBC.Writes P (IBC.inU n p Uin)
            (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
            (C * (IBC.SA2 n p * IBC.vA2 n p ^ 2)) ∧
          ∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
            D.gates.length (List.ofFn a) (P.run (IBC.St.init (IBC.inU n p Uin))).val.out =
              BitEval.evalA2 D a
        let Report (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : Prop :=
          let D := WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
          physicalClaim n p Uin (Physical Uin) ∧
          (∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
            (BitEval.evalA2 D a).cost ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p)) ∧
          (∀ a, D.eval a =
            Bin.OWA.oracleBitWireA n p (rCh n p) Uin a) ∧
          D.gates.length ≤
            Ksz * IBC.SA2 n p ∧
          (fun z => D.eval (sel z)) =
            (fun z => Bin.OWA.oracleBitWireA n p (rCh n p) Uin (sel z)) ∧
          Channels.HasDiscardedWorkspaceError
            (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
          ‖cleanV (dWA dW) (EOps.eval
                (fun t y => qWord (fun z => D.eval (sel z)) t
                  (y ∘ Sum.inl)) (amp3Ops dW os)) -
              cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
          Channels.DiamondNormLE
            (Channels.conjMap (cleanV (dWA dW) (EOps.eval
                (fun t y => qWord (fun z => D.eval (sel z)) t
                  (y ∘ Sum.inl)) (amp3Ops dW os))) -
              Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
            ((1 / 2 : ℝ) ^ p)
        (∀ Uin, (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) → Report Uin) ∧
        (∀ (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))), (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) i j‖ ≤
          (1/2:ℝ)^(Prm.inExp n p)) → Prm.CertifiedDenseInput n p U Uin ∧ Physical Uin ∧ Report Uin) ∧
        Prm.CertifiedDenseInput n p U X ∧ Physical X ∧ Report X

theorem queried_generator_for_every_operator_input : QueriedGeneratorSpec (fun _ _ _ physical => physical) := by
  obtain ⟨P,C,Wt⟩ := IBC.D11G.genA2_time_oracleCircD_of_operator
  obtain ⟨K,hQ⟩ := refined_wire_sharp_channel_addr_D
  obtain ⟨Keval,ĥ⟩ := WireD.circuitD_classical
  refine ⟨P,C,K,Keval,fun n p hn => ?_⟩
  obtain ⟨W,A,iW,jW,iA,jA,os,sel,dW,aw,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,run⟩ := hQ n p hn
  refine ⟨W,A,iW,jW,iA,jA,os,sel,dW,aw,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,?_⟩
  intro U
  apply (fun {A B : Prop} (mk : A → B) (ha : A) => And.intro ha (mk ha))
  · intro all
    apply (fun {A B : Prop} (mk : A → B) (ha : A) => And.intro ha (mk ha))
    · intro supply
      exact supply (Prm.roundedInput n p U) (Prm.roundedInput_certified n p U).grid_error
    · intro Y grid
      have cert := Prm.certify_dense_input grid
      have hy := all Y (cert.paper_operator.trans (Prm.tauMs_le_tolW n p))
      exact ⟨cert,hy.1,hy⟩
  · intro Uin hU
    refine ⟨?_,(ĥ n p Uin hn ⟨U,hU⟩).2.2,run U Uin hU⟩
    have generated := Wt n p Uin hn ⟨U,hU⟩
    refine ⟨generated,fun a => ?_⟩
    exact congrArg (BitEval.evalBits _ _ (List.ofFn a)) generated.1
theorem queried_generator_at_operator_promise :
    QueriedGeneratorSpec (fun n p Uin physical => AddrP.Adm n p Uin → physical) := by
  obtain ⟨P,C,K,Ke,work⟩ := queried_generator_for_every_operator_input
  refine ⟨P,C,K,Ke,fun n p hn => ?_⟩
  obtain ⟨W,A,iW,jW,iA,jA,os,sel,dW,aw,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,run⟩ := work n p hn
  refine ⟨W,A,iW,jW,iA,jA,os,sel,dW,aw,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,fun U => ?_⟩
  have h := run U
  refine ⟨fun Y hy => ⟨fun _ => (h.1 Y hy).1, (h.1 Y hy).2⟩,?_,?_⟩
  · intro Y gy
    obtain ⟨cy,py,report⟩ := h.2.1 Y gy
    exact ⟨cy,py,fun _ => report.1,report.2⟩
  · obtain ⟨cy,py,report⟩ := h.2.2
    exact ⟨cy,py,fun _ => report.1,report.2⟩

end LinearQuerySynthesis.Refined.RS
