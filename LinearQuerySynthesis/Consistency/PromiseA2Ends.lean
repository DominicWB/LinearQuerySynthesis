import LinearQuerySynthesis.Consistency.PromiseA2AddressWires

/-! # Theorem A.2 under the manuscript's input promise (`..._coord_tau`) and the corollaries `..._of_w` -/


open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/-- `refined_wire_compiled_ref_addr` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_wire_compiled_ref_addr_w`. -/
theorem refined_wire_compiled_ref_addr_tau (n p r : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesWR n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, hC⟩ := refined_wire_compiled_ref_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, fun U Uin hU => hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `refined_wire_compiled_ref_addr` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_wire_compiled_ref_addr_w`. -/
theorem refined_wire_compiled_ref_addr_coord_tau (n p r : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesWR n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, hC⟩ := refined_wire_compiled_ref_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, fun U Uin hU => hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `refined_wire_compiled_ref_addr` (the package's statement, entrywise `2^{-800(n+p+1)}`), as a corollary: from `refined_wire_compiled_ref_addr_w`. -/
theorem refined_wire_compiled_ref_addr_of_w (n p r : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesWR n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, hC⟩ := refined_wire_compiled_ref_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, fun U Uin hU => hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

example : type_of% @refined_wire_compiled_ref_addr := @refined_wire_compiled_ref_addr_of_w

/-- `refined_wire_sharp_channel_addr` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_wire_sharp_channel_addr_w`. -/
theorem refined_wire_sharp_channel_addr_tau (n p : ℕ)  :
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
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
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
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hC⟩ := refined_wire_sharp_channel_addr_w n p
  exact ⟨W, A, w2, w3, w4, w5, os, sel, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun U Uin hU => hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `refined_wire_sharp_channel_addr` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_wire_sharp_channel_addr_w`. -/
theorem refined_wire_sharp_channel_addr_coord_tau (n p : ℕ)  :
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
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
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
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hC⟩ := refined_wire_sharp_channel_addr_w n p
  exact ⟨W, A, w2, w3, w4, w5, os, sel, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun U Uin hU => hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `refined_wire_sharp_channel_addr` (the package's statement, entrywise `2^{-800(n+p+1)}`), as a corollary: from `refined_wire_sharp_channel_addr_w`. -/
theorem refined_wire_sharp_channel_addr_of_w (n p : ℕ)  :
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
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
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
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hC⟩ := refined_wire_sharp_channel_addr_w n p
  exact ⟨W, A, w2, w3, w4, w5, os, sel, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun U Uin hU => hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

example : type_of% @refined_wire_sharp_channel_addr := @refined_wire_sharp_channel_addr_of_w

/-- `refined_wire_sharp_channel_of_addr` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_wire_sharp_channel_of_addr_w`. -/
theorem refined_wire_sharp_channel_of_addr_tau (n p : ℕ)  :

    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A),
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
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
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
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, dW, h0, h1, h2, h3, h4, h5, h6, h7, h8, hC⟩ := refined_wire_sharp_channel_of_addr_w n p
  exact ⟨W, A, w2, w3, w4, w5, os, sel, dW, h0, h1, h2, h3, h4, h5, h6, h7, h8, fun U Uin hU => hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `refined_wire_sharp_channel_of_addr` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_wire_sharp_channel_of_addr_w`. -/
theorem refined_wire_sharp_channel_of_addr_coord_tau (n p : ℕ)  :

    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A),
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
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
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
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, dW, h0, h1, h2, h3, h4, h5, h6, h7, h8, hC⟩ := refined_wire_sharp_channel_of_addr_w n p
  exact ⟨W, A, w2, w3, w4, w5, os, sel, dW, h0, h1, h2, h3, h4, h5, h6, h7, h8, fun U Uin hU => hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `refined_wire_sharp_channel_of_addr` (the package's statement, entrywise `2^{-800(n+p+1)}`), as a corollary: from `refined_wire_sharp_channel_of_addr_w`. -/
theorem refined_wire_sharp_channel_of_addr_of_w (n p : ℕ)  :

    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A),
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
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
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
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, dW, h0, h1, h2, h3, h4, h5, h6, h7, h8, hC⟩ := refined_wire_sharp_channel_of_addr_w n p
  exact ⟨W, A, w2, w3, w4, w5, os, sel, dW, h0, h1, h2, h3, h4, h5, h6, h7, h8, fun U Uin hU => hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

example : type_of% @refined_wire_sharp_channel_of_addr := @refined_wire_sharp_channel_of_addr_of_w

/-- `refined_wire_compiled_addr` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_wire_compiled_addr_w`. -/
theorem refined_wire_compiled_addr_tau (n p r : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, hC⟩ := refined_wire_compiled_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, fun U Uin hU => hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `refined_wire_compiled_addr` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_wire_compiled_addr_w`. -/
theorem refined_wire_compiled_addr_coord_tau (n p r : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, hC⟩ := refined_wire_compiled_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, fun U Uin hU => hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `refined_wire_compiled_addr` (the package's statement, entrywise `2^{-800(n+p+1)}`), as a corollary: from `refined_wire_compiled_addr_w`. -/
theorem refined_wire_compiled_addr_of_w (n p r : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, hC⟩ := refined_wire_compiled_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, fun U Uin hU => hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

example : type_of% @refined_wire_compiled_addr := @refined_wire_compiled_addr_of_w

/-- `refined_wire_compiled_of_addr` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_wire_compiled_of_addr_w`. -/
theorem refined_wire_compiled_of_addr_tau (n p r : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, h0, h1, h2, h3, h4, hC⟩ := refined_wire_compiled_of_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, h0, h1, h2, h3, h4, fun U Uin hU => hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `refined_wire_compiled_of_addr` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_wire_compiled_of_addr_w`. -/
theorem refined_wire_compiled_of_addr_coord_tau (n p r : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, h0, h1, h2, h3, h4, hC⟩ := refined_wire_compiled_of_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, h0, h1, h2, h3, h4, fun U Uin hU => hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `refined_wire_compiled_of_addr` (the package's statement, entrywise `2^{-800(n+p+1)}`), as a corollary: from `refined_wire_compiled_of_addr_w`. -/
theorem refined_wire_compiled_of_addr_of_w (n p r : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, h0, h1, h2, h3, h4, hC⟩ := refined_wire_compiled_of_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, h0, h1, h2, h3, h4, fun U Uin hU => hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

example : type_of% @refined_wire_compiled_of_addr := @refined_wire_compiled_of_addr_of_w

/-- `refined_wire_compiled_ref_of_addr` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_wire_compiled_ref_of_addr_w`. -/
theorem refined_wire_compiled_ref_of_addr_tau (n p r : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesWR n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, h0, h1, h2, h3, h4, hC⟩ := refined_wire_compiled_ref_of_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, h0, h1, h2, h3, h4, fun U Uin hU => hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `refined_wire_compiled_ref_of_addr` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_wire_compiled_ref_of_addr_w`. -/
theorem refined_wire_compiled_ref_of_addr_coord_tau (n p r : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesWR n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, h0, h1, h2, h3, h4, hC⟩ := refined_wire_compiled_ref_of_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, h0, h1, h2, h3, h4, fun U Uin hU => hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `refined_wire_compiled_ref_of_addr` (the package's statement, entrywise `2^{-800(n+p+1)}`), as a corollary: from `refined_wire_compiled_ref_of_addr_w`. -/
theorem refined_wire_compiled_ref_of_addr_of_w (n p r : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W) (dW : Fin n ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesWR n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW W (OW.KM n p r) A),
        (cleanSt (inp a) : St (CW W (OW.KM n p r) A)) x =
          if h : ∃ j, dW j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, h0, h1, h2, h3, h4, hC⟩ := refined_wire_compiled_ref_of_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, dW, h0, h1, h2, h3, h4, fun U Uin hU => hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

example : type_of% @refined_wire_compiled_ref_of_addr := @refined_wire_compiled_ref_of_addr_of_w

/-- `refined_wire_sharp_addr` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_wire_sharp_addr_w`. -/
theorem refined_wire_sharp_addr_tau (n p r : ℕ) (hr : p + 93 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ r) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) +
        5484 * (r * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤
        2 ^ 25 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) ∧
      Function.Injective inp ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, aw, h0, h1, h2, h3, h4, h5, h6, h7, hC⟩ := refined_wire_sharp_addr_w n p r hr
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, aw, h0, h1, h2, h3, h4, h5, h6, h7, fun U Uin hU => hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `refined_wire_sharp_addr` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_wire_sharp_addr_w`. -/
theorem refined_wire_sharp_addr_coord_tau (n p r : ℕ) (hr : p + 93 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ r) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) +
        5484 * (r * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤
        2 ^ 25 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) ∧
      Function.Injective inp ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, aw, h0, h1, h2, h3, h4, h5, h6, h7, hC⟩ := refined_wire_sharp_addr_w n p r hr
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, aw, h0, h1, h2, h3, h4, h5, h6, h7, fun U Uin hU => hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `refined_wire_sharp_addr` (the package's statement, entrywise `2^{-800(n+p+1)}`), as a corollary: from `refined_wire_sharp_addr_w`. -/
theorem refined_wire_sharp_addr_of_w (n p r : ℕ) (hr : p + 93 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ r) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) +
        5484 * (r * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤
        2 ^ 25 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) ∧
      Function.Injective inp ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, aw, h0, h1, h2, h3, h4, h5, h6, h7, hC⟩ := refined_wire_sharp_addr_w n p r hr
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, aw, h0, h1, h2, h3, h4, h5, h6, h7, fun U Uin hU => hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

example : type_of% @refined_wire_sharp_addr := @refined_wire_sharp_addr_of_w

/-- `refined_wire_sharp_of_addr` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_wire_sharp_of_addr_w`. -/
theorem refined_wire_sharp_of_addr_tau (n p r : ℕ) (hr : p + 93 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ r) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) +
        5484 * (r * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤
        2 ^ 25 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) ∧
      Function.Injective inp ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, h0, h1, h2, h3, h4, hC⟩ := refined_wire_sharp_of_addr_w n p r hr
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, h0, h1, h2, h3, h4, fun U Uin hU => hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `refined_wire_sharp_of_addr` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_wire_sharp_of_addr_w`. -/
theorem refined_wire_sharp_of_addr_coord_tau (n p r : ℕ) (hr : p + 93 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ r) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) +
        5484 * (r * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤
        2 ^ 25 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) ∧
      Function.Injective inp ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, h0, h1, h2, h3, h4, hC⟩ := refined_wire_sharp_of_addr_w n p r hr
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, h0, h1, h2, h3, h4, fun U Uin hU => hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `refined_wire_sharp_of_addr` (the package's statement, entrywise `2^{-800(n+p+1)}`), as a corollary: from `refined_wire_sharp_of_addr_w`. -/
theorem refined_wire_sharp_of_addr_of_w (n p r : ℕ) (hr : p + 93 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ r) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) +
        5484 * (r * Nat.clog 2 (Prm.L n p + 1)) ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤
        2 ^ 25 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1) + r)) ∧
      Function.Injective inp ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, h0, h1, h2, h3, h4, hC⟩ := refined_wire_sharp_of_addr_w n p r hr
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, h0, h1, h2, h3, h4, fun U Uin hU => hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

example : type_of% @refined_wire_sharp_of_addr := @refined_wire_sharp_of_addr_of_w

/-- `refined_wire_channel_addr` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_wire_channel_addr_w`. -/
theorem refined_wire_channel_addr_tau (n p : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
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
      (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
        o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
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
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hC⟩ := refined_wire_channel_addr_w n p
  exact ⟨W, A, w2, w3, w4, w5, os, sel, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun U Uin hU => hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `refined_wire_channel_addr` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_wire_channel_addr_w`. -/
theorem refined_wire_channel_addr_coord_tau (n p : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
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
      (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
        o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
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
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hC⟩ := refined_wire_channel_addr_w n p
  exact ⟨W, A, w2, w3, w4, w5, os, sel, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun U Uin hU => hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `refined_wire_channel_addr` (the package's statement, entrywise `2^{-800(n+p+1)}`), as a corollary: from `refined_wire_channel_addr_w`. -/
theorem refined_wire_channel_addr_of_w (n p : ℕ)  :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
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
      (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
        o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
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
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hC⟩ := refined_wire_channel_addr_w n p
  exact ⟨W, A, w2, w3, w4, w5, os, sel, dW, aw, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun U Uin hU => hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

example : type_of% @refined_wire_channel_addr := @refined_wire_channel_addr_of_w

/-- `refined_wire_channel_of_addr` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_wire_channel_of_addr_w`. -/
theorem refined_wire_channel_of_addr_tau (n p : ℕ)  :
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
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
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
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, dW, h0, h1, h2, h3, h4, h5, h6, h7, h8, hC⟩ := refined_wire_channel_of_addr_w n p
  exact ⟨W, A, w2, w3, w4, w5, os, sel, dW, h0, h1, h2, h3, h4, h5, h6, h7, h8, fun U Uin hU => hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `refined_wire_channel_of_addr` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_wire_channel_of_addr_w`. -/
theorem refined_wire_channel_of_addr_coord_tau (n p : ℕ)  :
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
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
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
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, dW, h0, h1, h2, h3, h4, h5, h6, h7, h8, hC⟩ := refined_wire_channel_of_addr_w n p
  exact ⟨W, A, w2, w3, w4, w5, os, sel, dW, h0, h1, h2, h3, h4, h5, h6, h7, h8, fun U Uin hU => hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `refined_wire_channel_of_addr` (the package's statement, entrywise `2^{-800(n+p+1)}`), as a corollary: from `refined_wire_channel_of_addr_w`. -/
theorem refined_wire_channel_of_addr_of_w (n p : ℕ)  :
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
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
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
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, dW, h0, h1, h2, h3, h4, h5, h6, h7, h8, hC⟩ := refined_wire_channel_of_addr_w n p
  exact ⟨W, A, w2, w3, w4, w5, os, sel, dW, h0, h1, h2, h3, h4, h5, h6, h7, h8, fun U Uin hU => hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

example : type_of% @refined_wire_channel_of_addr := @refined_wire_channel_of_addr_of_w

/-- `refined_wire_final_addr` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_wire_final_addr_w`. -/
theorem refined_wire_final_addr_tau (n p r : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, aw, h0, h1, h2, h3, h4, h5, h6, hC⟩ := refined_wire_final_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, aw, h0, h1, h2, h3, h4, h5, h6, fun U Uin hU => hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `refined_wire_final_addr` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_wire_final_addr_w`. -/
theorem refined_wire_final_addr_coord_tau (n p r : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, aw, h0, h1, h2, h3, h4, h5, h6, hC⟩ := refined_wire_final_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, aw, h0, h1, h2, h3, h4, h5, h6, fun U Uin hU => hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `refined_wire_final_addr` (the package's statement, entrywise `2^{-800(n+p+1)}`), as a corollary: from `refined_wire_final_addr_w`. -/
theorem refined_wire_final_addr_of_w (n p r : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W)
      (aw : Fin (OW.width n p r) ↪ CW W (OW.KM n p r) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      (∀ (x : St (CW W (OW.KM n p r) A)) (u : Fin (OW.width n p r)),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p r) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨ o = EOp.look () (respEmb W (OW.KM n p r) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, aw, h0, h1, h2, h3, h4, h5, h6, hC⟩ := refined_wire_final_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, aw, h0, h1, h2, h3, h4, h5, h6, fun U Uin hU => hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

example : type_of% @refined_wire_final_addr := @refined_wire_final_addr_of_w

/-- `refined_wire_final_of_addr` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `refined_wire_final_of_addr_w`. -/
theorem refined_wire_final_of_addr_tau (n p r : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tauMs n p) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, h0, h1, h2, h3, hC⟩ := refined_wire_final_of_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, h0, h1, h2, h3, fun U Uin hU => hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `refined_wire_final_of_addr` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `refined_wire_final_of_addr_w`. -/
theorem refined_wire_final_of_addr_coord_tau (n p r : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, h0, h1, h2, h3, hC⟩ := refined_wire_final_of_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, h0, h1, h2, h3, fun U Uin hU => hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `refined_wire_final_of_addr` (the package's statement, entrywise `2^{-800(n+p+1)}`), as a corollary: from `refined_wire_final_of_addr_w`. -/
theorem refined_wire_final_of_addr_of_w (n p r : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.gates os ≤ gatesW n p r ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ qubitsW n p r ∧ Function.Injective inp ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a) ∧
        (WireM.oracleCircW n p r Uin).gates.length ≤
          13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) +
            4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) + 268435456 * WireM.V n p r ^ 6 +
            17181966336 * (WireM.V n p r ^ 7 * (2 ^ n * 2 ^ n)) +
            17181966336 * (WireM.V n p r ^ 13 * (2 ^ n * 2 ^ n)) +
            8224 * (WireM.V n p r ^ 4 * (2 ^ n * 2 ^ n)) + 13 ∧
        ‖(Matrix.of fun a a' => EOps.eval (qWord fun z => OW.oracleBitWire n p r Uin (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ∧
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) os
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) := by
  obtain ⟨W, A, w2, w3, w4, w5, os, sel, inp, h0, h1, h2, h3, hC⟩ := refined_wire_final_of_addr_w n p r
  exact ⟨W, A, w2, w3, w4, w5, os, sel, inp, h0, h1, h2, h3, fun U Uin hU => hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

example : type_of% @refined_wire_final_of_addr := @refined_wire_final_of_addr_of_w

end RS

end Refined

end LinearQuerySynthesis
