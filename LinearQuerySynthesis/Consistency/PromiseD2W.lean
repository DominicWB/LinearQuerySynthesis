import LinearQuerySynthesis.Consistency.ElementaryMainR
import LinearQuerySynthesis.Consistency.PromiseA2AddressWires

/-! # Input promise: Theorem A.1 in elementary gates (`thm_main_elementary`) at the manuscript's promise -/


open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/--
PROVED. **Theorem A.1 in
elementary gates with its qubit and oracle-input bound** (oracle_synthesis_10-12-26.tex:848-862,
quoted in the module docstring): one circuit `os` per `n, p`, independent of the target, with
`O(n + 1)` queries (exactly `3×` as many for the clean and joint variants), `O((n + p + 1)³) = poly(n + p)`
elementary gates, at most `2^45 QA1 n p` wires including the oracle input, response and all work
wires (`2^47 QA1` for the three-call variant with its scratch wires), an oracle input of
`OW.width ≤ 2^45 QA1 n p` bits read from wires of the circuit, the Boolean circuit of `f` with
`Cch p · N³ (n + 1)²` gates, and the three guarantees at `ε = 2^{-p}`, for every input of
`Prm.inExp n p` fractional bits within `Prm.tolW n p` of `U` in operator norm (`tolW ≥ τ`; the
manuscript's promise itself, `τ/(2N)` per coordinate, is `thm_main_elementary_coord_tau`).
-/
theorem thm_main_elementary_w (n p : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.looks (amp3Ops dW os) = 3 * EOps.looks os ∧
      EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * QA1 n p ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * QA1 n p ∧
      OW.width n p (rCh n p) ≤ 2 ^ 45 * QA1 n p ∧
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
        (∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
          OW.oracleBitWire n p (rCh n p) Uin a) ∧
        (WireM.oracleCircW n p (rCh n p) Uin).gates.length ≤
          Cch p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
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
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, hlk0, hlk, hg, hq, hlk30, -, hg3, hq3, hmem3,
    hsel, hresp, hlook, hU⟩ := refined_wire_sharp_channel_addr_w n p
  have hw := refined_width_le_A1 n p
  -- the oracle input lies on wires of the circuit
  have haw : OW.width n p (rCh n p) ≤ Fintype.card (CW W (OW.KM n p (rCh n p)) A) := by
    simpa using Fintype.card_le_of_embedding aw
  -- polynomial bounds on the two quantities of the gate counts
  obtain ⟨m, hm⟩ : ∃ m, n + p + 1 = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hJ1 : Prm.J n + 1 ≤ 180 * m := by have := Prm.J_le n; omega
  have hcl : Nat.clog 2 (n + 1) ≤ n :=
    Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := n); omega)
  have hcJ : Prm.cJ n ≤ 8 + Nat.clog 2 (n + 1) := by
    unfold Prm.cJ
    apply Nat.clog_le_of_le_pow
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) _
    rw [pow_add]
    have := Prm.J_le n
    omega
  have hL : Prm.L n p ≤ 18 * m := by
    unfold Prm.L
    have : (p + 10 + Prm.cJ n) / 2 ≤ p + 10 + Prm.cJ n := Nat.div_le_self _ _
    omega
  have hmm : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
  have hm23 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm1 (by norm_num)
  have hB : (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) ≤ 3420 * m ^ 3 := by
    have h1 : (n + 1) * Prm.L n p ≤ m * (18 * m) := Nat.mul_le_mul (by omega) hL
    have e1 : m * (18 * m) = 18 * m ^ 2 := by ring
    have h2 : (n + 1) * Prm.L n p + (n + p + 1) ≤ 19 * m ^ 2 := by omega
    have h3 := Nat.mul_le_mul hJ1 h2
    have e2 : 180 * m * (19 * m ^ 2) = 3420 * m ^ 3 := by ring
    omega
  have hR : rCh n p * Nat.clog 2 (Prm.L n p + 1) ≤ 2286 * m ^ 2 := by
    have h1 : rCh n p ≤ 127 * m := by have := rCh_le n p; omega
    have h2 : Nat.clog 2 (Prm.L n p + 1) ≤ 18 * m :=
      (Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := Prm.L n p); omega)).trans hL
    have h3 := Nat.mul_le_mul h1 h2
    have e : 127 * m * (18 * m) = 2286 * m ^ 2 := by ring
    omega
  obtain ⟨B, hBe⟩ : ∃ B, (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) = B := ⟨_, rfl⟩
  obtain ⟨R, hRe⟩ : ∃ R, rCh n p * Nat.clog 2 (Prm.L n p + 1) = R := ⟨_, rfl⟩
  obtain ⟨Q, hQe⟩ : ∃ Q, QA1 n p = Q := ⟨_, rfl⟩
  have hQe' : (n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)) = Q := hQe
  rw [hBe] at hB hg hq hg3 hq3 hw
  rw [hRe] at hR hg hg3
  rw [hQe'] at hw
  obtain ⟨M2, hM2⟩ : ∃ M2, m ^ 2 = M2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M3, m ^ 3 = M3 := ⟨_, rfl⟩
  rw [hM2] at hR hm23
  rw [hM3] at hB hm23
  have e32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have e34 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
  have e45 : (2 : ℕ) ^ 45 = 35184372088832 := by norm_num
  have e47 : (2 : ℕ) ^ 47 = 140737488355328 := by norm_num
  have e50 : (2 : ℕ) ^ 50 = 1125899906842624 := by norm_num
  have e52 : (2 : ℕ) ^ 52 = 4503599627370496 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  rw [e32] at hq hw
  rw [e34] at hq3
  rw [e45] at hw
  rw [e50] at hg
  rw [e52] at hg3
  have hG : EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 := by rw [hm, hM3, e64]; omega
  have hG3 : EOps.gates (amp3Ops dW os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 := by
    rw [hm, hM3, e64]; omega
  have hC : Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * QA1 n p := by
    rw [hQe, e45]; omega
  have hC3 : Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * QA1 n p := by
    rw [hQe, e47]; omega
  have hWd : OW.width n p (rCh n p) ≤ 2 ^ 45 * QA1 n p := by rw [hQe, e45]; omega
  have hlk3 : EOps.looks (amp3Ops dW os) = 3 * EOps.looks os := by rw [hlk30, hlk0]; ring
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, hlk, hlk3, hG, hG3, hC, hC3, hWd, hmem3, hsel,
    hresp, hlook, fun U Uin hUin => ?_⟩
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hU U Uin hUin
  exact ⟨h1, h2, h4, h5, h6⟩

/-- `Refined.RS.thm_main_elementary` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `thm_main_elementary_w`. -/
theorem thm_main_elementary_tau (n p : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.looks (amp3Ops dW os) = 3 * EOps.looks os ∧
      EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * QA1 n p ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * QA1 n p ∧
      OW.width n p (rCh n p) ≤ 2 ^ 45 * QA1 n p ∧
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
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22⟩ := (thm_main_elementary_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, (fun U Uin x23 => x22 U Uin (Prm.tolW_of_tauMs n p x23))⟩)

/-- `Refined.RS.thm_main_elementary` with the manuscript's promise (Section `sec:inputprecision`): errors at most `τ/(2N)` in each real and imaginary coordinate: from `thm_main_elementary_w`. -/
theorem thm_main_elementary_coord_tau (n p : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.looks (amp3Ops dW os) = 3 * EOps.looks os ∧
      EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * QA1 n p ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * QA1 n p ∧
      OW.width n p (rCh n p) ≤ 2 ^ 45 * QA1 n p ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
        o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤ Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤ Prm.tauMs n p / (2 * 2 ^ n)) →
        (∀ a, (WireM.oracleCircW n p (rCh n p) Uin).eval a =
          OW.oracleBitWire n p (rCh n p) Uin a) ∧
        (WireM.oracleCircW n p (rCh n p) Uin).gates.length ≤
          Cch p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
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
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22⟩ := (thm_main_elementary_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, (fun U Uin x23 => x22 U Uin (Prm.tolW_of_coord n p _ Uin x23))⟩)

/-- `Refined.RS.thm_main_elementary` (the package's statement), as a corollary: from `thm_main_elementary_w`. -/
theorem thm_main_elementary_of_w (n p : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.looks (amp3Ops dW os) = 3 * EOps.looks os ∧
      EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * QA1 n p ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * QA1 n p ∧
      OW.width n p (rCh n p) ≤ 2 ^ 45 * QA1 n p ∧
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
  exact (by obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22⟩ := (thm_main_elementary_w (n := n) (p := p)); exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, (fun U Uin x23 => x22 U Uin (Prm.tolW_of_entry n p _ Uin x23))⟩)


end RS

end Refined

end LinearQuerySynthesis

example : type_of% @LinearQuerySynthesis.Refined.RS.thm_main_elementary :=
  @LinearQuerySynthesis.Refined.RS.thm_main_elementary_of_w
