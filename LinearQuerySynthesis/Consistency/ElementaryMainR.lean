import LinearQuerySynthesis.Consistency.LinGeneric
import LinearQuerySynthesis.Consistency.AddressWires

/-! # Theorem A.1, elementary clauses, for the circuit of Theorem A.2 (`thm_main_elementary`) -/

/-!
Theorem A.1 (`thm:main`, oracle_synthesis_10-12-26.tex:848-862) is existential: "There is a
uniform family of quantum circuits... a deterministic classical compiler constructs a Boolean
circuit for a function $f$ with the following guarantees", with, for all three guarantees, "the
total number of qubits and the number of bits in an oracle input are
$\mathcal{O}((n+1)[1+p+\log(n+1)][n+\log(2+p+\log(n+1))])$" (tex:856-860), the qubit count
including "the full oracle input and response registers, and all temporary work qubits" and the
circuit using "$H,T,T^\dagger$ and CNOT outside its oracle calls" (tex:828). The manuscript says
(tex:846) that Theorem A.2 "strengthens its resource bounds without changing the error convention
or the model of access to the target". The circuit of Theorem A.2 in Lean
(`Refined.RS.refined_wire_sharp_channel_addr`) is in H, T, T†, CNOT with no rotation-synthesis
hypothesis, every query reads its address from `OW.width` wires of the circuit, and its width is
within Theorem A.1's bound (`refined_width_le_A1`, proved in `Consistency.LinGeneric`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

/-- **The qubit bound of Theorem A.1**: `(n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)`, `ℓ = 1 + p + ⌈log₂(n + 1)⌉`
(tex:856-860 with `log` read as `⌈log₂⌉`). -/
abbrev QA1 (n p : ℕ) : ℕ := (n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))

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
`Cch p · N³ (n + 1)²` gates, and the three guarantees at `ε = 2^{-p}`. The entrywise input precision
`2^{-800(n+p+1)}` assumed here is the package's reading of the manuscript's "It suffices to supply
$\poly(n+p)$ fractional bits" (tex:861). Under the manuscript's promise itself (each real and imaginary
coordinate of `U_in - U` within `τ/(2N)`, `τ = Prm.tauMs n p`, Section E.6.3), for the same inputs of
`Prm.inExp n p` fractional bits, the same clauses are `Refined.RS.thm_main_elementary_coord_tau`.
-/
theorem thm_main_elementary (n p : ℕ) :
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
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, hlk0, hlk, hg, hq, hlk30, -, hg3, hq3, hmem3,
    hsel, hresp, hlook, hU⟩ := refined_wire_sharp_channel_addr n p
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

end RS

end Refined

end LinearQuerySynthesis
