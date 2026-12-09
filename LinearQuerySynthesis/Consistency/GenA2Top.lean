import LinearQuerySynthesis.Consistency.GenA2ChainS
import LinearQuerySynthesis.Consistency.GenA2TopG

/-! # Theorem A.2, explicit chain: the clauses of `refined_wire_sharp_channel_addr` for the explicit circuit `osE` (`osE_clauses`) -/

/-!
* `levelE_chain` (`GenA2ChainS.lean`): the level specification at every level of the explicit chain;
* `compiled_of_spec` (`GenA2TopG.lean`, the package's proof of `refined_wire_compiled_ref_addr`) at the top
 level gives `osE_compiled`: query count, gate count, qubit count, clean codes and block error of
 `osE n p`;
* `clausesA2_of` (`GenA2TopG.lean`, the package's proof of `refined_wire_sharp_channel_addr`) with the
 explicit order `eRE n p` gives every clause of `ClausesA2`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section TopE

variable (n p : ℕ)

/-- **The explicit circuit of Theorem A.2, compiled** (`refined_wire_compiled_ref_addr` at
`r = rCh n p` for `osE n p`): `26 J + 106` queries, at most `gatesWR` gates and `qubitsW` qubits,
the data on the wires `dWE n p` of the clean codes, and the clean block within the package's error of
`U` for every admissible oracle table. -/
theorem osE_compiled :
    EOps.looks (osE n p) = 26 * Prm.J n + 106 ∧ EOps.gates (osE n p) ≤ gatesWR n p (rCh n p) ∧
    Fintype.card (CW (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
      (OW.KM n p (rCh n p)) (AW n p)) ≤ qubitsW n p (rCh n p) ∧
    ∃ inp : Fin (2 ^ n) → St (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p))),
      Function.Injective inp ∧
      (∀ (a : Fin (2 ^ n)) (x : CW (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
          (OW.KM n p (rCh n p)) (AW n p)),
        (cleanSt (inp a) : St (CW (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p)))
          (OW.KM n p (rCh n p)) (AW n p))) x =
          if h : ∃ j, dWE n p j = x then natBits n a h.choose else 0) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(Matrix.of fun a a' => EOps.eval
            (qWord fun z => OW.oracleBitWire n p (rCh n p) Uin (selE n p z)) (osE n p)
            (cleanSt (inp a)) (cleanSt (inp a'))) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ rCh n p) +
            (53 * (Prm.d₀ n * (8 * (1 / 2 ^ rCh n p))) +
              Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ rCh n p)))))) := by
  have he : (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εU +
      (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.hKh n p)).εΦ =
        32 * (1 / 2 ^ rCh n p) := famXP_err n p (rCh n p)
  exact compiled_of_spec n p (rCh n p) (ciE n p (Prm.J n) le_rfl) (dWE n p) (fun _ => rfl)
    ((levelE_chain n p (Prm.J n) le_rfl).mono (le_of_eq (by rw [he])) le_rfl le_rfl le_rfl le_rfl
      le_rfl)

/-- **The clauses of `refined_wire_sharp_channel_addr` for the explicit circuit, for EVERY order of the clean-test wires
of its three-call circuit** (the stronger form of `osE_clauses`). -/
theorem osE_clauses_all (eR : RIn (dWE n p) ≃ Fin (rk (dWE n p))) :
    ClausesA2 n p (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p))) (AW n p) (osE n p)
      (selE n p) (dWE n p) (awE n p) eR := by
  obtain ⟨hlk, hg, hq, inp, -, hcode, hU⟩ := osE_compiled n p
  have hsel := selA_wire (WP := WPE n p ⊕ QA (rCh n p) (Prm.L n p)) (rCh n p) (hwE n p (Prm.J n))
  have hresp := awA_ne_resp (WP := WPE n p ⊕ QA (rCh n p) (Prm.L n p)) (rCh n p)
    (hwE n p (Prm.J n))
  exact clausesA2_of n p eR hlk hg hq hcode hsel hresp
    (fun o ho => mem_ecompile_look _ _ o ho) hU

/--
 `osE n p`, its
address map `selE n p`, data wires `dWE n p`, address wires `awE n p` and the explicit order
`eRE n p` of the clean-test wires of its three-call circuit (`refined_wire_sharp_channel_addr`
with these explicit witnesses).
-/
theorem osE_clauses :
    ClausesA2 n p (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p))) (AW n p) (osE n p)
      (selE n p) (dWE n p) (awE n p) (eRE n p) :=
  osE_clauses_all n p (eRE n p)

end TopE

end GenA2

end RS

end Refined

end LinearQuerySynthesis
