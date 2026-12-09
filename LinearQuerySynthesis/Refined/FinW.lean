/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.CmpW
import LinearQuerySynthesis.Refined.WireFull

/-!
# The refined route: one Boolean oracle for the classical circuit and the quantum circuit

**`refined_wire_final`**: for all `n`, `p` and `r` there are an elementary quantum circuit `os`, an
address map `sel` into the wire addresses of `OW.oracleBitWire` and injective data inputs `inp` such
that

* `os` has `26 J + 106` queries, at most `gatesW n p r` elementary gates and at most
  `qubitsW n p r` qubits (all of its wires, which are present throughout);
* for every unitary `U` and every input `U_in` within `2^{-800(n+p+1)}` of `U` entrywise,
  - the classical Boolean circuit `WireM.oracleCircW n p r U_in` computes
    `OW.oracleBitWire n p r U_in` on every address: every mask, every depth and kind, and the
    disabled and out-of-range addresses;
  - it has at most `13297664 U² N³ + 4096 U⁶ N² + 2^28 V⁶ + 17181966336 V⁷ N² +
    17181966336 V¹³ N² + 8224 V⁴ N² + 13` Boolean gates, with `N = 2^n`, `U = 16384 (n + p + 1)`
    and `V = U + r`;
  - when every query of `os` is answered by `OW.oracleBitWire n p r U_in` at the address `sel`,
    the block of `os` between the clean data inputs is within
    `2^{-(p+1)}/8 + (32 L_{26} + 4096 J) 2^{-r} + (53 d₀ + 48 e_* J)·8·2^{-r}` of `U`;
  - the same bound holds when every query is answered by running `WireM.oracleCircW n p r U_in`
    on the address `sel`.

The counts `gatesW` and `qubitsW` are explicit: the gates and wires of the terminal, `J` times those
of one stage, and per query the address computation of `Elem.ecompile` (`Refined/CmpW.lean`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem Bin

/-- **The refined route with one Boolean oracle.** The elementary quantum circuit of Appendix H.4
and the classical Boolean circuit `WireM.oracleCircW` refer to the same oracle
`OW.oracleBitWire`: the quantum circuit has `26 J + 106` queries, at most `gatesW n p r` gates and
at most `qubitsW n p r` qubits, and for every input `U_in` within `2^{-800(n+p+1)}` of a unitary
`U` the classical circuit computes `OW.oracleBitWire n p r U_in` on every address with the stated
number of Boolean gates, and the quantum circuit, with its queries answered by that oracle (or by
running the classical circuit), is within
`2^{-(p+1)}/8 + (32 L_{26} + 4096 J) 2^{-r} + (53 d₀ + 48 e_* J)·8·2^{-r}` of `U`. -/
theorem refined_wire_final (n p r : ℕ) :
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
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, -, hlk, hg, hq, hinp, -, hU⟩ :=
    refined_wire_compiled n p r
  refine ⟨W, A, iW, jW, iA, jA, os, sel, inp, hlk, hg, hq, hinp, fun U Uin hU' => ?_⟩
  have hA : AddrP.Adm n p Uin := ⟨U, hU'⟩
  have hbit : ∀ a, (WireM.oracleCircW n p r Uin).eval a = OW.oracleBitWire n p r Uin a :=
    fun a => WireM.oracleCircW_bit a hA
  have e : (fun z => (WireM.oracleCircW n p r Uin).eval (sel z)) =
      fun z => OW.oracleBitWire n p r Uin (sel z) := funext fun z => hbit (sel z)
  refine ⟨hbit, WireM.oracleCircW_gates_le hA, hU U Uin hU', ?_⟩
  rw [e]
  exact hU U Uin hU'

end RS

end Refined

end LinearQuerySynthesis
