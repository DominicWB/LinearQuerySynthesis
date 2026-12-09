import LinearQuerySynthesis.Consistency.UniformDBridge

/-!
# One compiler for fixed-accuracy writing and one-address evaluation

`Refined.RS.GenA2.thm_main_gen_D_fixed_p_joint` states, for one classical compiler `P_C`, the
fixed-accuracy writing bound of `thm_main_gen_D_fixed_p_tolW` together with the one-address
evaluation bound of `thm_main_gen_D_eval_fixed_p`, under the operator-norm promise `AddrP.AdmW`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option autoImplicit false

namespace LinearQuerySynthesis.Refined.RS.GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Exec CoefA RandomSubcubic Elem.GenQ Gen

/-- **Fixed-accuracy writing and one-address evaluation by one compiler**: there is one classical
program `P_C` such that for every fixed `p : ℕ` there are constants `Cgen_p`, `Ksz_p` and `C_p`
such that for every `n : ℕ` and every input `Uin` satisfying the operator-norm promise
`AddrP.AdmW n p Uin`, with `D = WireD.oracleCircD n p (rCh n p) Uin ...`: `P_C` writes the
serialized gate list of `D` within `Cgen_p * ((2 ^ n) ^ 3 * (n + 1) ^ 4)` indexed bit operations
(`IBC.Writes`), `D` has at most `Ksz_p * ((2 ^ n) ^ 3 * (n + 1) ^ 2)` gates, and for every address
`a`, evaluating at `a` the bit list output by `P_C` gives `BitEval.evalA2 D a`, which returns the
oracle bit `Bin.OWA.oracleBitWireA n p (rCh n p) Uin a` at cost at most
`C_p * (2 ^ n) ^ 3 * (n + 1) ^ 3`. -/
theorem thm_main_gen_D_fixed_p_joint :
    ∃ P_C : IBC.Prog, ∀ p : ℕ, ∃ Cgen_p Ksz_p C_p : ℕ, ∀ (n : ℕ)
      (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      AddrP.AdmW n p Uin →
      let D := WireD.oracleCircD n p (rCh n p) Uin
        (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
      IBC.Writes P_C (IBC.inU n p Uin)
          (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
          (Cgen_p * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) ∧
        D.gates.length ≤ Ksz_p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
        ∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
            D.gates.length (List.ofFn a) (P_C.run (IBC.St.init (IBC.inU n p Uin))).val.out =
              BitEval.evalA2 D a ∧
          (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
          (BitEval.evalA2 D a).cost ≤ C_p * (2 ^ n) ^ 3 * (n + 1) ^ 3 := by
  obtain ⟨_, P_C, _, _, hT⟩ := thm_main_gen_D_fixed_p_tolW
  obtain ⟨_, hE⟩ := thm_main_gen_D_eval_fixed_p
  refine ⟨P_C, fun p => ?_⟩
  obtain ⟨Cgen_p, Ksz_p, _, hTp⟩ := hT p
  obtain ⟨C_p, hEp⟩ := hE p
  refine ⟨Cgen_p, Ksz_p, C_p, fun n Uin hA => ?_⟩
  have hEn := hEp n Uin hA
  obtain ⟨U, hOp⟩ := hA
  obtain ⟨o, -, -, W, A, iW, jW, iA, jA, os, sel, dW, aw, eR, ν,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hU⟩ := hTp n
  obtain ⟨hW, hbits, hev, -, hlen, -⟩ := hU U Uin hOp
  exact ⟨hW, hlen, fun a => ⟨hbits a, (hev a).1, (hEn a).2.2⟩⟩

end LinearQuerySynthesis.Refined.RS.GenA2
