import LinearQuerySynthesis.Consistency.UniformQGen.W3i.U7Asm
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.Core26
import LinearQuerySynthesis.Consistency.UniformQGen.D3.U8
import LinearQuerySynthesis.Consistency.UniformQGen.TW1.NumsTwin
import LinearQuerySynthesis.Consistency.UniformQGen.TW1.EusTwin
import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Trm
import LinearQuerySynthesis.Consistency.UniformQGen.TW17.Final
import LinearQuerySynthesis.Consistency.UniformQGen.TW3.Check5
import LinearQuerySynthesis.Consistency.UniformQGen.TW4.AmpTwin
import LinearQuerySynthesis.Consistency.UniformQGen.TW4.ChTwin
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.PermTwin
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcTwin
import LinearQuerySynthesis.Consistency.UniformQGen.TW6.AbTwin
import LinearQuerySynthesis.Consistency.UniformQGen.TW7.CfTwin
import LinearQuerySynthesis.Consistency.UniformQGen.TW18.PrefTwin
import LinearQuerySynthesis.Consistency.UniformQGen.TW8.Amp3Final

/-!
# Complete uniform quantum circuit generation for Theorem A.1 and its weaker corollary

Assembles all 16 component twin rows into `TwinRows`, instantiates `oE_twin_pf` and
`genA2_machine_u5_pf`, and closes both uniform polynomial-time generation endpoints:

* `refined_wire_gen_pf : UniformQGen GoodA2` (Theorem A.1 uniform quantum circuit generator)
* `goodA2_goodA1_pf : ∀ n p o, GoodA2 n p o → GoodA1 n p o`
* `thm_main_gen_pf : UniformQGen GoodA1` (`GoodA1` uniform quantum circuit generator)

Every endpoint depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ

/-- All 16 component rows of `TwinRows`, each proved unconditionally with standard axioms. -/
theorem twinRows_pf : TwinRows where
  nums := nums_twin
  eus := eus_twin
  trm := trm_twin
  core5 := core5_twin
  core2 := core2_twin_of_s core5_twin_s
  core6 := core6_twin_of_core2 (core2_twin_of_s core5_twin_s)
  unIn := unIn_twin
  unOut := unOut_twin
  amp := amp_twin
  ch := ch_twin
  perm := perm_twin
  ab := ab_twin
  cf := cf_twin
  pref := pref_twin
  ec := ec_twin
  amp3 := amp3_twin

/-- Unconditional list-program twin for the serialized output code of `oE n p`. -/
theorem oE_twin_final : LPTwin (fun n p => (oE n p).code) :=
  oE_twin_pf twinRows_pf

/-- Unconditional machine-level uniform polynomial-time writer for `genA2 cmD1`. -/
theorem genA2_machine_final : ∃ (P : IBC.Prog) (C k : ℕ), ∀ n p : ℕ,
    IBC.Writes P (IBC.Input.ofLists [(n : ℤ), (p : ℤ)] [])
      (IBC.serN (wQ n p) (genA2 cmD1 n p).val.code)
      (C * (n + p + 1) ^ k) :=
  genA2_machine_u5_pf twinRows_pf

/-- **Theorem A.1 uniform polynomial-time circuit generation (`refined_wire_gen_pf`)**. -/
theorem refined_wire_gen_pf : UniformQGen GoodA2 := by
  obtain ⟨P, C, k, hP⟩ := genA2_machine_final
  exact ⟨P, C, k, fun n p => ⟨(genA2 cmD1 n p).val, genA2_val cmD1 n p, genA2_code_lt cmD1 n p, hP n p⟩⟩

/-- **`GoodA1` uniform polynomial-time circuit generation (`thm_main_gen_pf`)**. -/
theorem thm_main_gen_pf : UniformQGen GoodA1 :=
  refined_wire_gen_pf.mono goodA2_goodA1_pf

end GenA2

end RS

end Refined

end LinearQuerySynthesis

