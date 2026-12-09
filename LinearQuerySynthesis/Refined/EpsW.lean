/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.EnvW

/-!
# The refined route at error `2^{-p}`

The block error of `refined_wire_final` is `2^{-(p+1)}/8 + C 2^{-r}` with
`C = 32 L_26 + 4096 J + 424 d₀ + 384 e_* J`. With `L_26 + 8 ≤ 2^85`, `J, e_* ≤ U` and `d₀ < 256`,
`C ≤ 2^91 U²` for `U = 16384 (n + p + 1)`, so the coefficient precision
`r ≥ p + 93 + 2 ⌈log₂ U⌉` gives error at most `2^{-p}` (`err_le_eps`).

**`refined_wire_eps`**: for every `n`, `p` and every such `r`, one elementary quantum circuit with at
most `4680 n + 106` queries of `OW.oracleBitWire`, at most `2^31 (U + r)^5` gates and at most
`2^13 (U + r)^5` qubits, whose block is within `2^{-p}` of `U` for every input within
`2^{-800(n+p+1)}` of a unitary `U`, together with the Boolean circuit that computes the same oracle at
every address and its gate count; the bound also holds when every query is answered by running
that Boolean circuit.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section Eps

variable (n p r : ℕ)

/-- **The coefficient precision for error `2^{-p}`.** -/
theorem err_le_eps (hr : p + 93 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ r) :
    (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
        Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ≤ (1 / 2 : ℝ) ^ p := by
  obtain ⟨U, hUdef⟩ : ∃ U : ℕ, U = 16384 * (n + p + 1) := ⟨_, rfl⟩
  have hUe : GateX.U n p = U := hUdef ▸ rfl
  rw [← hUdef] at hr
  have hJn : Prm.J n ≤ U := by rw [← hUe]; exact (GateX.env n p).2.2.2.1
  have hen : estar (Prm.L n p) ≤ U := by
    rw [← hUe]; exact (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdn : Prm.d₀ n ≤ 255 := Nat.lt_succ_iff.1 (Prm.ok n p).hd0'
  have hU1n : 1 ≤ U := by omega
  -- the powers of two
  have hpow : 2 ^ (p + 93) * U ^ 2 ≤ 2 ^ r := by
    have h1 : U ≤ 2 ^ Nat.clog 2 U := Nat.le_pow_clog (by norm_num) U
    calc 2 ^ (p + 93) * U ^ 2 ≤ 2 ^ (p + 93) * (2 ^ Nat.clog 2 U) ^ 2 := by gcongr
      _ = 2 ^ (p + 93 + 2 * Nat.clog 2 U) := by ring
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hpowR : (2 : ℝ) ^ p * 2 ^ 93 * (U : ℝ) ^ 2 ≤ 2 ^ r := by
    have := hpow
    rw [pow_add] at this
    exact_mod_cast this
  -- the constant
  have hL := ampLip_26_le
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  have hJ : (Prm.J n : ℝ) ≤ U := by exact_mod_cast hJn
  have he : (estar (Prm.L n p) : ℝ) ≤ U := by exact_mod_cast hen
  have hd : (Prm.d₀ n : ℝ) ≤ 255 := by exact_mod_cast hdn
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU1n
  have hJ0 : (0 : ℝ) ≤ Prm.J n := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ estar (Prm.L n p) := Nat.cast_nonneg _
  have hC : 32 * ampLip 26 + 4096 * (Prm.J n : ℝ) + 424 * Prm.d₀ n +
      384 * Prm.J n * estar (Prm.L n p) ≤ 2 ^ 91 * (U : ℝ) ^ 2 := by
    have hU0 : (0 : ℝ) ≤ U := by linarith
    have hJe : (Prm.J n : ℝ) * estar (Prm.L n p) ≤ (U : ℝ) * U := mul_le_mul hJ he he0 hU0
    have hUU : (U : ℝ) ≤ (U : ℝ) ^ 2 := le_self_pow₀ hU1 (by norm_num)
    have h1 : (1 : ℝ) ≤ (U : ℝ) ^ 2 := one_le_pow₀ hU1
    have e1 : 384 * (Prm.J n : ℝ) * estar (Prm.L n p) ≤ 384 * (U : ℝ) ^ 2 := by
      have : (U : ℝ) * U = (U : ℝ) ^ 2 := by ring
      rw [mul_assoc]
      linarith
    have e2 : 4096 * (Prm.J n : ℝ) ≤ 4096 * (U : ℝ) ^ 2 := by linarith
    have e3 : 424 * (Prm.d₀ n : ℝ) ≤ 108120 * (U : ℝ) ^ 2 := by linarith
    have e4 : 32 * ampLip 26 ≤ 2 ^ 90 * (U : ℝ) ^ 2 := by
      have : (2 : ℝ) ^ 90 ≤ 2 ^ 90 * (U : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) h1
      have h85 : (32 : ℝ) * 2 ^ 85 = 2 ^ 90 := by norm_num
      linarith
    have e5 : (2 : ℝ) ^ 90 * (U : ℝ) ^ 2 + 112600 * (U : ℝ) ^ 2 ≤ 2 ^ 91 * (U : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (U : ℝ) ^ 2 := by positivity
      have : (2 : ℝ) ^ 91 = 2 ^ 90 + 2 ^ 90 := by norm_num
      rw [this, add_mul]
      have : (112600 : ℝ) ≤ 2 ^ 90 := by norm_num
      nlinarith
    linarith
  -- the error
  set x : ℝ := 1 / 2 ^ r with hx
  have hx0 : 0 ≤ x := by positivity
  have hxR : x * 2 ^ r = 1 := by rw [hx]; field_simp
  have hy : (1 / 2 : ℝ) ^ p * 2 ^ p = 1 := by rw [← mul_pow]; norm_num
  have hy0 : 0 < (1 / 2 : ℝ) ^ p := by positivity
  have hp0 : 0 < (2 : ℝ) ^ p := by positivity
  -- `x U² 2^93 ≤ (1/2)^p`
  have hw : x * (U : ℝ) ^ 2 * 2 ^ 93 ≤ (1 / 2 : ℝ) ^ p := by
    have h1 : x * ((2 : ℝ) ^ p * 2 ^ 93 * (U : ℝ) ^ 2) ≤ 1 := by
      calc x * ((2 : ℝ) ^ p * 2 ^ 93 * (U : ℝ) ^ 2) ≤ x * 2 ^ r :=
            mul_le_mul_of_nonneg_left hpowR hx0
        _ = 1 := hxR
    have h2 : (x * (U : ℝ) ^ 2 * 2 ^ 93) * 2 ^ p ≤ (1 / 2 : ℝ) ^ p * 2 ^ p := by
      rw [hy]
      calc (x * (U : ℝ) ^ 2 * 2 ^ 93) * 2 ^ p = x * ((2 : ℝ) ^ p * 2 ^ 93 * (U : ℝ) ^ 2) := by
            ring
        _ ≤ 1 := h1
    exact le_of_mul_le_mul_right h2 hp0
  have hsplit : (1 / 2 : ℝ) ^ (p + 1) / 8 = (1 / 2 : ℝ) ^ p / 16 := by
    rw [pow_succ]; ring
  rw [hsplit]
  have hCx : (32 * ampLip 26 + 4096 * (Prm.J n : ℝ)) * x + (53 * (Prm.d₀ n * (8 * x)) +
      Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * x))))) ≤ 2 ^ 91 * (U : ℝ) ^ 2 * x := by
    have : (32 * ampLip 26 + 4096 * (Prm.J n : ℝ)) * x + (53 * (Prm.d₀ n * (8 * x)) +
        Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * x))))) =
        (32 * ampLip 26 + 4096 * (Prm.J n : ℝ) + 424 * Prm.d₀ n +
          384 * Prm.J n * estar (Prm.L n p)) * x := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hC hx0
  have hfin : 2 ^ 91 * (U : ℝ) ^ 2 * x ≤ (1 / 2 : ℝ) ^ p / 4 := by
    have : 2 ^ 91 * (U : ℝ) ^ 2 * x = (x * (U : ℝ) ^ 2 * 2 ^ 93) / 4 := by ring
    rw [this]
    linarith
  linarith

/-- **The refined route at error `2^{-p}`, with one Boolean oracle.** For every `n`, `p` and every
coefficient precision `r ≥ p + 93 + 2 ⌈log₂(16384 (n + p + 1))⌉` there is one elementary quantum
circuit with `26 J + 106 ≤ 4680 n + 106` queries, at most `2^31 V⁵` gates and at most `2^13 V⁵`
qubits, `V = 16384 (n + p + 1) + r`, such that for every input `U_in` within `2^{-800(n+p+1)}` of a
unitary `U`: the classical circuit `WireM.oracleCircW n p r U_in` computes `OW.oracleBitWire n p r
U_in` at every address, with the stated number of Boolean gates, and the block of the quantum
circuit is within `2^{-p}` of `U` when every query is answered by that oracle, or by running that
circuit. -/
theorem refined_wire_eps (hr : p + 93 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ r) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p r) A)))
      (sel : (Fin (OW.KM n p r) → ZMod 2) × (St A × St W) → Fin (OW.width n p r) → ZMod 2)
      (inp : Fin (2 ^ n) → St W),
      EOps.looks os = 26 * Prm.J n + 106 ∧ EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.gates os ≤ 2 ^ 31 * (16384 * (n + p + 1) + r) ^ 5 ∧
      Fintype.card (CW W (OW.KM n p r) A) ≤ 2 ^ 13 * (16384 * (n + p + 1) + r) ^ 5 ∧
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
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, hlk, hg, hq, hinp, hU⟩ :=
    refined_wire_final_poly n p r
  have he := err_le_eps n p r hr
  have hJ := Prm.J_le n
  refine ⟨W, A, iW, jW, iA, jA, os, sel, inp, hlk, by rw [hlk]; omega, hg, hq, hinp,
    fun U Uin hU' => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hU U Uin hU'
  exact ⟨h1, h2, h3.trans he, h4.trans he⟩

end Eps

end RS

end Refined

end LinearQuerySynthesis
