/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.ParamCost
import LinearQuerySynthesis.Gen.CostFinal

/-!
# Counted generation: the whole compiler

The counted compiler `compileC n p U_in` of the Boolean circuit of one oracle bit, from `n`, `p` and the supplied
matrix `U_in` alone. It

1. computes the data of the program (`PrmC.pdC`): the schedule, the prime `P`, the word sizes `W₄`, `E₁`, the
   offsets and lengths of the blocks, the numbers and tables of every level (the frequency, power and inverse
   tables mod `P`, the phase roots and their numerators), the shared power, phase and root tables, and the data of
   the decoder, the output, the terminal and the final blocks;
2. runs the generator from that data and the matrix (`GenD.genD`), which emits the let-program `oprog4`;
3. compiles the let-program to a word program (`letsCompC`);
4. emits the Boolean circuit of the word program and reads off the output wire, the low wire of the word of the
   output register (`wcircRC`).

Every arithmetic operation on numbers is charged by the bit-size model of `Exec.Cnt`; reading the data, the tables,
and the input, as well as the `tab.getD i (inWords W i)` fallback (`SLWord.lean:764`) and list traversal during compilation (`CompileAll.lean:51`), is free.

* **`compileC_val`**: `(compileC n p U_in).val = (bitCirc n p U_in, bitOut n p U_in)`.
* **`compileC_cost`**: `(compileC n p U_in).cost = (PrmC.pdC n p).cost + (bitCircC n p U_in).cost`.
* **`compileC_cost_le`**: for `U_in` within `2^{-800(n+p+1)}` of a unitary, at most `2^101 N⁴ T²³` bit operations
  (`N = 2^n`, `T = Tb n p = 2000 (n + p + 1)`).
* **`compileC_spec`**: for such `U_in`, the compiler costs at most `2^101 N⁴ T²³` bit operations and returns a
  well-formed circuit of at most `2^35 N⁴ T^13` gates and a wire on which the circuit computes the oracle bit
  `oracleBitX U_in a` on every address `a`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC Prm

/-! ### The circuit and the words of the registers -/

/-- **`wcircC` with the words of the registers**: the circuit of a word program and the wires of the word of each
register. -/
def wcircRC (W nIn : ℕ) (prog : List WIns) : Cnt (List Gt × (ℕ → List ℕ)) := do
  let pW ← pow2C W
  let kIn ← mulN nIn W
  let z1 ← addN kIn 1
  let k0 ← addN kIn 2
  let tab ← inTabC W nIn
  let c ← compWC W kIn z1 pW k0 (fun i => tab.getD i (inWords W i)) nIn prog
  pure (Gt.const 0 :: Gt.const 1 :: c.1, c.2)

theorem wcircRC_val (W nIn : ℕ) (prog : List WIns) :
    (wcircRC W nIn prog).val = (wcirc W nIn prog, wout W nIn prog) := by
  simp only [wcircRC, val_bind, pow2C_val, mulN_val, addN_val, inTabC_val, val_pure]
  rw [inTab_get, compWC_val]
  rfl

theorem wcircRC_cost (W nIn : ℕ) (prog : List WIns) : (wcircRC W nIn prog).cost = (wcircC W nIn prog).cost := by
  simp only [wcircRC, wcircC, cost_bind, cost_pure]

/-! ### The compiler -/

variable (n p : ℕ)

/-- **The counted compiler of the Boolean circuit of one oracle bit**: the data of the program, the generator, the
compilation to a word program, the circuit and its output wire. -/
def compileC (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : Cnt (List Gt × ℕ) := do
  let d ← PrmC.pdC n p
  let es ← GenD.genD d (topV n p Uin)
  let r ← letsCompC es id d.nX d.nX
  let g ← wcircRC d.W d.nX r.1
  pure (g.1, (g.2 (r.2.1 d.o4)).headD 0)

theorem pd_nX : (GenD.pd n p).nX = widthX n p := rfl

theorem pd_W : (GenD.pd n p).W = wJ4 n p := rfl

theorem pd_o4 : (GenD.pd n p).o4 = outPos4 n p (wJ4 n p) (eJ4 n p) := rfl

/-- **The compiler returns the circuit and its output wire.** -/
theorem compileC_val (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    (compileC n p Uin).val = (bitCirc n p Uin, bitOut n p Uin) := by
  simp only [compileC, val_bind, val_pure, PrmC.pdC_val, GenD.genD_eq, AsmT.oprog4C_val, pd_nX, pd_W, pd_o4]
  obtain ⟨h1, h2⟩ := letsCompC_val (oprog4 n p (wJ4 n p) (eJ4 n p) Uin) id (widthX n p) (widthX n p)
  rw [h1, h2, wcircRC_val]
  rfl

/-- **The cost of the compiler**: the cost of the data and the cost of `bitCircC`. -/
theorem compileC_cost (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    (compileC n p Uin).cost = (PrmC.pdC n p).cost + (bitCircC n p Uin).cost := by
  simp only [compileC, bitCircC, letsProgC, cost_bind, cost_pure, val_bind, val_pure, PrmC.pdC_val, GenD.genD_eq,
    pd_nX, pd_W, wcircRC_cost]
  omega

/-- **The cost of the compiler is `O(N⁴ T²³)`**: for an input within `2^{-800(n+p+1)}` of a unitary, at most
`2^101 N⁴ T²³` bit operations. -/
theorem compileC_cost_le (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤ (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    (compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Tb n p ^ 23) := by
  rw [compileC_cost]
  have h1 := PrmC.pdC_cost_le n p
  have h2 := bitCircC_cost_final n p Uin U hU
  have hT : 1 ≤ Tb n p := by have := Tb_ge n p; omega
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h3 : (2 ^ n) ^ 2 * Tb n p ^ 15 ≤ (2 ^ n) ^ 4 * Tb n p ^ 23 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hN (by norm_num)) (Nat.pow_le_pow_right hT (by norm_num))
  have h4 : 2 ^ 100 * ((2 ^ n) ^ 2 * Tb n p ^ 15) ≤ 2 ^ 100 * ((2 ^ n) ^ 4 * Tb n p ^ 23) :=
    Nat.mul_le_mul_left _ h3
  have h5 : 2 ^ 60 * ((2 ^ n) ^ 4 * Tb n p ^ 23) ≤ 2 ^ 100 * ((2 ^ n) ^ 4 * Tb n p ^ 23) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have e : 2 ^ 101 * ((2 ^ n) ^ 4 * Tb n p ^ 23) =
      2 ^ 100 * ((2 ^ n) ^ 4 * Tb n p ^ 23) + 2 ^ 100 * ((2 ^ n) ^ 4 * Tb n p ^ 23) := by ring
  omega

/-- **The counted compiler of the oracle circuit.** For every supplied matrix `U_in` within
`2^{-800(n+p+1)}` of a unitary entrywise, the counted compiler `compileC n p U_in`, from `n`, `p` and `U_in` alone,

* costs at most `2^101 N⁴ T²³` bit operations (`N = 2^n`, `T = 2000 (n + p + 1)`), every number and table of the
  program computed and charged;
* returns a well-formed Boolean circuit on `widthX · W₄` input wires with at most `2^35 N⁴ T^13` gates, and a
  wire;
* on every address `a`, running the circuit on the input `bitIn a` leaves the oracle bit `oracleBitX U_in a` on
  that wire. -/
theorem compileC_spec (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤ (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    (compileC n p Uin).cost ≤ 2 ^ 101 * ((2 ^ n) ^ 4 * Tb n p ^ 23) ∧
      WF (widthX n p * wJ4 n p) (compileC n p Uin).val.1 ∧
      (compileC n p Uin).val.1.length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Tb n p ^ 13 ∧
      ∀ a : Fin (widthX n p) → ZMod 2,
        run (bitIn n p a) (widthX n p * wJ4 n p) (compileC n p Uin).val.1 (compileC n p Uin).val.2 =
          oracleBitX n p Uin a := by
  obtain ⟨h1, h2, -, h4⟩ := bitCirc_spec n p Uin U hU
  rw [compileC_val]
  exact ⟨compileC_cost_le n p Uin U hU, h1, h2, h4⟩

end Gen

end LinearQuerySynthesis
