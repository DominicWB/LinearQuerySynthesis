/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.GateOracle
import LinearQuerySynthesis.FbCirc.ColBit

/-!
# Equal-register synthesis with its oracle as one Boolean circuit

The quantum circuits of `oracle_synthesis_bitX` and `oracle_synthesis_bit_cleanX` query the oracle
bit `Prm.oracleBitX U_in`; `Prm.oracle_bit_circuit_all` computes that bit on every address by one
generated Boolean circuit. This file puts the two together.

* `Prm.bitCirc U_in`: the Boolean circuit (`wcirc` of `Prm.oprog4` at word size `W₄`);
  `Prm.bitIn a`: its input wires for the address `a` (wire `u W₄` carries the address bit `a_u`, the
  other wires of the input word `u` carry `0`, `Prm.inBits_inOf_W`); `Prm.bitOut U_in`: its output
  wire, the low wire of the output word.
* `Prm.bitCirc_spec`: the circuit is well formed, has at most `2^{35} N⁴ T^{13}` gates
  (`N = 2^n`, `T = 2000 (n + p + 1)`), costs at most `2^{41} N⁴ T^{14}` bit operations to write,
  and its output wire is `oracleBitX U_in a` on every address `a`.
* **`oracle_synthesis_circuit`** (clean workspace and joint channel) and
  **`oracle_synthesis_circuit_disc`** (discarded workspace): Equal-register synthesis with every query answered
  by running that Boolean circuit: at most `3(4680 n + 106)` (resp. `4680 n + 106`) queries, the
  register width of the equal-register construction, and error `2^{-p}`, for every unitary `U` and every supplied matrix
  `U_in` within `2^{-800(n+p+1)}` of it entrywise.

The counted generator of the gate list is `Gen.compileC` (`Gen.compileC_spec`, reads and writes free); elementary gates
for the fixed unitaries of the quantum circuit are in `Elem/` under the hypothesis `Elem.RzSynth`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix SLC

namespace Prm

variable (n p : ℕ)

/-- **The Boolean circuit of one oracle bit**: the circuit of the program `oprog4` at word size
`W₄`, on `widthX` input words. -/
def bitCirc (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : List Gt :=
  wcirc (wJ4 n p) (widthX n p) (letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin))

/-- The input wires of the circuit for the address `a`: wire `u W₄` carries the address bit `a_u`,
the other wires of the input word `u` carry `0` (`inBits_inOf_W`). -/
def bitIn (a : Fin (widthX n p) → ZMod 2) : ℕ → ZMod 2 :=
  inBits (wJ4 n p) (widthX n p) (inOf n p a)

/-- The output wire of the circuit: the low wire of the output word. -/
def bitOut (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : ℕ :=
  (wout (wJ4 n p) (widthX n p) (letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin))
    (letsReg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin)
      (outPos4 n p (wJ4 n p) (eJ4 n p)))).headD 0

omit n p in
/-- A word holding a bit: its low wire is the bit. -/
theorem holds_low {w : ℕ → ZMod 2} {ws : List ℕ} {W : ℕ} {x : ZMod 2}
    (h : Holds w ws W (x.val : ℤ)) (hW : 1 ≤ W) : w (ws.headD 0) = x := by
  obtain ⟨hl, hv⟩ := h
  cases ws with
  | nil => simp at hl; omega
  | cons i is =>
    simp only [List.headD_cons]
    simp only [numW] at hv
    have hx := ZMod.val_lt x
    have h2 : (2 : ℤ) ≤ 2 ^ W := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
    have h3 : (x.val : ℤ) % 2 ^ W = x.val := Int.emod_eq_of_lt (by positivity) (by omega)
    rw [h3] at hv
    have hv' : (w i).val + 2 * numW w is = x.val := by exact_mod_cast hv
    have hwi := ZMod.val_lt (w i)
    apply ZMod.val_injective
    omega

/-- **The Boolean circuit of one oracle bit**: well formed, at most `2^{35} N⁴ T^{13}` gates, at most
`2^{41} N⁴ T^{14}` bit operations to write, and its output wire is the oracle bit on every
address. -/
theorem bitCirc_spec (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    WF (widthX n p * wJ4 n p) (bitCirc n p Uin) ∧
      (bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Tb n p ^ 13 ∧
      SelC.writeCost (bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Tb n p ^ 14 ∧
      ∀ a : Fin (widthX n p) → ZMod 2,
        run (bitIn n p a) (widthX n p * wJ4 n p) (bitCirc n p Uin) (bitOut n p Uin) =
          oracleBitX n p Uin a := by
  obtain ⟨h1, h2, h3⟩ := oracle_bit_circuit_all n p Uin U hU
  refine ⟨h1, h3, oracle_bit_write n p Uin U hU, fun a => ?_⟩
  exact holds_low (h2 a).2 (by unfold wJ4; omega)

/-- The oracle as the function computed by its Boolean circuit. -/
theorem oracleBitX_eq_run (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    (fun a => run (bitIn n p a) (widthX n p * wJ4 n p) (bitCirc n p Uin) (bitOut n p Uin)) =
      oracleBitX n p Uin :=
  funext (bitCirc_spec n p Uin U hU).2.2.2

end Prm

/-- **Equal-register synthesis with its oracle as one Boolean circuit, clean workspace.** One quantum circuit `C`
with at most `3(4680 n + 106)` queries and the equal-register width such that, for every
unitary `U` and every supplied matrix `U_in` within `2^{-800(n+p+1)}` of it entrywise:

* the classical oracle is the generated Boolean circuit `Prm.bitCirc U_in`: well formed, at most
  `2^{35} N⁴ T^{13}` gates (`N = 2^n`, `T = 2000 (n + p + 1)`), at most `2^{41} N⁴ T^{14}` bit
  operations to write, and its output wire is `Prm.oracleBitX U_in a` on every address `a`;
* with every query answered by running that circuit, `C` maps `ψ ⊗ |w₀⟩` to `(U ψ) ⊗ |w₀⟩` within
  `2^{-p}` in operator norm, and its joint channel is within diamond norm `2^{-p}` of
  `ρ ↦ (U ρ U†) ⊗ |w₀⟩⟨w₀|`. -/
theorem oracle_synthesis_circuit (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          SelC.writeCost (Prm.bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 14 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖(C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval fun a => run (Prm.bitIn n p a)
                (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
                (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bit_cleanX n p
  refine ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU => ?_⟩
  rw [Prm.oracleBitX_eq_run n p Uin U hU]
  exact ⟨Prm.bitCirc_spec n p Uin U hU, hC U Uin hU⟩

/-- **Equal-register synthesis with its oracle as one Boolean circuit, discarded workspace.** One quantum circuit
with at most `4680 n + 106` queries such that, with every query answered by running the Boolean
circuit `Prm.bitCirc U_in` (which computes `Prm.oracleBitX U_in` on every address, with at most
`2^{35} N⁴ T^{13}` gates), its channel on the data register is within diamond norm `2^{-p}` of
`ρ ↦ U ρ U†`, for every unitary `U` and every supplied matrix within `2^{-800(n+p+1)}` of it. -/
theorem oracle_synthesis_circuit_disc (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bitX n p
  refine ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU => ?_⟩
  rw [Prm.oracleBitX_eq_run n p Uin U hU]
  obtain ⟨h1, h2, -, h4⟩ := Prm.bitCirc_spec n p Uin U hU
  exact ⟨⟨h1, h2, h4⟩, hC U Uin hU⟩

end LinearQuerySynthesis
