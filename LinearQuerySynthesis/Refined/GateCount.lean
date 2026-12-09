/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.StageBd

set_option autoImplicit false

/-!
# The Boolean gate count of the refined oracle circuit

The circuit `AddrM.oracleCircR n p U_in` of `refined_oracle_circuit` (the same circuit whose
output equals the refined oracle bit at every address) is counted gate by gate:

* `GateX.gates_le_U`: at most `13297664 W_h² N³ + 2^36 U^13 N²` gates, with `N = 2^n`,
  `U = 16384 (n + p + 1)` and `W_h` the word length of the first stage;
* **`GateX.oracleCircR_gates_le`**: at most `2^51 (n+p+1)² N³ + 2^218 (n+p+1)^13 N²` gates;
* **`GateX.oracleCircR_gates_fixed`**: for each fixed accuracy `p` there is a constant `C` with at
  most `C N³ (n+1)²` gates for every `n`: the fixed-accuracy Boolean gate count `O(N³ n²)` of
  Eq. (A.9) and Appendix H.5, for this circuit.

The `N²` term carries the factor `(n+p+1)^13`, so this count does not give the arbitrary-accuracy
entry `O(N² [N + log(1/ε)] log²(N/ε))` of Eq. (A.9): the word lengths of the column and erasure
stages grow quadratically in `p`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GateX

open Bin AddrP

/-- `(n + 1)^k ≤ k! 2^k 2^n`. -/
theorem pow_le_two_pow (k n : ℕ) : (n + 1) ^ k ≤ (k.factorial * 2 ^ k) * 2 ^ n :=
  calc (n + 1) ^ k = (n + k + 1 - k) ^ k := by rw [show n + k + 1 - k = n + 1 by omega]
    _ ≤ (n + k).descFactorial k := Nat.pow_sub_le_descFactorial _ _
    _ = k.factorial * (n + k).choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ k.factorial * 2 ^ (n + k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = (k.factorial * 2 ^ k) * 2 ^ n := by rw [pow_add]; ring

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-- The gate count in terms of `W_h` and the envelope `U`. -/
theorem gates_le_U (hA : Adm n p Uin) :
    (AddrM.oracleCircR n p Uin).gates.length ≤
      13297664 * (PrmB.Wh n p ^ 2 * (2 ^ n) ^ 3) + 2 ^ 36 * (U n p ^ 13 * (2 ^ n * 2 ^ n)) := by
  have h0 := AddrM.oracleCircR_gates hA
  have hS1 := S1_le n p (Mtop n p Uin)
  have hST := ST_le n p
  have hSC := SC_le n p
  have hSR := SR_le n p
  have hWT := WT_le n p
  have hWC := WC_le n p
  have hWR := WR_le n p
  have hWh : PrmB.Wh n p ≤ U n p := by have := Wh_le n p; unfold U; omega
  have hU := U_big n p
  have hU1 : 1 ≤ U n p := by omega
  have hX2 : 1 ≤ U n p ^ 13 * (2 ^ n * 2 ^ n) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hw : PrmB.Wh n p ^ 2 * U n p ^ 7 ≤ U n p ^ 13 :=
    calc PrmB.Wh n p ^ 2 * U n p ^ 7 ≤ U n p ^ 2 * U n p ^ 7 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hWh 2)
      _ = U n p ^ 9 := by ring
      _ ≤ U n p ^ 13 := Nat.pow_le_pow_right hU1 (by norm_num)
  have a1 : 32 * PrmB.Wh n p ^ 2 * XC.xletsSize (prog n p (Mtop n p Uin)) ≤
      13297664 * (PrmB.Wh n p ^ 2 * (2 ^ n) ^ 3) + 16384 * (U n p ^ 13 * (2 ^ n * 2 ^ n)) :=
    calc 32 * PrmB.Wh n p ^ 2 * XC.xletsSize (prog n p (Mtop n p Uin))
        ≤ 32 * PrmB.Wh n p ^ 2 * (415552 * (2 ^ n) ^ 3 + 512 * (U n p ^ 7 * (2 ^ n * 2 ^ n))) :=
          Nat.mul_le_mul_left _ hS1
      _ = 13297664 * (PrmB.Wh n p ^ 2 * (2 ^ n) ^ 3) +
            16384 * (PrmB.Wh n p ^ 2 * U n p ^ 7 * (2 ^ n * 2 ^ n)) := by ring
      _ ≤ 13297664 * (PrmB.Wh n p ^ 2 * (2 ^ n) ^ 3) + 16384 * (U n p ^ 13 * (2 ^ n * 2 ^ n)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hw)) _
  have a2 : 32 * AddrT.WT n p ^ 2 * XC.xletsSize (AddrT.progT n p) ≤
      268435456 * (U n p ^ 13 * (2 ^ n * 2 ^ n)) :=
    calc 32 * AddrT.WT n p ^ 2 * XC.xletsSize (AddrT.progT n p)
        ≤ 32 * (256 * (U n p * U n p)) ^ 2 * (128 * (U n p * U n p)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWT 2)) hST
      _ = 268435456 * U n p ^ 6 := by ring
      _ ≤ 268435456 * (U n p ^ 13 * (2 ^ n * 2 ^ n)) :=
          Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_right hU1 (by norm_num))
            (Nat.le_mul_of_pos_right _ (by positivity)))
  have a3 : 32 * AddrC.WC n p ^ 2 * XC.xletsSize (AddrC.progC n p) ≤
      17181966336 * (U n p ^ 13 * (2 ^ n * 2 ^ n)) :=
    calc 32 * AddrC.WC n p ^ 2 * XC.xletsSize (AddrC.progC n p)
        ≤ 32 * (256 * (U n p * U n p)) ^ 2 *
            (8193 * (U n p * (U n p * U n p * (2 ^ n * 2 ^ n)))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWC 2)) hSC
      _ = 17181966336 * (U n p ^ 7 * (2 ^ n * 2 ^ n)) := by ring
      _ ≤ 17181966336 * (U n p ^ 13 * (2 ^ n * 2 ^ n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hU1 (by norm_num)))
  have a4 : 32 * AddrR.WR n p ^ 2 * XC.xletsSize (AddrR.progR n p) ≤
      17181966336 * (U n p ^ 13 * (2 ^ n * 2 ^ n)) :=
    calc 32 * AddrR.WR n p ^ 2 * XC.xletsSize (AddrR.progR n p)
        ≤ 32 * (256 * (U n p * U n p)) ^ 2 * (8193 * (U n p * (U n p ^ 8 * (2 ^ n * 2 ^ n)))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWR 2)) hSR
      _ = 17181966336 * (U n p ^ 13 * (2 ^ n * 2 ^ n)) := by ring
  have e36 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
  omega

/-- **The Boolean gate count of the refined oracle circuit.** For every admissible input matrix,
the circuit `AddrM.oracleCircR n p U_in` of `refined_oracle_circuit` has at most
`2^51 (n+p+1)² N³ + 2^218 (n+p+1)^13 N²` gates, where `N = 2^n`. -/
theorem oracleCircR_gates_le (hA : Adm n p Uin) :
    (AddrM.oracleCircR n p Uin).gates.length ≤
      2 ^ 51 * ((n + p + 1) ^ 2 * (2 ^ n) ^ 3) + 2 ^ 218 * ((n + p + 1) ^ 13 * (2 ^ n) ^ 2) := by
  have h := gates_le_U hA
  have hWh : PrmB.Wh n p ^ 2 ≤ (11182 * (n + p + 1)) ^ 2 := Nat.pow_le_pow_left (Wh_le n p) 2
  have h1 : 13297664 * (PrmB.Wh n p ^ 2 * (2 ^ n) ^ 3) ≤
      2 ^ 51 * ((n + p + 1) ^ 2 * (2 ^ n) ^ 3) :=
    calc 13297664 * (PrmB.Wh n p ^ 2 * (2 ^ n) ^ 3)
        ≤ 13297664 * ((11182 * (n + p + 1)) ^ 2 * (2 ^ n) ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hWh)
      _ = 1662701662478336 * ((n + p + 1) ^ 2 * (2 ^ n) ^ 3) := by ring
      _ ≤ 2 ^ 51 * ((n + p + 1) ^ 2 * (2 ^ n) ^ 3) := Nat.mul_le_mul_right _ (by norm_num)
  have h2 : 2 ^ 36 * (U n p ^ 13 * (2 ^ n * 2 ^ n)) =
      2 ^ 218 * ((n + p + 1) ^ 13 * (2 ^ n) ^ 2) := by
    unfold U; ring
  omega

/-- The explicit gate bound `2^51 (n+p+1)² N³ + 2^218 (n+p+1)^13 N²`. -/
def gateB (n p : ℕ) : ℕ :=
  2 ^ 51 * ((n + p + 1) ^ 2 * (2 ^ n) ^ 3) + 2 ^ 218 * ((n + p + 1) ^ 13 * (2 ^ n) ^ 2)

/-- At fixed `p` the explicit gate bound is `O(N³ (n+1)²)`. -/
theorem gateB_fixed (p : ℕ) : ∃ C : ℕ, ∀ n : ℕ, gateB n p ≤ C * ((2 ^ n) ^ 3 * (n + 1) ^ 2) := by
  refine ⟨2 ^ 51 * (p + 1) ^ 2 + 2 ^ 218 * (p + 1) ^ 13 * (Nat.factorial 11 * 2 ^ 11),
    fun n => ?_⟩
  have hX : n + p + 1 ≤ (p + 1) * (n + 1) := by
    have : (p + 1) * (n + 1) = p * n + n + p + 1 := by ring
    omega
  have h1 : (n + p + 1) ^ 2 ≤ (p + 1) ^ 2 * (n + 1) ^ 2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hX 2
  have h2 : (n + p + 1) ^ 13 ≤ (p + 1) ^ 13 * (n + 1) ^ 13 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hX 13
  have hK := pow_le_two_pow 11 n
  have h3 : (n + 1) ^ 13 * (2 ^ n) ^ 2 ≤
      (Nat.factorial 11 * 2 ^ 11) * ((2 ^ n) ^ 3 * (n + 1) ^ 2) :=
    calc (n + 1) ^ 13 * (2 ^ n) ^ 2 = (n + 1) ^ 11 * ((n + 1) ^ 2 * (2 ^ n) ^ 2) := by ring
      _ ≤ ((Nat.factorial 11 * 2 ^ 11) * 2 ^ n) * ((n + 1) ^ 2 * (2 ^ n) ^ 2) :=
          Nat.mul_le_mul_right _ hK
      _ = (Nat.factorial 11 * 2 ^ 11) * ((2 ^ n) ^ 3 * (n + 1) ^ 2) := by ring
  unfold gateB
  calc 2 ^ 51 * ((n + p + 1) ^ 2 * (2 ^ n) ^ 3) + 2 ^ 218 * ((n + p + 1) ^ 13 * (2 ^ n) ^ 2)
      ≤ 2 ^ 51 * ((p + 1) ^ 2 * (n + 1) ^ 2 * (2 ^ n) ^ 3) +
          2 ^ 218 * ((p + 1) ^ 13 * ((n + 1) ^ 13 * (2 ^ n) ^ 2)) := by
        rw [show (p + 1) ^ 13 * ((n + 1) ^ 13 * (2 ^ n) ^ 2) =
          (p + 1) ^ 13 * (n + 1) ^ 13 * (2 ^ n) ^ 2 by ring]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2))
    _ ≤ 2 ^ 51 * ((p + 1) ^ 2 * (n + 1) ^ 2 * (2 ^ n) ^ 3) +
          2 ^ 218 * ((p + 1) ^ 13 * ((Nat.factorial 11 * 2 ^ 11) * ((2 ^ n) ^ 3 * (n + 1) ^ 2))) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)) _
    _ = (2 ^ 51 * (p + 1) ^ 2 + 2 ^ 218 * (p + 1) ^ 13 * (Nat.factorial 11 * 2 ^ 11)) *
          ((2 ^ n) ^ 3 * (n + 1) ^ 2) := by ring

/-- **Fixed accuracy: `O(N³ n²)` Boolean gates.** For each accuracy parameter `p` there is a
constant `C` such that for every `n` and every admissible input matrix the circuit
`AddrM.oracleCircR n p U_in` has at most `C N³ (n + 1)²` gates, `N = 2^n`. -/
theorem oracleCircR_gates_fixed (p : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      Adm n p Uin → (AddrM.oracleCircR n p Uin).gates.length ≤ C * ((2 ^ n) ^ 3 * (n + 1) ^ 2) := by
  obtain ⟨C, hC⟩ := gateB_fixed p
  exact ⟨C, fun n Uin hA => (oracleCircR_gates_le hA).trans (hC n)⟩

end GateX

end Refined

end LinearQuerySynthesis
