import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.ChanW
import LinearQuerySynthesis.Consistency.PromiseA2WireFull

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/ChanW.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.ChanW` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section Prec

variable (n p r : ℕ)

end Prec

section Fixed

/-- **The gate count of the classical circuit under an envelope**: if `U ≤ c (n + 1)` and
`V ≤ c (n + 1)`, the circuit has at most `(13297664 + 34632380461 · 81749606400) c^13 N³ (n + 1)²`
gates (the computation of `oracleCircW_gates_fixed`). -/
theorem oracleCircW_gates_env_w {n p r c : ℕ}
    {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))} (hA : AddrP.AdmW n p Uin)
    (hc1 : 1 ≤ c) (hU : GateX.U n p ≤ c * (n + 1)) (hV : WireM.V n p r ≤ c * (n + 1)) :
    (WireM.oracleCircW n p r Uin).gates.length ≤
      (13297664 + 34632380461 * 81749606400) * c ^ 13 * ((2 ^ n) ^ 3 * (n + 1) ^ 2) := by
  have h0 := WireM.oracleCircW_gates_le_w (r := r) hA
  have hK : (n + 1) ^ 11 ≤ 81749606400 * 2 ^ n := by
    have h := GateX.pow_le_two_pow 11 n
    have e : Nat.factorial 11 * 2 ^ 11 = 81749606400 := by norm_num [Nat.factorial]
    rwa [e] at h
  set X := n + 1 with hX
  have hX1 : 1 ≤ X := by omega
  have key : ∀ a k, a ≤ c * X → k ≤ 13 → a ^ k ≤ c ^ 13 * X ^ 13 := fun a k ha hk =>
    calc a ^ k ≤ (c * X) ^ k := Nat.pow_le_pow_left ha k
      _ = c ^ k * X ^ k := mul_pow c X k
      _ ≤ c ^ 13 * X ^ 13 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hc1 hk) (Nat.pow_le_pow_right hX1 hk)
  have hU2 : GateX.U n p ^ 2 ≤ c ^ 13 * X ^ 2 :=
    calc GateX.U n p ^ 2 ≤ (c * X) ^ 2 := Nat.pow_le_pow_left hU 2
      _ = c ^ 2 * X ^ 2 := mul_pow c X 2
      _ ≤ c ^ 13 * X ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc1 (by norm_num))
  set A := c ^ 13 * ((2 ^ n) ^ 3 * X ^ 2) with hA'
  set B := c ^ 13 * X ^ 13 * ((2 ^ n) * (2 ^ n)) with hB'
  set KA := 81749606400 * A with hKA
  have t1 : GateX.U n p ^ 2 * (2 ^ n) ^ 3 ≤ A :=
    calc GateX.U n p ^ 2 * (2 ^ n) ^ 3 ≤ c ^ 13 * X ^ 2 * (2 ^ n) ^ 3 :=
          Nat.mul_le_mul_right _ hU2
      _ = A := by rw [hA']; ring
  have hMM : 1 ≤ (2 ^ n) * (2 ^ n) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have tB : ∀ a k, a ≤ c * X → k ≤ 13 → a ^ k * ((2 ^ n) * (2 ^ n)) ≤ B := fun a k ha hk =>
    Nat.mul_le_mul_right _ (key a k ha hk)
  have t2 := tB _ 6 hU (by norm_num)
  have t3 : WireM.V n p r ^ 6 ≤ B :=
    (key _ 6 hV (by norm_num)).trans (Nat.le_mul_of_pos_right _ hMM)
  have t4 := tB _ 7 hV (by norm_num)
  have t5 := tB _ 13 hV le_rfl
  have t6 := tB _ 4 hV (by norm_num)
  have hB1 : 1 ≤ B := by
    have : 1 ≤ c ^ 13 * X ^ 13 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact this.trans (Nat.le_mul_of_pos_right _ hMM)
  have hBK : B ≤ KA := by
    have h3 : X ^ 13 * ((2 ^ n) * (2 ^ n)) ≤ 81749606400 * ((2 ^ n) ^ 3 * X ^ 2) :=
      calc X ^ 13 * ((2 ^ n) * (2 ^ n)) = X ^ 11 * (X ^ 2 * ((2 ^ n) * (2 ^ n))) := by ring
        _ ≤ (81749606400 * (2 ^ n)) * (X ^ 2 * ((2 ^ n) * (2 ^ n))) := Nat.mul_le_mul_right _ hK
        _ = 81749606400 * ((2 ^ n) ^ 3 * X ^ 2) := by ring
    calc B = c ^ 13 * (X ^ 13 * ((2 ^ n) * (2 ^ n))) := by rw [hB']; ring
      _ ≤ c ^ 13 * (81749606400 * ((2 ^ n) ^ 3 * X ^ 2)) := Nat.mul_le_mul_left _ h3
      _ = KA := by rw [hKA, hA']; ring
  have e : (13297664 + 34632380461 * 81749606400) * c ^ 13 * ((2 ^ n) ^ 3 * X ^ 2) =
      13297664 * A + 34632380461 * KA := by rw [hKA, hA']; ring
  have m1 := Nat.mul_le_mul_left 13297664 t1
  have m2 := Nat.mul_le_mul_left 4096 t2
  have m3 := Nat.mul_le_mul_left 268435456 t3
  have m4 := Nat.mul_le_mul_left 17181966336 t4
  have m5 := Nat.mul_le_mul_left 17181966336 t5
  have m6 := Nat.mul_le_mul_left 8224 t6
  have fin : (WireM.oracleCircW n p r Uin).gates.length ≤ 13297664 * A + 34632380461 * KA := by
    clear_value A B KA
    clear e key tB t1 t2 t3 t4 t5 t6 hU2 hU hV hK hA' hB' hKA
    omega
  exact fin.trans e.symm.le

/-- **The Boolean gates of the classical circuit at the precision of the channel theorems**: for
every admissible input, at most `Cch p · N³ (n + 1)²`. -/
theorem oracleCircW_gates_ch_w {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
    (hA : AddrP.AdmW n p Uin) :
    (WireM.oracleCircW n p (rCh n p) Uin).gates.length ≤ Cch p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) := by
  set c := 49152 * (p + 1) + p + 97 with hc
  have hcl : Nat.clog 2 (16384 * (n + p + 1)) ≤ 16384 * (n + p + 1) :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hpn : n + p + 1 ≤ (p + 1) * (n + 1) := by nlinarith
  have hU : GateX.U n p ≤ c * (n + 1) := by
    have : GateX.U n p = 16384 * (n + p + 1) := rfl
    rw [this]
    have e : c * (n + 1) = 49152 * ((p + 1) * (n + 1)) + (p + 97) * (n + 1) := by rw [hc]; ring
    rw [e]
    have := Nat.mul_le_mul_left 16384 hpn
    nlinarith
  have hV : WireM.V n p (rCh n p) ≤ c * (n + 1) := by
    have : WireM.V n p (rCh n p) =
        16384 * (n + p + 1) + (p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1))) := rfl
    rw [this]
    have e : c * (n + 1) = 49152 * ((p + 1) * (n + 1)) + (p + 97) * (n + 1) := by rw [hc]; ring
    rw [e]
    have := Nat.mul_le_mul_left 49152 hpn
    have h2 : p + 97 ≤ (p + 97) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have := oracleCircW_gates_env_w hA (c := c) (by omega) hU hV
  simpa [Cch, hc, Nat.mul_assoc] using this

end Fixed

section Channel

variable (n p : ℕ)

end Channel

end RS

end Refined

end LinearQuerySynthesis
