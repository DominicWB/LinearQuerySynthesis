import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.GenC
import LinearQuerySynthesis.Consistency.Generation.Camp.W12j.NumsJ
import LinearQuerySynthesis.Refined.GateCount

set_option autoImplicit false

/-!
# The generators at the budgets of Theorem A.1 and its weaker corollary

* **`bdG_le_A2`** (no hypothesis): `BdG ≤ C · BdA2` with an explicit `C` (`BdA2 = SA2 · vA2²`), so the budget
 fits Theorem A.1 without `BdG_fit` for a generator run once;
* Downstream in `W12p/GenA2b.lean`: `bdG_le_A1` and `genSrcC_A1` (for every `4 ≤ k`), together with the
 specialized source and number generators (`genSrcC_A2`, `genNums3_*`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/-! ### Fits -/

/-- `k! 2^k`. -/
def PK (k : ℕ) : ℕ := k.factorial * 2 ^ k

theorem pw (k n : ℕ) : (n + 1) ^ k ≤ PK k * 2 ^ n := Refined.GateX.pow_le_two_pow k n

theorem clog_pow_le (n p : ℕ) : 2 ^ Nat.clog 2 (n + p + 3) ≤ 2 * (n + p + 3) := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (x := n + p + 3) (by norm_num) (by omega)
  have hc : 0 < Nat.clog 2 (n + p + 3) := Nat.clog_pos (by norm_num) (by omega)
  have e : 2 ^ Nat.clog 2 (n + p + 3) = 2 * 2 ^ (Nat.clog 2 (n + p + 3)).pred := by
    rw [← pow_succ']; exact congrArg (2 ^ ·) (Nat.succ_pred_eq_of_pos hc).symm
  omega

set_option maxHeartbeats 1000000 in
/--  **the generator budget fits Theorem A.1**, with no hypothesis. -/
theorem bdG_le_A2 : ∃ C : ℕ, ∀ n p, BdG n p ≤ C * D12.BdA2 n p := by
  set P4 := PK 4
  set P12 := PK 12
  set P17 := PK 17
  refine ⟨P12 + 12 * P4 * P17 + P4, fun n p => ?_⟩
  set N := 2 ^ n with hN
  set a := n + 1 with ha
  set b := n + p + 1 with hb
  set v := vA2 n p with hv
  set F := 2 ^ n + p with hF
  set c := Nat.clog 2 (n + p + 3) with hc
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hNF : N ≤ F := by omega
  have hbF : b ≤ a * F := by
    have : (n + 1) * (p + 1) ≤ (n + 1) * F := Nat.mul_le_mul_left _ (by omega)
    have e : (n + 1) * (p + 1) = n * p + n + p + 1 := by ring
    rw [ha]; nlinarith
  have hv1 : v = a + c := by rw [hv, ha, hc]; unfold vA2; ring
  have hva : v ≤ a * (c + 1) := by rw [hv1]; nlinarith
  have hc4 : (c + 1) ^ 4 ≤ P4 * (2 * (n + p + 3)) := (pw 4 c).trans (Nat.mul_le_mul_left _ (clog_pow_le n p))
  have h3 : n + p + 3 ≤ 3 * (a * F) := by
    have : (n + 1) * (p + 1) ≤ (n + 1) * F := Nat.mul_le_mul_left _ (by omega)
    have e : (n + 1) * (p + 1) = n * p + n + p + 1 := by ring
    rw [ha]; nlinarith
  have hv4 : v ^ 4 ≤ 6 * P4 * (a ^ 5 * F) := by
    calc v ^ 4 ≤ (a * (c + 1)) ^ 4 := Nat.pow_le_pow_left hva 4
      _ = a ^ 4 * (c + 1) ^ 4 := by ring
      _ ≤ a ^ 4 * (P4 * (2 * (3 * (a * F)))) := Nat.mul_le_mul_left _ (hc4.trans (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ h3)))
      _ = 6 * P4 * (a ^ 5 * F) := by ring
  have t1 : N ^ 2 * a ^ 12 * b ^ 2 * v ^ 2 ≤ P12 * (N ^ 2 * F * b ^ 2 * v ^ 2) := by
    calc N ^ 2 * a ^ 12 * b ^ 2 * v ^ 2 ≤ N ^ 2 * (P12 * N) * b ^ 2 * v ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pw 12 n)))
      _ ≤ N ^ 2 * (P12 * F) * b ^ 2 * v ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hNF)))
      _ = P12 * (N ^ 2 * F * b ^ 2 * v ^ 2) := by ring
  have t2 : N * a ^ 12 * b ^ 2 * v ^ 6 ≤ 12 * P4 * P17 * (N ^ 2 * F * b ^ 2 * v ^ 2) := by
    calc N * a ^ 12 * b ^ 2 * v ^ 6 = N * a ^ 12 * v ^ 4 * (b ^ 2 * v ^ 2) := by ring
      _ ≤ N * a ^ 12 * (6 * P4 * (a ^ 5 * F)) * (b ^ 2 * v ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv4)
      _ = 6 * P4 * (a ^ 17 * (N * F * (b ^ 2 * v ^ 2))) := by ring
      _ ≤ 6 * P4 * ((P17 * N) * (N * F * (b ^ 2 * v ^ 2))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pw 17 n))
      _ ≤ 12 * P4 * P17 * (N ^ 2 * F * b ^ 2 * v ^ 2) := by
          have : 6 * P4 * ((P17 * N) * (N * F * (b ^ 2 * v ^ 2))) = 6 * P4 * P17 * (N ^ 2 * F * b ^ 2 * v ^ 2) := by
            ring
          rw [this]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right P17 (Nat.mul_le_mul_right P4 (by norm_num)))
  have t3 : a ^ 3 * b ^ 3 * v ^ 2 ≤ P4 * (N ^ 2 * F * b ^ 2 * v ^ 2) := by
    calc a ^ 3 * b ^ 3 * v ^ 2 = a ^ 3 * b * (b ^ 2 * v ^ 2) := by ring
      _ ≤ a ^ 3 * (a * F) * (b ^ 2 * v ^ 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbF)
      _ = a ^ 4 * (F * (b ^ 2 * v ^ 2)) := by ring
      _ ≤ (P4 * N) * (F * (b ^ 2 * v ^ 2)) := Nat.mul_le_mul_right _ (pw 4 n)
      _ ≤ (P4 * N ^ 2) * (F * (b ^ 2 * v ^ 2)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _))
      _ = P4 * (N ^ 2 * F * b ^ 2 * v ^ 2) := by ring
  have hB : D12.BdA2 n p = N ^ 2 * F * b ^ 2 * v ^ 2 := by
    show SA2 n p * vA2 n p ^ 2 = _; unfold SA2; rfl
  have hG : BdG n p = N ^ 2 * a ^ 12 * b ^ 2 * v ^ 2 + N * a ^ 12 * b ^ 2 * v ^ 6 + a ^ 3 * b ^ 3 * v ^ 2 := rfl
  rw [hG, hB]
  have e : (P12 + 12 * P4 * P17 + P4) * (N ^ 2 * F * b ^ 2 * v ^ 2) = P12 * (N ^ 2 * F * b ^ 2 * v ^ 2) +
      12 * P4 * P17 * (N ^ 2 * F * b ^ 2 * v ^ 2) + P4 * (N ^ 2 * F * b ^ 2 * v ^ 2) := by ring
  omega

end W12p

end IBC

end LinearQuerySynthesis

