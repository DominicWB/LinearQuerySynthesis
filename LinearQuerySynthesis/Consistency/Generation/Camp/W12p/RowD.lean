import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.GenSrcQ
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.RowC
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.PostG

set_option autoImplicit false

/-! # The time of the row work, the row start, and the row numbers writer (`rowW`) -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

theorem bdg2 (n p : ℕ) : (n + 1) * ((n + p + 1) * vA2 n p ^ 3) ≤ BdG n p := by
  have hV := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have h1 : n + 1 ≤ (n + 1) ^ 12 := Nat.le_self_pow (by norm_num) _
  have h2 : vA2 n p ^ 3 ≤ vA2 n p ^ 6 := Nat.pow_le_pow_right hV (by norm_num)
  have h3 : n + p + 1 ≤ (n + p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h4 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have : (n + 1) * ((n + p + 1) * vA2 n p ^ 3) ≤ 2 ^ n * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 6 := by
    calc (n + 1) * ((n + p + 1) * vA2 n p ^ 3) = 1 * (n + 1) * (n + p + 1) * vA2 n p ^ 3 := by ring
      _ ≤ 2 ^ n * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 6 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h3) h2
  unfold BdG; omega

theorem Zr_le (n p : ℕ) : 2 * Zr n p + 3 ≤ 500 * vA2 n p := by
  have h1 := size_L_le n p
  have h2 : (fieldDeg n).size ≤ n + 1 := (Nat.size_le.2 Nat.lt_two_pow_self).trans (by unfold fieldDeg; omega)
  unfold Zr Tr vA2; omega

set_option maxHeartbeats 2000000 in
/-- **The row work within the budget.** -/
theorem uRCost_le (n p Zi : ℕ) : Prm.J n * uRCost n p (Zi + 12) ≤ 10 ^ 40 * BdG n p * cB Zi := by
  have hJ := Prm.J_le n
  have hL := L_le_N n p
  set X := cB Zi with hX
  set b := n + p + 1 with hb
  set v := vA2 n p with hv
  have hX4 : 4 ≤ X := by rw [hX]; exact cB_ge Zi
  have hb1 : 1 ≤ b := by omega
  have hv1 : 1 ≤ v := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hZj : Zi + 12 ≤ 4 * X := by rw [hX]; unfold cB; nlinarith
  have hc12 : cB (Zi + 12) ≤ 625 * X := cB12_le Zi
  have hDL : DL n p ≤ 100000012 * b := by show ZG n p + n + 10 ≤ _; rw [ZG_eq]; omega
  have hcD : cB (DL n p + 2) ≤ 4 * 300000000 ^ 2 * b ^ 2 := cB_le_sq _ (by omega)
  have hbb : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) _
  have Qb : b ^ 2 * 1 ≤ b ^ 2 * X := Nat.mul_le_mul_left _ (by omega)
  have Qx : 1 * X ≤ b ^ 2 * X := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
  have hW : cB (Zi + 12 + (DL n p + 2)) ≤ 625 * (4 * 300000000 ^ 2) * (b ^ 2 * X) := by
    calc cB (Zi + 12 + (DL n p + 2)) ≤ (625 * X) * (4 * 300000000 ^ 2 * b ^ 2) :=
          (cB_add_le _ _).trans (Nat.mul_le_mul hc12 hcD)
      _ = 625 * (4 * 300000000 ^ 2) * (b ^ 2 * X) := by ring
  have hop : AE.opC (Zr n p) ≤ 16 * 500 ^ 3 * v ^ 3 := opC_le_cube _ (Zr_le n p)
  have hopX : 8 * (43 + 1) * AE.opC (Zr n p) * cB (Zi + 12) ≤ 10 ^ 15 * (v ^ 3 * X) := by
    calc 8 * (43 + 1) * AE.opC (Zr n p) * cB (Zi + 12) ≤ 8 * (43 + 1) * (16 * 500 ^ 3 * v ^ 3) * (625 * X) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hop) hc12
      _ = 8 * 44 * 16 * 500 ^ 3 * 625 * (v ^ 3 * X) := by ring
      _ ≤ 10 ^ 15 * (v ^ 3 * X) := Nat.mul_le_mul_right _ (by norm_num)
  have hrd2 : cB (Zi + 12 + (DL n p + 2)) + 2 * (3 * (Zi + 12 + (DL n p + 2) + 1) + cB (DL n p + 2)) ≤
      10 ^ 21 * (b ^ 2 * X) := by
    have : cB (DL n p + 2) * 1 ≤ (4 * 300000000 ^ 2 * b ^ 2) * X := Nat.mul_le_mul hcD (by omega)
    have e : (4 * 300000000 ^ 2 * b ^ 2) * X = 4 * 300000000 ^ 2 * (b ^ 2 * X) := by ring
    omega
  have hJL : Prm.J n * (Prm.L n p + 1) ≤ 20000 * ((n + 1) * b) := by
    calc Prm.J n * (Prm.L n p + 1) ≤ (180 * (n + 1)) * (101 * b) := Nat.mul_le_mul (by omega) (by omega)
      _ = 18180 * ((n + 1) * b) := by ring
      _ ≤ 20000 * ((n + 1) * b) := Nat.mul_le_mul_right _ (by norm_num)
  have P1 : Prm.J n * (Prm.L n p + 1) * (10 ^ 21 * (b ^ 2 * X)) ≤ 10 ^ 26 * (BdG n p * X) := by
    calc Prm.J n * (Prm.L n p + 1) * (10 ^ 21 * (b ^ 2 * X)) ≤ (20000 * ((n + 1) * b)) * (10 ^ 21 * (b ^ 2 * X)) :=
          Nat.mul_le_mul_right _ hJL
      _ = 20000 * 10 ^ 21 * ((n + 1) * b ^ 3 * X) := by ring
      _ ≤ 10 ^ 26 * (BdG n p * X) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_right _ (_root_.LinearQuerySynthesis.IBC.W1ga.BdG_ge2 n p))
  have P2 : Prm.J n * (Prm.L n p + 1) * (10 ^ 15 * (v ^ 3 * X)) ≤ 10 ^ 20 * (BdG n p * X) := by
    calc Prm.J n * (Prm.L n p + 1) * (10 ^ 15 * (v ^ 3 * X)) ≤ (20000 * ((n + 1) * b)) * (10 ^ 15 * (v ^ 3 * X)) :=
          Nat.mul_le_mul_right _ hJL
      _ = 20000 * 10 ^ 15 * ((n + 1) * (b * v ^ 3) * X) := by ring
      _ ≤ 10 ^ 20 * (BdG n p * X) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_right _ (bdg2 n p))
  have b3 := small_le n p Zi
  have hcb : 2 * (DL n p + 2) + 1 ≤ cB (DL n p + 2) := by unfold cB; nlinarith
  have P3 : Prm.J n * (30 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) ≤ 5400 * (10 ^ 18 * BdG n p * X) := by
    calc Prm.J n * (30 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) ≤
          (180 * (n + 1)) * (30 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := Nat.mul_le_mul_right _ (by omega)
      _ = 5400 * ((n + 1) * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) := by ring
      _ ≤ 5400 * (10 ^ 18 * BdG n p * X) := Nat.mul_le_mul_left _ b3
  have hU : uRCost n p (Zi + 12) ≤ 30 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) +
      (Prm.L n p + 1) * (10 ^ 21 * (b ^ 2 * X) + 10 ^ 15 * (v ^ 3 * X)) := by
    unfold uRCost rdLCost rdCost
    have : (Prm.L n p + 1) * (cB (Zi + 12 + (DL n p + 2)) + (8 * (43 + 1) * AE.opC (Zr n p) * cB (Zi + 12) +
        (3 * (Zi + 12 + (DL n p + 2) + 1) + cB (DL n p + 2)) + (3 * (Zi + 12 + (DL n p + 2) + 1) + cB (DL n p + 2)))) ≤
        (Prm.L n p + 1) * (10 ^ 21 * (b ^ 2 * X) + 10 ^ 15 * (v ^ 3 * X)) := Nat.mul_le_mul_left _ (by omega)
    omega
  have e1 : Prm.J n * (30 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) +
      (Prm.L n p + 1) * (10 ^ 21 * (b ^ 2 * X) + 10 ^ 15 * (v ^ 3 * X))) =
      Prm.J n * (30 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2))) +
      Prm.J n * (Prm.L n p + 1) * (10 ^ 21 * (b ^ 2 * X)) + Prm.J n * (Prm.L n p + 1) * (10 ^ 15 * (v ^ 3 * X)) := by ring
  have e2 : 5400 * (10 ^ 18 * BdG n p * X) = 5400 * 10 ^ 18 * (BdG n p * X) := by ring
  have e3 : 10 ^ 40 * BdG n p * X = 10 ^ 40 * (BdG n p * X) := by ring
  have h4 : Prm.J n * uRCost n p (Zi + 12) ≤ Prm.J n * (30 * (Zi + 12 + DL n p + 3 + cB (DL n p + 2)) +
      (Prm.L n p + 1) * (10 ^ 21 * (b ^ 2 * X) + 10 ^ 15 * (v ^ 3 * X))) := Nat.mul_le_mul_left _ hU
  have h5 : 5400 * 10 ^ 18 * (BdG n p * X) + 10 ^ 26 * (BdG n p * X) + 10 ^ 20 * (BdG n p * X) ≤
      10 ^ 40 * (BdG n p * X) := by
    rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
  rw [e3]; omega

end W12p

end IBC

end LinearQuerySynthesis

