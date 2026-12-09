import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Prog

set_option autoImplicit false

/-!
* `jW_eq`: `j_W = size J = ⌈log₂ (J + 1)⌉ = c_J`;
* `pwW_eq`: the widest field `pwW n p` is `q_Q` (every other field is narrower);
* `pH_eq`: `p_H = 5 K₁ + 3 q_Q + c_J + D + K_h + 4 r + 16`;
* `nCh_eq`: `n_Ch = J (1 + L m) + 2 N²`;
* `eu_clog`: `e_{u+1} = ⌈log₂ (L / (u+1) + 1)⌉` for `u < L`;
* `regOff_zero`, `gW_eq`: the base offset and total group width in closed form.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gb

open Exec Gen Refined Refined.GenS Refined.Bin

theorem size_eq_clog (x : ℕ) : Nat.size x = Nat.clog 2 (x + 1) := by
  apply le_antisymm
  · exact Nat.size_le.2 (by have := Nat.le_pow_clog (b := 2) (by norm_num) (x + 1); omega)
  · exact Nat.clog_le_of_le_pow (by have := Nat.lt_size_self x; omega)

theorem jW_eq (n : ℕ) : OW.jW n = Prm.cJ n := size_eq_clog _

theorem clog_le_self (x : ℕ) : Nat.clog 2 x ≤ x :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

theorem pwW_eq (n p : ℕ) : FirstWT.pwW n p = Prm.qQ n p := by
  have h1 : OW.jW n ≤ Prm.qQ n p := by
    rw [jW_eq]; unfold Prm.qQ Prm.D; omega
  have h2 : estar (Prm.L n p) ≤ Prm.qQ n p := by
    have := clog_le_self (2 * Prm.L n p + 1)
    unfold estar Prm.qQ Prm.D; unfold Prm.L at this ⊢; omega
  have h3 : 3 ≤ Prm.qQ n p := by unfold Prm.qQ; omega
  have h4 : Prm.K₁ n p ≤ Prm.qQ n p := by unfold Prm.qQ; omega
  unfold FirstWT.pwW
  omega

theorem pH_eq (n p r : ℕ) : OW.pH n p r = 5 * Prm.K₁ n p + 3 * Prm.qQ n p + Prm.cJ n + Prm.D n p +
    Prm.Kh n p + 4 * r + 16 := by
  simp only [OW.pH, OW.pLb, OW.pO, OW.pA, OW.pM, OW.pX, OW.pC, OW.pJ, OW.KM, OW.KWW, CoefW.KW, CoefW.KR,
    CoefR.KC, CoefR.KF, CoefR.SW, jW_eq]
  omega

theorem nCh_eq (n p : ℕ) : AddrP.nCh n p = Prm.J n * (1 + Prm.L n p * fieldDeg n) + 2 * (2 ^ n * 2 ^ n) := by
  simp only [AddrP.nCh, ChainC.inCh, Prm.dimR_top]

theorem eu_clog (L u : ℕ) (hu : u < L) : eu L (u + 1) = Nat.clog 2 (L / (u + 1) + 1) := by
  have hq : L / (u + 1) ≠ 0 := (Nat.div_pos (by omega) (by omega)).ne'
  unfold eu
  apply le_antisymm
  · have h1 := Nat.pow_log_le_self 2 hq
    have h2 := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num) (x := L / (u + 1) + 1)
      (y := Nat.log 2 (L / (u + 1)))).2 (by omega)
    omega
  · apply Nat.clog_le_of_le_pow
    have h3 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (L / (u + 1))
    have h4 : L / (u + 1) < 2 ^ (1 + Nat.log 2 (L / (u + 1))) := by rw [Nat.add_comm 1]; exact h3
    omega

theorem regOff_zero (n p u : ℕ) : OW.regOff n p u 0 =
    estar (Prm.L n p) + fieldDeg n * ∑ v ∈ Finset.range u, eu (Prm.L n p) (v + 1) := by
  unfold OW.regOff; ring

theorem gW_eq (n p : ℕ) : OW.gW n p =
    estar (Prm.L n p) + fieldDeg n * ∑ v ∈ Finset.range (Prm.L n p), eu (Prm.L n p) (v + 1) := by
  show bgridBits _ _ = _
  unfold bgridBits
  rw [Fin.sum_univ_eq_sum_range (fun v => eu (Prm.L n p) (v + 1)) (Prm.L n p)]

end W1gb

end IBC

end LinearQuerySynthesis
