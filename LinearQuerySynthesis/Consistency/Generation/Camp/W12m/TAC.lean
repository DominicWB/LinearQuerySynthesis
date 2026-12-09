import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA2

set_option autoImplicit false

/-! # The time of the generator of `envTA` within `(n + p + 1)³ · cB Zi` -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12m

open Exec Gen Refined W1jB W1ga

/-- The constant of the terminal generator. -/
def KTA : ℕ := 2 ^ 102

theorem rE_ops : rE.ops = 7 := by decide
theorem txE_ops : AE.opsL txE ≤ 1000 := by decide

theorem cB_shift (Zi : ℕ) : cB (Zi + 20) ≤ 1681 * cB Zi := by
  unfold cB
  have h : 2 * (Zi + 20) + 1 ≤ 41 * (2 * Zi + 1) := by omega
  calc 4 * (2 * (Zi + 20) + 1) ^ 2 ≤ 4 * (41 * (2 * Zi + 1)) ^ 2 := by gcongr
    _ = 1681 * (4 * (2 * Zi + 1) ^ 2) := by ring

theorem cB_add (Zi x : ℕ) : cB (Zi + 20 + x) ≤ cB Zi * (2 * x + 41) ^ 2 := by
  unfold cB
  have : 2 * (Zi + 20 + x) + 1 ≤ (2 * Zi + 1) * (2 * x + 41) := by nlinarith
  calc 4 * (2 * (Zi + 20 + x) + 1) ^ 2 ≤ 4 * ((2 * Zi + 1) * (2 * x + 41)) ^ 2 := by gcongr
    _ = 4 * (2 * Zi + 1) ^ 2 * (2 * x + 41) ^ 2 := by ring

theorem zi_le_cB (Zi : ℕ) : Zi + 1 ≤ cB Zi  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1gb.le_cB, *]

set_option maxHeartbeats 1000000 in
/-- **The time of the generator of `envTA`** within `KTA · (n + p + 1)³ · cB Zi`. -/
theorem cost_ta (n p Zi : ℕ) :
    cw1 n p (Zi + 20) + cw2 n p (Zi + 20) ≤ KTA * (n + p + 1) ^ 3 * cB Zi := by
  have hbd := ta_bound n p
  have hJ := Prm.J_le n
  set T := n + p + 1 with hTdef
  set Z := ZT n p with hZdef
  have hZe : Z = 1048576 * T + 2 := by rw [hZdef, hTdef]; unfold ZT; simp only [pow_one]
  set S := 2 ^ 24 * T with hSdef
  set Q := cB Zi with hQdef
  have hT1 : 1 ≤ T := by omega
  have hS' : S = 16777216 * T := by rw [hSdef]; norm_num
  have hS1 : 1 ≤ S := by omega
  have hZS : 2 * Z + 41 ≤ S := by omega
  have hQ1 : Zi + 1 ≤ Q := zi_le_cB Zi
  -- the products
  set QS := Q * S with hQS
  set QS2 := Q * S ^ 2 with hQS2
  set QS3 := Q * S ^ 3 with hQS3
  have q12 : QS ≤ QS2 := by rw [hQS, hQS2, sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hS1)
  have q23 : QS2 ≤ QS3 := by
    rw [hQS2, hQS3, pow_succ]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hS1)
  -- linear quantities
  have k1 : ∀ x, x + 20 ≤ S → Zi + 20 + x ≤ QS := fun x hx => by
    rw [hQS]
    have : (Zi + 1) * S ≤ Q * S := Nat.mul_le_mul_right _ hQ1
    nlinarith
  have k2 : cB (Zi + 20) ≤ 1681 * Q := cB_shift Zi
  have k3 : cB (Zi + 20 + Z) ≤ QS2 := by
    have := cB_add Zi Z
    rw [hQS2]
    calc cB (Zi + 20 + Z) ≤ cB Zi * (2 * Z + 41) ^ 2 := this
      _ ≤ Q * S ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have k4 : cB Z ≤ QS2 := by
    have h1 : cB Z ≤ S ^ 2 := by
      unfold cB; rw [sq, sq]
      calc 4 * ((2 * Z + 1) * (2 * Z + 1)) = (2 * (2 * Z + 1)) * (2 * (2 * Z + 1)) := by ring
        _ ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
    have h2 : S ^ 2 ≤ QS2 := by rw [hQS2]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have k5 : cB (n + 10) ≤ QS2 := by
    have h1 : cB (n + 10) ≤ S ^ 2 := by
      unfold cB; rw [sq, sq]
      calc 4 * ((2 * (n + 10) + 1) * (2 * (n + 10) + 1)) = (2 * (2 * (n + 10) + 1)) * (2 * (2 * (n + 10) + 1)) := by
            ring
        _ ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
    have h2 : S ^ 2 ≤ QS2 := by rw [hQS2]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have k6 : AE.opC Z ≤ 2 * S ^ 3 := by
    unfold AE.opC cB
    have e1 : 4 * (Z + 2) * (4 * (2 * (Z + 1) + 1) ^ 2) = (16 * (Z + 2)) * ((2 * Z + 3) * (2 * Z + 3)) := by ring
    rw [e1, show 2 * S ^ 3 = (2 * S) * (S * S) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have k7 : ∀ c : ℕ, c * AE.opC Z * cB (Zi + 20) ≤ (3362 * c) * QS3 := fun c => by
    calc c * AE.opC Z * cB (Zi + 20) ≤ c * (2 * S ^ 3) * (1681 * Q) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ k6) k2
      _ = (3362 * c) * QS3 := by rw [hQS3]; ring
  have k8 : ∀ x y : ℕ, x ≤ S → y ≤ QS2 → x * y ≤ QS3 := fun x y hx hy => by
    calc x * y ≤ S * QS2 := Nat.mul_le_mul hx hy
      _ = QS3 := by rw [hQS2, hQS3]; ring
  -- the terms of phase 1 (atoms phase)
  have t1 : 10 * sc (Zi + 20) Z ≤ 40 * QS3 := by
    have := k1 (Z + 1) (by omega)
    show 10 * (3 * (Zi + 20 + Z + 1) + cB Z) ≤ 40 * QS3
    omega
  have t2 : 8 * (rE.ops + 1) * AE.opC Z * cB (Zi + 20) ≤ (3362 * 64) * QS3 := by
    exact (k7 _).trans (le_of_eq (by norm_num [rE_ops]))
  have t3 : (181 * n + 5) * (7 * cB (n + 10) + 16 * (Zi + 20 + n + 11)) ≤ 23 * QS3 := by
    have := k1 (n + 11) (by omega)
    calc (181 * n + 5) * (7 * cB (n + 10) + 16 * (Zi + 20 + n + 11)) ≤ (181 * n + 5) * (23 * QS2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 23 * ((181 * n + 5) * QS2) := by ring
      _ ≤ 23 * QS3 := Nat.mul_le_mul_left _ (k8 _ _ (by omega) le_rfl)
  have t4 : (Zi + 20 + (n + 10) + 2) + n * (cB (n + 10) + 3 * (Zi + 20 + (n + 10) + 1) + cB (n + 10)) ≤
      6 * QS3 := by
    have a1 := k1 (n + 12) (by omega)
    have a2 := k1 (n + 11) (by omega)
    have a3 : n * (cB (n + 10) + 3 * (Zi + 20 + (n + 10) + 1) + cB (n + 10)) ≤ 5 * QS3 := by
      calc n * (cB (n + 10) + 3 * (Zi + 20 + (n + 10) + 1) + cB (n + 10)) ≤ n * (5 * QS2) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 5 * (n * QS2) := by ring
        _ ≤ 5 * QS3 := Nat.mul_le_mul_left _ (k8 _ _ (by omega) le_rfl)
    omega
  have t5 : (Zi + 20 + (n + 10) + 2) + (Prm.J n - 1) * (6 * cB (n + 10) + 15 * (Zi + 20 + (n + 10) + 1)) ≤
      22 * QS3 := by
    have a1 := k1 (n + 12) (by omega)
    have a2 := k1 (n + 11) (by omega)
    have a3 : (Prm.J n - 1) * (6 * cB (n + 10) + 15 * (Zi + 20 + (n + 10) + 1)) ≤ 21 * QS3 := by
      calc (Prm.J n - 1) * (6 * cB (n + 10) + 15 * (Zi + 20 + (n + 10) + 1)) ≤ (Prm.J n - 1) * (21 * QS2) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 21 * ((Prm.J n - 1) * QS2) := by ring
        _ ≤ 21 * QS3 := Nat.mul_le_mul_left _ (k8 _ _ (by omega) le_rfl)
    omega
  -- the terms of phase 2
  have u1 : 8 * (AE.opsL taE + taE.length) * AE.opC Z * cB (Zi + 20) ≤ (3362 * 48976) * QS3 := by
    have e : 8 * (AE.opsL taE + taE.length) = 48976 := by rw [taE_ops0, taE_length]
    calc 8 * (AE.opsL taE + taE.length) * AE.opC Z * cB (Zi + 20) ≤
          (3362 * (8 * (AE.opsL taE + taE.length))) * QS3 := k7 _
      _ = (3362 * 48976) * QS3 := by rw [e]
  have u2 : 70 * (7 * ((Zi + 20 + Z) + Z + 1)) ≤ 490 * QS := by
    have := k1 (Z + Z + 1) (by omega); omega
  have u3 : EV n p (Zi + 20) ≤ (3362 * 8008) * QS3 := by
    have h := k7 (8 * (AE.opsL txE + 1))
    have e : EV n p (Zi + 20) = 8 * (AE.opsL txE + 1) * AE.opC Z * cB (Zi + 20) := by unfold EV; rw [← hZdef]
    rw [e]
    have ho := txE_ops
    generalize AE.opsL txE = o at ho h ⊢
    calc 8 * (o + 1) * AE.opC Z * cB (Zi + 20) ≤ (3362 * (8 * (o + 1))) * QS3 := h
      _ ≤ (3362 * 8008) * QS3 := Nat.mul_le_mul_right _ (by omega)
  have u7 : ∀ m, m ≤ S → 4 * ((Zi + 20 + Z) + Z + 1) + 2 * (Zi + 20 + Z) + 2 +
      m * (cB (Zi + 20 + Z) + (12 * ((Zi + 20 + Z) + Z + 1) + 2 * cB Z)) ≤ 22 * QS3 := fun m hm => by
    have a1 := k1 (Z + Z + 1) (by omega)
    have a2 := k1 Z (by omega)
    have a3 : m * (cB (Zi + 20 + Z) + (12 * ((Zi + 20 + Z) + Z + 1) + 2 * cB Z)) ≤ 15 * QS3 := by
      calc m * (cB (Zi + 20 + Z) + (12 * ((Zi + 20 + Z) + Z + 1) + 2 * cB Z)) ≤ m * (15 * QS2) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 15 * (m * QS2) := by ring
        _ ≤ 15 * QS3 := Nat.mul_le_mul_left _ (k8 _ _ hm le_rfl)
    omega
  have u7a := u7 (WTA9.bdP n p (RS.rCh n p) + 1) (by omega)
  -- the sum
  have hsum : cw1 n p (Zi + 20) + cw2 n p (Zi + 20) ≤ 2 ^ 30 * QS3 := by
    unfold cw1 cw2
    rw [← hZdef]
    omega
  calc cw1 n p (Zi + 20) + cw2 n p (Zi + 20) ≤ 2 ^ 30 * QS3 := hsum
    _ = 2 ^ 102 * T ^ 3 * Q := by rw [hQS3, hSdef]; ring
    _ = KTA * T ^ 3 * cB Zi := by rw [hQdef]; rfl

end W12m

end IBC

end LinearQuerySynthesis

