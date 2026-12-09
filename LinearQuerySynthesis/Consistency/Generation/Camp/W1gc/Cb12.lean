import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TAC
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Cb11
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.WTbC

set_option autoImplicit false

/-!
**`cost_cb`**: at `Y = Zi + 20`, `Yw = Y + Z`, the explicit times of the phases after the atoms (the dimension
table, pass 1, the global phase, the count move and the 116 level tables) are at most
`2^72 (2^50 + 131118 KR) · BdG n p · cB Zi`, through the bound `(n + 1) vA2 (n + p + 1)³ ≤ BdG n p`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

theorem bdg_ge' (n p : ℕ) : (n + 1) * (vA2 n p * (n + p + 1) ^ 3) ≤ BdG n p := by
  unfold BdG
  have hv : 1 ≤ vA2 n p := by unfold vA2; omega
  have h1 : (n + 1) * (vA2 n p * (n + p + 1) ^ 3) ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 := by
    have a : n + 1 ≤ (n + 1) ^ 3 := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have b : vA2 n p ≤ vA2 n p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
    calc (n + 1) * (vA2 n p * (n + p + 1) ^ 3) = (n + 1) * (n + p + 1) ^ 3 * vA2 n p := by ring
      _ ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ a) b
  omega

theorem c0_ops : (ge c0E 0).ops = 132 := by decide
theorem cg_ops : AE.opsL cgE = 1186 := by decide
theorem cp_ops : AE.opsL cpE = 27 := by decide
theorem cn_ops : AE.opsL cnE = 213 := by decide
theorem cb_ops : AE.opsL cbE = 7343 := by decide
theorem cz_ops : AE.opsL czE = 235 := by decide

/-- The constant of the column generator. -/
def KC (KR : ℕ) : ℕ := 2 ^ 72 * (2 ^ 50 + 131118 * KR)

set_option maxHeartbeats 2000000 in
/-- **The time after the atoms, within the budget.** -/
theorem cost_cb (KR n p Zi : ℕ) :
    cdims n (Zi + 20 + ZT n p) + cpass1 n p (Zi + 20) (Zi + 20 + ZT n p) + ccg n p (Zi + 20) KR +
      2 * ((Zi + 20 + ZT n p) + ZT n p + 1) + 116 * cTab n p (Zi + 20) ≤ KC KR * BdG n p * cB Zi := by
  obtain ⟨hBW, hpb, hzb, hbb⟩ := cg_bounds n p
  have h3 := bB_ge n p
  have hJ := Prm.J_le n
  set T := n + p + 1 with hTdef
  set Z := ZT n p with hZdef
  have hZe : Z = 1048576 * T + 2 := by rw [hZdef, hTdef]; unfold ZT; simp only [pow_one]
  set S := 2 ^ 24 * T with hSdef
  set Q := cB Zi with hQdef
  set v := vA2 n p with hvdef
  set N1 := n + 1 with hN1
  have hT1 : 1 ≤ T := by omega
  have hS' : S = 16777216 * T := by rw [hSdef]; norm_num
  have hS1 : 1 ≤ S := by omega
  have hZS : 2 * Z + 41 ≤ S := by omega
  have hQ1 : Zi + 1 ≤ Q := zi_le_cB Zi
  have hv1 : 1 ≤ v := by rw [hvdef]; unfold vA2; omega
  have hN : 1 ≤ N1 := by omega
  set QS := Q * S with hQS
  set QS2 := Q * S ^ 2 with hQS2
  set QS3 := Q * S ^ 3 with hQS3
  set NQ := N1 * QS3 with hNQ
  have q12 : QS ≤ QS2 := by rw [hQS, hQS2, sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hS1)
  have q23 : QS2 ≤ QS3 := by
    rw [hQS2, hQS3, pow_succ]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hS1)
  have q3N : QS3 ≤ NQ := by rw [hNQ]; exact Nat.le_mul_of_pos_left _ hN
  have k1 : ∀ x, x + 20 ≤ S → Zi + 20 + x ≤ QS := fun x hx => by
    rw [hQS]
    have : (Zi + 1) * S ≤ Q * S := Nat.mul_le_mul_right _ hQ1
    nlinarith
  have k2 : cB (Zi + 20) ≤ 1681 * Q := _root_.LinearQuerySynthesis.IBC.W12m.cB_shift Zi
  have k3 : cB (Zi + 20 + Z) ≤ QS2 := by
    have := _root_.LinearQuerySynthesis.IBC.W12m.cB_add Zi Z
    rw [hQS2]
    calc cB (Zi + 20 + Z) ≤ cB Zi * (2 * Z + 41) ^ 2 := this
      _ ≤ Q * S ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have sq_le : ∀ x, 2 * (2 * x + 1) ≤ S → cB x ≤ QS2 := fun x hx => by
    have h1 : cB x ≤ S ^ 2 := by
      unfold cB; rw [sq, sq]
      calc 4 * ((2 * x + 1) * (2 * x + 1)) = (2 * (2 * x + 1)) * (2 * (2 * x + 1)) := by ring
        _ ≤ S * S := Nat.mul_le_mul hx hx
    have h2 : S ^ 2 ≤ QS2 := by rw [hQS2]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have k4 : cB Z ≤ QS2 := sq_le Z (by omega)
  have k5 : cB (n + 10) ≤ QS2 := sq_le (n + 10) (by omega)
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
  have kJ : ∀ y c : ℕ, y ≤ c * QS3 → Prm.J n * y ≤ (180 * c) * NQ := fun y c hy => by
    calc Prm.J n * y ≤ (180 * N1) * (c * QS3) := Nat.mul_le_mul (by omega) hy
      _ = (180 * c) * NQ := by rw [hNQ]; ring
  have kJ1 : ∀ y c : ℕ, y ≤ c * QS3 → (Prm.J n + 1) * y ≤ (181 * c) * NQ := fun y c hy => by
    calc (Prm.J n + 1) * y ≤ (181 * N1) * (c * QS3) := Nat.mul_le_mul (by omega) hy
      _ = (181 * c) * NQ := by rw [hNQ]; ring
  have k9 : ∀ x, x + 1 ≤ S → (x + 1) ^ 3 * (Nat.log 2 (x + 1) + 1) * cB (Zi + 20) ≤ 43706 * (v * QS3) :=
    fun x hx => by
      have hl := log_bound n p (x + 1) (by omega)
      calc (x + 1) ^ 3 * (Nat.log 2 (x + 1) + 1) * cB (Zi + 20) ≤ S ^ 3 * (26 * v) * (1681 * Q) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hx 3) (by rw [← hvdef] at hl; exact hl)) k2
        _ = 43706 * (v * QS3) := by rw [hQS3]; ring
  have kR : ∀ x, x + 1 ≤ S → KR * ((x + 1) ^ 3 * (Nat.log 2 (x + 1) + 1)) * cB (Zi + 20) ≤
      43706 * (KR * (v * QS3)) := fun x hx => by
    calc KR * ((x + 1) ^ 3 * (Nat.log 2 (x + 1) + 1)) * cB (Zi + 20) =
        KR * ((x + 1) ^ 3 * (Nat.log 2 (x + 1) + 1) * cB (Zi + 20)) := by ring
      _ ≤ KR * (43706 * (v * QS3)) := Nat.mul_le_mul_left _ (k9 x hx)
      _ = 43706 * (KR * (v * QS3)) := by ring
  -- the linear terms
  have l1 := k1 (Z + n + 11) (by omega)
  have l2 := k1 (Z + Z + 1) (by omega)
  have l3 := k1 (Z + n + 12) (by omega)
  have l4 := k1 Z (by omega)
  have l5 := k1 (Z + 1) (by omega)
  -- the dimension table
  have d1 : cdims n (Zi + 20 + Z) ≤ 8000 * NQ := by
    have a1 : n * (cB (n + 10) + 3 * (Zi + 20 + Z + (n + 10) + 1) + cB (n + 10)) ≤ 5 * QS3 := by
      calc n * (cB (n + 10) + 3 * (Zi + 20 + Z + (n + 10) + 1) + cB (n + 10)) ≤ n * (5 * QS2) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 5 * (n * QS2) := by ring
        _ ≤ 5 * QS3 := Nat.mul_le_mul_left _ (k8 _ _ (by omega) le_rfl)
    have a2 : (Prm.J n + 1) * (cB (Zi + 20 + Z) + (5 * (Zi + 20 + Z + (n + 10) + 1) +
        5 * (3 * (Zi + 20 + Z + (n + 10) + 1) + cB (n + 10)) + (3 * (Zi + 20 + Z + (n + 10) + 1) + cB (n + 10)))) ≤
        (181 * 40) * NQ := kJ1 _ 40 (by omega)
    unfold cdims; omega
  -- pass 1
  have p1 : cpass1 n p (Zi + 20) (Zi + 20 + Z) ≤ (2 ^ 36) * NQ := by
    have e1 : 8 * ((ge c0E 0).ops + 1) * AE.opC Z * cB (Zi + 20) ≤ (3362 * (8 * 133)) * QS3 := by
      rw [c0_ops]; exact k7 _
    have e2 : 8 * (AE.opsL cpE + AE.opsL cnE + 1) * AE.opC Z * cB (Zi + 20) ≤ (3362 * (8 * 241)) * QS3 := by
      rw [cp_ops, cn_ops]; exact k7 _
    have e3 : cB (Zi + 20 + Z) + cp1 n p (Zi + 20) (Zi + 20 + Z) ≤ (2 ^ 26) * QS3 := by
      unfold cp1; rw [← hZdef]; omega
    have e4 := kJ _ (2 ^ 26) e3
    unfold cpass1; rw [← hZdef]; omega
  -- the global phase
  have g1 : ccg n p (Zi + 20) KR ≤ (2 ^ 40) * QS3 + 131118 * (KR * (v * QS3)) := by
    have e1 : 8 * (AE.opsL cgE + cgE.length) * AE.opC Z * cB (Zi + 20) ≤ (3362 * (8 * 1211)) * QS3 := by
      rw [cg_ops, cgE_length]; exact k7 _
    have e2 : WCT.BW n p (RS.rCh n p) * (cB (Zi + 20 + Z) + (12 * (Zi + 20 + Z + Z + 1) + 2 * cB Z)) ≤ 15 * QS3 := by
      calc WCT.BW n p (RS.rCh n p) * (cB (Zi + 20 + Z) + (12 * (Zi + 20 + Z + Z + 1) + 2 * cB Z)) ≤
          WCT.BW n p (RS.rCh n p) * (15 * QS2) := Nat.mul_le_mul_left _ (by omega)
        _ = 15 * (WCT.BW n p (RS.rCh n p) * QS2) := by ring
        _ ≤ 15 * QS3 := Nat.mul_le_mul_left _ (k8 _ _ (by omega) le_rfl)
    have e3 : Z * (cB (Zi + 20 + Z) + (10 * (Zi + 20 + Z + (Zi + 20 + Z) + 1) + cB (Zi + 20 + Z))) ≤ 22 * QS3 := by
      calc Z * (cB (Zi + 20 + Z) + (10 * (Zi + 20 + Z + (Zi + 20 + Z) + 1) + cB (Zi + 20 + Z))) ≤ Z * (22 * QS2) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 22 * (Z * QS2) := by ring
        _ ≤ 22 * QS3 := Nat.mul_le_mul_left _ (k8 _ _ (by omega) le_rfl)
    have r1 := kR (Prm.bB n p + Prm.prec n p) (by omega)
    have r2 := kR (AddrC.eK n p + Bin.PrmB.bZ n p) (by omega)
    have r3 := kR (Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p)) (by omega)
    unfold ccg; rw [← hZdef]; omega
  -- the tables
  have t1 : cTab n p (Zi + 20) ≤ (2 ^ 36) * NQ := by
    have e1 : EVt n p (Zi + 20) ≤ (3362 * (8 * 7579)) * QS3 := by
      unfold EVt; rw [← hZdef, cb_ops, cz_ops]; exact k7 _
    have e2 : 3 * cB (Zi + 20 + Z) + cBody n p (Zi + 20) + 10 * (Zi + 20 + Z) + 2 * Z + 8 ≤ (2 ^ 28) * QS3 := by
      unfold cBody; rw [← hZdef]; omega
    have e3 := kJ _ (2 ^ 28) e2
    unfold cTab; rw [← hZdef]; omega
  -- the sum
  have hv3 : NQ ≤ v * NQ := Nat.le_mul_of_pos_left _ (by omega)
  have hvq : QS3 ≤ NQ := q3N
  calc cdims n (Zi + 20 + Z) + cpass1 n p (Zi + 20) (Zi + 20 + Z) + ccg n p (Zi + 20) KR +
        2 * ((Zi + 20 + Z) + Z + 1) + 116 * cTab n p (Zi + 20)
      ≤ 2 ^ 50 * NQ + 131118 * (KR * (v * QS3)) := by omega
    _ ≤ 2 ^ 50 * (v * NQ) + 131118 * (KR * (v * NQ)) := by
        have a := Nat.mul_le_mul_left (2 ^ 50) hv3
        have b : KR * (v * QS3) ≤ KR * (v * NQ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hvq)
        omega
    _ = 2 ^ 72 * (2 ^ 50 + 131118 * KR) * (N1 * (v * T ^ 3)) * Q := by rw [hNQ, hQS3, hSdef]; ring
    _ ≤ KC KR * BdG n p * cB Zi := by
      unfold KC
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by rw [hN1, hvdef, hTdef]; exact bdg_ge' n p)) le_rfl

end W1gc

end IBC

end LinearQuerySynthesis

