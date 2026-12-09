import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TAC
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.WTb3

set_option autoImplicit false

/-!
**`cost_wt`**: at index width `Y = Zi + 20`, the explicit times of the two phases are at most
`KW KR · BdG n p · cB Zi`, `KW KR = 2^72 (2^40 + 87412 KR)` (`KR` the constant of the root-table writer).
The proof bounds every term by a multiple of `cB Zi · S³` (`S = 2^24 (n + p + 1)`), the two root-table terms by
a multiple of `KR · v · cB Zi · S³` (`v = vA2 n p`, the `log` of the table size below `25 + v`), and uses the
third term `(n+1)³ (n+p+1)³ v²` of `BdG`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

/-- The constant of the terminal generator. -/
def KW (KR : ℕ) : ℕ := 2 ^ 72 * (2 ^ 40 + 87412 * KR)

theorem rE_ops : rE.ops = 7 := by decide
theorem wxE_ops : AE.opsL wxE = 252 := by decide



theorem zi_le_cB (Zi : ℕ) : Zi + 1 ≤ cB Zi  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1gb.le_cB, *]

theorem log_bound (n p x : ℕ) (hx : x ≤ 2 ^ 24 * (n + p + 1)) : Nat.log 2 x + 1 ≤ 26 * vA2 n p := by
  have hc := Nat.le_pow_clog (by norm_num : 1 < 2) (n + p + 3)
  have hlt : x < 2 ^ (24 + Nat.clog 2 (n + p + 3)) := by
    rw [pow_add]
    calc x ≤ 2 ^ 24 * (n + p + 1) := hx
      _ < 2 ^ 24 * (n + p + 3) := by omega
      _ ≤ 2 ^ 24 * 2 ^ Nat.clog 2 (n + p + 3) := Nat.mul_le_mul_left _ hc
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · subst h0; rw [Nat.log_zero_right]; unfold vA2; omega
  · have := Nat.log_lt_of_lt_pow (by omega) hlt
    unfold vA2; omega

theorem bdg_ge (n p : ℕ) : vA2 n p * (n + p + 1) ^ 3 ≤ BdG n p := by
  unfold BdG
  have hv : 1 ≤ vA2 n p := by unfold vA2; omega
  have h1 : vA2 n p * (n + p + 1) ^ 3 ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 := by
    have a : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have b : vA2 n p ≤ vA2 n p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
    calc vA2 n p * (n + p + 1) ^ 3 = 1 * (n + p + 1) ^ 3 * vA2 n p := by ring
      _ ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ a) b
  omega

set_option maxHeartbeats 1000000 in
/-- **The time of the terminal generator** within `KW KR · BdG n p · cB Zi`. -/
theorem cost_wt (KR n p Zi : ℕ) :
    cw1 n p (Zi + 20) + cw2 n p (Zi + 20) KR ≤ KW KR * BdG n p * cB Zi := by
  obtain ⟨hbP, hprec, hm0, hbd⟩ := wt_bounds n p
  have h3 := bB_ge n p
  have hJ := Prm.J_le n
  set T := n + p + 1 with hTdef
  set Z := ZT n p with hZdef
  have hZe : Z = 1048576 * T + 2 := by rw [hZdef, hTdef]; unfold ZT; simp only [pow_one]
  set S := 2 ^ 24 * T with hSdef
  set Q := cB Zi with hQdef
  set v := vA2 n p with hvdef
  have hT1 : 1 ≤ T := by omega
  have hS' : S = 16777216 * T := by rw [hSdef]; norm_num
  have hm0' : m0T n p < Z := hm0
  have hS1 : 1 ≤ S := by omega
  have hZS : 2 * Z + 41 ≤ S := by omega
  have hQ1 : Zi + 1 ≤ Q := zi_le_cB Zi
  have hv1 : 1 ≤ v := by rw [hvdef]; unfold vA2; omega
  -- the products
  set QS := Q * S with hQS
  set QS2 := Q * S ^ 2 with hQS2
  set QS3 := Q * S ^ 3 with hQS3
  have q12 : QS ≤ QS2 := by rw [hQS, hQS2, sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hS1)
  have q23 : QS2 ≤ QS3 := by
    rw [hQS2, hQS3, pow_succ]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hS1)
  have qS1 : 2 ≤ QS := by
    have : 4 ≤ Q := by rw [hQdef]; unfold cB; nlinarith
    rw [hQS]; nlinarith
  -- linear quantities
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
  have k9 : ∀ x, x + 1 ≤ S → (x + 1) ^ 3 * (Nat.log 2 (x + 1) + 1) * cB (Zi + 20) ≤ 43706 * (v * QS3) :=
    fun x hx => by
      have hl := log_bound n p (x + 1) (by omega)
      calc (x + 1) ^ 3 * (Nat.log 2 (x + 1) + 1) * cB (Zi + 20) ≤ S ^ 3 * (26 * v) * (1681 * Q) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hx 3) (by rw [← hvdef] at hl; exact hl)) k2
        _ = 43706 * (v * QS3) := by rw [hQS3]; ring
  -- the terms of phase 1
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
  -- the terms of phases 2–4
  have u1 : 8 * (AE.opsL wtE + wtE.length) * AE.opC Z * cB (Zi + 20) ≤ (3362 * 46344) * QS3 := by
    exact (k7 _).trans (le_of_eq (by norm_num [_root_.LinearQuerySynthesis.IBC.W1gc.wtE_ops0, wtE_length]))
  have u2 : 70 * (7 * (Zi + 20 + Z + Z + 1)) ≤ 490 * QS := by
    have := k1 (Z + Z + 1) (by omega); omega
  have u3 : 8 * EV n p (Zi + 20) ≤ (3362 * 16192) * QS3 := by
    have h := k7 (8 * (AE.opsL wxE + 1))
    have e : EV n p (Zi + 20) = 8 * (AE.opsL wxE + 1) * AE.opC Z * cB (Zi + 20) := by unfold EV; rw [← hZdef]
    rw [e]
    calc 8 * (8 * (AE.opsL wxE + 1) * AE.opC Z * cB (Zi + 20)) ≤ 8 * (3362 * (8 * (AE.opsL wxE + 1)) * QS3) :=
          Nat.mul_le_mul_left _ h
      _ = (3362 * 16192) * QS3 := by rw [wxE_ops]; ring
  have u4 : KR * ((Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p) + 1) ^ 3 *
      (Nat.log 2 (Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p) + 1) + 1)) * cB (Zi + 20) ≤
      43706 * (KR * (v * QS3)) := by
    have := k9 (Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p)) (by omega)
    calc KR * ((Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p) + 1) ^ 3 *
        (Nat.log 2 (Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p) + 1) + 1)) * cB (Zi + 20) =
        KR * ((Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p) + 1) ^ 3 *
          (Nat.log 2 (Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p) + 1) + 1) * cB (Zi + 20)) := by ring
      _ ≤ KR * (43706 * (v * QS3)) := Nat.mul_le_mul_left _ this
      _ = 43706 * (KR * (v * QS3)) := by ring
  have u5 : 24 * ((Zi + 20 + Z) + Z + 1) ≤ 24 * QS := by
    have := k1 (Z + Z + 1) (by omega); omega
  have u6 : 2 * (2 * ((Zi + 20 + Z) + (Zi + 20 + Z) + 1) + 2 * (Zi + 20 + Z) + 2 +
      (Prm.bB n p - 1) * (cB (Zi + 20 + Z) + (10 * ((Zi + 20 + Z) + (Zi + 20 + Z) + 1) + cB (Zi + 20 + Z)))) ≤
      56 * QS3 := by
    have a1 := k1 (Z + 1) (by omega)
    have a2 := k1 Z (by omega)
    have a3 : (Prm.bB n p - 1) * (cB (Zi + 20 + Z) + (10 * ((Zi + 20 + Z) + (Zi + 20 + Z) + 1) +
        cB (Zi + 20 + Z))) ≤ 22 * QS3 := by
      calc (Prm.bB n p - 1) * (cB (Zi + 20 + Z) + (10 * ((Zi + 20 + Z) + (Zi + 20 + Z) + 1) + cB (Zi + 20 + Z)))
          ≤ (Prm.bB n p - 1) * (22 * QS2) := Nat.mul_le_mul_left _ (by omega)
        _ = 22 * ((Prm.bB n p - 1) * QS2) := by ring
        _ ≤ 22 * QS3 := Nat.mul_le_mul_left _ (k8 _ _ (by omega) le_rfl)
    omega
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
  have u8 : KR * ((Prm.bB n p + (WireT.T n p (RS.rCh n p)).prec + 1) ^ 3 *
      (Nat.log 2 (Prm.bB n p + (WireT.T n p (RS.rCh n p)).prec + 1) + 1)) * cB (Zi + 20) ≤
      43706 * (KR * (v * QS3)) := by
    have := k9 (Prm.bB n p + (WireT.T n p (RS.rCh n p)).prec) (by
      have : (WireT.T n p (RS.rCh n p)).bB = Prm.bB n p := rfl
      omega)
    calc KR * ((Prm.bB n p + (WireT.T n p (RS.rCh n p)).prec + 1) ^ 3 *
        (Nat.log 2 (Prm.bB n p + (WireT.T n p (RS.rCh n p)).prec + 1) + 1)) * cB (Zi + 20) =
        KR * ((Prm.bB n p + (WireT.T n p (RS.rCh n p)).prec + 1) ^ 3 *
          (Nat.log 2 (Prm.bB n p + (WireT.T n p (RS.rCh n p)).prec + 1) + 1) * cB (Zi + 20)) := by ring
      _ ≤ KR * (43706 * (v * QS3)) := Nat.mul_le_mul_left _ this
      _ = 43706 * (KR * (v * QS3)) := by ring
  have u7a := u7 (m0T n p) (by omega)
  have u7b := u7 (WTermT.bdT n p (RS.rCh n p) + 1) (by omega)
  -- the sum
  have hsum : cw1 n p (Zi + 20) + cw2 n p (Zi + 20) KR ≤ 2 ^ 40 * QS3 + 87412 * (KR * (v * QS3)) := by
    unfold cw1 cw2
    rw [← hZdef]
    omega
  have hv3 : QS3 ≤ v * QS3 := Nat.le_mul_of_pos_left _ (by omega)
  calc cw1 n p (Zi + 20) + cw2 n p (Zi + 20) KR ≤ 2 ^ 40 * QS3 + 87412 * (KR * (v * QS3)) := hsum
    _ ≤ 2 ^ 40 * (v * QS3) + 87412 * (KR * (v * QS3)) := by
      have := Nat.mul_le_mul_left (2 ^ 40) hv3
      omega
    _ = (2 ^ 40 + 87412 * KR) * (v * QS3) := by ring
    _ = 2 ^ 72 * (2 ^ 40 + 87412 * KR) * (v * T ^ 3) * Q := by rw [hQS3, hSdef]; ring
    _ ≤ KW KR * BdG n p * cB Zi := by
      unfold KW
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by rw [hvdef, hTdef]; exact bdg_ge n p)) le_rfl

end W1gc

end IBC

end LinearQuerySynthesis

