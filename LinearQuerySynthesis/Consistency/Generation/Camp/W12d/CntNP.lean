import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.CntBlk

set_option autoImplicit false

/-!
# The flagged constants of the row stage are `O(N² (N + p) v²)`

In the cut environment `envWRBb n p (rCh n p)`, per level the flagged constants (`blkRBX_cnt`) are
`O((n + p + 1)(N + n + 1))`: the decoder `3 L m + (L + 1) s`, the row-word block `2 n_Pre + L` and the gate and
coefficient blocks `O(q + β)` (`Q = n + p + 1`, `L, q, β ≤ c Q`, `m ≤ n + 1`, `s, k_L ≤ N`). Over the `J ≤ 180 n`
levels and the three prefix words:

* **`progRBX_cnt_np`**: `xpC fR (envWRBb n p (rCh n p)) [] progRBX ≤ 11000000 · N² (N + p) v_{A.2}²`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12d

open Gen Refined Refined.Bin Refined.WRowBT RelT

variable (n p : ℕ)

set_option maxHeartbeats 2000000 in
/-- One level of the cut environment: `blkB ≤ 30000 Q (N + n + 1)`. -/
theorem blkB_le {i : ℕ} (hi : i < Prm.J n) :
    blkB (envWRBb n p (RS.rCh n p)) i ≤ 30000 * ((n + p + 1) * (2 ^ n + n + 1)) := by
  have hE := rOK_envWRBb n p (RS.rCh n p)
  set E := envWRBb n p (RS.rCh n p)
  have e17 : E.tn 17 i = Prm.L n p * fieldDeg n := hE.hdec i hi 7 (by norm_num)
  have e12 : E.tn 12 i = Prm.L n p := hE.hdec i hi 2 (by norm_num)
  have e11 : E.tn 11 i = AddrR.sL n i := hE.hdec i hi 1 (by norm_num)
  have r20 : (rEnv E i).en 20 = (Rl n p (RS.rCh n p) i).nPre := by
    show (if 20 < 47 then E.tn (20 + 20) i else 0) = _
    rw [ite_eq_left (by norm_num)]; exact hE.hrn i hi 20 (by norm_num)
  have r3 : (rEnv E i).en 3 = Prm.L n p := by
    show (if 3 < 47 then E.tn (20 + 3) i else 0) = _
    rw [ite_eq_left (by norm_num)]; exact hE.hrn i hi 3 (by norm_num)
  have r4 : (rEnv E i).en 4 = Prm.qQ n p := by
    show (if 4 < 47 then E.tn (20 + 4) i else 0) = _
    rw [ite_eq_left (by norm_num)]; exact hE.hrn i hi 4 (by norm_num)
  have r9 : (rEnv E i).en 9 = 1 := by
    show (if 9 < 47 then E.tn (20 + 9) i else 0) = _
    rw [ite_eq_left (by norm_num)]; exact hE.hrn i hi 9 (by norm_num)
  have c71 : (cEnv E 70 i).en 1 = Prm.qQ n p := by
    show (if 1 < 10 then E.tn (70 + 1) i else 0) = _
    rw [ite_eq_left (by norm_num)]; exact hE.hc1 i hi 1 (by norm_num)
  have c73 : (cEnv E 70 i).en 3 = Prm.bB n p := by
    show (if 3 < 10 then E.tn (70 + 3) i else 0) = _
    rw [ite_eq_left (by norm_num)]; exact hE.hc1 i hi 3 (by norm_num)
  have c81 : (cEnv E 80 i).en 1 = Prm.qQ n p := by
    show (if 1 < 10 then E.tn (80 + 1) i else 0) = _
    rw [ite_eq_left (by norm_num)]; exact hE.hc2 i hi 1 (by norm_num)
  have c83 : (cEnv E 80 i).en 3 = Prm.bB n p := by
    show (if 3 < 10 then E.tn (80 + 3) i else 0) = _
    rw [ite_eq_left (by norm_num)]; exact hE.hc2 i hi 3 (by norm_num)
  have hks := AddrR.kL_le n hi
  have hpre : (Rl n p (RS.rCh n p) i).nPre = 4 * (AddrR.kL n i + AddrR.sL n i + Prm.L n p) + Prm.L n p + 26 := by
    show 15 + Prm.L n p + 2 * (AddrC.kL n i + AddrC.sL n i + Prm.L n p + 1) +
      2 * (AddrC.kL n i + AddrC.sL n i + Prm.L n p) + 9 = _
    show 15 + Prm.L n p + 2 * (AddrR.kL n i + AddrR.sL n i + Prm.L n p + 1) +
      2 * (AddrR.kL n i + AddrR.sL n i + Prm.L n p) + 9 = _
    ring
  have hL := GateX.L_le n p
  have hq := GateX.qQ_le n p
  have hb := GateX.bB_le n p
  have hm : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega
  set Q := n + p + 1
  set N := 2 ^ n
  have hLm : Prm.L n p * fieldDeg n ≤ 191 * (Q * (n + 1)) := by
    calc Prm.L n p * fieldDeg n ≤ (191 * Q) * (n + 1) := Nat.mul_le_mul hL hm
      _ = 191 * (Q * (n + 1)) := by ring
  have hLs : (Prm.L n p + 1) * AddrR.sL n i ≤ 192 * (Q * N) := by
    calc (Prm.L n p + 1) * AddrR.sL n i ≤ (192 * Q) * N := Nat.mul_le_mul (by omega) (by omega)
      _ = 192 * (Q * N) := by ring
  have hQ1 : 1 ≤ Q := by omega
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hQN : Q ≤ Q * N := Nat.le_mul_of_pos_right _ hN1
  have hNQ : N ≤ Q * N := Nat.le_mul_of_pos_left _ hQ1
  have e : Q * (N + n + 1) = Q * N + Q * (n + 1) := by ring
  have hQn : Q ≤ Q * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold blkB gateB coefB
  rw [e17, e12, e11, r20, r3, r4, r9, c71, c73, c81, c83, hpre, e]
  omega


set_option maxHeartbeats 2000000 in
/-- **The flagged constants of the row stage**: `xpC fR … ≤ 11000000 · N² (N + p) v_{A.2}²`. -/
theorem progRBX_cnt_np :
    xpC fR (envWRBb n p (RS.rCh n p)) [] progRBX ≤ 11000000 * ((2 ^ n) ^ 2 * (2 ^ n + p) * vA2 n p ^ 2) := by
  have h1 := progRBX_cnt (envWRBb n p (RS.rCh n p))
  have hJ : (envWRBb n p (RS.rCh n p)).en 1 = Prm.J n := rfl
  have hK : (envWRBb n p (RS.rCh n p)).en 3 = Prm.K₁ n p := rfl
  rw [hJ, hK] at h1
  have h2 := sum_range_le (Prm.J n) (30000 * ((n + p + 1) * (2 ^ n + n + 1)))
    (fun i => blkB (envWRBb n p (RS.rCh n p)) i) fun i hi => blkB_le n p hi
  have hJn := Prm.J_le n
  have hK1 := GateX.K₁_le n p
  have hv : n + 1 ≤ vA2 n p := by unfold vA2; omega
  have hs := _root_.LinearQuerySynthesis.IBC.W12f.n1_le_N n
  set N := 2 ^ n
  set v := vA2 n p
  -- (n + p + 1) ≤ (N + p) (n + 1), N + n + 1 ≤ 2 N
  have hP : n + p + 1 ≤ (N + p) * v := by nlinarith
  have hN2 : N + n + 1 ≤ 2 * N := by omega
  have hnv : n ≤ v := by omega
  have hNv : 1 ≤ N := by omega
  -- J · 30000 · P (N + n + 1) ≤ 180 n · 30000 · (N + p) v · 2 N ≤ 10800000 · N (N + p) v²
  have a1 : Prm.J n * (30000 * ((n + p + 1) * (N + n + 1))) ≤
      (180 * v) * (30000 * (((N + p) * v) * (2 * N))) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hP hN2))
  have a2 : (180 * v) * (30000 * (((N + p) * v) * (2 * N))) = 10800000 * (N * (N + p) * v ^ 2) := by ring
  have a3 : N * (N + p) * v ^ 2 ≤ N ^ 2 * (N + p) * v ^ 2 := by
    have : N ≤ N ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  have a4 : 3 * Prm.K₁ n p ≤ 585 * ((N + p) * v) := by nlinarith
  have a5 : (N + p) * v ≤ N ^ 2 * (N + p) * v ^ 2 := by
    have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : v ≤ v ^ 2 := by nlinarith
    calc (N + p) * v = 1 * (N + p) * v := by ring
      _ ≤ N ^ 2 * (N + p) * v ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
  have hfin : 3 * Prm.K₁ n p + Prm.J n * (30000 * ((n + p + 1) * (N + n + 1))) ≤
      11000000 * (N ^ 2 * (N + p) * v ^ 2) := by omega
  have e : (2 ^ n) ^ 2 * (2 ^ n + p) * vA2 n p ^ 2 = N ^ 2 * (N + p) * v ^ 2 := rfl
  rw [e]
  omega

end W12d

end D12

end IBC

end LinearQuerySynthesis

