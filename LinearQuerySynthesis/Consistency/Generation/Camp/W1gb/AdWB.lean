import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.AdWCost

set_option autoImplicit false

/-!
**`adw_bounds`**: with `b = n + p + 1`, `W = dN n p = 4b + 64`, `DT = 3 vA2 n p + 30`: the table lengths and
the eight numbers of `prmAdW` are below `2^W`; the widths, offsets and `W` are below `2^DT`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gb

open Exec Gen W1jB Refined Refined.GenS Refined.Bin

theorem adw_bounds (n p : ℕ) :
    Prm.L n p + 1 ≤ 2 ^ dN n p ∧ Prm.qQ n p < 2 ^ dN n p ∧ 2 * (2 ^ n * 2 ^ n) < 2 ^ dN n p ∧
    8 < 2 ^ dN n p ∧ 2 * Prm.L n p + 4 ≤ 2 ^ (3 * vA2 n p + 30) ∧ dN n p < 2 ^ (3 * vA2 n p + 30) ∧
    estar (Prm.L n p) + fieldDeg n * (Prm.L n p * (Prm.L n p + 1)) + Prm.L n p * (Prm.L n p + 1) +
      Prm.L n p + 1 < 2 ^ (3 * vA2 n p + 30) ∧ fieldDeg n < 2 ^ (3 * vA2 n p + 30) ∧
    AddrP.nCh n p < 2 ^ dN n p ∧ WireP.nZ n p < 2 ^ dN n p ∧ Prm.J n * WireP.nZ n p < 2 ^ dN n p ∧
    OW.pH n p (RS.rCh n p) < 2 ^ dN n p ∧ Prm.J n < 2 ^ dN n p ∧
    estar (Prm.L n p) + fieldDeg n * (Prm.L n p * (Prm.L n p + 1)) < 2 ^ dN n p ∧
    estar (Prm.L n p) < 2 ^ dN n p ∧ fieldDeg n < 2 ^ dN n p := by
  obtain ⟨B, hB⟩ : ∃ B, B = n + p + 1 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Prm.L n p := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = fieldDeg n := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = Prm.J n := ⟨_, rfl⟩
  obtain ⟨es, hes⟩ : ∃ es, es = estar (Prm.L n p) := ⟨_, rfl⟩
  have bL : L ≤ 191 * B := by rw [hL, hB]; exact GateX.L_le n p
  have bm : m ≤ B := by rw [hm, hB]; exact GateX.m_le n p
  have bJ : J ≤ 180 * B := by rw [hJ, hB]; exact GateX.J_le n p
  have bes : es ≤ 383 * B := by rw [hes, hB]; exact GateX.es_le n p
  have bq : Prm.qQ n p ≤ 748 * B := by rw [hB]; exact GateX.qQ_le n p
  have bK := GateX.K₁_le n p
  have bD := GateX.D_le n p
  have bKh := GateX.Kh_le n p
  have bcJ : Prm.cJ n ≤ J + 1 := by rw [hJ]; exact clog_le_self _
  have brc : Nat.clog 2 (16384 * (n + p + 1)) ≤ 16384 * (n + p + 1) := clog_le_self _
  have hpH : OW.pH n p (RS.rCh n p) ≤ 200000 * B := by
    rw [pH_eq]
    show 5 * Prm.K₁ n p + 3 * Prm.qQ n p + Prm.cJ n + Prm.D n p + Prm.Kh n p +
      4 * (p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1))) + 16 ≤ _
    omega
  -- the powers
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ B := ⟨_, rfl⟩
  have hBt : B < t := by rw [ht]; exact Nat.lt_two_pow_self
  have ht1 : 1 ≤ t := by omega
  have hDN : dN n p = 4 * B + 64 := by rw [hB]; unfold dN; ring
  have h2DN : 2 ^ dN n p = 2 ^ 64 * (t * t * t * t) := by rw [hDN, pow_add, pow_mul', ← ht]; ring
  have htt : t ≤ t * t := Nat.le_mul_of_pos_right t ht1
  have httt : t * t ≤ t * t * t := Nat.le_mul_of_pos_right _ ht1
  have htttt : t * t * t ≤ t * t * t * t := Nat.le_mul_of_pos_right _ ht1
  have hNN : 2 ^ n * 2 ^ n ≤ t * t := by
    have : 2 ^ n ≤ t := by rw [ht]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.mul_le_mul this this
  obtain ⟨u, hu⟩ : ∃ u, u = 2 ^ vA2 n p := ⟨_, rfl⟩
  have hBu : B + 2 ≤ u := by
    rw [hu, hB]
    have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (n + p + 3)
    have h2 : 2 ^ Nat.clog 2 (n + p + 3) ≤ 2 ^ vA2 n p := Nat.pow_le_pow_right (by norm_num) (by unfold vA2; omega)
    omega
  have h2DT : 2 ^ (3 * vA2 n p + 30) = 2 ^ 30 * (u * u * u) := by rw [pow_add, pow_mul', ← hu]; ring
  have hBBB : B * B * B ≤ u * u * u := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hBB : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ (by omega)
  have hB2 : B ≤ B * B := Nat.le_mul_of_pos_right _ (by omega)
  have hB1 : 1 ≤ B * B := by
    have := Nat.mul_le_mul (show 1 ≤ B by omega) (show 1 ≤ B by omega); simpa using this
  have hBBt : B * B * B ≤ t * t * t := Nat.mul_le_mul (Nat.mul_le_mul hBt.le hBt.le) hBt.le
  have hLL : L * (L + 1) ≤ 36672 * (B * B) := by
    have := Nat.mul_le_mul bL (show L + 1 ≤ 192 * B by omega)
    calc L * (L + 1) ≤ 191 * B * (192 * B) := this
      _ = 36672 * (B * B) := by ring
  have hmLL : m * (L * (L + 1)) ≤ 36672 * (B * B * B) := by
    have := Nat.mul_le_mul bm hLL
    calc m * (L * (L + 1)) ≤ B * (36672 * (B * B)) := this
      _ = 36672 * (B * B * B) := by ring
  have hnZ : WireP.nZ n p = L * m + 1 := by rw [hL, hm]; show 1 + _ = _; omega
  have hLm : L * m ≤ 191 * (B * B) := by
    have := Nat.mul_le_mul bL bm
    calc L * m ≤ 191 * B * B := this
      _ = 191 * (B * B) := by ring
  have hJnZ : J * (L * m + 1) ≤ 34560 * (B * B * B) := by
    have := Nat.mul_le_mul bJ (show L * m + 1 ≤ 192 * (B * B) by omega)
    calc J * (L * m + 1) ≤ 180 * B * (192 * (B * B)) := this
      _ = 34560 * (B * B * B) := by ring
  have hnCh := nCh_eq n p
  rw [← hJ, ← hL, ← hm] at hnCh
  rw [← hes, ← hL, ← hm, ← hJ, h2DT, h2DN, hnZ, hnCh]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, by omega, ?_,
    by omega, by omega, by omega, by omega, by omega⟩
  · have : J * (1 + L * m) = J * (L * m + 1) := by ring
    omega
  · omega

end W1gb

end IBC

end LinearQuerySynthesis

