import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.EnvBd
import LinearQuerySynthesis.Consistency.Generation.Camp.W1d.PermQ

set_option autoImplicit false

/-!
# The permutation stage at index width `vA2` (`TStageInV BdA2 vA2`)

The template is `PermQT.progQX` at `envQ n p` (`progQX_eval_envQ`). At index width `vA2` (see `SQv`, `le_pow_v`, `envQ_v`, `Mg_ge`, `bd10_lt`, `sq_ltv`, ...).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12f

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 Gen.PrmC

/--  **The permutation stage** (`SQ`, literally). -/
def SQv : TStage :=
  ⟨fun n p _ => WireQ.progQ n p, fun n p _ => WireQ.srcQ n p (RS.rCh n p), fun n p _ => WireQ.Wq n p,
    fun n p _ => WireQ.nInq n p, fun n p _ => WireQ.outq n p⟩

theorem le_pow_v {x k a c v e : ℕ} (hx : x ≤ k * 2 ^ (a * v)) (hk : k ≤ 2 ^ c) (h : c + a * v ≤ e) :
    x ≤ 2 ^ e :=
  calc x ≤ k * 2 ^ (a * v) := hx
    _ ≤ 2 ^ c * 2 ^ (a * v) := Nat.mul_le_mul_right _ hk
    _ = 2 ^ (c + a * v) := by rw [pow_add]
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h

/-! ### The numbers of `envQ` at the index width -/

theorem envQ_v (n p : ℕ) : EnvB (PermQT.envQ n p) (2 ^ (16 * vA2 n p)) := by
  obtain ⟨hb, hN⟩ := two_pow_v n p
  have hv := v_pos n p
  set v := vA2 n p
  have hX : 2 ^ (1 * v) = 2 ^ v := by rw [one_mul]
  have hW := GateX.Wh_le n p
  have hK := GateX.K₁_le n p
  have hJ := GateX.J_le n p
  have hL := GateX.L_le n p
  have hNm : AddrP.Nm n ≤ 2 ^ v := by show 2 ^ n ≤ _; omega
  have h2v : 2 ^ (2 * v) = 2 ^ v * 2 ^ v := by rw [two_mul, pow_add]
  have h1v : 2 ^ v ≤ 2 ^ (2 * v) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h0v : 1 ≤ 2 ^ v := Nat.one_le_two_pow
  refine envG_B ?_ (by simp) ?_ (by simp)
  · simp only [PermQT.prmQ, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact le_pow_v (v := v) (k := 11182) (a := 1) (c := 14) (by rw [hX]; show PrmB.Wh n p - 1 ≤ _; omega) (by norm_num)
        (by omega)
    · exact le_pow_v (v := v) (k := 195) (a := 1) (c := 8) (by rw [hX]; omega) (by norm_num) (by omega)
    · exact le_pow_v (v := v) (k := 1) (a := 1) (c := 0) (by rw [hX]; omega) (by norm_num) (by omega)
    · have hJN : Prm.J n * AddrP.Nm n ≤ 180 * 2 ^ (2 * v) := by
        rw [h2v, ← Nat.mul_assoc]
        exact Nat.mul_le_mul (by omega) hNm
      exact le_pow_v (v := v) (k := 512) (a := 2) (c := 9) (by unfold WireQ.nInq; omega) (by norm_num) (by omega)
    · exact le_pow_v (v := v) (k := 8) (a := 1) (c := 3) (by rw [hX]; show 2 * 2 ^ n + 7 ≤ _; omega) (by norm_num)
        (by omega)
    · exact le_pow_v (v := v) (k := 180) (a := 1) (c := 8) (by rw [hX]; omega) (by norm_num) (by omega)
    · exact le_pow_v (v := v) (k := 191) (a := 1) (c := 8) (by rw [hX]; omega) (by norm_num) (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro l (rfl | rfl) x hx
    · simp at hx
    · simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have := AddrP.nl_le n hi
      have e : WireQ.nlq n i = dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) := rfl
      exact le_pow_v (v := v) (k := 1) (a := 1) (c := 0) (by rw [hX, e]; omega) (by norm_num) (by omega)

theorem Mg_ge (n p : ℕ) {a : ℕ} (ha : a ≤ 2000) : 2 ^ (a * vA2 n p) ≤ Mg n p :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul ha (v_le_Tb n p))

/-- `bd M (10, 2) < 2^(4004 Z)` for `M ≤ 2^(2000 Z)`. -/
theorem bd10_lt {M Z : ℕ} (hZ : 1 ≤ Z) (hM : M ≤ 2 ^ (2000 * Z)) : bd M (10, 2) < 2 ^ (4004 * Z) := by
  have h1 : M ^ 2 ≤ 2 ^ (4000 * Z) := by
    calc M ^ 2 ≤ (2 ^ (2000 * Z)) ^ 2 := Nat.pow_le_pow_left hM 2
      _ = 2 ^ (4000 * Z) := by rw [← pow_mul]; ring_nf
  have h2 : 10 < 2 ^ (4 * Z) := lt_of_lt_of_le (show 10 < 2 ^ 4 by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  show 10 * M ^ 2 < _
  calc 10 * M ^ 2 ≤ 10 * 2 ^ (4000 * Z) := Nat.mul_le_mul_left _ h1
    _ < 2 ^ (4 * Z) * 2 ^ (4000 * Z) := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    _ = 2 ^ (4004 * Z) := by rw [← pow_add]; ring_nf

/-- **The two-width bound of the permutation stage** at `(4004 vA2, 4004 Tb)`. -/
theorem sq_ltv (n p : ℕ) : xpLtV (PermQT.envQ n p) (4004 * vA2 n p) (4004 * Prm.Tb n p) [] PermQT.progQX := by
  have hv := v_pos n p
  have hs := envQ_v n p
  have hb := (W12fE.envQ_ok n p).1
  refine xpLtV_of_cdA_nil Nat.one_le_two_pow (Mg_ge n p (by norm_num)) hs.1 hb PermQT.progQX ?_ ?_
  · rw [PermQT.progQX_cdA]
    exact bd10_lt hv (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [PermQT.progQX_cdA]
    exact bd10_lt (by have := v_le_Tb n p; omega) le_rfl

/-! ### The cost -/

/-- A monomial `N^a B^b v^c` (`a ≤ 2`, `b ≤ 1`, `c ≤ 2`) is at most `N² B v²`. -/
theorem mono_le {N B v a b c : ℕ} (hN : 1 ≤ N) (hB : 1 ≤ B) (hv : 1 ≤ v) (ha : a ≤ 2) (hb : b ≤ 1)
    (hc : c ≤ 2) : N ^ a * B ^ b * v ^ c ≤ N * N * B * (v * v) :=
  calc N ^ a * B ^ b * v ^ c ≤ N ^ 2 * B ^ 1 * v ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hN ha) (Nat.pow_le_pow_right hB hb))
          (Nat.pow_le_pow_right hv hc)
    _ = N * N * B * (v * v) := by ring

/-- The operations and the word length of the permutation stage within `10⁷ N² (N + p) vA2²`. -/
theorem sq_ob_le (n p : ℕ) :
    RT.XP.ob (PermQT.envQ n p) [] PermQT.progQX + WireQ.Wq n p + 1 ≤ 10 ^ 7 * QB n p := by
  have hob := PermQT.progQX_ob_envQ n p
  have hJ0 := Prm.J_le n
  have hnv := n_le_v n p
  have hv := v_pos n p
  have hK := GateX.K₁_le n p
  have hW := GateX.Wh_le n p
  have hN := one_le_N n
  have hbB := b_le_B n p
  have hQ : QB n p = 2 ^ n * 2 ^ n * (2 ^ n + p) * (vA2 n p * vA2 n p) := by unfold QB; ring
  have hNm : AddrP.Nm n = 2 ^ n := rfl
  rw [hNm] at hob
  rw [hQ]
  set N := 2 ^ n
  set v := vA2 n p
  set B := N + p
  have hJ : Prm.J n ≤ 180 * v := by omega
  have hBq : WireQ.Bq n ≤ 9 * N := by show 2 * N + 7 ≤ _; omega
  have hK' : Prm.K₁ n p ≤ 195 * B := by omega
  have hB1 : 1 ≤ B := by omega
  have t0 : 1 ≤ N * N * B * (v * v) := by
    have := mono_le hN hB1 hv (a := 0) (b := 0) (c := 0) (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  have t1 : Prm.J n ≤ 180 * (N * N * B * (v * v)) := by
    have := mono_le hN hB1 hv (a := 0) (b := 0) (c := 1) (by norm_num) (by norm_num) (by norm_num)
    simp only [pow_zero, pow_one, one_mul] at this
    calc Prm.J n ≤ 180 * v := hJ
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have t2 : Prm.J n * WireQ.Bq n ≤ 1620 * (N * N * B * (v * v)) := by
    calc Prm.J n * WireQ.Bq n ≤ (180 * v) * (9 * N) := Nat.mul_le_mul hJ hBq
      _ = 1620 * (N ^ 1 * B ^ 0 * v ^ 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (mono_le hN hB1 hv (by norm_num) (by norm_num) (by norm_num))
  have t3 : Prm.J n * WireQ.Bq n * N ≤ 1620 * (N * N * B * (v * v)) := by
    calc Prm.J n * WireQ.Bq n * N ≤ (180 * v) * (9 * N) * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul hJ hBq)
      _ = 1620 * (N ^ 2 * B ^ 0 * v ^ 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (mono_le hN hB1 hv (by norm_num) (by norm_num) (by norm_num))
  have t4 : Prm.J n * WireQ.Bq n * Prm.K₁ n p ≤ 315900 * (N * N * B * (v * v)) := by
    calc Prm.J n * WireQ.Bq n * Prm.K₁ n p ≤ (180 * v) * (9 * N) * (195 * B) :=
          Nat.mul_le_mul (Nat.mul_le_mul hJ hBq) hK'
      _ = 315900 * (N ^ 1 * B ^ 1 * v ^ 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (mono_le hN hB1 hv (by norm_num) (by norm_num) (by norm_num))
  have t5 : WireQ.Wq n p + 1 ≤ 11183 * (N * N * B * (v * v)) := by
    have := mono_le hN hB1 hv (a := 0) (b := 1) (c := 0) (by norm_num) (by norm_num) (by norm_num)
    simp only [pow_zero, pow_one, one_mul, mul_one] at this
    have h1 : WireQ.Wq n p + 1 ≤ 11183 * B := by show PrmB.Wh n p + 1 ≤ _; omega
    exact h1.trans (Nat.mul_le_mul_left _ this)
  omega

end W12f

end IBC

end LinearQuerySynthesis

