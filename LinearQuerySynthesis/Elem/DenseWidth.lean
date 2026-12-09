/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.DenseCost

/-!
# Corollary D.2 in elementary gates: the number of wires

The wires of the compiled circuit `circE` are the register in binary (`DgW`), one pool of clean
wires per gate (`PoolD`), the word buffer of the lookups, the address wire and the response.

* `kh_cube_le`: `(k + 3)² (6k + 17) ≤ 400 · 4^{k-1}`; with `2^{Kh - 1} ≤ q` (`two_pow_Kh_pred_le`)
  it bounds the work wires of the mask flip, `xG_le`.
* `wire_poly`: the count as a polynomial, bounded by `4000 N³` for `N ≥ 22`.
* **`card_wires_le`**: at most `4000 K₂³` wires, `K₂ = 2⌈log₂ D⌉ + 5e + 22`.

The manuscript's width `O(log D + log(1/η))` (Corollary D.2) is that of the register (`Dense.card_regG`).
Here each classical gate is a let-program compiled with `O(W² s)` work wires (`letCirc_spec`), `W` the
word width and `s` the size of the program, so the count is cubic.
-/

set_option synthInstance.maxSize 4096

namespace LinearQuerySynthesis

namespace Elem

open _root_.LinearQuerySynthesis.Dense Exec

theorem kh_cube_le (k : ℕ) : (k + 3) ^ 2 * (6 * k + 17) ≤ 400 * 4 ^ (k - 1) := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h4 : 4 ^ (n + 1 - 1) = 4 * 4 ^ (n - 1) := by
        rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]; ring
      have h : (n + 1 + 3) ^ 2 * (6 * (n + 1) + 17) ≤ 4 * ((n + 3) ^ 2 * (6 * n + 17)) := by
        ring_nf; omega
      rw [h4]
      calc _ ≤ 4 * ((n + 3) ^ 2 * (6 * n + 17)) := h
        _ ≤ 4 * (400 * 4 ^ (n - 1)) := Nat.mul_le_mul_left 4 ih
        _ = 400 * (4 * 4 ^ (n - 1)) := by ring

variable {D e : ℕ} [NeZero D]

omit [NeZero D] in
theorem two_pow_Kh_pred_le : 2 ^ (Kh D e - 1) ≤ q D e := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := q D e + 1) (by unfold q; omega)
  rw [Nat.pred_eq_sub_one] at h
  unfold Kh
  omega

omit [NeZero D] in
/-- The work wires of the mask flip. -/
theorem xG_le : xG D e ≤ 2 + 2400 * q D e ^ 3 := by
  have h1 := kh_cube_le (Kh D e)
  have h2 : 4 ^ (Kh D e - 1) ≤ q D e ^ 2 := by
    have : (4 : ℕ) ^ (Kh D e - 1) = (2 ^ (Kh D e - 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    exact Nat.pow_le_pow_left two_pow_Kh_pred_le 2
  have h3 : (Kh D e + 3) ^ 2 * (6 * Kh D e + 17) ≤ 400 * q D e ^ 2 :=
    h1.trans (Nat.mul_le_mul_left _ h2)
  unfold xG
  calc 2 + 6 * xWd D e ^ 2 * (q D e * (6 * Kh D e + 17)) =
        2 + 6 * q D e * ((Kh D e + 3) ^ 2 * (6 * Kh D e + 17)) := by
        simp only [xWd]; ring
    _ ≤ 2 + 6 * q D e * (400 * q D e ^ 2) := by gcongr
    _ = 2 + 2400 * q D e ^ 3 := by ring

/-- **The count of the wires as a polynomial**, at most `4000 N³` when every parameter is at most
`N` and `N ≥ 22`. -/
theorem wire_poly {N K₁ q K₂ Kh bP bF X : ℕ} (h1 : K₁ ≤ N) (h2 : q ≤ N) (h3 : K₂ ≤ N)
    (h4 : Kh ≤ N) (h5 : bP ≤ N) (h6 : bF ≤ N) (hX : X ≤ 2 + 2400 * q ^ 3) (hN : 22 ≤ N) :
    K₁ + (K₁ + (K₂ + (Kh + bF) + K₁)) + (q + 1) +
        (K₁ + K₁ + ((K₁ + K₁) * (K₁ + 3) + (2 + 6 * (K₁ + 4) ^ 2 * (6 * K₁ + 13))) +
          (K₂ + q + ((K₂ + q) * (3 * K₂ + 3) +
              (2 + 6 * (3 * K₂ + 4) ^ 2 * (3 * K₂ + 3 * q + 30))) +
            (bP + (K₂ * (K₂ + 2) + ((2 + 6 * (K₂ + 3) ^ 2 * (3 * K₂ + 11)) + 1)) +
              (bF + ((K₂ + bF + q) * (3 * K₂ + 3) +
                  (2 + 6 * (3 * K₂ + 4) ^ 2 * (3 * K₂ + 3 * q + bF + 40))) +
                (Kh + q + ((Kh + q) * (Kh + 2) + X) +
                  ((q + 1) * (q + 3) + ((2 + 6 * (q + 4) ^ 2 * (3 * q + 7)) + 1))))))) +
      (K₁ + (K₂ + (Kh + bF)) + 1 + 1) ≤ 4000 * N ^ 3 := by
  have hX' : X ≤ 2 + 2400 * N ^ 3 := hX.trans (by gcongr)
  calc _ ≤ N + (N + (N + (N + N) + N)) + (N + 1) +
        (N + N + ((N + N) * (N + 3) + (2 + 6 * (N + 4) ^ 2 * (6 * N + 13))) +
          (N + N + ((N + N) * (3 * N + 3) +
              (2 + 6 * (3 * N + 4) ^ 2 * (3 * N + 3 * N + 30))) +
            (N + (N * (N + 2) + ((2 + 6 * (N + 3) ^ 2 * (3 * N + 11)) + 1)) +
              (N + ((N + N + N) * (3 * N + 3) +
                  (2 + 6 * (3 * N + 4) ^ 2 * (3 * N + 3 * N + N + 40))) +
                (N + N + ((N + N) * (N + 2) + (2 + 2400 * N ^ 3)) +
                  ((N + 1) * (N + 3) + ((2 + 6 * (N + 4) ^ 2 * (3 * N + 7)) + 1))))))) +
      (N + (N + (N + N)) + 1 + 1) := by gcongr
    _ ≤ 4000 * N ^ 3 := by
      have a : 22 * N ^ 2 ≤ N ^ 3 := by
        calc 22 * N ^ 2 ≤ N * N ^ 2 := Nat.mul_le_mul_right _ hN
          _ = N ^ 3 := by ring
      have b : 22 * N ≤ N ^ 2 := by
        calc 22 * N ≤ N * N := Nat.mul_le_mul_right _ hN
          _ = N ^ 2 := by ring
      ring_nf
      omega

omit [NeZero D] in
/-- **The number of wires** of the circuit of Corollary D.2 in elementary gates: at most
`4000 K₂³`, `K₂ = 2⌈log₂ D⌉ + 5e + 22`. -/
theorem card_wires_le : Fintype.card (CW (WD D e) (KD D e) Unit) ≤ 4000 * K₂ D e ^ 3 := by
  simp only [CW, WD, PoolD, DgW, DecA, SubA, PhA, DgA, XorA, N0A, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hq : q D e ≤ K₂ D e := q_le_K₂
  have hK₁ : K₁ D ≤ K₂ D e := by unfold K₂ q K₁; omega
  have hKh : Kh D e ≤ K₂ D e := Kh_le_q.trans hq
  have hbP : bP e ≤ K₂ D e := by unfold K₂ q bP; omega
  have hbF : bF e ≤ K₂ D e := by unfold K₂ q bP bF; omega
  have hN : 22 ≤ K₂ D e := by unfold K₂ q bP; omega
  have e1 : decWd D - 1 = K₁ D + 3 := by simp only [decWd]; omega
  have e2 : subWd D e - 1 = 3 * K₂ D e + 3 := by simp only [subWd]; omega
  have e3 : phWd D e - 1 = K₂ D e + 2 := by simp only [phWd]; omega
  have e5 : xWd D e - 1 = Kh D e + 2 := by simp only [xWd]; omega
  have e6 : nWd D e - 1 = q D e + 3 := by simp only [nWd]; omega
  simp only [e1, e2, e3, e5, e6]
  simp only [decG, subG, phG, dG, nG, KD, Kx, decWd, subWd, phWd, dWd, nWd]
  exact wire_poly hK₁ hq le_rfl hKh hbP hbF xG_le hN

end Elem

end LinearQuerySynthesis
