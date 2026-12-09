import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.ChainWord

/-! # Input promise: `Refined.ChainWord` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace WordB

open Exec CholE

section Bounds

variable {k s c : ℕ}

end Bounds

end WordB

namespace ChainC

open SLC XC Exec CholE

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {L m d₀ W Dτ : ℕ} {s : ℕ → ℕ}
  {Kf : (s : ℕ) → Bin.Code 𝔽 s m} {eS : ℕ → ℕ}

end ChainC

namespace Bin

namespace PrmB

open SLC XC WordB ChainC CholE Exec

variable (n p : ℕ)

/--
 **The gates of the history circuit**: at most `2 + 32 Wh² (415552 N³ + 38 N (2 + L m + e_*))`.
At fixed accuracy this is `O(N³ n²)`; at fixed `n` the second term grows like `p³`, and the whole
bound is `O(N² (N + p) (n + p)²)` (`history_gates_table`).
-/
theorem history_gates_w (hJ : 0 < Prm.J n) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
    (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
        (eS n p) (Prm.J n)).length ≤ 2 + 32 * Wh n p ^ 2 *
      (415552 * (2 ^ n) ^ 3 + 38 * 2 ^ n * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1)) :=
  (history_circuit_w n p hJ U Uin hU (fun _ => 0)).2.1.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (history_sum_le n p)) _)

/--
 **The history circuit within the bound of Eq. (A.9).** Its gate count is at most
`C N² (N + p + 1) (n + p + 1)²` with `C = 32 · 437440 · 11182² + 2`, the form of the manuscript's
arbitrary-accuracy bound `O(N² (N + log(1/ε)) log²(N/ε))` for `p = ⌈log₂(1/ε)⌉`.
-/
theorem history_gates_table_w (hJ : 0 < Prm.J n) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
    (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
        (eS n p) (Prm.J n)).length ≤
      (32 * 437440 * 11182 ^ 2 + 2) * ((2 ^ n) ^ 2 * (2 ^ n + p + 1) * (n + p + 1) ^ 2) := by
  have hg := history_gates_w n p hJ U Uin hU
  clear hU
  set N := 2 ^ n with hNdef
  set X := n + p + 1 with hX
  have hnN : n + 1 ≤ N := Nat.lt_two_pow_self
  have hN1 : 1 ≤ N := by omega
  have hW := Wh_le n p
  have hL := Prm.L_le' n p
  have hE : estar (Prm.L n p) ≤ 2 * Prm.L n p + 1 := clog_le (Nat.lt_two_pow_self.le)
  have hm : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega
  -- the inner sum
  have hLm : Prm.L n p * fieldDeg n ≤ 191 * X * N := by
    calc Prm.L n p * fieldDeg n ≤ (191 * X) * N :=
          Nat.mul_le_mul (by omega) (le_trans hm hnN)
      _ = _ := by ring
  have hXN : X ≤ N + p + 1 := by omega
  have hin : 1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1 ≤ 576 * X * N := by
    have : X * 1 ≤ X * N := Nat.mul_le_mul_left _ hN1
    nlinarith
  have hI : 415552 * N ^ 3 + 38 * N * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1) ≤
      437440 * (N ^ 2 * (N + p + 1)) := by
    have h1 : 38 * N * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1) ≤
        38 * N * (576 * X * N) := Nat.mul_le_mul_left _ hin
    have h2 : 38 * N * (576 * X * N) ≤ 21888 * (N ^ 2 * (N + p + 1)) := by
      have : N ^ 2 * X ≤ N ^ 2 * (N + p + 1) := Nat.mul_le_mul_left _ hXN
      nlinarith
    have h3 : 415552 * N ^ 3 ≤ 415552 * (N ^ 2 * (N + p + 1)) := by
      have : N ^ 3 = N ^ 2 * N := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    omega
  have hW2 : Wh n p ^ 2 ≤ 11182 ^ 2 * X ^ 2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hW 2
  have hY : 1 ≤ N ^ 2 * (N + p + 1) * X ^ 2 := by
    apply Nat.one_le_iff_ne_zero.2; positivity
  calc _ ≤ 2 + 32 * Wh n p ^ 2 * (415552 * N ^ 3 +
        38 * N * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1)) := hg
    _ ≤ 2 + 32 * (11182 ^ 2 * X ^ 2) * (437440 * (N ^ 2 * (N + p + 1))) :=
        Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ hW2) hI) _
    _ = 2 + (32 * 437440 * 11182 ^ 2) * (N ^ 2 * (N + p + 1) * X ^ 2) := by ring
    _ ≤ _ := by nlinarith

end PrmB

end Bin

end Refined

end LinearQuerySynthesis
