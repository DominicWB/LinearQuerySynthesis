import LinearQuerySynthesis.Consistency.UniformQGen.TW17.Top

set_option autoImplicit false

/-!
* `L_le`, `estar_le`, `fieldDeg_le`: `L ≤ 191 N`, `e_* ≤ 383 N`, `nR ≤ N` for `N = n + p + 1`.
* `Wcore_mono`, `Wcore_le`: the work of the grid is at most `250000 Y^4` when every size is at most
  `Y ≥ 1`.
* `pow_le_pow_N`: `N^a ≤ N^b` for `a ≤ b`, `N ≥ 1`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW17

theorem clog_le_self (x : ℕ) : Nat.clog 2 x ≤ x :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

theorem L_le (n p : ℕ) : Prm.L n p ≤ 191 * (n + p + 1) := by
  have h1 := Prm.J_le n
  have h2 : Prm.cJ n ≤ Prm.J n + 1 := clog_le_self _
  have h3 : Prm.L n p ≤ p + 10 + Prm.cJ n := Nat.div_le_self _ _
  omega

theorem estar_le (L : ℕ) : estar L ≤ 2 * L + 1 := clog_le_self _

theorem fieldDeg_le (n : ℕ) : fieldDeg n ≤ n + 1 := by
  unfold fieldDeg
  omega

theorem Wcore_mono {L nR M E Y : ℕ} (hL : L ≤ Y) (hn : nR ≤ Y) (hM : M ≤ Y) (hE : E ≤ Y) :
    Wcore L nR M E ≤ Wcore Y Y Y Y := by
  unfold Wcore WuB Wsb Wws
  gcongr

theorem Wcore_le (Y : ℕ) (hY : 1 ≤ Y) : Wcore Y Y Y Y ≤ 250000 * Y ^ 4 := by
  unfold Wcore WuB Wsb Wws
  have h1 : Y ≤ Y ^ 4 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by norm_num)
  have h2 : Y ^ 2 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by norm_num)
  have h3 : Y ^ 3 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by norm_num)
  have h0 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ hY
  ring_nf
  nlinarith

theorem pow_le_pow_N {N a b : ℕ} (hN : 1 ≤ N) (h : a ≤ b) : N ^ a ≤ N ^ b := Nat.pow_le_pow_right hN h

end TW17

end GenA2

end RS

end Refined

end LinearQuerySynthesis
