import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Arith
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Cards
set_option autoImplicit false

/-!
`K₁`, `D`, `Kh`, `rCh`, `fieldDeg n`, `estar L`, `∑ e_{u+1}` and `⌈log₂(L + 1)⌉` in the operations
of the scalar table (`Prm.lean`): sizes, sums, products and halvings.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TNC

variable (n p : ℕ)

theorem L_eq' : Prm.L n p = (p + 10 + Nat.size (Prm.J n)) / 2 := by
  rw [Prm.L, Prm.cJ, TNA.clog_two_succ]

theorem K1_size : Prm.K₁ n p =
    Nat.size (2 * ((Prm.L n p + 1) * 2 ^ n) + (p + 8 + Nat.size (Prm.J n)) / 2) := by
  have hL := L_eq' n p
  unfold Prm.K₁
  have e : 2 * (Prm.L n p + 1) * 2 ^ n + Prm.L n p =
      (2 * ((Prm.L n p + 1) * 2 ^ n) + (p + 8 + Nat.size (Prm.J n)) / 2) + 1 := by
    rw [show 2 * (Prm.L n p + 1) * 2 ^ n = 2 * ((Prm.L n p + 1) * 2 ^ n) by ring]
    omega
  rw [e, TNA.clog_two_succ]

theorem D_eq : Prm.D n p = p + 10 + Nat.size (Prm.J n) + 84 := by
  unfold Prm.D Prm.cJ
  rw [TNA.clog_two_succ]
  omega

theorem Kh_eq : Prm.Kh n p = Nat.size (Prm.qQ n p) := by
  unfold Prm.Kh
  rw [TNA.clog_two_succ]

theorem rCh_eq : rCh n p = p + 2 * Nat.size (16384 * (n + p) + 16383) + 97 := by
  show p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1)) = _
  rw [show 16384 * (n + p + 1) = (16384 * (n + p) + 16383) + 1 by ring, TNA.clog_two_succ]
  omega

theorem fieldDeg_eq : fieldDeg n = n + (if n = 0 then 1 else 0) := by
  unfold fieldDeg
  split_ifs <;> omega

theorem estar_size (L : ℕ) : estar L = Nat.size (2 * L) := by
  rw [estar, TNA.clog_two_succ]

theorem eSF_eq (L : ℕ) : eSF L = ∑ j ∈ Finset.range L, L / 2 ^ j := TNA.sum_eu L

theorem clogL (L : ℕ) : Nat.clog 2 (L + 1) = Nat.size L := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TNA.clog_two_succ, *]

end TNC

end GenA2

end RS

end Refined

end LinearQuerySynthesis
