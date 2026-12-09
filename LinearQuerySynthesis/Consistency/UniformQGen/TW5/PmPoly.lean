import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Cards
import LinearQuerySynthesis.Refined.ParamX

set_option autoImplicit false

/-! Supporting definitions and lemmas (`J_polyP`, `locW_polyP`, `rCh_le'`, `KE_le`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Bin

theorem J_polyP : ∃ C j : ℕ, ∀ n p : ℕ, Prm.J n ≤ C * (n + p + 1) ^ j :=
  ⟨180, 1, fun n p => by rw [pow_one]; exact GateX.J_le n p⟩

theorem locW_polyP : ∃ C j : ℕ, ∀ n p : ℕ, OW.locW n p ≤ C * (n + p + 1) ^ j :=
  ⟨1528, 1, fun n p => by
    have h1 := GateX.K₁_le n p
    have h2 := GateX.qQ_le n p
    rw [pow_one]; show 4 * Prm.K₁ n p + Prm.qQ n p ≤ _; omega⟩

theorem rCh_le' (n p : ℕ) : rCh n p ≤ 32866 * (n + p + 1) := by
  show p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ _
  have := Nat.clog_le_of_le_pow (b := 2) (Nat.lt_two_pow_self (n := 16384 * (n + p + 1))).le
  omega

theorem KE_le (n p : ℕ) : KE n p ≤ 140000 * (n + p + 1) := by
  show Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) ≤ _
  rw [TNC.card_KW]
  unfold TNC.kwF
  have := GateX.K₁_le n p; have := GateX.qQ_le n p; have := GateX.Kh_le n p
  have := GateX.D_le n p; have := rCh_le' n p
  omega

end GenA2

end RS

end Refined

end LinearQuerySynthesis

