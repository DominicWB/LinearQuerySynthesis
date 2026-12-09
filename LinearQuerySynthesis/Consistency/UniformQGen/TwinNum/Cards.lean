import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Arith
import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Arith
import LinearQuerySynthesis.Consistency.UniformQGen.W3h.Iface
import LinearQuerySynthesis.Consistency.UniformQGen.W3f.U5Port
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Cards

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
Every card the chain's numbers need, as an explicit polynomial in the parameters
(`K₁ q Kh r β L nR mb`), `estar L`, `eSF L = ∑_{u < L} e_{u+1}` and `2^Kh`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TNC

open Elem Elem.GenQ NatW PrepGW Bin



variable (K₁ q Kh r β L nR mb : ℕ)


theorem card_GW : Enum.card (GridQ.GW L nR) = estar L + nR * eSF L := by
  show estar L + Enum.card ((u : Fin L) × Fin nR × Fin (eu L (↑u + 1))) = _
  rw [card_sigma]


theorem card_SWX : Enum.card (SWX K₁ (CoefW.KW q Kh r β) q r) = swxF K₁ q Kh r β := by
  simp only [Enum.card_sum, Enum.card_fin]
  simp only [card_KW, swxF, kwF]
  omega
















/-! ### At the chain's parameters -/

section Chain

variable (n p : ℕ)

abbrev awN : ℕ := Nat.size (Prm.J n) + 3 + 4 * Prm.K₁ n p + Prm.qQ n p
abbrev wlN (i : ℕ) : ℕ := i * ewxN n p + twrxN n p + wpeN n p + qaN n p
abbrev ctopN : ℕ := wlN n p (Prm.J n) + kmN n p + awN n p + 1




theorem card_WL (i : ℕ) : Enum.card (WL n p i) = wlN n p i := by
  show Enum.card (WRE n p i) + (Enum.card (WPE n p) + Enum.card (QA (rCh n p) (Prm.L n p))) = _
  rw [card_WRE, card_WPE, card_QA]; ring

theorem KM_eq : OW.KM n p (rCh n p) = kmN n p := by
  show Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) = _
  rw [card_KW]

theorem card_AW : Enum.card (AW n p) = awN n p := by
  show OW.jW n + 3 + OW.locW n p = _
  simp only [OW.jW, OW.locW, awN]
  ring

theorem card_CTop : Enum.card (CTop n p) = ctopN n p := by
  show Enum.card (WL n p (Prm.J n)) + ((OW.KM n p (rCh n p) + Enum.card (AW n p)) + 1) = _
  rw [card_WL, KM_eq, card_AW]; ring

theorem card_compl_range {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} (dW : Fin m ↪ X) :
    Fintype.card {x // ∀ j, dW j ≠ x} = Fintype.card X - m := by
  have h1 : Fintype.card {x // ∀ j, dW j ≠ x} = Fintype.card {x // ¬ (∃ j, dW j = x)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by simp))
  rw [h1, Fintype.card_subtype_compl]
  congr 1
  have h2 := Fintype.card_congr (Equiv.ofInjective dW dW.injective)
  rw [Fintype.card_fin] at h2
  convert h2.symm
  exact Iff.rfl

end Chain

end TNC

end GenA2

end RS

end Refined

end LinearQuerySynthesis
