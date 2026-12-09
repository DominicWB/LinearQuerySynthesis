import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcEq
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcOut
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IDefs2

set_option autoImplicit false
set_option synthInstance.maxSize 8192

/-!
The cards the builder needs, as arithmetic in the entries of `prmV` (`card_EWXE`, `card_WRE`,
`cWE_eq`), the entries read (`prmV_get`), and the builder's rows at these numbers (`rowZ_eq`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ NumL IBC IBC.LP IBC.LP.TW5

section Cards

variable (n p : ℕ)

/-- `S`, the card of the scratch wires. -/
noncomputable def SE : ℕ :=
  2 * Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) + Prm.qQ n p + rCh n p + 3

theorem card_EWXE : Enum.card (EWXE n p) =
    3 * Prm.K₁ n p + Enum.card (GridQ.GW (Prm.L n p) (fieldDeg n)) + 2 + 2 * SE n p := by
  simp only [EWXE, EWX, SWX, FWW, card_sum', card_fin', SE]
  ring

theorem card_WRE_succ (i : ℕ) : Enum.card (WRE n p (i + 1)) = Enum.card (EWXE n p) + Enum.card (WRE n p i) :=
  rfl

theorem card_WRE : ∀ i, Enum.card (WRE n p i) = Enum.card (WRE n p 0) + i * Enum.card (EWXE n p)
  | 0 => by simp
  | i + 1 => by rw [card_WRE_succ, card_WRE i]; ring

theorem cWE_eq : cWE n p = Enum.card (WRE n p 0) + Prm.J n * Enum.card (EWXE n p) + Enum.card (WPE n p) +
    Enum.card (QA (rCh n p) (Prm.L n p)) := by
  have e : cWE n p = Enum.card (WRE n p (Prm.J n)) + (Enum.card (WPE n p) + Enum.card (QA (rCh n p) (Prm.L n p))) :=
    rfl
  rw [e, card_WRE]; ring

theorem length_prmV : (prmV n p).length = 28 := by
  simp [prmV, stPoolParts, encL]

theorem prmV_get :
    (prmV n p).getD 0 0 = (Prm.J n : ℤ) ∧ (prmV n p).getD 2 0 = (Prm.K₁ n p : ℤ) ∧
    (prmV n p).getD 4 0 = (Prm.qQ n p : ℤ) ∧ (prmV n p).getD 6 0 = (rCh n p : ℤ) ∧
    (prmV n p).getD 7 0 = (KE n p : ℤ) ∧ (prmV n p).getD 11 0 = (Enum.card (EWXE n p) : ℤ) ∧
    (prmV n p).getD 12 0 = (Enum.card (WRE n p 0) : ℤ) ∧ (prmV n p).getD 15 0 = (Enum.card (WPE n p) : ℤ) ∧
    (prmV n p).getD 16 0 = (Enum.card (QA (rCh n p) (Prm.L n p)) : ℤ) ∧
    (prmV n p).getD 19 0 = (OW.jW n : ℤ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The builder's rows at the chain's numbers are the full rows `rowsE`.** -/
theorem rowZ_eq :
    rowZ (Prm.J n) (OW.jW n) (Enum.card (EWXE n p)) (Prm.K₁ n p) (Prm.qQ n p)
      (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (Enum.card (GridQ.GW (Prm.L n p) (fieldDeg n))) (SE n p) (AE n p) = rowsE n p := by
  funext c
  simp only [rowZ, rowsE, rowN]
  refine List.map_congr_left fun a _ => ?_
  exact congrArg (Prod.mk a) (codeZ_eq (apE n p) (S := SE n p) rfl (c / 8) (c % 8) a)

end Cards

end GenA2

end RS

end Refined

end LinearQuerySynthesis

