import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafV
import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafDefs

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`prmV_get1`, `prmV_get2`, `prmV_get10`, `prmV_len`, `pw2_get`, `pw2_len`, ...). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

/-! ### Values -/

theorem prmV_get1 (n p : ℕ) : (prmV n p).getD 1 0 = ((Prm.L n p : ℕ) : ℤ) := rfl
theorem prmV_get2 (n p : ℕ) : (prmV n p).getD 2 0 = ((Prm.K₁ n p : ℕ) : ℤ) := rfl
theorem prmV_get10 (n p : ℕ) : (prmV n p).getD 10 0 = ((estar (Prm.L n p) : ℕ) : ℤ) := rfl
theorem prmV_len (n p : ℕ) : 10 < (prmV n p).length := by simp [prmV]

theorem pw2_get (k : ℕ) : (encL ((List.range (k + 1)).map (fun t => 2 ^ t))).getD k 0 = ((2 ^ k : ℕ) : ℤ) := by
  simp [encL, List.getD_eq_getElem?_getD]

theorem pw2_len (k : ℕ) : k < (encL ((List.range (k + 1)).map (fun t => 2 ^ t))).length := by
  simp [encL]

/-- The default wire of the degree test. -/
def dtDflt (k mb : ℕ) : LocW (k + mb + 4) (k + mb + 1) 1 (ldtG k mb) := .inr (.inr (.inr ⟨0, ldtG_pos k mb⟩))

/-- The default wire of the degree test, by its enumeration index. -/
theorem dt_dflt (k mb : ℕ) :
    ((Enum.equiv (dtDflt k mb) : Fin (Enum.card (LocW (k + mb + 4) (k + mb + 1) 1 (ldtG k mb)))) : ℕ) =
      2 * (k + mb + 1) + 3 := by
  simp [dtDflt, Enum.equiv, Enum.card]
  omega

theorem g4E_eq (n p i : ℕ) :
    g4E n p i = ECirc.map
      (nuDt (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl) ∘
        (Sum.elim (dtInX1 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
          (fieldDeg n) (Prm.K₁ n p)) Sum.inr :
          LocW (estar (Prm.L n p) + Prm.K₁ n p + 4) (estar (Prm.L n p) + Prm.K₁ n p + 1) 1
            (ldtG (estar (Prm.L n p)) (Prm.K₁ n p)) → _))
      (lpermCan (estar (Prm.L n p) + Prm.K₁ n p + 4) (estar (Prm.L n p) + Prm.K₁ n p + 1) 1
        (ldtG (estar (Prm.L n p)) (Prm.K₁ n p))
        (.inr (.inr (.inr ⟨0, ldtG_pos (estar (Prm.L n p)) (Prm.K₁ n p)⟩)))
        (ldtProg (estar (Prm.L n p)) (Prm.K₁ n p) (Prm.L n p) (-1))
        (ldtProg (estar (Prm.L n p)) (Prm.K₁ n p) (Prm.L n p) 1)
        (ldtO (estar (Prm.L n p)) (Prm.K₁ n p)) (ldtO (estar (Prm.L n p)) (Prm.K₁ n p))) := by
  unfold g4E g4XN
  rw [dtCX_eq, ecirc_map_map]
  rfl

theorem g4_vals_le (n p : ℕ) : estar (Prm.L n p) + Prm.K₁ n p + Prm.L n p + 1 ≤ 600 * (n + p + 1) := by
  have h1 := estar_le (Prm.L n p)
  have h2 := Elem.L_le_lin n p
  have h3 := Elem.K₁_le_lin n p
  omega

end GenA2

end RS

end Refined

end LinearQuerySynthesis
