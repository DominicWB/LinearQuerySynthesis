import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IDefs2
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.PTw

set_option autoImplicit false
set_option maxRecDepth 100000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IfaceP2` (`KE_poly_pf`, `locW_poly_pf`, `J_poly_pf`, `gNT_twin_pf`, `pTgtT_twin_pf`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW Bin TN TNC

/-! ### Polynomial bounds -/

theorem KE_poly_pf : ∃ C j : ℕ, ∀ n p : ℕ, KE n p ≤ C * (n + p + 1) ^ j := by
  refine ⟨3247, 1, fun n p => ?_⟩
  have e : KE n p = kmN n p := by
    show Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) = _
    rw [card_KW]
  rw [e, ← f46]
  exact gv_bd n p 46 3247 1 (by decide)

theorem locW_poly_pf : ∃ C j : ℕ, ∀ n p : ℕ, OW.locW n p ≤ C * (n + p + 1) ^ j := by
  refine ⟨1518, 1, fun n p => ?_⟩
  have h1 := gv_bd n p 22 193 1 (by decide)
  have h2 := gv_bd n p 26 746 1 (by decide)
  rw [f22] at h1
  rw [f26] at h2
  show 4 * Prm.K₁ n p + Prm.qQ n p ≤ _
  simp only [pow_one] at h1 h2 ⊢
  omega

theorem J_poly_pf : ∃ C j : ℕ, ∀ n p : ℕ, Prm.J n ≤ C * (n + p + 1) ^ j := by
  refine ⟨180, 1, fun n p => ?_⟩
  have := Prm.J_le n
  rw [pow_one]
  omega

/-! ### The numbering of the row permutation -/

theorem gNT_twin_pf : NPITwin fun n p i _ => gNT n p i := TNC.gNT_twinP

theorem pTgtT_twin_pf : NPITwin fun n p i _ => pTgtT n p i := TNC.pTgtT_twinP

end GenA2

end RS

end Refined

end LinearQuerySynthesis

