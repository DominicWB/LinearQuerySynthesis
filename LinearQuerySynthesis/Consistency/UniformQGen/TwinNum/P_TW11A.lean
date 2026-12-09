import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Iface4D
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Pw2

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`pw2_twin`, `νc_injective`, `νr_injective`, `inj_twin`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW11

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW

/--  **Iface3 `pw2_twin`**, from `pw2P_twin` (explicit `C = 2^22`, `j = 2`). -/
theorem pw2_twin :
    NPTwin fun n p => encL ((List.range (estar (Prm.L n p) + 1)).map (fun t => 2 ^ t)) :=
  ⟨TN.pw2P, 2 ^ 22, 2, fun n p => TN.pw2P_twin n p⟩

/-- `νc` is injective at every level (stronger: no `i ≤ J`). -/
theorem νc_injective (n p i : ℕ) : Function.Injective (νc n p i) := by
  unfold νc nuPc
  exact (num_injective.comp (poolInl (W := WRE n p (i + 1)) (P := WPE n p)
    (Q := QA (rCh n p) (Prm.L n p))).injective).comp
    ((ιCX _ _ _ _ _ _ _ _ _ _).injective.comp (xwE _).injective)

/-- `νr` is injective at every level (stronger: no `i ≤ J`). -/
theorem νr_injective (n p i : ℕ) : Function.Injective (νr n p i) := by
  unfold νr nuPr
  exact (num_injective.comp (poolInl (W := WRE n p (i + 1)) (P := WPE n p)
    (Q := QA (rCh n p) (Prm.L n p))).injective).comp
    ((ιRX _ _ _ _ _ _ _ _ _ _).injective.comp (xwE _).injective)

/-- **Iface4 `inj_twin`.** -/
theorem inj_twin :
    (∀ n p i, i ≤ Prm.J n → Function.Injective (νc n p i)) ∧
      (∀ n p i, i ≤ Prm.J n → Function.Injective (νr n p i)) :=
  ⟨fun n p i _ => νc_injective n p i, fun n p i _ => νr_injective n p i⟩

end TW11

end GenA2

end RS

end Refined

end LinearQuerySynthesis

