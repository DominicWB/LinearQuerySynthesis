import LinearQuerySynthesis.Consistency.UniformQGen.TW12.Lay
import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.LayT

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-!
* `νT_inl`, `νT_inr`: TrmIface's `νT` is `num` on the terminal wires `TWrX`, then the pool `TPoolX`.
* **`νTP_lay`**: the terminal preparation's numbering `νTP n p` has layout `(2 K₁ + 2, |TWrX|)` (its
  scratch sits after the index `K₁`, the tag `MixW K₁ 0` and the attenuation flag; its pool `PrepA` is the
  first part of `TPoolX`).
* **`mixT_runs`**: the mixed exchange table is three runs: the tag `[K₁, 2 K₁]`, the label word
  `[2 K₁ + 2, 3 K₁ + 1]`, the exchange's ancillas after `PrepA` in the pool.
* `νTP_injective`, `νTM_injective`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW12

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW PrepG TwinRC TwinLX LX CopyW TW11

section T

variable (n p : ℕ)










/-- `νTM` is injective. -/
theorem νTM_injective : Function.Injective (νTM n p) := by
  have hfg : ∀ a b, LX.lpMixIn (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (Prm.K₁ n p) 0 (P := TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) a ≠
      (Sum.inr ∘ tpMxX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) b := by
    intro a b h
    simp only [LX.lpMixIn, pMixIn, Function.Embedding.coeFn_mk, pMixInF, Function.comp_apply] at h
    split_ifs at h
  exact (νT_injective n p).comp ((ιTX _ _ _ _ _ _).injective.comp (Sum.inl_injective.comp
    ((LX.lpMixIn _ _ _).injective.sumElim (Sum.inr_injective.comp (tpMxX _ _ _ _ _).injective) hfg)))

end T

end TW12

end GenA2

end RS

end Refined

end LinearQuerySynthesis
