import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.IfaceBCore
set_option autoImplicit false

/-! Supporting definitions and lemmas (`lpMixC_eq`). -/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP Elem SLC Refined Refined.LX Refined.RS TwinRC

namespace TW9

set_option synthInstance.maxSize 1024 in
/-- **The mixed exchange** is the canonical circuit relabelled. -/
theorem lpMixC_eq (pp : Elem.PPar) (mX mY ℓ cY D : ℕ) {P : Type*} [Fintype P] [DecidableEq P]
    (pa : LPMixA pp mX mY ℓ ↪ P) :
    lpMixC pp mX mY ℓ cY D pa = ECirc.map
      (Sum.elim (lpMixIn pp mX mY) (Sum.inr ∘ pa) :
        LocW (lpMixWd pp mX mY) (pMixN pp mX mY) 1 (lpMixG pp mX mY ℓ) → _)
      (lpermCan (lpMixWd pp mX mY) (pMixN pp mX mY) 1 (lpMixG pp mX mY ℓ)
        (.inr (.inr (.inr ⟨0, lpMixG_pos pp mX mY ℓ⟩)))
        (lmixProg mX mY pp.K₁ ℓ cY D) (lmixProg mX mY pp.K₁ ℓ cY D) (lmixO mX mY pp.K₁ ℓ)
        (lmixO mX mY pp.K₁ ℓ)) := by
  have hinj : Function.Injective
      (Sum.elim (lpMixIn pp mX mY) (Sum.inr ∘ pa) :
        LocW (lpMixWd pp mX mY) (pMixN pp mX mY) 1 (lpMixG pp mX mY ℓ) → _) := by
    refine Function.Injective.sumElim (lpMixIn pp mX mY).injective
      (Sum.inr_injective.comp pa.injective) ?_
    intro d b h
    simp only [lpMixIn, Function.Embedding.coeFn_mk, Function.comp_apply, pMixIn, pMixInF] at h
    split_ifs at h
  unfold lpermCan
  rw [show (Sum.elim (lpMixIn pp mX mY) (Sum.inr ∘ pa) :
      LocW (lpMixWd pp mX mY) (pMixN pp mX mY) 1 (lpMixG pp mX mY ℓ) → PW (MixW mX mY) pp ⊕ P) =
    ⇑(⟨_, hinj⟩ : LocW (lpMixWd pp mX mY) (pMixN pp mX mY) 1 (lpMixG pp mX mY ℓ) ↪
      PW (MixW mX mY) pp ⊕ P) from rfl,
    RS.GenA2.NatW.lowerPerm_map]
  rfl


end TW9

end TwinLX

end LinearQuerySynthesis

