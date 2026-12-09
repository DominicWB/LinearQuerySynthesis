import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.IfaceBCore

set_option autoImplicit false

/-! Supporting definitions and lemmas (`lpDecC_eq`). -/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP Elem SLC Refined Refined.LX Refined.RS TwinRC

namespace TW4

theorem lpDecC_eq (pp : Elem.PPar) (D : ℕ) {P : Type*} [Fintype P] [DecidableEq P]
    (pa : LPDecA pp ↪ P) :
    lpDecC pp D pa = ECirc.map
      (Sum.elim (lpDecIn pp) (Sum.inr ∘ pa) : LocW (pp.K₁ + 2) pp.K₁ 2 (lpDecG pp) → _)
      (lpermCan (pp.K₁ + 2) pp.K₁ 2 (lpDecG pp) (.inr (.inr (.inr ⟨0, lpDecG_pos pp⟩)))
        (ldecProg pp.K₁ D) (ldecProg pp.K₁ D) (ldecO pp.K₁) (ldecO pp.K₁)) := by
  have hinj : Function.Injective
      (Sum.elim (lpDecIn pp) (Sum.inr ∘ pa) : LocW (pp.K₁ + 2) pp.K₁ 2 (lpDecG pp) → _) := by
    refine Function.Injective.sumElim (lpDecIn pp).injective
      (Sum.inr_injective.comp pa.injective) ?_
    intro d b h
    simp only [lpDecIn, Function.Embedding.coeFn_mk, Function.comp_apply, pDecIn, pDecInF] at h
    split_ifs at h
  unfold lpermCan
  rw [show (Sum.elim (lpDecIn pp) (Sum.inr ∘ pa) : LocW (pp.K₁ + 2) pp.K₁ 2 (lpDecG pp) → _) =
    ⇑(⟨_, hinj⟩ : LocW (pp.K₁ + 2) pp.K₁ 2 (lpDecG pp) ↪ _) from rfl, RS.GenA2.NatW.lowerPerm_map]
  rfl

end TW4

end TwinLX

end LinearQuerySynthesis
