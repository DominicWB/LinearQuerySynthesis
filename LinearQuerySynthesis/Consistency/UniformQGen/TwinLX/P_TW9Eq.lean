import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.IfaceBCore
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW9Eq

set_option autoImplicit false

/-! Supporting definitions and lemmas (`dtCX_eq`). -/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP Elem SLC Refined Refined.LX Refined.RS TwinRC

namespace TW9


/-- **The degree test** is the canonical circuit relabelled. -/
theorem dtCX_eq (K₁ q Kh r β L nR mb : ℕ) {P' : Type*} [Fintype P'] [DecidableEq P']
    (pd : LDtA (estar L) mb ↪ P') :
    dtCX K₁ q Kh r β L nR mb pd = ECirc.map
      (Sum.elim (dtInX1 K₁ q Kh r β L nR mb) (Sum.inr ∘ pd) :
        LocW (estar L + mb + 4) (estar L + mb + 1) 1 (ldtG (estar L) mb) → _)
      (lpermCan (estar L + mb + 4) (estar L + mb + 1) 1 (ldtG (estar L) mb)
        (.inr (.inr (.inr ⟨0, ldtG_pos (estar L) mb⟩)))
        (ldtProg (estar L) mb L (-1)) (ldtProg (estar L) mb L 1) (ldtO (estar L) mb)
        (ldtO (estar L) mb)) := by
  have hinj : Function.Injective
      (Sum.elim (dtInX1 K₁ q Kh r β L nR mb) (Sum.inr ∘ pd) :
        LocW (estar L + mb + 4) (estar L + mb + 1) 1 (ldtG (estar L) mb) → _) := by
    refine Function.Injective.sumElim (dtInX1 K₁ q Kh r β L nR mb).injective
      (Sum.inr_injective.comp pd.injective) ?_
    intro d b h
    simp only [dtInX1, Function.Embedding.coeFn_mk, Function.comp_apply, dtInXF] at h
    split_ifs at h
  unfold dtCX lpermCan
  rw [show (Sum.elim (dtInX1 K₁ q Kh r β L nR mb) (Sum.inr ∘ pd) :
      LocW (estar L + mb + 4) (estar L + mb + 1) 1 (ldtG (estar L) mb) → _) =
    ⇑(⟨_, hinj⟩ : LocW (estar L + mb + 4) (estar L + mb + 1) 1 (ldtG (estar L) mb) ↪ _) from rfl,
    RS.GenA2.NatW.lowerPerm_map]
  rfl

end TW9

end TwinLX

end LinearQuerySynthesis

