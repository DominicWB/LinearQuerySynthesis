import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.IfaceBCore
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4Perm
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4Eq
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW9Eq
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.IfaceB
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4Perm

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP Elem SLC Refined Refined.LX Refined.RS TwinRC


/-! ### The three circuits in canonical form -/

/-- **The label exchange** is the canonical circuit relabelled. -/
theorem lpDecC_eq (pp : Elem.PPar) (D : ℕ) {P : Type*} [Fintype P] [DecidableEq P]
    (pa : LPDecA pp ↪ P) :
    lpDecC pp D pa = ECirc.map
      (Sum.elim (lpDecIn pp) (Sum.inr ∘ pa) : LocW (pp.K₁ + 2) pp.K₁ 2 (lpDecG pp) → _)
      (lpermCan (pp.K₁ + 2) pp.K₁ 2 (lpDecG pp) (.inr (.inr (.inr ⟨0, lpDecG_pos pp⟩)))
        (ldecProg pp.K₁ D) (ldecProg pp.K₁ D) (ldecO pp.K₁) (ldecO pp.K₁)) := by
  apply TW4.lpDecC_eq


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
  apply TW9.dtCX_eq

end TwinLX

end LinearQuerySynthesis
