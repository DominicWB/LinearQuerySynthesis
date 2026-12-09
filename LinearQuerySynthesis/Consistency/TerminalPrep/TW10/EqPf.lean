import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.IfaceB
import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.Copies
set_option autoImplicit false

/-!
`TwinLX.TW10.pSubWC0_eq` and `TwinLX.TW10.lpXorC0_eq` establish the canonical permutation-circuit
identities over `TerminalPrep/TwinLX/IfaceB.lean`. The relabelling `Sum.elim inW (Sum.inr ∘ pa)` is
injective (the input wires lie in
the register `inl`, the ancillas in the pool `inr`), so lowering commutes with it (`lowerPerm_map`).
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP Elem SLC Refined Refined.LX Refined.RS Refined.PrepGW TwinRC

namespace TW10

/-- **The subtraction exchange** `pSubWC0` is the canonical circuit relabelled. -/
theorem pSubWC0_eq (K₁ q Kh r β : ℕ) (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*}
    [Fintype P] [DecidableEq P] (pa : PSubWA q ↪ P) :
    GenA2.CopyW.pSubWC0 K₁ q Kh r β WT pa = ECirc.map
      (Sum.elim (sIn K₁ q Kh r β WT) (Sum.inr ∘ pa) : LocW (sWd q) q 2 (sG q) → _)
      (lpermCan (sWd q) q 2 (sG q) (.inr (.inr (.inr ⟨0, sG_pos q⟩)))
        (subWProg q true) (subWProg q false) (subWO q) (subWO q)) := by
  have hinj : Function.Injective
      (Sum.elim (sIn K₁ q Kh r β WT) (Sum.inr ∘ pa) : LocW (sWd q) q 2 (sG q) → _) := by
    refine Function.Injective.sumElim (sIn K₁ q Kh r β WT).injective
      (Sum.inr_injective.comp pa.injective) ?_
    intro d b h
    simp only [sIn, Function.Embedding.coeFn_mk, Function.comp_apply, sInF] at h
    split_ifs at h
  unfold lpermCan
  rw [show (Sum.elim (sIn K₁ q Kh r β WT) (Sum.inr ∘ pa) : LocW (sWd q) q 2 (sG q) → _) =
    ⇑(⟨_, hinj⟩ : LocW (sWd q) q 2 (sG q) ↪ _) from rfl, RS.GenA2.NatW.lowerPerm_map]
  rfl

/-- **The mask exchange** `lpXorC0` (inside `hhC0`) is the canonical circuit relabelled. -/
theorem lpXorC0_eq (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
    [DecidableEq P] (pp : Elem.PPar) (pa : LHh.LXorA pp ↪ P) :
    GenA2.CopyW.lpXorC0 WT pp pa = ECirc.map
      (Sum.elim (LHh.lpXIn pp WT) (Sum.inr ∘ pa) : LocW 3 1 (pp.Kh + pp.q) (LHh.lXG pp) → _)
      (lpermCan 3 1 (pp.Kh + pp.q) (LHh.lXG pp) (.inr (.inr (.inr ⟨0, LHh.lXG_pos pp⟩)))
        (lxorProg pp.Kh pp.q) (lxorProg pp.Kh pp.q) (lxorO pp.Kh pp.q) (lxorO pp.Kh pp.q)) := by
  have hinj : Function.Injective
      (Sum.elim (LHh.lpXIn pp WT) (Sum.inr ∘ pa) : LocW 3 1 (pp.Kh + pp.q) (LHh.lXG pp) → _) := by
    refine Function.Injective.sumElim (LHh.lpXIn pp WT).injective
      (Sum.inr_injective.comp pa.injective) ?_
    intro d b h
    simp only [LHh.lpXIn, Elem.pXIn, Elem.pXInF, Function.Embedding.coeFn_mk,
      Function.comp_apply] at h
    split_ifs at h
  unfold lpermCan
  rw [show (Sum.elim (LHh.lpXIn pp WT) (Sum.inr ∘ pa) : LocW 3 1 (pp.Kh + pp.q) (LHh.lXG pp) → _) =
    ⇑(⟨_, hinj⟩ : LocW 3 1 (pp.Kh + pp.q) (LHh.lXG pp) ↪ _) from rfl, RS.GenA2.NatW.lowerPerm_map]
  rfl

end TW10

end TwinLX

end LinearQuerySynthesis

