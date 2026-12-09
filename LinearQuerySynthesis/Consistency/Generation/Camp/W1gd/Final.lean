import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.EzTab

set_option autoImplicit false

/-! Supporting definitions and lemmas (`genWRb_of`, `WRbFieldTab`, `WRbRoundTabs`, `WRbLevelTabs`, `genWRb_of'`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gd

open Exec Gen W1jB

/-- **`GenWRb` from `DecTabW`, `RootTabW` and the writers of the field table and the level tables.** -/
theorem genWRb_of (hDec : DecTabW) (hRoot : RootTabW)
    (htz5 : TabW (fun n p i => (EWR n p).tz 5 i))
    (hrd : ∀ t, 2 ≤ t → t ≤ 4 → TabW (fun n p i => ((EWR n p).tn t i : ℤ)))
    (hlv : ∀ t, 10 ≤ t → t < 98 → TabW (fun n p i => ((EWR n p).tn t i : ℤ))) : GenWRb := by
  refine genWRb_of_pieces hDec tab_en (tab_ez hRoot) (fun t ht => ?_) (fun t ht => ?_)
  · rcases ht with rfl | rfl | rfl | rfl
    · exact tab_tz0
    · exact tab_tz1
    · exact tab_tz4
    · exact htz5
  · rcases ht with ht | ⟨h1, h2⟩
    · rcases (show t = 0 ∨ t = 1 ∨ (2 ≤ t ∧ t ≤ 4) by omega) with rfl | rfl | ⟨h1, h2⟩
      · exact tab_tn0
      · exact tab_tn1
      · exact hrd t h1 h2
    · exact hlv t h1 h2

/-! ### The field and level table statements -/

/-- **The field table** (`envWRb`'s integer table `5`, `GFB.rt n` on `m³` entries). -/
def WRbFieldTab : Prop := TabW (fun n p i => (EWR n p).tz 5 i)

/-- **The round tables** (`envWRb`'s natural tables `2, 3, 4`: `oRd`, `tt`, `pdR` of the decoders). -/
def WRbRoundTabs : Prop := ∀ t, 2 ≤ t → t ≤ 4 → TabW (fun n p i => ((EWR n p).tn t i : ℤ))

/-- **The level tables** (`envWRb`'s natural tables `10 … 97`: the numbers of the levels). -/
def WRbLevelTabs : Prop := ∀ t, 10 ≤ t → t < 98 → TabW (fun n p i => ((EWR n p).tn t i : ℤ))

/-- **`GenWRb` from the target `DecTabW`, `RootTabW` and the three table writers.** -/
theorem genWRb_of' (hDec : DecTabW) (hRoot : RootTabW) (h5 : WRbFieldTab) (hrd : WRbRoundTabs)
    (hlv : WRbLevelTabs) : GenWRb :=
  genWRb_of hDec hRoot h5 hrd hlv

end W1gd

end IBC

end LinearQuerySynthesis

