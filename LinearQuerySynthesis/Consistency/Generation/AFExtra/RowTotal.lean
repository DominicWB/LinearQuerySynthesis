import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowNum
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLevels

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.AFINRow
open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1gd
theorem genWRBb : ∀ T, 98 ≤ T → ∀ g, 4 ≤ g → EnvGenZAB BdG (fun n p _ => EWB n p) g T := by
  refine genWRBb_of_pieces W1y.decTabW tab_enD (W1gd.tab_ez W1x.rootTabW) (fun t ht => ?_) (fun t ht => ?_)
  · rcases ht with rfl | rfl | rfl | rfl
    · exact W1gd.tab_tz0
    · exact W1gd.tab_tz1
    · exact W1gd.tab_tz4
    · exact W1y.rtTab (fun n p => RS.rCh n p)
  · rcases ht with ht | ⟨h1,h2⟩
    · rcases (show t = 0 ∨ t = 1 ∨ (2 ≤ t ∧ t ≤ 4) by omega) with rfl | rfl | ⟨h1,h2⟩
      · exact W1gd.tab_tn0
      · exact W1gd.tab_tn1
      · exact roundTabs_of W1ge.wRbRoundTabs t h1 h2
    · exact levelTabs_of W1ge.wRbLevelTabs t h1 h2

theorem genWRBb_A2 {T : ℕ} (hT : 98 ≤ T) : ∀ g, 4 ≤ g → EnvGenZAB D12.BdA2 (fun n p _ => EWB n p) g T := by
  intro g hg
  exact D12.W12b.envGen_A2 W1y.bdG_fit (genWRBb T hT g hg)

end LinearQuerySynthesis.IBC.AFINRow

