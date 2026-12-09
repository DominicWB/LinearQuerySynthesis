import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.IfcD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ai.W11p.EnvOKAC
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsGenD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsLvD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsRdEq
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsTabEnD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsWidthTabs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.EzTab
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.MgTab
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Steps
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.TabsA
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.TabsB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Final
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvStmtB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.GenStmts
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.RootTab
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Main
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Poly
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Rt

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace W11ai

open Exec Gen SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB W1gd

/--
 **The generator of `envWRD` at `BdG`, outright** (`W11p.genWRD_of_pieces` with its writer hypotheses
discharged: `wrbFieldTab`, `wRbRoundTabs` / `wRbLevelTabs`, and `wRDWidthTabs`).
-/
theorem genWRD : ∀ T, 98 ≤ T → ∀ g, 4 ≤ g → EnvGenZAB BdG (fun n p _ => W11p.EWD n p) g T := by
  refine W11p.genWRD_of_pieces W1y.decTabW W11p.tab_enD (W1gd.tab_ez W1x.rootTabW) (fun t ht => ?_)
    (fun t ht => ?_)
  · rcases ht with rfl | rfl | rfl | rfl
    · exact W1gd.tab_tz0
    · exact W1gd.tab_tz1
    · exact W1gd.tab_tz4
    · exact W1y.rtTab (fun n p => RS.rCh n p)
  · rcases ht with ht | ⟨h1, h2⟩
    · rcases (show t = 0 ∨ t = 1 ∨ (2 ≤ t ∧ t ≤ 4) ∨ (5 ≤ t ∧ t ≤ 6) by omega) with
        rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact W1gd.tab_tn0
      · exact W1gd.tab_tn1
      · exact W11p.roundTabs_of W1ge.wRbRoundTabs t h1 h2
      · exact wRDWidthTabs t h1 h2
    · exact W11p.levelTabs_of W1ge.wRbLevelTabs t h1 h2

end W11ai

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/-- **`srd_envC_holds`**: environment generation and `EnvOKA` for `envWRD` at every `T ≥ 98`. -/
theorem srd_envC_holds {T : ℕ} (hT : 98 ≤ T) :
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => YGen.RowDY.envWRD n p (RS.rCh n p)) g T) ∧
      W1jB.EnvOKA (fun n p _ => YGen.RowDY.envWRD n p (RS.rCh n p)) T := by
  refine ⟨fun g hg => ?_, W11p.envOKA_envWRD_ge hT⟩
  obtain ⟨C, hC⟩ := W1y.bdG_fit
  have hB : ∀ n p, W1jB.BdG n p ≤ C * BdA2 n p := fun n p =>
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (hC n p)
  exact W1jB.EnvGenZAB.monoC C hB (W11ai.genWRD T hT g hg)

end D11G

end IBC

end LinearQuerySynthesis
