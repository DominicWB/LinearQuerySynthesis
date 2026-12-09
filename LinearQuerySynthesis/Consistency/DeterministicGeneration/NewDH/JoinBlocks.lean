import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BlockInputs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.JoinReadyThree
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.JoinStep
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Block
open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

theorem genA2_time_oracleCircD_of_blocks (p₁ : Lay → AT → G1 → ℕ → ℕ → Prog)
    (pE : Lay → AT → GC → ℕ → ℕ → Prog) (pH : Lay → AT → GC → NE → ℕ → ℕ → Prog) (K : ℕ)
    (hp : ∀ (Y : Lay) (F : Fx) (Zb : ℕ), HypB Y F 12 12 → F.Z ≤ Zb → F.sh = 0 → CacheRoom Y →
      (∀ a g L d, YTSpecY Y F Zb K (BCYc.crY Y F) (.bc1 a g) L d (p₁ Y a g L d)) ∧
      (∀ a g L d, YTSpecY Y F Zb K (BCYc.crY Y F) (.bcE a g) L d (pE Y a g L d)) ∧
      ∀ a g h L d, YTSpecY Y F Zb K (BCYc.crY Y F) (.bcH a g h) L d (pH Y a g h L d)) : GenTimeA2W (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireD.oracleCircD n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) := by
  exact genA2_time_oracleCircD_of_step (step_of_three p₁ pE pH K hp)

end LinearQuerySynthesis.IBC.D11G.GY.Block
