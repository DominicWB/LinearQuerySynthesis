import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonData
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonWords
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.JoinBlocks
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.D11G.GY.Block
open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

/-- A common outer block compiler applied to the three concrete list-valued gadget programs. -/
theorem genA2_time_oracleCircD_of_entry
    (entry : Lay → AT → Gl .l → ℕ → ℕ → Prog) (K : ℕ)
    (spec : ∀ {Y : Lay} {F : Fx} {Zb : ℕ}, HypB Y F 12 12 → CacheRoom Y →
      ∀ (u : YT) (a : AT) (p : Gl .l) (L d : ℕ),
        (∀ (ctx bounds : List ℕ) (t : ℕ), Bnd ctx bounds → ytLtV F.E F.Z Zb ctx u →
          szYT u < 2^F.Z → YC.YLetsOK [u.eval F.E ctx] t → GLM.EntryData F.E F.Z ctx bounds u a p) →
        YTSpecY Y F Zb K (BCYc.crY Y F) u L d (entry Y a p L d)) : GenTimeA2W (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireD.oracleCircD n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) := by
  apply genA2_time_oracleCircD_of_blocks (fun Y a g => entry Y a (GLM.oneWord g))
    (fun Y a g => entry Y a (GC.gl g)) (fun Y a g h => entry Y a (GLM.pickWord g h)) K
  intro Y F Zb H _ _ room
  refine ⟨?_,?_,?_⟩
  · intro a g L d
    apply spec H room
    intro ctx bounds t bd lt sz ok
    exact GLM.data_bc1 a g H.tabOK bd lt sz ok
  · intro a g L d
    apply spec H room
    intro ctx bounds t bd lt sz _
    exact GLM.data_bcE a g H.tabOK bd lt sz
  · intro a g h L d
    apply spec H room
    intro ctx bounds t bd lt sz _
    exact GLM.data_bcH a g h H.tabOK bd lt sz

end LinearQuerySynthesis.IBC.D11G.GY.Block
