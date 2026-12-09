import LinearQuerySynthesis.Consistency.Generation.Camp.W12e.Final
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.GenV2

set_option autoImplicit false

/-! # `TStageInV2` of the term and column slots -/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12e

open Exec Gen SLC Refined Refined.XC Refined.RT RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k

/-- **`TStageInV2 BdA2 vA2` of the terminal slot.** -/
theorem stageInV2_term (hEV : EVC2) {T : ℕ} (hT : 1 ≤ T)
    (hgen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => WTA9.envTA n p (RS.rCh n p)) g T)
    (hokP : ∀ n p r, XLetsOK (WireTA.progTA n p r) (WireT.nT n p r)) (S : TStage)
    (hp : ∀ n p Uin, S.prog n p Uin = WireTA.progTA n p (RS.rCh n p))
    (hs : ∀ n p Uin, S.src n p Uin = WireT.src1 n p (RS.rCh n p))
    (hW : ∀ n p Uin, S.W n p Uin = WireTA.WTA n p (RS.rCh n p))
    (hn : ∀ n p Uin, S.nIn n p Uin = WireT.nT n p (RS.rCh n p))
    (hu : ∀ n p Uin, S.uo n p Uin = WireTA.outTA n p (RS.rCh n p))
    (hsrc : W1jB.SrcInGB BdA2 S.src S.nIn T)
    (hnums : W1jB.NumsInB BdA2 3 (fun n p Uin j => [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0) T) :
    TStageInV2 BdA2 vA2 S T := by
  obtain ⟨h1, h2, h3, h4⟩ := sideV_term hokP S hp hs hW hn hu
  exact ⟨tmplV2_term hEV hT hgen S hp hW hn, hsrc, hnums, fun n p Uin hA => h1 n p Uin hA.admW,
    fun n p Uin hA => h2 n p Uin hA.admW, fun n p Uin hA => h3 n p Uin hA.admW,
    let ⟨c, hc⟩ := h4; ⟨c, fun n p Uin hA => hc n p Uin hA.admW⟩⟩

/-- **`TStageInV2 BdA2 vA2` of the column slot.** -/
theorem stageInV2_col (hEV : EVC2) {T : ℕ} (hT : 4 * 73 ≤ T)
    (hgen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => WCA9.envCA n p (RS.rCh n p)) g T)
    (hokP : ∀ n p r, XLetsOK (WireCA.progCA n p r) (WireC.nC n p r)) (S : TStage)
    (hp : ∀ n p Uin, S.prog n p Uin = WireCA.progCA n p (RS.rCh n p))
    (hs : ∀ n p Uin, S.src n p Uin = WireC.srcC n p (RS.rCh n p))
    (hW : ∀ n p Uin, S.W n p Uin = WireCA.WWA n p (RS.rCh n p))
    (hn : ∀ n p Uin, S.nIn n p Uin = WireC.nC n p (RS.rCh n p))
    (hu : ∀ n p Uin, S.uo n p Uin = WireCA.outCA n p (RS.rCh n p))
    (hsrc : W1jB.SrcInGB BdA2 S.src S.nIn T)
    (hnums : W1jB.NumsInB BdA2 3 (fun n p Uin j => [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0) T) :
    TStageInV2 BdA2 vA2 S T := by
  obtain ⟨h1, h2, h3, h4⟩ := sideV_col hokP S hp hs hW hn hu
  exact ⟨tmplV2_col hEV hT hgen S hp hW hn, hsrc, hnums, fun n p Uin hA => h1 n p Uin hA.admW,
    fun n p Uin hA => h2 n p Uin hA.admW, fun n p Uin hA => h3 n p Uin hA.admW,
    let ⟨c, hc⟩ := h4; ⟨c, fun n p Uin hA => hc n p Uin hA.admW⟩⟩

end W12e

end D12

end IBC

end LinearQuerySynthesis

