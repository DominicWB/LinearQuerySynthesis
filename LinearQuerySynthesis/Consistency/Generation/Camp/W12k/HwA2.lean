import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12k.Stages

set_option autoImplicit false

/-! # `HwG ≤ C · S_{A.2}` for EVERY `n`, with an explicit `C` -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i

/--  `h1`, `h2` are the interface statements of this world. -/
def CHw : ℕ :=
  1 + 420000 + 8600000 * 11183 + 5504300000 * 64640001 + 100700000000 * 49250001 +
    (1479862280 * 16512 * 16511 + 700000000) * 11574212 + 1803000 * 11183

/-- **`HwG ≤ CHw · S_{A.2}` for every `n` (also `n = 0`), `p` and `U_in`**, from the row stage's length
(`h1`, `h2`) and size (`hS`) at `r = rCh n p`. -/
theorem HwG_le_SA2 (n p : ℕ) (Uin : UM n p)
    (h1 : (WireRB.progRB n p (RS.rCh n p)).length = (WireRS.progRS n p (RS.rCh n p)).length)
    (h2 : (WireRS.progRS n p (RS.rCh n p)).length = (WireR.progR n p (RS.rCh n p)).length)
    (hS : xletsSize (WireRB.progRB n p (RS.rCh n p)) ≤
      1479862280 * ((2 ^ n) ^ 2 * (2 ^ n + WireM.V n p (RS.rCh n p)) * WireM.V n p (RS.rCh n p))) :
    W1k.HwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin ≤ CHw * SA2 n p := by
  have hSA := SA2_eq n p
  have hZ : ZA2 n p ≤ SA2 n p := by
    rw [hSA]; exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨m1, m2, m3, m4⟩ := monos n p
  have a0 : (2 ^ n) ^ 2 ≤ SA2 n p := by
    have : (2 ^ n) ^ 2 ≤ (2 ^ n) ^ 2 * (n + p + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have aA : Aw n p ≤ 420000 * SA2 n p := by
    have h := width_le n p
    have : 420000 * ((2 ^ n) ^ 2 * (n + p + 1)) ≤ 420000 * SA2 n p :=
      Nat.mul_le_mul_left _ (m2.trans hZ)
    exact h.trans this
  have aP := stP_le n p (AddrP.Mtop n p Uin)
  have aT : W1m.STA.sz n p Uin ≤ 5504300000 * 64640001 * SA2 n p := stTA_le n p
  have aC : W1m.SCA.sz n p Uin ≤ 100700000000 * 49250001 * SA2 n p := stCA_le n p
  have aR : W1m.SRB.sz n p Uin ≤ (1479862280 * 16512 * 16511 + 700000000) * 11574212 * SA2 n p :=
    stRB_le n p h1 h2 hS
  have aQ : W1m.SQ.sz n p Uin ≤ 1803000 * 11183 * SA2 n p := stQ_le n p
  unfold W1k.HwG CHw
  generalize SA2 n p = S at a0 aA aP aT aC aR aQ ⊢
  omega

/-- **Row-stage size bound `hHw_of`**: proves `HwG ≤ CHw * SA2` from `progRB_length`,
`progRS_length`, and `xletsSize_progRB_le` (consumed below by `genA2_time_oracleCircB_of_RB`). -/
theorem hHw_of
    (h1 : ∀ n p r : ℕ, (WireRB.progRB n p r).length = (WireRS.progRS n p r).length)
    (h2 : ∀ n p r : ℕ, (WireRS.progRS n p r).length = (WireR.progR n p r).length)
    (hS : ∀ n p r : ℕ, xletsSize (WireRB.progRB n p r) ≤
      1479862280 * ((2 ^ n) ^ 2 * (2 ^ n + WireM.V n p r) * WireM.V n p r)) :
    ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      W1k.HwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin ≤ C * SA2 n p :=
  ⟨CHw, fun n p Uin _ => HwG_le_SA2 n p Uin (h1 n p _) (h2 n p _) (hS n p _)⟩

/-- **Proof of `WireBA.termSlotA_size`** (`⟨10²⁷, circTA_rCh_le⟩`, using `Generation/CampW9b/TermSizeA.lean`). -/
theorem termSlotA_size' :
    ∃ K : ℕ, ∀ n p : ℕ, (WireBA.termSlotA n p (RS.rCh n p)).circ.length ≤ K * (n + p + 1) ^ 3 :=
  ⟨10 ^ 27, fun n p => WireTA.circTA_rCh_le n p⟩

/--  `termSlotA_size'` is the interface statement. -/
theorem gwB_length_le_all'
    (hRB : ∃ K : ℕ, ∀ n p : ℕ, (WireRB.circRB n p (RS.rCh n p)).length ≤ K * SA2 n p) :
    ∃ K : ℕ, ∀ (n p : ℕ) (Uin : UM n p),
      (W1k.GwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin).length ≤ K * SA2 n p := by
  obtain ⟨KT, hKT⟩ := termSlotA_size'
  obtain ⟨KR, hKR⟩ := hRB
  refine ⟨2 * (32 * 11182 ^ 2 * 1800000 + 2) + KT + WireCA.KC + KR + 3, fun n p Uin => ?_⟩
  rw [W12h.gwG_length]
  have h1 := W12h.gates1_table_all n p Uin
  have h2 : (W1m.STA.circ n p Uin).length ≤ KT * SA2 n p :=
    (hKT n p).trans (Nat.mul_le_mul_left KT (WireBA.cube_le_SA2 n p))
  have h3 : (W1m.SCA.circ n p Uin).length ≤ WireCA.KC * SA2 n p := WireCA.circCA_length_le_ch n p
  have h4 : (W1m.SRB.circ n p Uin).length ≤ KR * SA2 n p := hKR n p
  have h5 : (W1m.SQ.circ n p Uin).length ≤ (32 * 11182 ^ 2 * 1800000 + 2) * SA2 n p :=
    W12h.circQ_table_all n p
  have hS : 1 ≤ SA2 n p := le_trans (Nat.one_le_pow _ _ (by omega)) (WireBA.cube_le_SA2 n p)
  nlinarith [h1, h2, h3, h4, h5, hS]

/-- **`|GwG| + HwG ≤ C · S_{A.2}` for every `n`** from `hRB` and the three exact forms. -/
theorem size_le_all
    (hRB : ∃ K : ℕ, ∀ n p : ℕ, (WireRB.circRB n p (RS.rCh n p)).length ≤ K * SA2 n p)
    (h1 : ∀ n p r : ℕ, (WireRB.progRB n p r).length = (WireRS.progRS n p r).length)
    (h2 : ∀ n p r : ℕ, (WireRS.progRS n p r).length = (WireR.progR n p r).length)
    (hS : ∀ n p r : ℕ, xletsSize (WireRB.progRB n p r) ≤
      1479862280 * ((2 ^ n) ^ 2 * (2 ^ n + WireM.V n p r) * WireM.V n p r)) :
    ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
      (W1k.GwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin).length +
        W1k.HwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin ≤ C * SA2 n p := by
  obtain ⟨K, hK⟩ := gwB_length_le_all' hRB
  refine ⟨K + CHw, fun n p Uin _ => ?_⟩
  have a := hK n p Uin
  have b := HwG_le_SA2 n p Uin (h1 n p _) (h2 n p _) (hS n p _)
  rw [Nat.add_mul]
  omega

/--
 **Theorem A.2's generation time `O(S v²)`** from `GenOfV`,
`CoreInV`, the four `TStageInV`, the row stage's `hRB` (`circRB_le_ch`) and the three exact forms
`h1`, `h2`, `hS`: `genA2_time_oracleCircB_of_size` with its size input proved (`size_le_all`).
Standard axioms only: neither `hHw` nor the target `termSlotA_size` remains.
-/
theorem genA2_time_oracleCircB_of_RB (hG : D12.GenOfV) {T : ℕ}
    (hcore : D12.CoreInV D12.BdA2 vA2 T)
    (hT : D12.TStageInV D12.BdA2 vA2 W1m.STA T) (hC : D12.TStageInV D12.BdA2 vA2 W1m.SCA T)
    (hR : D12.TStageInV D12.BdA2 vA2 W1m.SRB T) (hQ : D12.TStageInV D12.BdA2 vA2 W1m.SQ T)
    (hRB : ∃ K : ℕ, ∀ n p : ℕ, (WireRB.circRB n p (RS.rCh n p)).length ≤ K * SA2 n p)
    (h1 : ∀ n p r : ℕ, (WireRB.progRB n p r).length = (WireRS.progRS n p r).length)
    (h2 : ∀ n p r : ℕ, (WireRS.progRS n p r).length = (WireR.progR n p r).length)
    (hS : ∀ n p r : ℕ, xletsSize (WireRB.progRB n p r) ≤
      1479862280 * ((2 ^ n) ^ 2 * (2 ^ n + WireM.V n p r) * WireM.V n p r)) :
    GenTimeA2 (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireB.oracleCircB n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) :=
  W12h.genA2_time_oracleCircB_of_size hG hcore hT hC hR hQ (by
    obtain ⟨C,hC⟩ := size_le_all hRB h1 h2 hS
    exact ⟨C,fun n p Uin hA => hC n p Uin hA.admW⟩)

/--
 **`genA2_time_oracleCircB_of_parts` with `hw` and `hlen` discharged** (every field of the stage
inputs listed, `GenOfV` and `F1bV` as hypotheses): standard axioms only.
-/
theorem genA2_time_oracleCircB_of_parts_RB (hG : D12.GenOfV)
    (hfit : W1jB.BdG_fit) (hD : W1jB.GenDecW) (hA : W1jB.GenAdW) (hL : W1jB.GenLv) (hN : W1jB.NumsFirst)
    (hSQ : W1jB.GenSrcQ) {T : ℕ} (hT : 3 ≤ T)
    (f1b : D12.F1bV) (f1a : W1k.F1aNETmpl)
    (chFit : ∀ n p, LvT.ChFit (PrmC.chEnvsOf (PrmC.lvDs n p)) (PrmC.Mg n p) (PrmC.Zg n p) (Prm.J n)
      (WireP.oA n p (RS.rCh n p)))
    (ltv : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      ∀ st ∈ W1k.firstSteps n p Uin, D12.xpLtV st.2.1 (c * vA2 n p) (c * Prm.Tb n p) [] st.1)
    (cost : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      D12.stepsCostV (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
          (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (vA2 n p) (Prm.Tb n p) (W1k.firstSteps n p Uin)
          (W1k.initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤
        C * (((WireM.gates1 n p (RS.rCh n p) Uin).length +
          stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))) *
            cB (vA2 n p) + D12.BdA2 n p))
    (tTA : W12h.TmplV D12.BdA2 vA2 W1m.STA T) (tCA : W12h.TmplV D12.BdA2 vA2 W1m.SCA T)
    (tRB : W12h.TmplV D12.BdA2 vA2 W1m.SRB T) (tQ : W12h.TmplV D12.BdA2 vA2 W1m.SQ T)
    (sTA : W1jB.SrcInGB D12.BdA2 (fun n p _ => WireT.src1 n p (RS.rCh n p))
      (fun n p _ => WireT.nT n p (RS.rCh n p)) T)
    (sCA : W1jB.SrcInGB D12.BdA2 (fun n p _ => WireC.srcC n p (RS.rCh n p))
      (fun n p _ => WireC.nC n p (RS.rCh n p)) T)
    (sRB : W1jB.SrcInGB D12.BdA2 (fun n p _ => WireR.srcR n p (RS.rCh n p))
      (fun n p _ => WireR.nIn n p (RS.rCh n p)) T)
    (nTA : W12h.NumsV D12.BdA2 W1m.STA T) (nCA : W12h.NumsV D12.BdA2 W1m.SCA T)
    (nRB : W12h.NumsV D12.BdA2 W1m.SRB T) (nQ : W12h.NumsV D12.BdA2 W1m.SQ T)
    (dTA : W12h.SideV W1m.STA) (dCA : W12h.SideV W1m.SCA) (dRB : W12h.SideV W1m.SRB)
    (dQ : W12h.SideV W1m.SQ)
    (hRB : ∃ K : ℕ, ∀ n p : ℕ, (WireRB.circRB n p (RS.rCh n p)).length ≤ K * SA2 n p)
    (h1 : ∀ n p r : ℕ, (WireRB.progRB n p r).length = (WireRS.progRS n p r).length)
    (h2 : ∀ n p r : ℕ, (WireRS.progRS n p r).length = (WireR.progR n p r).length)
    (hS : ∀ n p r : ℕ, xletsSize (WireRB.progRB n p r) ≤
      1479862280 * ((2 ^ n) ^ 2 * (2 ^ n + WireM.V n p r) * WireM.V n p r)) :
    GenTimeA2 (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireB.oracleCircB n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) := by
  obtain ⟨C, hCs⟩ := size_le_all hRB h1 h2 hS
  exact W12h.genA2_time_oracleCircB_of_parts hG hfit hD hA hL hN hSQ hT f1b f1a chFit ltv cost
    tTA tCA tRB tQ sTA sCA sRB nTA nCA nRB nQ dTA dCA dRB dQ
    ⟨C + 3, fun n p Uin hA => by
      have h1 := hCs n p Uin hA.admW
      have h2 := W12h.size_lt_pow_vA2 C n p
      omega⟩
    ⟨C, fun n p Uin _ hA => hCs n p Uin hA.admW⟩


end W12k

end IBC

end LinearQuerySynthesis

