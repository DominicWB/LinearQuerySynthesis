import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.AFExtra.A1Final
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.GenVWH
import LinearQuerySynthesis.Consistency.Generation.Camp.W1u.F1aK
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1bVHHolds
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.B2VHHolds
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.GenDecW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.GenQ
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.GenSrcQ
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.NumsFirst
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.AdW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gf.Final
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Poly
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EnvA2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EVC2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12q.SrcNumsL
import LinearQuerySynthesis.Consistency.Generation.Camp.W12o.GenSrcO
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.RowE
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Assemble
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.PermC
import LinearQuerySynthesis.Consistency.Generation.Camp.W12e.Stage
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.GenTA
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.Final
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.TmplR
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.WW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBbB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1n.ObA1
import LinearQuerySynthesis.Consistency.Generation.Camp.W12r.Bridge
import LinearQuerySynthesis.Consistency.Generation.Camp.W12k.HwA2
import LinearQuerySynthesis.Consistency.Generation.CampW9i.TermGlueA
import LinearQuerySynthesis.Consistency.Generation.CampW9j.LayA

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
Linking only. Route: `genA2_VH` (`GenVWH.lean`) at `S = W1m.STA, SCA, SRB, SQ`, `T = 292`,
`G` = the gate list of `WireB.oracleCircB` (`W1m.GwB_eq`, `rfl`), the chain-offset bound `chOffW_A2`, and the gate-size
bound `size_le_all` (which gives `hlen` and, together with `size_lt_pow_vA2`, the width side condition).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace AFIN2

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 W12l

/-- The table count of `A2` (`envCA` needs `T ≥ 292`). -/
abbrev T2 : ℕ := 292

theorem envOKA_mono : type_of% @_root_.LinearQuerySynthesis.IBC.AFIN.envOKA_mono :=
  @_root_.LinearQuerySynthesis.IBC.AFIN.envOKA_mono

/--  `F1bVH` outright: `f1bVH_of_B2VH_exists` applied to `b2VH_exists`. -/
theorem f1bVH : type_of% @_root_.LinearQuerySynthesis.IBC.AFIN.f1bVH :=
  @_root_.LinearQuerySynthesis.IBC.AFIN.f1bVH

/-! ### The first stage -/

/-- **`CoreInV2LH BdA2 vA2 T`** from the linked pieces (no open input). -/
theorem coreInV2LH_A2 (T : ℕ) (hT : 2 ≤ T) : CoreInV2LH BdA2 vA2 T :=
  ⟨by omega, f1bVH, W1uF.F1a_NE_tmpl, W12b.dec_A2 W1y.bdG_fit W1ga.genDecW T (by omega),
    W12b.ad_A2 W1y.bdG_fit W1gb.genAdW T hT, W12b.genLv_A2 W1y.bdG_fit W1gf.genLv T (by omega),
    fun n p => W12fE.chFit_wire_rCh n p,
    W12q.coreNumsL_v (fun g hg => W12b.envGen_A2 W1y.bdG_fit
      (W1ga.genNums W1ga.firstE W1ga.firstE_wf W1ga.firstE_mx W1ga.firstE_ops (by decide) _
        (fun n p => W1ga.firstE_val n p) g T).toA),
    W12f.coreInV_ltv, ⟨6009, W12f.Cfc 6009, by norm_num, W12f.first_cost_c 6009⟩⟩


-- `envA2_allL` with budget fit `bdG_fit`, environment generators `genQ`, `genSrcQ`, `genSrc1_A2`, `genSrcR_A2`,
-- `genSrcC_A2`, `genNums3_STA_A2`, `genNums3_SCA_A2`, `genNums3_SRB_A2` (used inline below).

/-! ### The four later stages in `TStageInV2W` form -/

/-- **The terminal slot.** -/
theorem stW_STA : TStageInV2W BdA2 vA2 W1m.STA T2 := by
  have hok := W12e.envOKA_envTA (T := T2) (by norm_num)
  have hTO : ∀ n p (Uin : UM n p), AddrP.AdmW n p Uin →
      WTA9.TOKA n p (RS.rCh n p) ((fun n p (_ : UM n p) => WTA9.envTA n p (RS.rCh n p)) n p Uin) :=
    fun n p _ _ => WTA9.tOK_envTA n p _
  obtain ⟨C, hC⟩ := W12e.term_cost W12b.evc2_holds _ hTO hok W1m.STA (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  obtain ⟨h1, h2, h3, h4⟩ := W12e.sideV_term (fun n p r => WireTAv.progTA_ok n p r) W1m.STA
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  obtain ⟨s1, -, -, -, n1, -, -, -⟩ :=
    W12q.envA2_allL W1y.bdG_fit W1ga.genQ W1ga.genSrcQ W12o.genSrc1_A2 W12o.genSrcR_A2 W12p.genSrcC_A2
    W12p.genNums3_STA_A2 W12p.genNums3_SCA_A2 W12p.genNums3_SRB_A2 T2 (by norm_num)
  exact ⟨⟨WTA9.progTAX, fun n p _ => WTA9.envTA n p (RS.rCh n p),
    fun n p _ _ => WTA9.progTAX_eval_envTA n p _, W12m.genTA_A2 T2 (by norm_num), hok,
    W12e.term_ltv _ hTO hok, 1, C, le_rfl, fun n p Uin hA => by rw [one_mul]; exact hC n p Uin hA⟩,
    s1, n1, h1, h2, h3, fun n p Uin hA => (h4.choose_spec n p Uin hA).1⟩

/--  **The column slot** (generator: `genCA_o`, the canonical form with the tape conjunct). -/
theorem stW_SCA : TStageInV2W BdA2 vA2 W1m.SCA T2 := by
  have hok := W12e.envOKA_envCA (T := T2) (by norm_num)
  obtain ⟨C, hC⟩ := W12e.col_cost W12b.evc2_holds _ (fun _ _ _ _ => W12e.agreeC_refl _)
    (fun n p _ _ => WCA9.progCAX_eval n p _) hok W1m.SCA (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  obtain ⟨h1, h2, h3, h4⟩ := W12e.sideV_col (fun n p r => WireCA.progCA_ok n p r) W1m.SCA
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  obtain ⟨-, sC, -, -, -, nC, -, -⟩ :=
    W12q.envA2_allL W1y.bdG_fit W1ga.genQ W1ga.genSrcQ W12o.genSrc1_A2 W12o.genSrcR_A2 W12p.genSrcC_A2
    W12p.genNums3_STA_A2 W12p.genNums3_SCA_A2 W12p.genNums3_SRB_A2 T2 (by norm_num)
  exact ⟨⟨WCA9.progCAX, fun n p _ => WCA9.envCA n p (RS.rCh n p),
    fun n p _ _ => WCA9.progCAX_eval n p _, fun g _ => W12n.genCA_o T2 (by norm_num) g, hok,
    W12e.col_ltv_envCA hok, 1, C, le_rfl, fun n p Uin hA => by rw [one_mul]; exact hC n p Uin hA⟩,
    sC, nC, h1, h2, h3, fun n p Uin hA => (h4.choose_spec n p Uin hA).1⟩

/-- **The row stage**, parameterized by its environment generator `hgenRB` and the three row-stage
interfaces `h1`, `h2`, `hokRB` (discharged explicitly in `Generation/AFExtra/Frozen.lean` via
`genWRBb_A2`, `progRB_length`, `progRS_length`, and `progRB_ok`). -/
theorem stW_SRB
    (hgenRB : ∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => WRowBT.envWRBb n p (RS.rCh n p)) g T2)
    (h1 : ∀ n p r : ℕ, (WireRB.progRB n p r).length = (WireRS.progRS n p r).length)
    (h2 : ∀ n p r : ℕ, (WireRS.progRS n p r).length = (WireR.progR n p r).length)
    (hokRB : ∀ n p r : ℕ, XLetsOK (WireRB.progRB n p r) (WireR.nIn n p r)) :
    TStageInV2W BdA2 vA2 W1m.SRB T2 := by
  obtain ⟨-, -, sR, -, -, -, nR, -⟩ :=
    W12q.envA2_allL W1y.bdG_fit W1ga.genQ W1ga.genSrcQ W12o.genSrc1_A2 W12o.genSrcR_A2 W12p.genSrcC_A2
    W12p.genNums3_STA_A2 W12p.genNums3_SCA_A2 W12p.genNums3_SRB_A2 T2 (by norm_num)
  obtain ⟨cW, hW⟩ := W12d.SRB_W
  exact ⟨⟨WRowBT.progRBX, fun n p _ => WRowBT.envWRBb n p (RS.rCh n p),
    fun n p _ _ => WRowBT.progRBX_eval_envWRBb n p (RS.rCh n p), hgenRB,
    envOKA_mono W1m.envOKA_envWRBb (by norm_num), W12d.SRB_ltv, W12d.cR, W12d.CR, by norm_num,
    fun n p Uin _ => by
      have hW : W1m.SRB.W n p Uin ≤ 4438100 * (n + p + 1) := by
        have h1 := W12d.WWrS_le_lin n p (RS.rCh n p)
        have h2 : RS.rCh n p ≤ 2 * n + 3 * p + 127 := RS.rCh_le n p
        show WireRS.WWrS n p (RS.rCh n p) ≤ _
        omega
      have h := W12d.SRB_stepsCostV_le n p (W1m.SRB.W n p Uin) hW
      have e : BdA2 n p = SA2 n p * vA2 n p ^ 2 := rfl
      refine h.trans ?_
      rw [e]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)⟩,
    sR, nR, fun n p _ _ => hokRB n p (RS.rCh n p),
    fun n p Uin _ q hq => WireR.srcR_lt (Uin := Uin) hq,
    fun n p Uin hA => by
      have hu := W1n.SR_uoLt n p Uin hA
      show WireR.outR n p (RS.rCh n p) < WireR.nIn n p (RS.rCh n p) + (WireRB.progRB n p (RS.rCh n p)).length
      rw [h1, h2]
      exact hu,
    fun n p Uin _ => (hW n p Uin).1⟩

/-- **The permutation stage.** -/
theorem stW_SQ : TStageInV2W BdA2 vA2 W1m.SQ T2 := by
  obtain ⟨-, -, -, sQ, -, -, -, nQ⟩ :=
    W12q.envA2_allL W1y.bdG_fit W1ga.genQ W1ga.genSrcQ W12o.genSrc1_A2 W12o.genSrcR_A2 W12p.genSrcC_A2
    W12p.genNums3_STA_A2 W12p.genNums3_SCA_A2 W12p.genNums3_SRB_A2 T2 (by norm_num)
  have h := W12f.sq_tStageInV T2 (by norm_num) (W12b.genQ_A2 W1y.bdG_fit W1ga.genQ T2 (by norm_num))
    sQ.toB nQ.toB
  exact ⟨⟨PermQT.progQX, fun n p _ => PermQT.envQ n p, fun n p _ _ => PermQT.progQX_eval_envQ n p,
    W12b.genQ_A2 W1y.bdG_fit W1ga.genQ T2 (by norm_num), W12f.envQ_okA T2 (by norm_num),
    ⟨4004, fun n p _ _ => W12f.sq_ltv n p⟩, 4004, W12f.Csq 4004, by norm_num,
    fun n p Uin _ => W12f.sq_cost_c 4004 n p Uin⟩,
    sQ, nQ, h.ok, h.srcLt, h.uoLt, fun n p Uin hA => (h.W.choose_spec n p Uin hA).1⟩

/-! ### Theorem A.1 -/

/-- **Theorem A.1's generation time `O(S v²)` (`genA2_time_oracleCircB_of_open`)**, parameterized by the
six explicit row-stage hypotheses `hgenRB`, `h1`, `h2`, `hokRB`, `hS`, and `hRB` (all discharged
unconditionally in `Generation/AFExtra/Frozen.lean`). -/
theorem genA2_time_oracleCircB_of_open
    (hgenRB : ∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => WRowBT.envWRBb n p (RS.rCh n p)) g T2)
    (h1 : ∀ n p r : ℕ, (WireRB.progRB n p r).length = (WireRS.progRS n p r).length)
    (h2 : ∀ n p r : ℕ, (WireRS.progRS n p r).length = (WireR.progR n p r).length)
    (hokRB : ∀ n p r : ℕ, XLetsOK (WireRB.progRB n p r) (WireR.nIn n p r))
    (hS : ∀ n p r : ℕ, xletsSize (WireRB.progRB n p r) ≤
      1479862280 * ((2 ^ n) ^ 2 * (2 ^ n + WireM.V n p r) * WireM.V n p r))
    (hRB : ∃ K : ℕ, ∀ n p : ℕ, (WireRB.circRB n p (RS.rCh n p)).length ≤ K * SA2 n p) :
    GenTimeA2 (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireB.oracleCircB n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) := by
  obtain ⟨C, hCs⟩ := W12k.size_le_all hRB h1 h2 hS
  exact genA2_VH W1m.STA W1m.SCA W1m.SRB W1m.SQ (coreInV2LH_A2 T2 (by norm_num)) stW_STA stW_SCA
    (stW_SRB hgenRB h1 h2 hokRB) stW_SQ
    ⟨C + 3, fun n p Uin hA => by
      have a := hCs n p Uin hA.admW
      have b := W12h.size_lt_pow_vA2 C n p
      omega⟩
    W12r.chOffW_A2 _ (fun n p Uin _ _ => (W1m.GwB_eq n p Uin).symm) ⟨C, fun n p Uin _ hA => hCs n p Uin hA.admW⟩


end AFIN2

end IBC

end LinearQuerySynthesis
