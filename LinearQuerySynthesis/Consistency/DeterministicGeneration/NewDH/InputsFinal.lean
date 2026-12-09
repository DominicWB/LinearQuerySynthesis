import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ah.StmtYwH
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BlockInputs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsRow
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsSize
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.Top
import LinearQuerySynthesis.Consistency.Generation.AFExtra.A2Final
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowTotal
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W12h.C2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.DefsVH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.GenVWH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12r.Bridge
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1V
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Inter

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

theorem genA2_time_oracleCircD_of_step_gate (h : F1bVYwH)
    {K : ℕ} (hRD : ∀ n p, (WireRD.circRD n p (RS.rCh n p)).length ≤ K * SA2 n p) :
    GenTimeA2W (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireD.oracleCircD n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) := by
  have core := AFIN2.coreInV2LH_A2 AFIN2.T2 (by decide)
  have hD : CoreInV2LHD BdA2 vA2 AFIN2.T2 :=
    ⟨core.hT, core.f1b, core.f1a, core.dec, core.ad, core.lv, core.chFit, core.nums, core.ltv, core.cost⟩
  have R := AFIN2.stW_SRB (AFINRow.genWRBb_A2 (by decide)) _root_.LinearQuerySynthesis.Refined.WireRB.progRB_length _root_.LinearQuerySynthesis.Refined.WireRS.progRS_length
    _root_.LinearQuerySynthesis.Refined.WireRB.progRB_ok
  obtain ⟨C, hc⟩ := W11t.size_of_row_gates hRD
  exact genA2_time_oracleCircD_of4H W11z.genOfVD4H_closed h hD AFIN2.stW_STA AFIN2.stW_SCA
    (srd_inputs4_verified _ (by decide) R) AFIN2.stW_SQ
    ⟨C+3, fun n p Uin hA => by have := hc n p Uin hA; have := W12h.size_lt_pow_vA2 C n p; omega⟩
    W12r.chOffW_A2 W12l.zwProg_vA2 ⟨C, fun n p Uin _ hA => hc n p Uin hA⟩

end LinearQuerySynthesis.IBC.D11G
