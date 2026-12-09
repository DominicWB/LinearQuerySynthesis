import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.IfcD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.RowDX
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11t.Cong
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11t.SrdLtY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD4
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.GDC4
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.BcW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsRD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsSrdEnvCW
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.Cnt
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.CntNP
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.RowE2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvStmtB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1V
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Inter
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBb

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 Refined.YGen

theorem srd_inputs4_verified : ∀ T : ℕ, 98 ≤ T → W1k.TStageInV2W BdA2 vA2 W1m.SRB T → TStageInVY4 BdA2 vA2 SRD T := by
  intro T hT hR
  obtain ⟨c,C,hc,hC⟩ := GDC4.srd_cost4 (fun n p Z => W11t.xpBg_envWRD_eq n p (RS.rCh n p) Z [])
    (fun n p => (W12d.progRBX_xpBg_le n p).trans (W12d.progRBX_cnt_np n p))
  have he := srd_envC_holds hT
  refine ⟨⟨RowDY.progRDY, fun n p _ => RowDY.envWRD n p (RS.rCh n p),
    fun n p Uin _ => srd_tmpl_eval n p Uin, he.1, he.2, W11t.srdLt_ycm, c,C,hc,hC⟩,
    hR.src,hR.nums,fun n p _ _ => WireRD.progRD_ok_dh n p _, hR.srcLt, ?_, hR.W, W11z.srd_bcW⟩
  intro n p Uin _
  show WireR.outR n p (RS.rCh n p) < WireR.nIn n p (RS.rCh n p) + (WireRD.progRD n p (RS.rCh n p)).length
  have heq := WireRS.progRS_out_len n p (RS.rCh n p)
  rw [WireRD.progRD_length_dh]
  omega

end LinearQuerySynthesis.IBC.D11G
