import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CommonEntry
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonBind
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonCharge
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.D11G
open GY.Block

theorem genA2_time_oracleCircD_of_operator : GenTimeA2W (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireD.oracleCircD n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) :=
  genA2_time_oracleCircD_of_entry blockEntry blockK block_entry_spec

theorem genA2_time_oracleCircD : GenTimeA2 (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireD.oracleCircD n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) :=
  genA2_time_oracleCircD_of_operator.toEntry


end LinearQuerySynthesis.IBC.D11G
