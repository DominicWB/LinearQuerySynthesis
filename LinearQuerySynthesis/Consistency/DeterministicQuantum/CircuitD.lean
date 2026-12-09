import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.DeterministicQuantum.Camp.D9.Statements
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11k.AD
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.Statements
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

set_option autoImplicit false
namespace LinearQuerySynthesis.Refined.WireD
open Matrix SLC Gen Exec Bin RandomSubcubic

theorem circuitD_answer {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
    (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2) :
    (oracleCircD n p r Uin (WireBA.termSlotA n p r) (WireBA.colSlotA n p r)).eval a =
      OWA.oracleBitWireA n p r Uin a :=
  (oracleCircD_eval (WireBA.termSlotA_specW n p r) (WireBA.colSlotA_specW n p r) hA a).trans
    (WireBA.slotsA_bit hA a)

theorem circuitD_classical :
    BitEval.ClassicalA2F (fun n p=>AddrP.AdmW n p)
      (fun n p Uin=>OWA.oracleBitWireA n p (RS.rCh n p) Uin)
      (fun n p Uin=>oracleCircD n p (RS.rCh n p) Uin (WireBA.termSlotA n p (RS.rCh n p))
        (WireBA.colSlotA n p (RS.rCh n p))) :=
  BitEval.classicalA2F_oracleCircD (fun n p=>WireBA.termSlotA n p (RS.rCh n p))
    (fun n p=>WireBA.colSlotA n p (RS.rCh n p)) (fun n p=>WireBA.vTA n p (RS.rCh n p))
    (fun n p=>WireBA.vCA n p (RS.rCh n p)) (fun n p=>WireBA.termSlotA_specW n p _)
    (fun n p=>WireBA.colSlotA_specW n p _) WireBA.termSlotA_table WireBA.colSlotA_table _
    (fun _ _ _ h a=>WireBA.slotsA_bit h a)

end LinearQuerySynthesis.Refined.WireD

