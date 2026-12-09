import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.Statements

set_option autoImplicit false

/-!
# The generation time of Theorem A.2 for `WireB.oracleCircB`

    GenTimeA2 (fun n p => OW.width n p (rCh n p))
      (fun n p Uin => (WireB.oracleCircB n p (rCh n p) Uin
        (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))).gates)

* `GwB`: the gate list of `WireB.oracleCircB` with amplitude-coefficient slots `WireBA.termSlotA`
  and `WireBA.colSlotA` at precision `RS.rCh n p`.
* `genB_list`: definitional serialization identity (proved by `rfl`) showing that the serialized
  bitstream written for `GwB` coincides with the bitstream passed to `evalBits` by the indexed evaluator `BitEval.evalA2`
  (`WireBA.classicalA2F_oracleCircBA`).
* The corresponding machine-generation theorem `IBC.genA2_time_oracleCircB` is proved in
  `LinearQuerySynthesis/Consistency/Generation/AFExtra/Frozen.lean:20`.
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC RandomSubcubic

/-- **The gate list of the Theorem A.2 circuit**: `WireB.oracleCircB` at the precision
`RS.rCh n p` with the terminal slot `WireBA.termSlotA` and the column slot `WireBA.colSlotA`. -/
noncomputable abbrev GwB (n p : ℕ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : List Gt :=
  (Refined.WireB.oracleCircB n p (Refined.RS.rCh n p) Uin
    (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
    (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates


/-- The list written in `genA2_time_oracleCircB` is the list read by the indexed evaluator `BitEval.evalA2`
of the same circuit (`WireBA.classicalA2F_oracleCircBA`). -/
theorem genB_list (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    serial (EvaluateBit.width (Refined.Bin.OW.width n p (Refined.RS.rCh n p)) (GwB n p Uin).length)
        (GwB n p Uin) =
      (ProductSerial.emit
        (EvaluateBit.width (Refined.Bin.OW.width n p (Refined.RS.rCh n p))
          (Refined.WireB.oracleCircB n p (Refined.RS.rCh n p) Uin
            (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
            (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates.length)
        (Refined.WireB.oracleCircB n p (Refined.RS.rCh n p) Uin
          (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
          (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates).val :=
  rfl

end IBC

end LinearQuerySynthesis

