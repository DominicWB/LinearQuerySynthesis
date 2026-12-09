import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.RangeA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10g.A1
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.ValA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Consistency.Generation.CampW9j.LayA
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/-! # The column slot `colSlotA` meets the interface -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireCA

open SLC SLC.WExp XC Exec Bin WireB WireC


variable {n p r : ℕ}

variable (n p r) in
/-- Auxiliary specification `colSlotA_specW_of`. -/
theorem colSlotA_specW_of
    (hK : ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)), AddrP.AdmW n p Uin →
      ∀ a : Fin (OW.width n p r) → ZMod 2, ColAOK n p r Uin a) :
    (Slot.mk (circCA n p r) (srcC n p r) (WWA n p r) (nC n p r) (outWCA n p r (outCA n p r))).SpecW
      n p r (fun Uin a => GCA n p r Uin a (outCA n p r)) := by
  have hl : outCA n p r < nC n p r + (progCA n p r).length := by
    have := progCA_length n p r; omega
  exact WireB.specW_mk (by have := WWA_ge n p r; omega)
    (stage_circuitCA_w (r := r) (fun _ => 0) (WireB.idInB_admW n p) (hK _ (WireB.idInB_admW n p) _)).1
    fun Uin hA => ⟨fun k hk => WireC.srcC_lt hk, fun a => ⟨GCA n p r Uin a,
      fun k hk => GCA_inp a hk, (stage_circuitCA_w a hA (hK Uin hA a)).2.1 _ hl,
      (stage_circuitCA_w a hA (hK Uin hA a)).2.2.1 _ hl⟩⟩

end WireCA

end Refined

end LinearQuerySynthesis
