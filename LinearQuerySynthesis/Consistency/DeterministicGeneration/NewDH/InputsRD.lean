import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11j.RD
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements

set_option autoImplicit false

namespace LinearQuerySynthesis.Refined.WireRD

open SLC SLC.WExp XC Exec Bin YC

open FbC CholE Matrix ChainC Decoder WireR WireRS

variable (n p r : ℕ)

theorem progRD_length_dh : type_of% @_root_.LinearQuerySynthesis.Refined.WireRD.progRD_length :=
  @_root_.LinearQuerySynthesis.Refined.WireRD.progRD_length

/--  Every entry reads earlier words (`LevD_ok`, `progRB_ok` for the rest). -/
theorem progRD_ok_dh (n p r : ℕ) : YLetsOK (progRD n p r) (WireR.nIn n p r) := by
  exact progRD_ok_aux n p r

end LinearQuerySynthesis.Refined.WireRD
