import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.IfcD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.RowDX
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements

set_option autoImplicit false

/-!
# Width-bound proposition `SrdLt` for the Boolean-block row stage `SRD`

Defines the row-stage two-width template predicate `SrdLt` (`M.LtY (envWRD n p (rCh n p)) (c * vA2 n p) (c * Tb n p) progRDY`).
The row-stage input implication `srd_inputs4_verified` (taking `98 ≤ T` and
`W1k.TStageInV2W BdA2 vA2 W1m.SRB T` to produce `TStageInVY4 BdA2 vA2 SRD T`) is proved in
`NewDH/InputsRow.lean`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace W11t

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/-! ## The model's facts at the row template -/

/-- **Two-width bound predicate `SrdLt (M : YCM)` for the fixed row template `RowDY.progRDY` and
environment `RowDY.envWRD`** (varying the cost model `M`; specializing to `M = ycm` provides the
witnessed `LtY` conjunct of `TStageInVY4.tmpl` in `CampD11/StatementsGD4.lean`). -/
def SrdLt (M : YCM) : Prop :=
  ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
    M.LtY (YGen.RowDY.envWRD n p (RS.rCh n p)) (c * vA2 n p) (c * Prm.Tb n p) YGen.RowDY.progRDY


end W11t

end D11G

end IBC

end LinearQuerySynthesis
