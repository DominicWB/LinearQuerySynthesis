import LinearQuerySynthesis.Consistency.RowLayout.W5af.RowLets
import LinearQuerySynthesis.Consistency.TerminalRows.W5bf.RowGsSplit
import LinearQuerySynthesis.Consistency.RowLayout.W5af.RowAsmJ
set_option autoImplicit false

/-!
 `S.gs = S.F.gateList ++ link S.freqEnd S.pins (S.D.gs ++ [const 0])`.

| component | statement | value |
| --- | --- | --- |
| Prefix input pins | `layPins_twin_statement` / `layPins_twin_explicit` | `encL S.pins`: the `S.D.o` input words of the prefix, from the decoder's let-program on the heap |
| Row-layout bounds | `rowBounds_explicit` | the sizes of the row layout at level `i < J` against `dim (i+1)` and `tailSmall` |
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

open IBC IBC.LP SLC TwinRC GateTwin OracleRecords RecordDispatchStage RecursiveSchedule BodyTwin
open IBC.LP.TC

attribute [-instance] Refined.instEnumPiFin

noncomputable section

/-! ## Definitions -/

/-- The small sizes of a joined row layout (polynomial in `tailSmall` at the scheduled configuration). -/
def rowSm (S : RecordWordRowJoined.Layout) : ℕ :=
  S.R.W + S.R.L + S.KM + S.A + S.P.size + S.R.K₁ + S.R.K₂ + S.R.Kh + S.R.bF

/--
 The bit sizes of the data numbers of a joined row layout (linear in `tailSmall` at the scheduled
configuration): the decoder's numbers (`fqM`, `dec_twin`), the prefix's numbers (`rwM`,
`pre_twin`), the decoder's table sizes, the wire offsets of the decoder's words, `KM`, `A` and the
size of `P`.
-/
def rowFitW (S : RecordWordRowJoined.Layout) : ℕ :=
  (13 * fqM S.F.R S.F.pz S.F.o ^ 3).size + (64 * (S.R.s + S.R.L + 1) ^ 3).size +
    (17 * rwM S.R S.D.q S.D.m S.D.u S.D.ok S.D.o).size + (S.F.o + S.F.R.nQ + S.R.W + S.D.o).size +
    S.KM + S.A + S.P.size





end

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis
