import LinearQuerySynthesis.Consistency.TerminalRows.W5af.RowAsmJ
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



/-! ## P: the input words of the prefix -/

abbrev layPins_twin_statement : Prop := ∃ (T : LProg) (c : ℕ), ∀ (S : RecordWordRowJoined.Layout) (aE : ℕ), 1 ≤ S.R.W → IsTwin T 6 (fun xs m => xs = [(S.R.W : ℤ), (S.R.s : ℤ), (S.R.L : ℤ), (S.D.o : ℤ), (aE : ℤ), ((TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)).length : ℤ)] ∧ HeapAt m aE (TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e))) (fun _ _ => encL S.pins) (fun _ => c * (S.R.L + (TwinLX.encLEs ((S.F.R.Dec S.F.pz S.F.o).map Refined.LX.LE.e)).length + S.D.o * S.R.W + 1) * (S.R.W + 1) ^ 2) (fun _ => (S.F.o + S.F.R.nQ + S.R.W).size + c)



end

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis
