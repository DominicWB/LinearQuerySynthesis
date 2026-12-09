import LinearQuerySynthesis.Consistency.TerminalRows.W5af.RowSubJ
set_option autoImplicit false

/-!
# Row part: the assembly pieces at levels `i < J`

* gates: `rowReads b ++ link (rowBase b) (inPins (rowInputs b)) lay.gs` (`RecordRowKinds.block`,
 `gates`, WiredProduct's `link`);
* pins of kind `k`: `(if k = 2 then D.leftPins else D.rightPins).map (port rb N₂ ∘ port fe N₁)` with
 `rb = rowBase b`, `N₂ = |inPins| + |lay.gs|`, `fe = lay.freqEnd`, `N₁ = |lay.pins| + |D.gateList|`
 (`outL`, `outR`, `Layout.output`).

| piece | statement | value | from |
| --- | --- | --- | --- |
| 2a | `reads_twinJ_statement` | `rowReads b` | `rowNums`, `fieldGatesR_twin`, `regPins_eq`, `affine_twin` |
| 2b | `inPins_twinJ_statement` | `inPins (rowInputs b)` | `rowNums`, `fieldPinsR_twin` |
| 2c | `layGs_twinJ_statement` | `lay.gs` | `dec_twin`, `pre_twin`, `wcircLets_twin`, `link_twin`, `TwinLX.TW9.lprogOut_twin_of` |
| 2d | `prefixPins_twinJ_statement` | `D.leftPins` / `D.rightPins` (kind `k`) | `pre_twin`, `TwinLX.TW9.lprogOut_twin_of`, `wcircLets_twin` |
| 2e | `layNums_twinJ_statement` | `[lay.freqEnd, lay.pins.length + D.gateList.length]` | as 2c |
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

open IBC IBC.LP SLC TwinRC GateTwin OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin
open IBC.LP.TC

attribute [-instance] Refined.instEnumPiFin

noncomputable section

/-- The `L + 2` field reads of the row part at `b`. -/
def rowReadsAt (C₀ n p i b : ℕ) : List Gt :=
  RecordRowKinds.rowReads (final C₀ n p) (exponent C₀ n p) i b

/-- The input pins of the row circuit (the reads' output words, flattened). -/
def inPinsAt (C₀ n p i b : ℕ) : List ℕ :=
  RecordRowKinds.inPins (final C₀ n p) i (SubcubicFile.rowQ n p)
    (RecordRowKinds.rowInputs (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p) b)

abbrev reads_twinJ_statement : Prop := ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J → IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b) (fun _ _ => encGtL (rowReadsAt C₀ n p i b)) (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

abbrev inPins_twinJ_statement : Prop := ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J → IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b) (fun _ _ => encL (inPinsAt C₀ n p i b)) (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))


end

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis
