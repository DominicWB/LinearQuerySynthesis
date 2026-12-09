import LinearQuerySynthesis.Consistency.RowLayout.W5af.RowAsmJ
set_option autoImplicit false

/-! # The row part in terms of the assembly pieces (value equations) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

open IBC IBC.LP SLC TwinRC GateTwin OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin
open RecordPayload

attribute [-instance] Refined.instEnumPiFin

theorem gates_eq (C₀ n p i b : ℕ) :
    (p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).gates b =
      rowReadsAt C₀ n p i b ++
        WiredProduct.link (b + (rowReadsAt C₀ n p i b).length) (inPinsAt C₀ n p i b) (rowLay C₀ n p i).gs := rfl

theorem pins_eq (C₀ n p i b : ℕ) (k : Fin 8) :
    (p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).pins b k =
      (if k = 2 then (rowLay C₀ n p i).D.leftPins else (rowLay C₀ n p i).D.rightPins).map fun t =>
        WiredProduct.port (b + (rowReadsAt C₀ n p i b).length)
          ((inPinsAt C₀ n p i b).length + (rowLay C₀ n p i).gs.length)
          (WiredProduct.port (rowLay C₀ n p i).freqEnd
            ((rowLay C₀ n p i).pins.length + (rowLay C₀ n p i).D.gateList.length) t) := by
  by_cases hk : k = 2
  · simp only [p2, hk, ↓reduceIte, RecordRowKinds.pins2, RecordRowKinds.outL,
      RecordWordRowJoined.Layout.output, List.map_map]
    rfl
  · simp only [p2, hk, ↓reduceIte, RecordRowKinds.pins3, RecordRowKinds.outR,
      RecordWordRowJoined.Layout.output, List.map_map]
    rfl

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis
