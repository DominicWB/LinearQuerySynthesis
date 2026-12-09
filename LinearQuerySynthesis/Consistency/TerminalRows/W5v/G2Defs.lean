import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Table
import LinearQuerySynthesis.RandomSubcubic.RecordRootFront
import LinearQuerySynthesis.RandomSubcubic.WiredRowsInput
import LinearQuerySynthesis.RandomSubcubic.GateBank
import LinearQuerySynthesis.RandomSubcubic.WiredScreenChild
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
import LinearQuerySynthesis.Consistency.SubcubicCounts.Levels
set_option autoImplicit false

/-!
**Inputs.** The body twin reads the inputs (`frontArgs H aK aU`, `FrontHeap`: the kernel emission
and the level's code list on the heap) and the public numbers of the level (`pubArgs`, 26 parameters,
as `frontPub`: computing them is not part of the twin). It runs `front_twin`,
`ports_twin_stmt` and `chosen_twin_pf`; the payload twin reads the chosen array (`encAP H.chosen`, the
encoding) and the level's row permutation; the body twin computes the table of `GateFactor.front`.

**Hypotheses** of `body_twin`, `bodyC_spec` beyond the machine's: `FrontOK` (public front
permutation, certified kernel), `i < J` and `BaseIdentity` of the formula: those of
`payload_spec` and `levels`, which give the common pin width `K` the eight-way read needs.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule

/-! ## Encodings and public data -/


/-- **The public numbers of level `i`** (26 parameters): configuration fields, level values,
dimensions, exponents, word widths, cardinalities, the slot width and the row precision. -/
noncomputable def pubArgs (C₀ n p i : ℕ) : List ℤ :=
  let C := final C₀ n p
  let es := exponent C₀ n p
  [(i : ℤ), (C.J : ℤ), (C.d₀ : ℤ), (C.L : ℤ), (C.K : ℤ), (C.K₁ : ℤ), (C.K₂ : ℤ), (C.Q : ℤ),
    (C.Bbits : ℤ), (C.prime : ℤ), (C.prec : ℤ), (C.rowBits : ℤ), (C.zBits : ℤ), (C.drop (i+1) : ℤ),
    (C.mixBits i : ℤ), (dim C i : ℤ), (dim C (i+1) : ℤ), (es i : ℤ), (es (i+1) : ℤ),
    (AssembledBit.W C : ℤ), (AssembledBit.D C : ℤ), (AssembledBit.K C : ℤ), (card C i : ℤ),
    (card C (i+1) : ℤ), ((ComplexStageSchedule.shape C₀ n p i).vSlot : ℤ), (SubcubicFile.rowQ n p : ℤ)]

/-- **The small public sizes of level `i`**: counts, widths and bit sizes (no dimension). -/
noncomputable def tailSmall (C₀ n p i : ℕ) : ℕ :=
  let C := final C₀ n p
  let es := exponent C₀ n p
  C.J + C.L + C.K + C.K₁ + C.K₂ + C.Q.size + C.Bbits + C.prime.size + C.prec + C.rowBits + C.zBits +
    C.mixBits i + es i + es (i+1) + AssembledBit.W C + AssembledBit.D C + AssembledBit.K C +
    (ComplexStageSchedule.shape C₀ n p i).vSlot

/--  **Work of the part of a level body**: quadratic in the dimension, polynomial in the small sizes. -/
noncomputable def tailWork (C₀ n p i c j : ℕ) : ℕ :=
  c * (dim (final C₀ n p) (i+1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ j





end BodyTwin

namespace SubcubicFile

open IBC IBC.LP RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin


end SubcubicFile

end RandomSubcubic

end LinearQuerySynthesis
