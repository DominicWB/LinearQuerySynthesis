import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.BSubDefs

set_option autoImplicit false

/-!
**The stage.** `G.floorsG = G.seed ++ RecordColumnMass.code …` (`ColWords.lean`), with
`G.seed = Seed.code P G.w G.e G.L G.base G.zp G.op G.inPins` = `SLC.comp` of the let-program
`Seed.prog P w e` on the input words `G.inPins` (`n = P.n + 1`), then `SLC.comp` of `P.code L` on its
result words (`n = P.n`), then `SLC.comp` of `RecordColumnPrefix.es (degree L k) (dim L k) Q b` on
the words `RecordColumnMass.inputs …` (`n = 2 (dim L k)`). `compLets_twin` needs each
let-program encoded on the heap (`TwinLX.encLEs (es.map LE.e)`) and its input table (`srcTab`) (see `encRt`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace B1

open IBC IBC.LP SLC TwinRC HornerTwin GateTwin RecordColumn RecordColumn.Arrays ColumnWords
  ComplexFeedbackInput

/-! ## Definitions -/

/-- The table of a seed-port family `r`: `r j c q` for `j < L`, `c < k`, `q < 2`, in this order
(`encR G = encRt G.L P.k G.r`). -/
def encRt (L k : ℕ) (r : ℕ → Fin k → ℕ → List ℕ) : List ℤ :=
  encL ((List.range L).flatMap fun j => (List.finRange k).flatMap fun c =>
    (List.range 2).flatMap fun q => r j c q)

/-! Seed input-table twin (`seedIn_twin`) is proved in `W5as/B1a.lean`. -/

/-! Seed-program encoding twin (`encSeed_twin`) is proved in `W5as/B1b.lean`. -/

/-! Row-cache encoding twin (`encCode_twin`) is proved in `W5as/B1c.lean`. -/

/-! Prefix-floor encoding twin (`encEs_twin`) is proved in `W5as/B1d.lean`. -/

/-! Floors input-table twin (`massIn_twin`) is proved in `W5as/B1e.lean`. -/

end B1

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
