import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cList

set_option autoImplicit false

/-! Supporting definitions and lemmas (`cellA`, `alignedP`). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5

/-- One word `q` (level `9`, the words in the order `q = (i d + j) 2 + k`): its address `a + q w`
(level `11`), then the grid reset of the word. -/
def cellA : LProg :=
  .bind .mul (av 9) (av 5) (.bind .add (av 6) (av 10) (gridP.call 6 12 [av 0, av 1, av 2, av 3, av 11, av 5]))

/-- **The aligned input array** `ComplexFeedbackInput.aligned e f V z P`, `P` at heap address `a`:
`d d` (level `7`), `2 d d` words (level `8`). -/
def alignedP : LProg :=
  .bind .mul (av 4) (av 4) (.bind .add (av 7) (av 7) (.loop (av 8) cellA))

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
