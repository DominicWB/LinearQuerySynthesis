import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cDefs
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Glue2

set_option autoImplicit false

/-! Supporting definitions and lemmas (`bodyG`, `gridP`). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5

/-! ## The grid reset: parameters `E, b, V, z, a, n` at levels `0 … 5` -/

/-- One output wire `j` (level `10`): the source index `idx = j + (E - b)` (level `11`); below the word
the pad wire `z`, inside it the word's wire (heap), above it the top `T` (level `9`). -/
def bodyG : LProg :=
  .bind .add (av 10) (av 6) (.bind .lt (av 11) (al 0) (.ite (av 12) (.out (av 3))
    (.bind .lt (av 11) (av 5) (.ite (av 13)
      (.bind .add (av 4) (av 11) (.hget (av 14) (.out (av 15)))) (.out (av 9))))))

/-- **The grid reset** `WiredGridRound.output E b V z ws`, the word `ws` (length `n`) at heap address `a`:
`E - b` (level `6`), the top `T` (level `9`: the top wire, or `z` / `0` for the empty word), `V` wires. -/
def gridP : LProg :=
  .bind .sub (av 0) (av 1) (.ite (av 5)
    (.bind .add (av 4) (av 5) (.bind .sub (av 7) (al 1) (.hget (av 8) (.loop (av 2) bodyG))))
    (.bind .add (al 0) (al 0) (.bind .lt (av 6) (al 0) (.bind .mul (av 8) (av 3) (.loop (av 2) bodyG)))))

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
