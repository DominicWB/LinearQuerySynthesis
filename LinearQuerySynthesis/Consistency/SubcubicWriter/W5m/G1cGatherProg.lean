import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cSteps

set_option autoImplicit false

/-! Supporting definitions and lemmas (`wireG`, `colG`, `rowG`, `gatherP`). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5

/-- One wire `t` (level `30`) of entry `(I, J)` (its first wire at level `29`). -/
def wireG : LProg := .bind .add (av 29) (av 30) (.hget (av 31) (.out (av 32)))

/-- One column `J` (level `19`): the half `g = [b ≤ J]`, the index `J - g b`, the column `g d + cc[J - g b]`,
the address of the entry, then its `W` wires. -/
def colG : LProg :=
  stepsP [.b .le (av 2) (av 19), .b .mul (av 20) (av 2), .b .sub (av 19) (av 21), .b .add (av 6) (av 22), .h (av 23),
    .b .mul (av 20) (av 0), .b .add (av 25) (av 24), .b .add (av 18) (av 26), .b .mul (av 27) (av 3),
    .b .add (av 4) (av 28)] (.loop (av 3) wireG)

/-- One row `I` (level `10`): the half `f = [a ≤ I]`, the index `I - f a`, the row `f d + rr[I - f a]`, then the
columns. -/
def rowG : LProg :=
  stepsP [.b .le (av 1) (av 10), .b .mul (av 11) (av 1), .b .sub (av 10) (av 12), .b .add (av 5) (av 13), .h (av 14),
    .b .mul (av 11) (av 0), .b .add (av 16) (av 15), .b .mul (av 17) (av 9)] (.loop (av 8) colG)

/-- **The signed sub-block** `gather P rr cc`: `2 a`, `2 b`, `2 d` (levels `7, 8, 9`), then the rows. -/
def gatherP : LProg :=
  stepsP [.b .add (av 1) (av 1), .b .add (av 2) (av 2), .b .add (av 0) (av 0)] (.loop (av 7) rowG)

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
