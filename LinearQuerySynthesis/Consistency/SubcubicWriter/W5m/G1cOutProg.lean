import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cChain

set_option autoImplicit false

/-! Supporting definitions and lemmas (`pinB`, `outWordP`, `cellC`, `childP`). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5

/-- One wire `t` (level `29`) of the word: `top + min (kOut I J t) P` (`top` level `19`, the table row at
level `28`), pushed on the heap. -/
def pinB : LProg :=
  .bind .add (av 28) (av 29) (.hget (av 30) (.bind .monus (av 31) (av 3) (.bind .sub (av 31) (av 32)
    (.bind .add (av 19) (av 33) (.push (av 34))))))

/-- **One rounded child word**: the heap length `L` (level `16`), `top = base + (m + 1) cost` (`19`),
`side = d + s + d` (`21`), the row `I = imag side + i` (`23`) and column `J = d + s + j` (`24`), the table
row `aK + (I N + J) W` (`28`); push the `W` wires at `L`, then the grid reset at `E = (m + 1)(e + e)`. -/
def outWordP : LProg :=
  .hlen (bindsP [(.add, av 8, al 1), (.mul, av 17, av 2), (.add, av 6, av 18), (.add, av 4, av 5),
      (.add, av 20, av 4), (.mul, av 12, av 21), (.add, av 22, av 13), (.add, av 20, av 14), (.mul, av 23, av 1),
      (.add, av 25, av 24), (.mul, av 26, av 0), (.add, av 15, av 27)]
    (.seq (.loop (av 0) pinB)
      (bindsP [(.add, av 7, av 7), (.mul, av 17, av 29)] (gridP.call 6 31 [av 30, av 9, av 10, av 11, av 16, av 0]))))

/-- One child word `q` (level `15`, `q = (i d + j) 2 + k`): `q / 2` (`16`), `k = q % 2` (`17`), `i` (`18`),
`j` (`19`), then the rounded word with `imag = (k ≠ 0)`. -/
def cellC : LProg :=
  bindsP [(.div, av 15, al 2), (.mod, av 15, al 2), (.div, av 16, av 4), (.mod, av 16, av 4)]
    (outWordP.call 16 20 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9, av 10, av 11, av 17, av 18,
      av 19, av 12])

/-- **All rounded child words** (parameters `W, N, cost, P, d, s, base, e, m, grid, V, z, aK`): `d d` (level `13`),
`2 d d` words (level `14`). -/
def childP : LProg :=
  bindsP [(.mul, av 4, av 4), (.add, av 13, av 13)] (.loop (av 14) cellC)

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
