import LinearQuerySynthesis.Consistency.UniformQGen.TW17.Ws

set_option autoImplicit false

/-!
`coreP` over `[E, o, O, nR, L, aE]` (the register sizes `es` on the heap at `aE`): the blocks
`u = L - 1, …, 0` of the grid (`uBody`), each the registers `h = nR - 1, …, 0` (`hBody`, the transform
`wsP` of the register `startN E o nR es u h`, size `es[u]`), then the degree register (`wsP` at `o`, size
`E`). The offset `Σ_{v < u} nR es[v]` of block `u` is the length of a counted output (`sumP`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW17

open IBC IBC.LP IBC.LP.TW17 Elem SLC TwinRC

/-- The prefix sum of block `u` (depth `10`): `nR · es[v]` zeros for every `v < u`. -/
def sumP : LProg :=
  .loop (.var 6) (bindsP [(.add, .var 5, .var 10)] (.hget (.var 11)
    (.bind .mul (.var 3) (.var 12) (.loop (.var 13) (.out (.lit 0))))))

/-- Register `h` of block `u` (depth `13`, `h` at level `12`): the start, then `wsP`. -/
def hBody : LProg :=
  bindsP [(.mul, .var 8, .var 12), (.add, .var 11, .var 13)] (wsP.call 4 15 [.var 0, .var 2, .var 14, .var 8])

/-- Block `u` of the grid (depth `7`, `u` at level `6`). -/
def uBody : LProg :=
  bindsP [(.add, .var 5, .var 6)] (.hget (.var 7) (.count sumP
    (bindsP [(.add, .var 1, .var 0), (.add, .var 10, .var 9)] (revLoopP (.var 3) 12 hBody))))

/-- **The product transform of the grid registers** over `[E, o, O, nR, L, aE]`. -/
def coreP : LProg :=
  .seq (revLoopP (.var 4) 6 uBody) (wsP.call 4 6 [.var 0, .var 2, .var 1, .var 0])

end TW17

end GenA2

end RS

end Refined

end LinearQuerySynthesis
