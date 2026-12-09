import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false

/-!
# The programs of the kit (`size_twin`, `resize_twin`)

`sizeP`: push `x`, then count the outputs of `m` halving steps (one output per nonzero value).
`resizeP`: for `l < V`, output the heap cell at `a + min l (len - 1)` (`WiredScreen.resize` reads the
word at `min l (len - 1)`, the top wire past the end; an empty word gives `0`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5al

/-- One halving step (level 3 + counter at level 3): read the heap top `y`, push `y / 2`, output `1`
if `y ≠ 0`. Levels: `3` counter, `4` heap length, `5` its predecessor, `6` `y`, `7` `y / 2`. -/
def halfStep : LProg :=
  .hlen (.bind .sub (.var 4) (.lit 1) (.hget (.var 5) (.bind .div (.var 6) (.lit 2)
    (.seq (.push (.var 7)) (.ite (.var 6) (.out (.lit 1)) .skip)))))

/-- **The bit size** of `x` (level 0) below `2^m` (level 1). -/
def sizeP : LProg :=
  .seq (.push (.var 0)) (.count (.loop (.var 1) halfStep) (.out (.var 2)))

/-- One resize step (levels `0` address, `1` length, `2` width, `3` index `l`): `4` = `len - 1`,
`5` = `l - (len - 1)` (truncated), `6` = `min l (len - 1)`, `7` = address, `8` = the cell. -/
def readStep : LProg :=
  .bind .monus (.var 1) (.lit 1) (.bind .monus (.var 3) (.var 4) (.bind .sub (.var 3) (.var 5)
    (.bind .add (.var 0) (.var 6) (.hget (.var 7) (.out (.var 8))))))

/-- One resize step: an empty word gives `0`. -/
def resizeStep : LProg := .ite (.var 1) readStep (.out (.lit 0))

/-- **A heap-held word resized** to width `V`. -/
def resizeP : LProg := .loop (.var 2) resizeStep

end W5al

end LP

end IBC

end LinearQuerySynthesis
