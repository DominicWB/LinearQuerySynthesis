import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G4Defs
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Glue2

set_option autoImplicit false

/-! Supporting definitions and lemmas (`bitP`, `wordP`, `wordsP`, `rootP`). -/

namespace LinearQuerySynthesis.RandomSubcubic.RootTwin

open IBC IBC.LP IBC.LP.TW5

/-- One bit: the heap's last cell `u` (level `13`), output `[u % 2, 0]`, push `u / 2`.
Depth `11` (level `10` is the bit index). -/
def bitP : LProg :=
  .hlen (.bind .sub (av 11) (al 1) (.hget (av 12)
    (.bind .mod (av 13) (al 2) (.seq (outsP [av 14, al 0]) (.bind .div (av 13) (al 2) (.push (av 15)))))))

/-- One word (level `7` its index): read `y` at `aX + w`, push it, then `e + 4` bits. Depth `8`. -/
def wordP : LProg :=
  .bind .add (av 3) (av 7) (.hget (av 8) (.seq (.push (av 9)) (.loop (av 4) bitP)))

/-- The words: `N = e + 4` (level `4`), `d d` (level `5`), `2 d d` (level `6`). Depth `4`. -/
def wordsP : LProg :=
  .bind .add (av 1) (al 4) (.bind .mul (av 2) (av 2) (.bind .add (av 5) (av 5) (.loop (av 6) wordP)))

/-- **The root pins**: `zero, one`, the tag pins, the register pins, then the bit pins. -/
def rootP : LProg :=
  .seq (outsP [al 0, al 0, al 1, al 0])
    (.seq (.loop (av 0) (outsP [al 2, av 4]))
      (.seq (.loop (av 0) (outsP [al 3, av 4])) wordsP))

end LinearQuerySynthesis.RandomSubcubic.RootTwin
