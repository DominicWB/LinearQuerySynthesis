import LinearQuerySynthesis.Consistency.TerminalPrep.TW10.Util
set_option autoImplicit false

/-!
* `benP TL TO TW TB` over `[Wd, K, n, m, G, ν dflt, aD, aP, aW, aO, aX, |encLEs xs|, aQ]`: `n Wd`; the
  compiled circuit `gs` (`TL`, copied to the heap), `|gs|`, `N = n Wd + |gs|`; the output wires
  `lpo` (`TO`), interleaved with the output-wire numbers (`zipP`) into the pair list of the Bennett
  circuit; the wire map below `N` (`TW`); the lowered Bennett circuit (`TB`).
* `phP TL TO TW TP` over `[Wd, K, n, G, ν dflt, ν a, aD, aP, aW, aX, |encLEs xs|, o.1, o.2]`: the
  same, with the one pair `o` written to the heap, its output wire read back, and the phase circuit
  (`TP`).
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW10L

namespace TW10

/-- **The program of `lwordBen_twin`.** -/
def benP (TL TO TW TB : LProg) : LProg :=
  .bind .mul (.var 2) (.var 0) <|
  matP 14 (shiftP (TL.call 4 14 [.var 0, .var 2, .var 10, .var 11]) 14 1) <|
  .bind .div (.var 14) (.lit 3) <| .bind .add (.var 13) (.var 17) <|
  matP 19 (shiftP (TO.call 6 19 [.var 0, .var 2, .var 10, .var 11, .var 12, .var 3]) 19 1) <|
  matP 22 (shiftP (zipP.call 3 22 [.var 21, .var 9, .var 3]) 22 1) <|
  matP 25 (shiftP (TW.call 9 25
    [.var 0, .var 1, .var 2, .var 4, .var 18, .var 5, .var 6, .var 7, .var 8]) 25 1) <|
  TB.call 6 28 [.var 13, .var 27, .var 16, .var 17, .var 24, .var 3]

/-- **The program of `lwordPhaseC_twin`.** -/
def phP (TL TO TW TP : LProg) : LProg :=
  .bind .mul (.var 2) (.var 0) <|
  matP 14 (shiftP (TL.call 4 14 [.var 0, .var 2, .var 9, .var 10]) 14 1) <|
  .bind .div (.var 14) (.lit 3) <| .bind .add (.var 13) (.var 17) <|
  matP 19 (shiftP (outsP [.var 11, .var 12]) 19 1) <|
  matP 22 (shiftP (TO.call 6 22 [.var 0, .var 2, .var 9, .var 10, .var 21, .lit 1]) 22 1) <|
  .hget (.var 24) <|
  matP 26 (shiftP (TW.call 9 26
    [.var 0, .var 1, .var 2, .var 3, .var 18, .var 4, .var 6, .var 7, .var 8]) 26 1) <|
  TP.call 6 29 [.var 13, .var 28, .var 16, .var 17, .var 25, .var 5]

end TW10

end TwinLX

end LinearQuerySynthesis
