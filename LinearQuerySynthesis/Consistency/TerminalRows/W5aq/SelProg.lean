import LinearQuerySynthesis.Consistency.TerminalRows.W5n.G3IfaceV3
import LinearQuerySynthesis.Consistency.TerminalRows.W5n.G3SubDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.TerminalRows.W5t.Rows
import LinearQuerySynthesis.Consistency.TerminalRows.W5q.G3C
set_option autoImplicit false

/-!
Parameters (levels `0 … 11`): `termArgs C es` (`d₀, L, Q, K₁, K₂, prec, Bbits, e = es 0, W`), then
`base`, `aJ` (heap address of the selector wires `idx`), `k = |idx|`.

* levels `12, 13, 14`: `U = e + 4`, `d₀ U`, `w = 2 d₀ U` (the row width);
* copy of `matT` output (`encAP (matrix d₀ W e)`) to the heap: levels `15, 16, 17` (`h₁` at 17);
* copy of `selP` output (`encRows (row P U 0) k`) to the heap: levels `18, 19, 20`
 (`len₂ = 2^k w` at 18, `aR` at 20);
* the table program `TT` (`table_twin`) on `[base, w, aR, aJ, k]`: the gates;
* the output wires: if `k ≠ 0`, the progression `a, a + 3, …` of `w` wires with
 `a = base + (3 len₂ - 6 w) + 2` (`affine_twin` program `TA`); if `k = 0`, row `0` read back from
 the heap (`outHP`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SelTwin

open IBC IBC.LP

/-- The tail after both copies (depth 21). -/
def tailP (TT TA : LProg) : LProg :=
  .seq (TT.call 5 21 [.var 9, .var 14, .var 20, .var 10, .var 11])
    (.ite (.var 11)
      (.bind .mul (.var 18) (.lit 3) <| .bind .mul (.var 14) (.lit 6) <| .bind .sub (.var 21) (.var 22) <|
        .bind .add (.var 9) (.var 23) <| .bind .add (.var 24) (.lit 2) <|
        TA.call 3 26 [.var 25, .lit 3, .var 14])
      (outHP.call 2 21 [.var 20, .var 18]))

/-- The rows copy, then the tail (depth 18). -/
def rowsP (TT TA : LProg) : LProg :=
  matP 18 (shiftP (GuardTwin.selP.call 6 18 [.var 0, .var 12, .lit 0, .var 11, .var 12, .var 17]) 18 1)
    (tailP TT TA)

/-- **The column selection program** (depth 12), for the table program `TT` and the progression
program `TA`. -/
def selProg (TT TA : LProg) : LProg :=
  .bind .add (.var 7) (.lit 4) <| .bind .mul (.var 0) (.var 12) <| .bind .mul (.var 13) (.lit 2) <|
    matP 15 (shiftP (TermTwin.matT.call 3 15 [.var 0, .var 8, .var 7]) 15 1) (rowsP TT TA)

end SelTwin

end RandomSubcubic

end LinearQuerySynthesis
