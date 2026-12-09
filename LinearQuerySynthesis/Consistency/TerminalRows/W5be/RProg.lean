import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit
set_option autoImplicit false

/-!
# The list programs of the row reads (RowAsmJ pieces 2a, 2b)

* `rlP TR` (6 parameters `b, U, cnt, aD, aR, rl`): the reads loop. It binds the output length `ℓ₀`, then
  for `j < cnt` reads the output length `ℓ`, puts `base = b + (ℓ - ℓ₀) / 3`, reads `D = heap[aD + 2j]`,
  `M = heap[aD + 2j + 1]` and calls the field-read twin `TR` on `[base, U, D, M, aR, rl, U]`.
* `plP TL TP` (7 parameters `b, U, cnt, aD, aR, rl, B`): the pins loop. For `j < cnt` it counts the
  output of the reads loop `TL` on `cnt = j` (the gates before read `j`), puts `base = b + count / 3`,
  reads `D`, `M` as above and calls the field-pins twin `TP` on `[base, U, D, M, B, aR, rl, U]`.
* `readsTop TN TA TL`, `pinsTop TN TA TPL` (27 parameters `partArgs`): copy the row numbers (`TN`) and
  the register wires (`TA` on `[2 + U, 1, U]`) to the heap, then call `TL` / `TPL`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

namespace ReadsR

open IBC IBC.LP

/-- The body of the reads loop at depth 8 (levels `0..5` parameters, `6` = `ℓ₀`, `7` = `j`). -/
def rlBody (TR : LProg) : LProg :=
  .blen (.bind .sub (.var 8) (.var 6) (.bind .div (.var 9) (.lit 3) (.bind .add (.var 0) (.var 10)
    (.bind .add (.var 7) (.var 7) (.bind .add (.var 3) (.var 12) (.hget (.var 13)
    (.bind .add (.var 13) (.lit 1) (.hget (.var 15)
      (TR.call 7 17 [.var 11, .var 1, .var 14, .var 16, .var 4, .var 5, .var 1])))))))))

/-- The reads loop (6 parameters `b, U, cnt, aD, aR, rl`). -/
def rlP (TR : LProg) : LProg := .blen (.loop (.var 2) (rlBody TR))

/-- The count of the reads before read `j` (depth 9: levels `0..6` parameters, `7` = `j`, `8` the
output length bound by `count`). -/
def plCnt (TL : LProg) : LProg := TL.call 6 9 [.var 0, .var 1, .var 7, .var 3, .var 4, .var 5]

/-- The rest of the body of the pins loop at depth 9 (level `8` = the count). -/
def plRest (TP : LProg) : LProg :=
  .bind .div (.var 8) (.lit 3) (.bind .add (.var 0) (.var 9)
    (.bind .add (.var 7) (.var 7) (.bind .add (.var 3) (.var 11) (.hget (.var 12)
    (.bind .add (.var 12) (.lit 1) (.hget (.var 14)
      (TP.call 8 16 [.var 10, .var 1, .var 13, .var 15, .var 6, .var 4, .var 5, .var 1])))))))

/-- The body of the pins loop at depth 8 (levels `0..6` parameters, `7` = `j`). -/
def plBody (TL TP : LProg) : LProg := .count (plCnt TL) (plRest TP)

/-- The pins loop (7 parameters `b, U, cnt, aD, aR, rl, B`). -/
def plP (TL TP : LProg) : LProg := .loop (.var 2) (plBody TL TP)

/-- The affine twin on `[2 + U, 1, U]` at depth 31. -/
def affC (TA : LProg) : LProg := TA.call 3 31 [.var 30, .lit 1, .var 19]

/-- The common prefix at 27 parameters: the row numbers at `aN` (levels 27, 28, 29), `2 + U` (30), the
register wires at `aR` (31, 32, 33), `aD = aN + 2` (34), `cnt = L + 2` (35), then `rest`. -/
def pre27 (TN TA rest : LProg) : LProg :=
  matP 27 (shiftP TN 27 1) (.bind .add (.lit 2) (.var 19)
    (matP 31 (shiftP (affC TA) 31 1) (.bind .add (.var 29) (.lit 2) (.bind .add (.var 3) (.lit 2) rest))))

/-- The call of the reads loop at depth 36. -/
def rdC (TL : LProg) : LProg := TL.call 6 36 [.var 26, .var 19, .var 35, .var 34, .var 33, .var 19]

/-- **(2a)** The field reads of the row part. -/
def readsTop (TN TA TL : LProg) : LProg := pre27 TN TA (rdC TL)

/-- The call of the pins loop at depth 37 (level 36 = `B`, the first row number). -/
def pnC (TPL : LProg) : LProg :=
  TPL.call 7 37 [.var 26, .var 19, .var 35, .var 34, .var 33, .var 19, .var 36]

/-- **(2b)** The input pins of the row circuit. -/
def pinsTop (TN TA TPL : LProg) : LProg := pre27 TN TA (.hget (.var 29) (pnC TPL))

end ReadsR

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis
