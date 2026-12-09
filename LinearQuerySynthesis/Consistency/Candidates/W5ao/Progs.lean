import LinearQuerySynthesis.Consistency.Candidates.W5ao.Base
set_option autoImplicit false

/-!
* `powP` `[m]`: the powers `2^0, …, 2^m`.
* `emP` `[d4, o, d, t, x, y, s]`: the entries of one row (type `t`, rows `x`, `y`, sign `s`), all columns.
* `rowQ` `[d4, o, d, P, i, κ, a, b, pa, pb]`: row `i` of the gate with code `(κ, a, b)`.
* `gateP` `[d4, o, d, P, κ, a, b, pa, pb]`: all rows of one gate.
* `finP` `[d4, d, o, E]`: the finishing block.
* `elpP` `[d, m, nG, aG, aPw, E]`: the zeroed let-program of `complete` (gates and powers on the heap).
* `sarP` `[n, w, c, a]`: heap words shifted (`sarW`).
* `slotP` `[s, d, nG, dimL, aR]`: the variables of the corner words.
* `rangeP` `[a, n]`: `a, a + 1, …, a + n - 1`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5

/-! ## Powers -/

def pwStep : LProg :=
  .hlen (.bind .sub (.var 3) (.lit 1) (.hget (.var 4) (.bind .mul (.var 5) (.lit 2) (.push (.var 6)))))

def pwOut : LProg := .bind .add (.var 1) (.var 3) (.hget (.var 4) (.out (.var 5)))

def powP : LProg :=
  .hlen (.seq (.push (.lit 1)) (.seq (.loop (.var 0) pwStep) (.bind .add (.var 0) (.lit 1) (.loop (.var 2) pwOut))))

/-! ## The entries of one row -/

/-- An expression of one instruction, as atoms. -/
def a8 (op p q : Atom) : List Atom := [op, p, q, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

/-- A doubled expression of one instruction, as atoms. -/
def a16 (op p q : Atom) : List Atom :=
  [op, p, q, .lit 0, op, p, q, .lit 0, .lit 2, .lit (-2), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

def cpO : LProg :=
  outs (a8 (.lit 2) (.var 11) (.var 11) ++ a8 (.lit 2) (.var 12) (.var 12) ++ a8 (.lit 2) (.var 13) (.var 13) ++
    a8 (.lit 2) (.var 14) (.var 14))

def phO : LProg :=
  outs (a8 (.var 22) (.var 13) (.var 14) ++ a8 (.var 21) (.var 14) (.var 13) ++ a16 (.var 22) (.var 11) (.var 12) ++
    a16 (.var 21) (.var 12) (.var 11))

def btO : LProg :=
  outs (a8 (.var 21) (.var 13) (.var 19) ++ a8 (.var 21) (.var 14) (.var 20) ++ a16 (.var 21) (.var 11) (.var 17) ++
    a16 (.var 21) (.var 12) (.var 18))

/-- The dispatch on the row type (levels `0..22`). -/
def emT : LProg := .ite (.var 3) (.bind .eq (.var 3) (.lit 1) (.ite (.var 23) phO btO)) cpO

/-- Levels `0..6` = `[d4, o, d, t, x, y, s]`, `7` = `j`. -/
def emB : LProg :=
  .bind .mul (.lit 4) (.var 7) (.bind .mul (.var 0) (.var 4) (.bind .add (.var 8) (.var 9)
  (.bind .add (.var 1) (.var 10) (.bind .add (.var 11) (.lit 1) (.bind .add (.var 11) (.lit 2)
  (.bind .add (.var 11) (.lit 3) (.bind .mul (.var 0) (.var 5) (.bind .add (.var 8) (.var 15)
  (.bind .add (.var 1) (.var 16) (.bind .add (.var 17) (.lit 1) (.bind .add (.var 17) (.lit 2)
  (.bind .add (.var 17) (.lit 3) (.bind .add (.lit 2) (.var 6) (.bind .sub (.lit 3) (.var 6) emT))))))))))))))

def emP : LProg := .loop (.var 2) emB

/-! ## One row of a gate -/

def brC : LProg := emP.call 7 13 [.var 0, .var 1, .var 2, .lit 0, .var 4, .var 4, .lit 0]

def brH : LProg :=
  .bind .mul (.var 12) (.var 8) (.bind .sub (.var 4) (.var 14) (.bind .add (.var 15) (.var 8)
    (emP.call 7 17 [.var 0, .var 1, .var 2, .lit 2, .var 15, .var 16, .var 12])))

def brX : LProg :=
  .bind .eq (.var 6) (.var 7) (.bind .sub (.lit 1) (.var 15) (.bind .div (.var 4) (.var 9)
  (.bind .mod (.var 17) (.lit 2) (.bind .mul (.var 18) (.var 9) (.bind .add (.var 19) (.var 19)
  (.bind .sub (.var 9) (.var 20) (.bind .mul (.var 12) (.var 21) (.bind .mul (.var 16) (.var 22)
  (.bind .add (.var 4) (.var 23) (emP.call 7 25 [.var 0, .var 1, .var 2, .lit 0, .var 24, .var 24, .lit 0]))))))))))

def brT : LProg :=
  .bind .eq (.var 5) (.lit 2) (.bind .mul (.var 15) (.var 12)
    (emP.call 7 17 [.var 0, .var 1, .var 2, .var 12, .var 4, .var 4, .var 16]))

/-- Levels `0..9` = `[d4, o, d, P, i, κ, a, b, pa, pb]`. -/
def rowQ : LProg :=
  .bind .lt (.var 4) (.var 3) (.bind .div (.var 4) (.var 8) (.bind .mod (.var 11) (.lit 2)
    (.ite (.var 10)
      (.bind .eq (.var 5) (.lit 0) (.ite (.var 13) brH (.bind .eq (.var 5) (.lit 3) (.ite (.var 14) brX brT))))
      brC)))

/-- Levels `0..8` = `[d4, o, d, P, κ, a, b, pa, pb]`. -/
def gateP : LProg :=
  .loop (.var 2) (rowQ.call 10 10 [.var 0, .var 1, .var 2, .var 3, .var 9, .var 4, .var 5, .var 6, .var 7, .var 8])

/-! ## The finishing block -/

def aF (u u2 E : Atom) : List Atom :=
  [.lit 1, .lit 0, .lit 0, .lit 0, .lit 4, .lit (-1), u, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0, .lit 4, .lit (-1), u2,
    .lit 0, .lit 2, .lit (-3), .lit (-1), .lit 0, .lit 5, .lit (-1), E, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

/-- Levels `0..3` = `[d4, d, o, E]`, `4` = `x`, `5` = `y`. -/
def finB : LProg :=
  .bind .mul (.lit 4) (.var 5) (.bind .mul (.var 0) (.var 4) (.bind .add (.var 6) (.var 7)
  (.bind .add (.var 2) (.var 8) (.bind .add (.var 9) (.lit 1) (.bind .add (.var 9) (.lit 2)
  (.bind .add (.var 10) (.lit 2) (outs (aF (.var 9) (.var 11) (.var 3) ++ aF (.var 10) (.var 12) (.var 3)))))))))

def finP : LProg := .loop (.var 1) (.loop (.var 1) finB)

/-! ## The zeroed let-program -/

/-- Levels `0..9` = `[d, m, nG, aG, aPw, E, d4, cells, aPw + m, P]`, `10` = gate `t`. -/
def gtB : LProg :=
  .bind .mul (.var 10) (.lit 3) (.bind .add (.var 3) (.var 11) (.hget (.var 12)
  (.bind .add (.var 12) (.lit 1) (.hget (.var 14) (.bind .add (.var 12) (.lit 2) (.hget (.var 16)
  (.bind .add (.var 4) (.var 15) (.hget (.var 18) (.bind .add (.var 4) (.var 17) (.hget (.var 20)
  (.bind .mul (.var 10) (.var 7)
    (gateP.call 9 23 [.var 6, .var 22, .var 0, .var 9, .var 13, .var 15, .var 17, .var 19, .var 21]))))))))))))

def elpP : LProg :=
  .bind .mul (.var 0) (.lit 4) (.bind .mul (.var 0) (.var 6) (.bind .add (.var 4) (.var 1) (.hget (.var 8)
    (.seq (.loop (.var 2) gtB)
      (.bind .mul (.var 2) (.var 7) (finP.call 4 11 [.var 6, .var 0, .var 10, .var 5]))))))

/-! ## Shifted words, corner variables, ranges -/

/-- Levels `0..3` = `[n, w, c, a]`, `4` = word `j`, `5` = element `t`. -/
def sarB : LProg :=
  .bind .add (.var 5) (.var 2) (.bind .monus (.var 1) (.lit 1) (.bind .monus (.var 6) (.var 7)
  (.bind .monus (.var 6) (.var 8) (.bind .mul (.var 4) (.var 1) (.bind .add (.var 3) (.var 10)
  (.bind .add (.var 11) (.var 9) (.hget (.var 12) (.out (.var 13)))))))))

def sarP : LProg := .loop (.var 0) (.loop (.var 1) sarB)

/-- Levels `0..9` = `[s, d, nG, dimL, aR, d d, cells, nG + 1, B0, 2 d]`, `10` = `i`, then `11..14`, `15` = `j`. -/
def slotJ : LProg :=
  .bind .add (.var 3) (.var 15) (.bind .add (.var 16) (.var 16) (.bind .add (.var 14) (.var 17)
    (.bind .add (.var 18) (.lit 1) (outs [.var 18, .var 19]))))

def slotI : LProg :=
  .bind .add (.var 4) (.var 10) (.hget (.var 11) (.bind .mul (.var 9) (.var 12) (.bind .add (.var 8) (.var 13)
    (.loop (.var 0) slotJ))))

def slotP : LProg :=
  .bind .mul (.var 1) (.var 1) (.bind .mul (.var 5) (.lit 4) (.bind .add (.var 2) (.lit 1)
    (.bind .mul (.var 7) (.var 6) (.bind .add (.var 1) (.var 1) (.loop (.var 0) slotI)))))

def rangeP : LProg := .loop (.var 1) (.bind .add (.var 0) (.var 2) (.out (.var 3)))

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
