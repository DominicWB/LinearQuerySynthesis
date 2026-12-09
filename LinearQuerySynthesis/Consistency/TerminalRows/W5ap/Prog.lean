import LinearQuerySynthesis.Consistency.TerminalRows.W5t.Lib
set_option autoImplicit false

/-!
`preT S` writes `preRec C es ++ encGtL (RecordTerminalLeaf.pre C es)` from `termArgs C es`
(`C.Q = 2 ^ C.prec`). It runs in four phases joined by calls, so each phase is proved on its own
short argument list:

* `p1a` (9 parameters, `termArgs`): `base₀ = 2 + 2W + 2 d d (e + 4)`, the tables `2^K₁`, `2^K₂`
  (`tabP`), `colD = d 2 2 (2^K₁ (2^K₂ 2^K₁) Q)`, `d + L`, `labD = Q (2^K₂ 2^K₁)`;
* `p1b` (16): the working exponents `bits` of the three field reads (sizes counted by `sizeP`);
* `p1c` (19): `colBits = size (d + L - 1)`, `fexp`, `idxW = (fexp + 2) 40 + 2`;
* `p2` (16): the state array, tag word and register word copied to the heap, the gate counts of the
  guard and the three field reads (`count`), the first wires `base₁ … base₆`, then the output: the
  flag, `q₁ q₂ base₆ |jP| |tP| |nP|`, the three pin lists, the six gate lists.

The sub-twins are parameters (`Subs`, one per call site, so a known-answer test can plug in
checking oracles); the proof uses one program per kind (`Subs.uni`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PreTwin

open IBC IBC.LP IBC.LP.TW5 GuardTwin

/-- **`Nat.size X` in unary** over `[X, K]` (`size X ≤ K`): the table `X / 2^i`, `i ≤ K`, then one
`0` per nonzero entry `i < K`. -/
def sizeP : LProg :=
  tabP .div 2 (.var 0) (.var 1) 2
    (.loop (.var 1) (.bind .add (.var 2) (.var 3) (.hget (.var 4) (.ite (.var 5) (.out (.lit 0)) .skip))))

/-- **The progression `s, s + 1, …, s + n - 1`** over `[s, n]`. -/
def listP : LProg := .loop (.var 1) (.bind .add (.var 0) (.var 2) (.out (.var 3)))

/-- The sub-twins, one per call site. -/
structure Subs where
  cgC : LProg
  cgE : LProg
  cf : LProg
  fgJc : LProg
  fgTc : LProg
  fgNc : LProg
  fpJ : LProg
  fpT : LProg
  fpN : LProg
  fgJ : LProg
  fgT : LProg
  fgN : LProg
  tt1 : LProg
  tt2 : LProg

/-- One program per kind: guard gates, guard flag, field-read gates, field-read pins, tag test. -/
def Subs.uni (TCG TCF TFG TFP TTT : LProg) : Subs :=
  ⟨TCG, TCG, TCF, TFG, TFG, TFG, TFP, TFP, TFP, TFG, TFG, TFG, TTT, TTT⟩

local notation "v" i => Atom.var i
local notation "l" k => Atom.lit k

/-- The emission at depth `42` (see `p2`). -/
def emitP (S : Subs) : LProg :=
  .seq (S.cf.call 4 42 [v 6, v 0, v 4, v 2]) <|
  .seq (outs [v 29, v 31, v 41, v 14, v 15, v 15]) <|
  .seq (S.fpJ.call 8 42 [v 32, v 3, v 8, v 9, v 14, v 25, v 3, v 11]) <|
  .seq (S.fpT.call 8 42 [v 35, v 3, l 1, v 1, v 15, v 25, v 3, v 12]) <|
  .seq (S.fpN.call 8 42 [v 38, v 3, v 10, v 7, v 15, v 25, v 3, v 13]) <|
  .seq (S.cgE.call 6 42 [v 6, v 0, v 4, v 2, v 4, v 18]) <|
  .seq (S.tt1.call 4 42 [v 28, l 0, v 21, v 3]) <|
  .seq (S.tt2.call 4 42 [v 30, l 1, v 21, v 3]) <|
  .seq (S.fgJ.call 7 42 [v 32, v 3, v 8, v 9, v 25, v 3, v 11]) <|
  .seq (S.fgT.call 7 42 [v 35, v 3, l 1, v 1, v 25, v 3, v 12]) <|
  S.fgN.call 7 42 [v 38, v 3, v 10, v 7, v 25, v 3, v 13]

/-- The gate counts and first wires (from depth `26`, after the three copies). -/
def p2c (S : Subs) : LProg :=
  .count (S.cgC.call 6 27 [v 6, v 0, v 4, v 2, v 4, v 18]) <|
  .bind .div (v 26) (l 3) <| .bind .add (v 6) (v 27) <|
  .bind .add (v 28) (v 5) <| .bind .add (v 29) (l 1) <| .bind .add (v 30) (v 5) <|
  .bind .add (v 31) (l 1) <|
  .count (S.fgJc.call 7 34 [v 32, v 3, v 8, v 9, v 25, v 3, v 11]) <|
  .bind .div (v 33) (l 3) <| .bind .add (v 32) (v 34) <|
  .count (S.fgTc.call 7 37 [v 35, v 3, l 1, v 1, v 25, v 3, v 12]) <|
  .bind .div (v 36) (l 3) <| .bind .add (v 35) (v 37) <|
  .count (S.fgNc.call 7 40 [v 38, v 3, v 10, v 7, v 25, v 3, v 13]) <|
  .bind .div (v 39) (l 3) <| .bind .add (v 38) (v 40) <|
  emitP S

/-- **Phase 2** over `[d, Q, e, W, u, 2W, base₀, 2^K₁, colD, d + L, labD, bitsJ, bitsT, bitsN, colBits,
idxW]`. -/
def p2 (TM : LProg) (S : Subs) : LProg :=
  matP 16 (shiftP (TM.call 3 16 [v 0, v 3, v 2]) 16 1) <|
  matP 19 (shiftP (listP.call 2 19 [l 2, v 3]) 19 1) <|
  .bind .add (v 3) (l 2) <|
  matP 23 (shiftP (listP.call 2 23 [v 22, v 3]) 23 1) <|
  p2c S

/-- **Phase 1c** over `[d, L, Q, K₁, K₂, prec, Bbits, e, W, u, 2W, base₀, 2^K₁, colD, d + L, labD,
bitsJ, bitsT, bitsN]`. -/
def p1c (TM : LProg) (S : Subs) : LProg :=
  .bind .monus (v 14) (l 1) <|
  .count (sizeP.call 2 21 [v 19, v 14]) <|
  .bind .add (v 0) (l 1) <| .bind .add (v 2) (l 1) <| .bind .mul (v 21) (v 22) <|
  .bind .add (v 23) (v 23) <| .bind .monus (v 24) (l 1) <| .bind .add (v 0) (v 5) <|
  .bind .add (v 26) (l 3) <|
  .count (sizeP.call 2 29 [v 25, v 27]) <|
  .bind .add (v 3) (v 4) <| .bind .add (v 29) (v 6) <| .bind .add (v 30) (v 28) <|
  .bind .add (v 31) (l 1) <| .bind .add (v 32) (l 2) <| .bind .mul (v 33) (l 40) <|
  .bind .add (v 34) (l 2) <|
  (p2 TM S).call 16 36 [v 0, v 2, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 15, v 16, v 17, v 18,
    v 20, v 35]

/-- **Phase 1b** over `[d, L, Q, K₁, K₂, prec, Bbits, e, W, u, 2W, base₀, 2^K₁, colD, d + L, labD]`. -/
def p1b (TM : LProg) (S : Subs) : LProg :=
  .bind .add (v 0) (v 5) <| .bind .add (v 16) (v 3) <| .bind .add (v 17) (v 3) <|
  .bind .add (v 18) (v 4) <| .bind .add (v 19) (l 2) <|
  .count (sizeP.call 2 22 [v 13, v 20]) <|
  .count (sizeP.call 2 23 [v 14, v 14]) <|
  .bind .monus (v 22) (v 21) <| .bind .add (v 21) (v 23) <| .bind .monus (v 24) (v 8) <|
  .bind .add (v 8) (v 25) <|
  .bind .add (v 5) (l 1) <| .bind .monus (v 27) (v 8) <| .bind .add (v 8) (v 28) <|
  .bind .add (v 27) (v 4) <| .bind .add (v 30) (v 3) <| .bind .monus (v 31) (v 8) <|
  .bind .add (v 8) (v 32) <|
  (p1c TM S).call 19 34 [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14,
    v 15, v 26, v 29, v 33]

/-- **Phase 1a** over `termArgs = [d, L, Q, K₁, K₂, prec, Bbits, e, W]`. -/
def p1a (TM : LProg) (S : Subs) : LProg :=
  .bind .add (v 7) (l 4) <| .bind .add (v 8) (v 8) <| .bind .mul (v 0) (v 0) <|
  .bind .mul (v 11) (v 9) <| .bind .add (v 12) (v 12) <| .bind .add (v 10) (l 2) <|
  .bind .add (v 14) (v 13) <|
  tabP .mul 2 (l 1) (v 3) 16 (.bind .add (v 16) (v 3) <| .hget (v 17) <|
  tabP .mul 2 (l 1) (v 4) 19 (.bind .add (v 19) (v 4) <| .hget (v 20) <|
  .bind .mul (v 21) (v 18) <| .bind .mul (v 18) (v 22) <| .bind .mul (v 23) (v 2) <|
  .bind .mul (v 0) (l 2) <| .bind .mul (v 25) (l 2) <| .bind .mul (v 26) (v 24) <|
  .bind .add (v 0) (v 1) <| .bind .mul (v 2) (v 22) <|
  (p1b TM S).call 16 30 [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 15, v 18, v 27, v 28,
    v 29]))

end PreTwin

end RandomSubcubic

end LinearQuerySynthesis
