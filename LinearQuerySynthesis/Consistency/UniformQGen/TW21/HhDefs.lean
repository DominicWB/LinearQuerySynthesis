import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafMixW
import LinearQuerySynthesis.Consistency.UniformQGen.TW3.PrepParts
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Pw2e
import LinearQuerySynthesis.Consistency.UniformQGen.TW10.EqPf
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`prtHh` is `hhC0`, i.e. `V^{†⊗q}` on the offset wires, the mask exchange `lpXorC0` (TwinLX's canonical
`lpermCan` relabelled, `lpXorC0_eq`), `V^{⊗q}` on the offset wires (`vWord = T H T T`).

* templates: `hhHeadA` (`[.e (.cst 0)]`), `hhOrA`, `hhAndA` (the two halves of a thermometer level),
 `hhXorA` (`lxorX`), `hhWA`, `hhWC` (the words `owAdj vWord = T† T† H T†` and `vWord` on one wire);
* `hhFW`: the writer of `encLEs (lxorProg Kh q)` over `[Kh + q, Kh, q, a, 2^Kh]` (the powers `2^s`,
 `s ≤ Kh`, at `a`);
* `hhOW`: the writer of `encPr (ofFn (lxorO Kh q))` over `[Kh, q, Kh + q, 2^(Kh+1)]`;
* `hhP`: the part's program over `[n, p, i]`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

/-! ### Templates -/

/-- `[.e (.cst 0)]`, encoded. -/
def hhHeadA : List Atom := [.lit 1, .lit 0, .lit 0, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

/-- `thOr`: `[2, k, u, 0, 1, 1, 0, 0, 2, -2, -1, 0, 5, -1, 1, 0, 6, -1, 0, 0]`. -/
def hhOrA (k u : ℕ) : List Atom :=
  [.lit 2, .var k, .var u, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 2, .lit (-2), .lit (-1), .lit 0,
    .lit 5, .lit (-1), .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

/-- `thAnd`: `[2, k, u, 0, 5, -1, 1, 0, 6, -1, 0, 0]`. -/
def hhAndA (k u : ℕ) : List Atom :=
  [.lit 2, .var k, .var u, .lit 0, .lit 5, .lit (-1), .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

/-- `lxorX`: the exclusive or of the variables `x`, `y`. -/
def hhXorA (x y : ℕ) : List Atom :=
  [.lit 2, .var x, .var y, .lit 0, .lit 2, .var x, .var y, .lit 0, .lit 5, .lit (-1), .lit 1, .lit 0,
    .lit 2, .var x, .var y, .lit 0, .lit 5, .lit (-1), .lit 1, .lit 0, .lit 2, .lit (-3), .lit (-1), .lit 0,
    .lit 3, .lit (-6), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

/-- The word `owAdj vWord = [T†, T†, H, T†]` on the wire numbered by the variable `v`. -/
def hhWA (v : ℕ) : List Atom :=
  [.lit 2, .var v, .lit 0, .lit 2, .var v, .lit 0, .lit 0, .var v, .lit 0, .lit 2, .var v, .lit 0]

/-- The word `vWord = [T, H, T, T]` on the wire numbered by the variable `v`. -/
def hhWC (v : ℕ) : List Atom :=
  [.lit 1, .var v, .lit 0, .lit 0, .var v, .lit 0, .lit 1, .var v, .lit 0, .lit 1, .var v, .lit 0]

/-! ### The writer of the mask-flip program -/

/-- One half `thOr` of level `k`, over `[t, Kh, q, a, P, k, a + k, 2^k, t + 2^k, t + 2^k - 1, j]`. -/
def hhOrB : LProg := .bind .add (.var 9) (.var 10) (outsP (hhOrA 5 11))

/-- The other half `thAnd` of level `k`, same parameters. -/
def hhAndB : LProg := .bind .add (.var 9) (.var 10) (outsP (hhAndA 5 11))

/-- Level `k + 1` of the thermometer, over `[t, Kh, q, a, P, k]`. -/
def hhLvB : LProg :=
  .bind .add (.var 3) (.var 5) <| .hget (.var 6) <| .bind .add (.var 0) (.var 7) <|
  .bind .sub (.var 8) (.lit 1) <| .seq (.loop (.var 7) hhOrB) (.loop (.var 7) hhAndB)

/-- One entry `lxorX Kh q j`, over `[t, Kh, q, a, P, j]`. -/
def hhXB : LProg :=
  .bind .add (.var 1) (.var 5) <| .bind .add (.var 0) (.var 4) <| .bind .sub (.var 7) (.lit 1) <|
  .bind .add (.var 8) (.var 5) <| outsP (hhXorA 6 9)

/-- **The writer of `encLEs (lxorProg Kh q)`** over `[Kh + q, Kh, q, a, 2^Kh]`. -/
def hhFW : LProg := .seq (outsP hhHeadA) (.seq (.loop (.var 1) hhLvB) (.loop (.var 2) hhXB))

/-! ### The writer of the output map -/

/-- The second loop's body over `[Kh, q, Kh + q, P₂, j]`. -/
def hhOB : LProg :=
  .bind .add (.var 2) (.var 3) <| .bind .sub (.var 5) (.lit 1) <| .bind .add (.var 6) (.var 4) <|
  outsP [.var 7, .lit 0]

/-- **The writer of `encPr (ofFn (lxorO Kh q))`** over `[Kh, q, Kh + q, 2^(Kh+1)]`. -/
def hhOW : LProg := .seq (.loop (.var 0) (outsP [.var 4, .lit 0])) (.loop (.var 1) hhOB)

/-! ### The part's program -/

/-- One wire of a word, over the chain's 34 values and the wire index `j` (level 34). -/
def hhOffB (w : ℕ → List Atom) : LProg := .bind .add (.var 33) (.var 34) <| .hget (.var 35) <| outsP (w 36)

/-- **The part's program.** Levels: `0 n, 1 p, 2 i`; `3 4 5` the copy of `prmV`; `7 q`, `9 Kh`,
`10 Kh + 1`; `11 12 13` the copy of `2^s`, `s ≤ Kh + 1`; `14 15 16` the copy of `ptXor`; `17 Kh + q`;
`19 2^Kh`; `21 2^(Kh+1)`; `22 23 24` the let-program; `25 26 27` the output map; `31 G`, `32` the
default wire's index, `33` the address of the offset wires' numbers; then the three pieces. -/
def hhP (Tp Tw Tx Tl : LProg) : LProg :=
  matP 3 (shiftP (Tp.call 2 3 [.var 0, .var 1]) 3 1) <|
  .bind .add (.var 5) (.lit 4) <| .hget (.var 6) <|
  .bind .add (.var 5) (.lit 5) <| .hget (.var 8) <|
  .bind .add (.var 9) (.lit 1) <|
  matP 11 (shiftP (Tw.call 1 11 [.var 10]) 11 1) <|
  matP 14 (shiftP (Tx.call 3 14 [.var 0, .var 1, .var 2]) 14 1) <|
  .bind .add (.var 9) (.var 7) <|
  .bind .add (.var 13) (.var 9) <| .hget (.var 18) <|
  .bind .add (.var 13) (.var 10) <| .hget (.var 20) <|
  matP 22 (shiftP (hhFW.call 5 22 [.var 17, .var 9, .var 7, .var 13, .var 19]) 22 1) <|
  matP 25 (shiftP (hhOW.call 4 25 [.var 9, .var 7, .var 17, .var 21]) 25 1) <|
  .bind .mul (.var 19) (.lit 48) <|
  .bind .mul (.var 7) (.lit 78) <|
  .bind .add (.var 28) (.var 29) <|
  .bind .add (.var 30) (.lit 5) <|
  .bind .mul (.var 17) (.lit 4) <|
  .bind .add (.var 16) (.var 9) <|
  .seq (.loop (.var 7) (hhOffB hhWA))
    (.seq (Tl.call 13 34 [.lit 3, .lit 1, .var 17, .var 31, .var 32, .lit 0, .var 16, .var 24, .var 22,
      .var 24, .var 22, .var 27, .var 27])
    (.loop (.var 7) (hhOffB hhWC)))

end GenA2

end RS

end Refined

end LinearQuerySynthesis
