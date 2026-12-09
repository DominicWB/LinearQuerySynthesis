import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircM
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Pos
set_option autoImplicit false

/-!
`lwP` over `[W, nIn, a, len]` (`encLIs prog` at `a`):

1. `kP`: the first free wire `kk j` before each instruction, `j ≤ len` (`K₀ = nIn W + 2`, then
   `K_{j+1} = K_j + lenF`, the previous entry read back from the output), copied to the heap at `aK`;
2. `rP`: every bit of every register word, `t < (nIn + len) W` (`rdf (t / W) (t % W)`: an input
   bit is `t`, an instruction bit is `cellF`, a shifted bit read back from the output), copied to
   the heap at `aR`;
3. the constants `0`, `1`, then `cP`: the gates of each instruction (`gateF`) from the two tables,
   by the sub-programs `cstT` (the bits of the constant pushed on the heap one by one), `addT`, `subT`,
   `mulT`, `selT`.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC Refined Refined.LX TwinRC

/-- A literal. -/
abbrev L (z : ℤ) : Atom := .lit z

/-- Output the atoms, in order. -/
def outs : List Atom → LProg
  | [] => .skip
  | [a] => .out a
  | a :: as => .seq (.out a) (outs as)

/-! ### The first free wires -/

/-- One entry: `K_{j+1} = K_j + lenF` (levels: `W nIn a len nW K₀ bl b₀ WW W-1 W(W-1) /2 6WW mulLen
len·6WW KB j`, `KB` a bound of every entry). -/
def kBody : LProg :=
  .bind .mul (L 4) (V 16) (.bind .add (V 2) (V 17) (.hget (V 18) (
  .bind .add (V 7) (V 16) (.bget (V 20) (
  .bind .eq (V 19) (L 0) (.bind .mul (V 22) (V 0) (
  .bind .eq (V 19) (L 1) (.bind .mul (L 5) (V 0) (.bind .mul (V 24) (V 25) (
  .bind .eq (V 19) (L 2) (.bind .mul (L 6) (V 0) (.bind .mul (V 27) (V 28) (
  .bind .eq (V 19) (L 3) (.bind .mul (V 30) (V 13) (
  .bind .eq (V 19) (L 5) (.bind .mul (L 3) (V 0) (.bind .mul (V 32) (V 33) (
  .bind .add (V 23) (V 26) (.bind .add (V 35) (V 29) (.bind .add (V 36) (V 31) (.bind .add (V 37) (V 34) (
  .bind .add (V 21) (V 38) (.out (V 39))))))))))))))))))))))))

/-- **The first free wires** `kk 0, …, kk len`. -/
def kP : LProg :=
  .bind .mul (V 1) (V 0) (.bind .add (V 4) (L 2) (.seq (.out (V 5)) (.blen (
  .bind .sub (V 6) (L 1) (.bind .mul (V 0) (V 0) (.bind .sub (V 0) (L 1) (.bind .mul (V 0) (V 9) (
  .bind .div (V 10) (L 2) (.bind .mul (L 6) (V 8) (.bind .sub (V 12) (V 11) (
  .bind .mul (V 3) (V 12) (.bind .add (V 5) (V 14) (.loop (V 3) kBody)))))))))))))

/-! ### The register words -/

/-- An arithmetic shift bit (levels to `29`; `i = f₁`, `c = f₂`). -/
def sarB : LProg :=
  .bind .sub (V 0) (V 13) (.bind .lt (V 20) (V 30) (.bind .mul (V 18) (V 0) (.bind .add (V 8) (V 32) (
  .ite (V 31)
    (.bind .add (V 33) (V 13) (.bind .add (V 34) (V 20) (.bget (V 35) (.out (V 36)))))
    (.bind .add (V 33) (V 0) (.bind .sub (V 34) (L 1) (.bget (V 35) (.out (V 36)))))))))

/-- A left-shift bit (levels to `30`; `i = f₁`, `s = f₂`). -/
def shlB : LProg :=
  .bind .lt (V 13) (V 20) (.ite (V 31) (.out (V 7))
    (.bind .mul (V 18) (V 0) (.bind .add (V 8) (V 32) (.bind .add (V 33) (V 13) (
      .bind .sub (V 34) (V 20) (.bget (V 35) (.out (V 36))))))))

/-- One bit of an instruction word (levels: `W nIn a len aK T' T nW b₀ t lt u j b 4j adr typ adr+1 f₁
adr+2 f₂ aK+j K_j aK+j+1 K_{j+1}`). -/
def rIns : LProg :=
  .bind .eq (V 16) (L 0) (.ite (V 25) (.bind .add (V 22) (V 13) (.out (V 26))) (
  .bind .eq (V 16) (L 1) (.ite (V 26)
    (.bind .mul (L 5) (V 13) (.bind .add (V 22) (V 27) (.bind .add (V 28) (L 1) (.out (V 29))))) (
  .bind .eq (V 16) (L 2) (.ite (V 27)
    (.bind .mul (L 5) (V 13) (.bind .add (V 22) (V 28) (.bind .add (V 29) (V 0) (.bind .add (V 30) (L 1)
      (.out (V 31)))))) (
  .bind .eq (V 16) (L 3) (.ite (V 28)
    (.bind .mul (L 5) (V 0) (.bind .sub (V 24) (V 29) (.bind .mul (L 5) (V 13) (.bind .add (V 30) (V 31) (
      .bind .add (V 32) (L 1) (.out (V 33))))))) (
  .bind .eq (V 16) (L 4) (.ite (V 29) sarB (
  .bind .eq (V 16) (L 5) (.ite (V 30)
    (.bind .mul (L 3) (V 13) (.bind .add (V 22) (V 31) (.bind .add (V 32) (L 2) (.out (V 33)))))
    shlB)))))))))))

/-- One bit of the table of words. -/
def rBody : LProg :=
  .bind .lt (V 9) (V 7) (.ite (V 10) (.out (V 9)) (
  .bind .sub (V 9) (V 7) (.bind .div (V 11) (V 0) (.bind .mod (V 11) (V 0) (
  .bind .mul (L 4) (V 12) (.bind .add (V 2) (V 14) (.hget (V 15) (
  .bind .add (V 15) (L 1) (.hget (V 17) (.bind .add (V 15) (L 2) (.hget (V 19) (
  .bind .add (V 4) (V 12) (.hget (V 21) (.bind .add (V 21) (L 1) (.hget (V 23) rIns)))))))))))))))

/-- **The words of all registers**, bit by bit (parameters `W nIn a len aK`). -/
def rP : LProg :=
  .bind .add (V 1) (V 3) (.bind .mul (V 5) (V 0) (.bind .mul (V 1) (V 0) (.blen (.loop (V 6) rBody))))

/-! ### The gates of one instruction -/

/-- The gates of a full adder `[a ⊕ b, k ⊕ c, a b, k c, (k+2) ⊕ (k+3)]`, the operands at levels
`a k b c`, the current depth `d` (where `k + 2` is bound). -/
def faOut (a k b c d : ℕ) : LProg :=
  .bind .add (V k) (L 2) (.bind .add (V k) (L 3) (outs
    [L 3, V a, V b, L 3, V k, V c, L 2, V a, V b, L 2, V k, V c, L 3, V d, V (d + 1)]))

/-- One bit of a constant: the top of the heap `v = c / 2^t`, the gate `const (v % 2)`, then `v / 2`
pushed (parameters `c W`, level `2` the bit). -/
def cstBody : LProg :=
  .hlen (.bind .sub (V 3) (L 1) (.hget (V 4) (.bind .mod (V 5) (L 2) (.seq (outs [L 0, V 6, L 0])
    (.bind .div (V 5) (L 2) (.push (V 7)))))))

/-- **The constant gates** (parameters `c W`). -/
def cstT : LProg := .seq (.push (V 0)) (.loop (V 1) cstBody)

/-- One full adder of `addW` (parameters `k aI aJ cin W kEnd`, level `6` the bit). -/
def addBody : LProg :=
  .bind .add (V 1) (V 6) (.hget (V 7) (.bind .add (V 2) (V 6) (.hget (V 9) (
  .bind .mul (L 5) (V 6) (.bind .add (V 0) (V 11) (
  .bind .eq (V 6) (L 0) (.bind .sub (V 12) (L 1) (.bind .mul (V 13) (V 3) (
  .bind .sub (L 1) (V 13) (.bind .mul (V 16) (V 14) (.bind .add (V 15) (V 17) (
  faOut 8 12 10 18 19))))))))))))

/-- **An adder** `addW k a b cin` (parameters `k aI aJ cin W kEnd`). -/
def addT : LProg := .loop (V 4) addBody

/-- One negation of `subG` (parameters `k aI aJ z1 W kEnd`). -/
def notBody : LProg := .bind .add (V 2) (V 6) (.hget (V 7) (outs [L 1, V 8, L 0]))

/-- One full adder of `subG`: `b = k + bit`. -/
def sfaBody : LProg :=
  .bind .add (V 1) (V 6) (.hget (V 7) (.bind .add (V 0) (V 6) (
  .bind .mul (L 5) (V 6) (.bind .add (V 0) (V 4) (.bind .add (V 11) (V 10) (
  .bind .eq (V 6) (L 0) (.bind .sub (V 12) (L 1) (.bind .mul (V 13) (V 3) (
  .bind .sub (L 1) (V 13) (.bind .mul (V 16) (V 14) (.bind .add (V 15) (V 17) (
  faOut 8 12 9 18 19))))))))))))

/-- **A subtractor** `subG k a b z1` (parameters `k aI aJ z1 W kEnd`). -/
def subT : LProg := .seq (.loop (V 4) notBody) (.loop (V 4) sfaBody)

/-- One bit of a selection (parameters `k aC aI aJ W kEnd`). -/
def selBody : LProg :=
  .hget (V 1) (.bind .add (V 2) (V 6) (.hget (V 8) (.bind .add (V 3) (V 6) (.hget (V 10) (
  .bind .mul (L 3) (V 6) (.bind .add (V 0) (V 12) (.bind .add (V 13) (L 1) (
  outs [L 3, V 9, V 11, L 2, V 7, V 13, L 3, V 11, V 14]))))))))

/-- **A selection** `selG k c a b` (parameters `k aC aI aJ W kEnd`). -/
def selT : LProg := .loop (V 4) selBody

/-- One AND gate of step `j` (levels to `16`, `17` the bit `t`). -/
def andBody : LProg := .bind .add (V 1) (V 17) (.hget (V 18) (outs [L 2, V 19, V 16]))

/-- One full adder of step `j` (levels to `16`, `17` the bit `b`). -/
def maBody : LProg :=
  .bind .add (V 13) (V 14) (.bind .mul (L 5) (V 17) (.bind .add (V 18) (V 19) (
  .bind .eq (V 6) (L 0) (.bind .mul (L 5) (V 4) (.bind .sub (V 13) (V 22) (
  .bind .add (V 23) (V 19) (.bind .add (V 24) (L 1) (
  .bind .mul (V 21) (V 3) (.bind .sub (L 1) (V 21) (.bind .mul (V 27) (V 25) (.bind .add (V 26) (V 28) (
  .bind .lt (V 17) (V 6) (.bind .add (V 13) (V 17) (.bind .sub (V 31) (V 6) (
  .bind .mul (V 30) (V 3) (.bind .sub (L 1) (V 30) (.bind .mul (V 34) (V 32) (.bind .add (V 33) (V 35) (
  .bind .eq (V 17) (L 0) (.bind .sub (V 20) (L 1) (
  .bind .mul (V 37) (V 3) (.bind .sub (L 1) (V 37) (.bind .mul (V 40) (V 38) (.bind .add (V 39) (V 41) (
  faOut 29 20 36 42 43)))))))))))))))))))))))))

/-- Step `j` of the multiplier (parameters `k aI aJ z0 W kEnd`, level `6` the step): its first wire
`s = k + (6 W j - j (j - 1) / 2)`, the AND gates, the adder. -/
def mulBody : LProg :=
  .bind .mul (L 6) (V 4) (.bind .mul (V 7) (V 6) (.bind .sub (V 6) (L 1) (.bind .mul (V 6) (V 9) (
  .bind .div (V 10) (L 2) (.bind .sub (V 8) (V 11) (.bind .add (V 0) (V 12) (
  .bind .sub (V 4) (V 6) (.bind .add (V 2) (V 6) (.hget (V 15) (
  .seq (.loop (V 14) andBody) (.loop (V 4) maBody)))))))))))

/-- **A multiplier** `mulG W z0 k a b` (parameters `k aI aJ z0 W kEnd`). -/
def mulT : LProg := .loop (V 4) mulBody

/-- The gates of instruction `j` (levels `W nIn a len aK aR aK+len K_len 2K_len kEnd z0 z1 j 4j adr typ adr+1
f₁ adr+2 f₂ adr+3 f₃ aK+j K_j`). -/
def cIns : LProg :=
  .bind .eq (V 15) (L 0) (.ite (V 24) (cstT.call 2 25 [V 17, V 0]) (
  .bind .eq (V 15) (L 1) (.ite (V 25)
    (.bind .mul (V 17) (V 0) (.bind .add (V 5) (V 26) (.bind .mul (V 19) (V 0) (.bind .add (V 5) (V 28) (
      addT.call 6 30 [V 23, V 27, V 29, V 10, V 0, V 9]))))) (
  .bind .eq (V 15) (L 2) (.ite (V 26)
    (.bind .mul (V 17) (V 0) (.bind .add (V 5) (V 27) (.bind .mul (V 19) (V 0) (.bind .add (V 5) (V 29) (
      subT.call 6 31 [V 23, V 28, V 30, V 11, V 0, V 9]))))) (
  .bind .eq (V 15) (L 3) (.ite (V 27)
    (.bind .mul (V 17) (V 0) (.bind .add (V 5) (V 28) (.bind .mul (V 19) (V 0) (.bind .add (V 5) (V 30) (
      mulT.call 6 32 [V 23, V 29, V 31, V 10, V 0, V 9]))))) (
  .bind .eq (V 15) (L 5) (.ite (V 28)
    (.bind .mul (V 17) (V 0) (.bind .add (V 5) (V 29) (.bind .mul (V 19) (V 0) (.bind .add (V 5) (V 31) (
      .bind .mul (V 21) (V 0) (.bind .add (V 5) (V 33) (
      selT.call 6 35 [V 23, V 30, V 32, V 34, V 0, V 9]))))))) .skip)))))))))

/-- The gates of one instruction. -/
def cBody : LProg :=
  .bind .mul (L 4) (V 12) (.bind .add (V 2) (V 13) (.hget (V 14) (
  .bind .add (V 14) (L 1) (.hget (V 16) (.bind .add (V 14) (L 2) (.hget (V 18) (
  .bind .add (V 14) (L 3) (.hget (V 20) (.bind .add (V 4) (V 12) (.hget (V 22) cIns))))))))))

/-- **The gates of all instructions** (parameters `W nIn a len aK aR`): `kEnd = 2 K_len + 8`. -/
def cP : LProg :=
  .bind .add (V 4) (V 3) (.hget (V 6) (.bind .add (V 7) (V 7) (.bind .add (V 8) (L 8) (
  .bind .mul (V 1) (V 0) (.bind .add (V 10) (L 1) (.loop (V 3) cBody))))))

/-! ### The circuit -/

/-- **The circuit of a word program** (parameters `W nIn a len`): the first free wires copied to the
heap, the words copied to the heap, the constants, the gates. -/
def lwP : LProg :=
  matP 4 (shiftP kP 4 1) (matP 7 (shiftP (rP.call 5 7 [V 0, V 1, V 2, V 3, V 6]) 7 1)
    (.seq (outs [L 0, L 0, L 0, L 0, L 1, L 0]) (cP.call 6 10 [V 0, V 1, V 2, V 3, V 6, V 9])))

end TW9

end TwinLX

end LinearQuerySynthesis
