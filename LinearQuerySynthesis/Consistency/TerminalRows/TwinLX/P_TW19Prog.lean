import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Math
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Pos
set_option autoImplicit false

/-!
Parameters `[nIn, a, L]`, the let-program `encLEs xs` at `a`, `L = 4 P` (`P` tokens).

1. `passA`: the instruction counts `cur 0 = nIn, …, cur P` (`cur (p + 1) = cur p + [type ≠ 6]`, the
   previous entry read back from the output); copied to the heap at `aC` (`matP`).
2. `passB`: for every closing token the register of its entry (`rgB`): an end token resolves its
   operand (a variable `o ≥ nIn` read back from this pass's own output), a selection or a shift is
   `cur p`; this is the register table `E`, copied to the heap at `aE`.
3. `passC`: for every token its instruction (`emC`), a variable `o ≥ nIn` read from `E` on the heap.

`rvAt` resolves one operand (`rr`): `o < 0` gives `cur + o`, `o < nIn` gives `o`, else the table cell
`o - nIn` (of the output for `passB`, of the heap for `passC`).
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW19

open IBC IBC.LP Elem SLC Refined Refined.LX

open TW9 (V)

/-- A literal. -/
abbrev I (z : ℤ) : Atom := .lit z

/-- **One operand** at depth `d`: the operand at level `io`, the count at `ic`, `nIn` at `inn`, the
table address at `ib` (an output index when `b`, a heap address otherwise). -/
def rvAt (b : Bool) (d io ic inn ib : ℕ) : LProg :=
  .bind .lt (V io) (I 0) (.ite (V d)
    (.bind .add (V ic) (V io) (.out (V (d + 1))))
    (.bind .lt (V io) (V inn) (.ite (V (d + 1)) (.out (V io))
      (.bind .sub (V io) (V inn) (.bind .add (V ib) (V (d + 2))
        (if b then .bget (V (d + 3)) (.out (V (d + 4))) else .hget (V (d + 3)) (.out (V (d + 4)))))))))

/-! ### Pass A: the instruction counts -/

/-- One token (levels `nIn a L P nIn+L b p`). -/
def bodyA : LProg :=
  .bind .mul (I 4) (V 6) (.bind .add (V 1) (V 7) (.hget (V 8) (
  .bind .add (V 5) (V 6) (.bget (V 10) (
  .bind .eq (V 9) (I 6) (.bind .sub (I 1) (V 12) (.bind .add (V 11) (V 13) (.out (V 14)))))))))

/-- **The instruction counts** `cur 0, …, cur P` (parameters `nIn a L`). -/
def passA : LProg :=
  .bind .div (V 2) (I 4) (.bind .add (V 0) (V 2) (.blen (.seq (.out (V 0)) (.loop (V 3) bodyA))))

/-! ### Pass B: the registers of the entries -/

/-- One token (levels `nIn a L lenC hC aC P b p`). -/
def bodyB : LProg :=
  .bind .mul (I 4) (V 8) (.bind .add (V 1) (V 9) (.hget (V 10) (
  .bind .add (V 10) (I 1) (.hget (V 12) (
  .bind .add (V 5) (V 8) (.hget (V 14) (
  .bind .eq (V 11) (I 6) (.ite (V 16) (rvAt true 17 13 15 0 7)
    (.bind .lt (I 6) (V 11) (.ite (V 17) (.out (V 15)) .skip))))))))))

/-- **The register table** (parameters `nIn a L lenC hC aC`, the counts at `aC`). -/
def passB : LProg := .bind .div (V 2) (I 4) (.blen (.loop (V 6) bodyB))

/-! ### Pass C: the instructions -/

/-- An operand of pass C at depth `d` (the field at level `o`). -/
def rvC (d o : ℕ) : LProg := rvAt false d o 21 0 8

/-- A binary instruction at depth `d`. -/
def binC (d : ℕ) (code : ℤ) : LProg :=
  .seq (.out (I code)) (.seq (rvC d 15) (.seq (rvC d 17) (.out (I 0))))

/-- The instruction of one token (levels `nIn a L lenC hC aC lenE hE aE P p 4p adr typ adr+1 f₁ adr+2 f₂
adr+3 f₃ aC+p cur`). -/
def dispC : LProg :=
  .bind .eq (V 13) (I 1) (.ite (V 22) (.seq (.out (I 0)) (.seq (.out (V 15)) (.seq (.out (I 0)) (.out (I 0))))) (
  .bind .eq (V 13) (I 2) (.ite (V 23) (binC 24 1) (
  .bind .eq (V 13) (I 3) (.ite (V 24) (binC 25 2) (
  .bind .eq (V 13) (I 4) (.ite (V 25) (binC 26 3) (
  .bind .eq (V 13) (I 5) (.ite (V 26) (.seq (.out (I 4)) (.seq (rvC 27 15) (.seq (.out (V 17)) (.out (I 0))))) (
  .bind .eq (V 13) (I 7) (.ite (V 27) (.seq (.out (I 5)) (.seq (rvC 28 15) (.seq (rvC 28 17) (rvC 28 19)))) (
  .bind .eq (V 13) (I 8) (.ite (V 28) (.seq (.out (I 6)) (.seq (rvC 29 15) (.seq (.out (V 17)) (.out (I 0)))))
    .skip)))))))))))))

/-- One token (levels `nIn a L lenC hC aC lenE hE aE P p`). -/
def bodyC : LProg :=
  .bind .mul (I 4) (V 10) (.bind .add (V 1) (V 11) (.hget (V 12) (
  .bind .add (V 12) (I 1) (.hget (V 14) (
  .bind .add (V 12) (I 2) (.hget (V 16) (
  .bind .add (V 12) (I 3) (.hget (V 18) (
  .bind .add (V 5) (V 10) (.hget (V 20) dispC))))))))))

/-- **The instructions** (parameters `nIn a L lenC hC aC lenE hE aE`). -/
def passC : LProg := .bind .div (V 2) (I 4) (.loop (V 9) bodyC)

/-! ### The twins -/

/-- **The register table of a let-program** (parameters `nIn a L`). -/
def regP : LProg := matP 3 (shiftP passA 3 1) passB

/-- **The compiled let-program** (parameters `nIn a L`). -/
def lletsP : LProg := matP 3 (shiftP passA 3 1) (matP 6 (shiftP passB 6 1) passC)

end TW19

end TwinLX

end LinearQuerySynthesis
