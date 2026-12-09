import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9LE
set_option autoImplicit false

/-!
`lpP T1 TE` over `[Wd, n, a, L, aO, no]`: the compiled program (`T1`, the let-program compiler) copied
to the heap, its length, the first free wires and the words (`kP`, `rP`) copied, the register table
(`TE`) copied, then for each pair `(u, b)` of `o` the word bit `RT (reg u · Wd + b)`, `reg u = u` below
`n`, else the register table at `u - n`.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC Refined Refined.LX TwinRC

/-- The bit of the register word at level `r` (current depth `d`; `aR` at `15`, `b` at `24`). -/
def lpCell (r d : ℕ) : LProg :=
  .bind .mul (V r) (V 0) (.bind .add (V 15) (V d) (.bind .add (V (d + 1)) (V 24) (.hget (V (d + 2))
    (.out (V (d + 3))))))

/-- One pair of `o` (levels: `Wd n a L aO no |v| aP+|v| aP len lenK endK aK T endR aR |xs| endE aE i`). -/
def lpBody : LProg :=
  .bind .mul (L 2) (V 19) (.bind .add (V 4) (V 20) (.hget (V 21) (.bind .add (V 21) (L 1) (.hget (V 23) (
  .bind .lt (V 22) (V 1) (.ite (V 25) (lpCell 22 26)
    (.bind .sub (V 22) (V 1) (.bind .add (V 18) (V 26) (.hget (V 27) (lpCell 28 29))))))))))

/-- The loop over the pairs. -/
def lpLoop : LProg := .loop (V 5) lpBody

/-- **The output wires** (parameters `Wd n a L aO no`), from the compiler `T1` and the register-table
program `TE`. -/
def lpP (T1 TE : LProg) : LProg :=
  matP 6 (shiftP (T1.call 3 6 [V 1, V 2, V 3]) 6 1) (.bind .div (V 6) (L 4)
    (matP 10 (shiftP (kP.call 4 10 [V 0, V 1, V 8, V 9]) 10 1)
      (matP 13 (shiftP (rP.call 5 13 [V 0, V 1, V 8, V 9, V 12]) 13 1)
        (matP 16 (shiftP (TE.call 3 16 [V 1, V 2, V 3]) 16 1) lpLoop))))

end TW9

end TwinLX

end LinearQuerySynthesis
