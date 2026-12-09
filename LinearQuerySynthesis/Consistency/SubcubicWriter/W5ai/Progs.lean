import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.G1bIface

set_option autoImplicit false

/-!
* `testP`: the trace test `WiredScreen.testE s e u` in TwinLX's encoding (params `s e u`). The constants
  `8^(2u) = 64^u` and `3^(2u) 2^e = 9^u 2^e` are built on the heap by `powS` loops (each step reads the
  heap top and pushes it times a literal).
* `widthP`: the word width `WiredScreen.width s e u v = 6u + e + v + log2 s + 5` (params `s e u v`);
  `log2 s` is the heap growth of a halving loop (`halfS`: read the top `t`, push `t / 2` when nonzero).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP

/-- One power step, a loop body at depth `n` (the counter is level `n - 1`): push `top * b`. -/
def powS (b : ℤ) (n : ℕ) : LProg :=
  .hlen (.bind .sub (.var n) (.lit 1) (.hget (.var (n + 1))
    (.bind .mul (.var (n + 2)) (.lit b) (.push (.var (n + 3))))))

/-- One halving step, a loop body at depth `n`: push `top / 2` when it is nonzero. -/
def halfS (n : ℕ) : LProg :=
  .hlen (.bind .sub (.var n) (.lit 1) (.hget (.var (n + 1))
    (.bind .div (.var (n + 2)) (.lit 2) (.ite (.var (n + 3)) (.push (.var (n + 3))) .skip))))

/-- The head of the template (level 5 holds `64^u`). -/
def tePre : List Atom := [.lit 1, .var 5, .lit 0, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0]

/-- One trace entry (level 10 is the counter). -/
def teMid : List Atom := [.lit 2, .lit (-1), .var 10, .lit 0]

/-- The tail of the template (level 9 holds `-2 - s`, level 8 holds `9^u 2^e`). -/
def tePost : List Atom := [.lit 4, .var 9, .lit (-1), .lit 0, .lit 1, .var 8, .lit 0, .lit 0,
  .lit 3, .lit (-2), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

/-- The output part (depth 10). -/
def teOut : LProg :=
  .seq (TW5.outs tePre) (.seq (.loop (.var 0) (TW5.outs teMid)) (TW5.outs tePost))

/-- **The trace test** (params `s e u`). -/
def testP : LProg :=
  .seq (.push (.lit 1)) (.seq (.loop (.var 2) (powS 64 4))
  (.hlen (.bind .sub (.var 3) (.lit 1) (.hget (.var 4)
  (.seq (.push (.lit 1)) (.seq (.loop (.var 2) (powS 9 7)) (.seq (.loop (.var 1) (powS 2 7))
  (.hlen (.bind .sub (.var 6) (.lit 1) (.hget (.var 7)
  (.bind .sub (.lit (-2)) (.var 0) teOut)))))))))))

/-- The arithmetic tail of the width (depth 7: level 6 is `log2 s + 1`). -/
def wTail : LProg :=
  .bind .mul (.var 2) (.lit 6) (.bind .add (.var 7) (.var 1) (.bind .add (.var 8) (.var 3)
    (.bind .add (.var 9) (.var 6) (.bind .add (.var 10) (.lit 4) (.out (.var 11))))))

/-- **The word width** (params `s e u v`). -/
def widthP : LProg :=
  .hlen (.seq (.push (.var 0)) (.seq (.loop (.var 0) (halfS 6))
    (.hlen (.bind .sub (.var 5) (.var 4) wTail))))

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
