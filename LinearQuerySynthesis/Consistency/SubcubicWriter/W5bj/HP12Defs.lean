import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aw.HSplit

set_option autoImplicit false

/-! Supporting definitions and lemmas (`p1Al`, `p1Ga`, `aGsP`, `phAtoms2`, `p2Ph`, `p2Al`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorG

open IBC IBC.LP

/-! ## P1 -/

/-- The aligned slices (level `32`). -/
def p1Al (TA : LProg) : LProg := TA.call 7 32 [.var 5, .var 7, .var 8, .lit 0, .var 0, .var 4, .var 31]

/-- The realification gates of the aligned slices (level `35`). -/
def p1Ga (TG : LProg) : LProg := TG.call 7 35 [.var 0, .var 8, .var 8, .var 14, .lit 0, .lit 1, .var 34]

/-- **P1**: `aP + 1`, `aP + 1 + K`, the aligned slices to the heap, their realification gates. -/
def aGsP (TA TG : LProg) : LProg :=
  .bind .add (.var 19) (.lit 1) (.bind .add (.var 30) (.var 3) (matP 32 (shiftP (p1Al TA) 32 1) (p1Ga TG)))

/-! ## P2 -/

/-- The phase circuit's parameters (levels `20`–`28`). -/
def phAtoms2 : List Atom := [.var 20, .var 21, .var 22, .var 23, .var 24, .var 25, .var 26, .var 27, .var 28]

/-- The phase refs (level `30`). -/
def p2Ph (TR : LProg) : LProg := TR.call 9 30 phAtoms2

/-- The aligned phase refs (level `33`). -/
def p2Al (TA : LProg) : LProg := TA.call 7 33 [.var 6, .var 7, .var 8, .lit 0, .var 1, .var 29, .var 32]

/-- The realification gates of the aligned phase refs (level `36`). -/
def p2Ga (TG : LProg) : LProg := TG.call 7 36 [.var 1, .var 8, .var 8, .var 15, .lit 0, .lit 1, .var 35]

/-- **P2**: the phase refs to the heap, aligned to the heap, their realification gates. -/
def zGsP (TR TA TG : LProg) : LProg :=
  matP 30 (shiftP (p2Ph TR) 30 1) (matP 33 (shiftP (p2Al TA) 33 1) (p2Ga TG))

end HorG

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
