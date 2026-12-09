import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cSteps

set_option autoImplicit false

/-! Supporting definitions and lemmas (`copyB`, `portB`, `constW`, `constB`, `siteG`, `siteP`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5

/-- One wire `t` (level `56`) of a port entry (its first wire at level `55`). -/
def copyB : LProg := .bind .add (av 55) (av 56) (.hget (av 57) (.out (av 58)))

/-- **A port entry** (port at `aX`, blocks `n × m`): row `r n + ii` (`48`), column `c m + jj` (`50`), first wire
`aX + ((r n + ii)(m + m) + c m + jj) W` (`55`), then its `W` wires. -/
def portB (an am aX : Atom) : LProg :=
  stepsP [.b .mul (av 15) an, .b .add (av 47) (av 25), .b .mul (av 27) am, .b .add (av 49) (av 37), .b .add am am,
    .b .mul (av 48) (av 51), .b .add (av 52) (av 50), .b .mul (av 53) (av 2), .b .add aX (av 54)] (.loop (av 2) copyB)

/-- One wire `t` (level `47`) of a constant entry with bit `bit` (level `46`): `z + bit [t = e] (o - z)`. -/
def constW : LProg :=
  stepsP [.b .eq (av 47) (av 3), .b .mul (av 46) (av 48), .b .sub (av 5) (av 4), .b .mul (av 49) (av 50),
    .b .add (av 4) (av 51)] (.out (av 52))

/-- **A constant entry**: `W` wires. -/
def constB : LProg := .loop (av 2) constW

/-- The site of `route … gSite` (level `38 …`): the indicators of `A, B, C, D` and the constant bit (`46`). -/
def siteG : LProg :=
  stepsP [.b .mul (av 18) (av 33), .b .mul (av 18) (av 32), .b .mul (av 20) (av 33), .b .mul (av 20) (av 32),
    .b .mul (av 21) (av 33), .b .eq (av 25) (av 37), .b .eq (av 15) (av 27), .b .mul (av 42) (av 43),
    .b .mul (av 45) (av 44)]
    (.ite (av 38) (portB (av 0) (av 0) (av 6)) (.ite (av 39) (portB (av 0) (av 1) (av 7))
      (.ite (av 40) (portB (av 1) (av 0) (av 8)) (.ite (av 41) (portB (av 1) (av 1) (av 9)) constB))))

/-- The site of `route … pSite`: the indicator of `Z` and the constant bit (`46`). -/
def siteP : LProg :=
  stepsP [.b .mul (av 20) (av 32), .b .mul (av 18) (av 30), .b .mul (av 21) (av 33), .b .add (av 39) (av 40),
    .b .eq (av 25) (av 37), .b .eq (av 15) (av 27), .b .mul (av 41) (av 42), .b .mul (av 44) (av 43),
    .b .add (av 45) (al 0)]
    (.ite (av 38) (portB (av 1) (av 1) (av 10)) constB)

/-- One column `J` (level `26`): `c` (`27`), `j0` (`29`), classes `y0, y1, y2` (`30, 32, 33`), index `jj` (`37`). -/
def colR (site : LProg) : LProg :=
  stepsP [.b .le (av 12) (av 26), .b .mul (av 27) (av 12), .b .sub (av 26) (av 28), .b .lt (av 29) (av 0),
    .b .lt (av 29) (av 11), .b .sub (av 31) (av 30), .b .sub (al 1) (av 31), .b .mul (av 32) (av 0),
    .b .mul (av 33) (av 11), .b .sub (av 29) (av 34), .b .sub (av 36) (av 35)] site

/-- One row `I` (level `14`): `r` (`15`), `i0` (`17`), classes `x0, x1, x2` (`18, 20, 21`), index `ii` (`25`). -/
def rowR (site : LProg) : LProg :=
  stepsP [.b .le (av 12) (av 14), .b .mul (av 15) (av 12), .b .sub (av 14) (av 16), .b .lt (av 17) (av 0),
    .b .lt (av 17) (av 11), .b .sub (av 19) (av 18), .b .sub (al 1) (av 19), .b .mul (av 20) (av 0),
    .b .mul (av 21) (av 11), .b .sub (av 17) (av 22), .b .sub (av 24) (av 23)] (.loop (av 13) (colR site))

/-- **A routed factor**: `d + s` (`11`), `side` (`12`), `2 side` (`13`), then the rows. -/
def routeP (site : LProg) : LProg :=
  stepsP [.b .add (av 0) (av 1), .b .add (av 11) (av 0), .b .add (av 12) (av 12)] (.loop (av 13) (rowR site))

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
