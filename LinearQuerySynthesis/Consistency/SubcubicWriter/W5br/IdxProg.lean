import LinearQuerySynthesis.Consistency.SubcubicWriter.W5au.B3SubDefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivProg

set_option autoImplicit false

/-!
# B3I: list programs for `RecordTerminalIndex`

* `preStepAtoms`, `enAtoms`, `sec1Atoms`, `sec2Atoms`, `idxEncP`: writes
  `TwinLX.encLEs ((RecordTerminalIndex.es (width d a) d Q).map LE.e)` at `[d, a, Q]`
  (20 integers per step of `preCount`, then `enable` and `secondIndex`).
* `idxGatesP TWC`: compiles `RecordTerminalIndex.gates d a Q` via `wcircLets_twin`.
* `idxRegsP TLO`: extracts register word `RecordTerminalIndex.regs d a Q i` via `TwinLX.TW9.lprogOut_twin_of`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5br

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK FrontTwin.DivZ

/-- One step of `preCount` at `[d, a, Q, 40*a, W-1, d+2, 2*d, k, k+3]` (20 numbers). -/
def preStepAtoms : List Atom :=
  [
    .lit 1, .lit 1, .lit 0, .lit 0,
    .lit 3, .lit 0, .var 8, .lit 0,
    .lit 5, .lit (-1), .var 4, .lit 0,
    .lit 2, .lit (-3), .lit (-1), .lit 0,
    .lit 2, .lit (-5), .lit (-1), .lit 0
  ]

/-- End of `preCount` + `enable` at `[d, a, Q, 40*a, W-1, d+2, 2*d]` (28 numbers). -/
def enAtoms : List Atom :=
  [
    .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .var 2, .lit 0, .lit 0,
    .lit 3, .lit (-1), .var 5, .lit 0, .lit 5, .lit (-1), .var 4, .lit 0,
    .lit 2, .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0
  ]

/-- First half of `secondIndex`: `.mul hit half` (68 numbers). -/
def sec1Atoms : List Atom :=
  [
    .lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .lit 2, .lit 0, .lit 0,
    .lit 5, .lit 1, .lit 1, .lit 0, .lit 4, .lit (-2), .lit (-1), .lit 0,
    .lit 3, .lit (-1), .lit 1, .lit 0, .lit 5, .lit (-1), .var 4, .lit 0,
    .lit 2, .lit (-6), .lit (-1), .lit 0, .lit 1, .lit 1, .lit 0, .lit 0,
    .lit 1, .var 6, .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0,
    .lit 3, .lit (-2), .lit (-1), .lit 0, .lit 3, .lit (-1), .lit 1, .lit 0,
    .lit 5, .lit (-1), .var 4, .lit 0, .lit 2, .lit (-6), .lit (-1), .lit 0,
    .lit 4, .lit (-8), .lit (-1), .lit 0, .lit 5, .lit 1, .lit 1, .lit 0,
    .lit 4, .lit (-2), .lit (-1), .lit 0
  ]

/-- Second half of `secondIndex`: `.mul (.sub (.cst 1) hit) (.cst d)` + closing tokens (84 numbers). -/
def sec2Atoms : List Atom :=
  [
    .lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0,
    .lit 1, .lit 2, .lit 0, .lit 0, .lit 5, .lit 1, .lit 1, .lit 0,
    .lit 4, .lit (-2), .lit (-1), .lit 0, .lit 3, .lit (-1), .lit 1, .lit 0,
    .lit 5, .lit (-1), .var 4, .lit 0, .lit 2, .lit (-6), .lit (-1), .lit 0,
    .lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .var 6, .lit 0, .lit 0,
    .lit 1, .lit 1, .lit 0, .lit 0, .lit 3, .lit (-2), .lit (-1), .lit 0,
    .lit 3, .lit (-1), .lit 1, .lit 0, .lit 5, .lit (-1), .var 4, .lit 0,
    .lit 2, .lit (-6), .lit (-1), .lit 0, .lit 4, .lit (-8), .lit (-1), .lit 0,
    .lit 3, .lit (-16), .lit (-1), .lit 0, .lit 1, .var 0, .lit 0, .lit 0,
    .lit 4, .lit (-2), .lit (-1), .lit 0, .lit 2, .lit (-20), .lit (-1), .lit 0,
    .lit 6, .lit (-1), .lit 0, .lit 0
  ]

/-- Loop body for `preCount`: `[d, a, Q, 40*a, W-1, d+2, 2*d, k]`, `8: k + 3`. -/
def preStepP : LProg := .bind .add (.var 7) (.lit 3) (outs preStepAtoms)

/-- Body of `idxEncP` at `[d, a, Q, 40*a, W-1, d+2, 2*d]`. -/
def idxEncBody : LProg :=
  .seq (outs [.lit 1, .lit 0, .lit 0, .lit 0])
    (.seq (.loop (.var 0) preStepP)
      (.seq (outs enAtoms) (.seq (outs sec1Atoms) (outs sec2Atoms))))

/-- `[d, a, Q]`; `3: 40*a`, `4: W - 1 = 40*a + 81`, `5: d + 2`, `6: 2*d`. -/
def idxEncP : LProg :=
  .bind .mul (.var 1) (.lit 40)
    (.bind .add (.var 3) (.lit 81)
      (.bind .add (.var 0) (.lit 2)
        (.bind .mul (.var 0) (.lit 2) idxEncBody)))

/-- `[d, a, Q]`; `3: 40*a`, `4: W = 40*a + 82`, `5: n = d + 3`, `6..8: |E|, -, aE`. -/
def idxGatesP (TWC : LProg) : LProg :=
  .bind .mul (.var 1) (.lit 40)
    (.bind .add (.var 3) (.lit 82)
      (.bind .add (.var 0) (.lit 3)
        (matP 6 (shiftP (idxEncP.call 3 6 [.var 0, .var 1, .var 2]) 6 1)
          (TWC.call 4 9 [.var 4, .var 5, .var 8, .var 6]))))

/-- `[d, a, Q, i]`; `4: 40*a`, `5: W = 40*a + 82`, `6: n = d + 3`, `7: u = d + 3 + i`,
`8..10: |E|, -, aE`, `11..13: |O|, -, aO`. -/
def idxRegsP (TLO : LProg) : LProg :=
  .bind .mul (.var 1) (.lit 40)
    (.bind .add (.var 4) (.lit 82)
      (.bind .add (.var 0) (.lit 3)
        (.bind .add (.var 6) (.var 3)
          (matP 8 (shiftP (idxEncP.call 3 8 [.var 0, .var 1, .var 2]) 8 1)
            (matP 11 (shiftP (toP.call 2 11 [.var 5, .var 7]) 11 1)
              (TLO.call 6 14 [.var 5, .var 6, .var 10, .var 8, .var 13, .var 5]))))))

end W5br

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
