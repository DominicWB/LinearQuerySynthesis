import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.Main

set_option autoImplicit false
set_option maxRecDepth 8192
namespace LinearQuerySynthesis.RandomSubcubic.ColTwin.A2Public
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ak SLC TwinRC GateTwin ColumnKinds W5akF W5akR W5akC W5akP W5akA W5akM
open OracleRecords RecursiveSchedule BodyTwin RecordRoot
attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ
noncomputable section

def targetA : List Atom := [av 52,av 19,av 32,av 31,av 49]
def offsetA : List Atom := [av 55,av 19,av 37,av 7,av 49]
def labelA : List Atom := [av 58,av 19,av 39,av 27,av 49]
def pinsA : List Atom := [av 52,av 19,av 32,av 31,av 45,av 49]
def clampA : List Atom := [av 61,av 15,av 13,av 44,av 64]

def tripleP (P : LProg) : LProg :=
  .seq (P.call 5 62 targetA) (.seq (P.call 5 62 offsetA) (P.call 5 62 labelA))

def clampP (P T : LProg) : LProg :=
  matP 62 (shiftP (P.call 6 62 pinsA) 62 1) (T.call 5 65 clampA)

def gatesP (R P T : LProg) : LProg := .seq (tripleP R) (clampP P T)

end
end LinearQuerySynthesis.RandomSubcubic.ColTwin.A2Public
