import LinearQuerySynthesis.RandomSubcubic.GateFields

/- A non-projective regression test on an incomplete qubit register:
H on wire 0, CNOT(0,1), T on wire 1. The fifth row is a spectator.
For the active column the encoded amplitudes are 1/√2 and (1+i)/2;
for the spectator column the amplitude is exactly 1. -/
namespace RandomSubcubicGateRowsCheck
open LinearQuerySynthesis LinearQuerySynthesis.Exec
open LinearQuerySynthesis.RandomSubcubic
open GateFields WordNumerics

def actual := decode 2 3 (code 2 12 [0,6,3])
def runColumn (column : Fin 5) : ArrayPair 5 1 :=
  let A : QArr 5 1 := QArr.ofMat fun i _ => if i=column then 1 else 0
  run (actual.map (GateRows.row (GateRows.layout 2 (by decide)))) (A,QArr.ofMat 0)

#guard actual.length == 3
#guard atEntry (runColumn 0) 0 0 == (0,1)
#guard atEntry (runColumn 0) 3 0 == (⟨1/2,1/2⟩,0)
#guard atEntry (runColumn 0) 1 0 == (0,0)
#guard atEntry (runColumn 0) 4 0 == (0,0)
#guard atEntry (runColumn 4) 4 0 == (1,0)
#guard atEntry (runColumn 4) 3 0 == (0,0)
end RandomSubcubicGateRowsCheck
