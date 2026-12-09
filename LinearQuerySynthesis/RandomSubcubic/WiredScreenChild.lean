import LinearQuerySynthesis.RandomSubcubic.WiredScreenDefault
import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackNumerics
import LinearQuerySynthesis.RandomSubcubic.WiredScreenCost

/-! One physical circuit from a stored matrix, earlier phase-coordinate
matrix pins and fixed candidate programs through the first-passing selector
and the actual rounded feedback child. Every gate has bounded fan-in. The
success wire survives the feedback. On a total miss the selector supplies a
zero parent and the same feedback list is evaluated speculatively. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreenChild
open SLC Exec OracleRecords WiredScreenBank WiredChoice ComplexFeedbackInput ComplexWireChain WiredScreenCandidate
open ComplexFeedback ComplexFeedbackFull
set_option maxHeartbeats 2000000
variable {C : Config} {S : Public C}

structure Horner (S : Public C) where
  ker : Kernel
  ez : ℕ
  phase : ArrayPins S.s
  c : ℕ
  padded : side (dim C S.i) S.s+side (dim C S.i) S.s ≤ ker.k^ker.h

namespace Horner
variable (R : Horner S)
def lay (base : ℕ) (us : List (Code C)) : ComplexFeedbackArrays.Layout C :=
  ⟨S.bank,S.i,R.ker,S.b,R.ez,base+(S.mux base us).gs.length,S.z,S.o,S.slices base us,R.phase⟩

def circ (base : ℕ) (us : List (Code C)) : List Gt :=
  (S.mux base us).gs ++ (R.lay base us).gates R.padded

def afterPins (base : ℕ) (us : List (Code C)) (V : ℕ) :=
  ComplexFeedbackNumerics.Layout.pins (R.lay base us) R.padded V

theorem child (X : ArrayAt C (S.i+1)) (base : ℕ) (src : Mem) (us : List (Code C)) (I : S.Input X base src us)
    (pt : Grid (2^C.K) C.L) (wz vz : ℕ)
    (phase : ArrayAtPins wz base R.ez vz ((R.lay base us).Z pt) R.phase src)
    (ct : Certified R.ker) (dim : side (dim C S.i) S.s≤2^R.c)
    (hw : guard (R.lay base us).e (max S.outW vz) R.c (R.lay base us).m≤R.ker.w)
    (V : ℕ) (hv : (R.lay base us).b+mag (max S.outW vz) R.c (R.lay base us).m+4≤V)
    (g : ℕ) (rows : ∀ u∈us,(S.bank.rows S.i u).length≤g) :
    let F := R.circ base us
    let x := SLC.run src base F
    let L := R.lay base us
    WF base F ∧ F.length≤
        2+us.length*((S.U+1)*S.K.cost+WiredScreenCost.rowsAndFlags S g+3*WiredScreenCost.muxWidth S)
          +(S.d*S.d+S.s*S.s)*(6*R.ker.W)+(L.m+2)*R.ker.cost ∧
      S.passWire base us<base+F.length ∧ (x (S.passWire base us)=1 ↔ (chooseList S.bank S.i X us).isSome) ∧
      ArrayAtPins V (base+F.length) L.b (mag (max S.outW vz) R.c L.m+2)
        (OracleRecords.child S.bank S.i (S.actual X us) pt) (R.afterPins base us V) x := by
  let L := R.lay base us
  let F := S.mux base us
  let Y := SLC.run src base F.gs
  have check0 := S.check_result X base src us I
  obtain ⟨bound,pass,selected⟩ := S.selected X base src us I
  have p0 : S.z<L.base := I.hz.trans_le (Nat.le_add_right ..)
  have p1 : S.o<L.base := I.ho.trans_le (Nat.le_add_right ..)
  have z0 : Y S.z=0 := (run_lt _ _ _ I.hz).trans I.v0
  have z1 : Y S.o=1 := (run_lt _ _ _ I.ho).trans I.v1
  have phase' := phase.persist F.gs
  have step := L.child_spec (S.actual X us) pt Y selected phase' ct R.padded dim hw p0 p1 z0 z1 V
  have raw := ComplexFeedbackNumerics.Layout.buffer L (S.actual X us) pt Y selected phase' ct R.padded dim hw
    p0 p1 z0 z1 V hv
  have cost := check0.2.2.2.1.trans (WiredScreenCost.ledger S us g rows)
  have len : base+(R.circ base us).length=L.base+(L.gates R.padded).length := by
    change base+(F.gs++L.gates R.padded).length=base+F.gs.length+_
    rw [List.length_append,Nat.add_assoc]
  have eval : SLC.run src base (R.circ base us)=SLC.run Y L.base (L.gates R.padded) := run_append ..
  dsimp only
  rw [len,eval]
  refine ⟨WF_append check0.1 step.1,?_,bound.trans_le (Nat.le_add_right ..),?_,raw⟩
  · change (F.gs++L.gates R.padded).length≤_
    rw [List.length_append,step.2.1]
    exact (Nat.add_le_add_right cost _).trans_eq (Nat.add_assoc _ _ _).symm
  · have bnd : S.passWire base us<L.base := bound
    rw [run_lt Y L.base (L.gates R.padded) bnd]
    exact pass
end Horner
end LinearQuerySynthesis.RandomSubcubic.WiredScreenChild
