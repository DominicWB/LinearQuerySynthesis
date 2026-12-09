import LinearQuerySynthesis.RandomSubcubic.WiredPhaseArray
import LinearQuerySynthesis.RandomSubcubic.WiredScreenChild

/-! One complete numeric level reads the **numbered** phase-point register
and the ordinary source matrix. Phase, all candidates, comparisons, muxes
and the regridded feedback matrix are on the same wire tape. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreenNumber
open SLC Exec OracleRecords WiredScreenBank WiredChoice ComplexFeedbackInput ComplexWireChain WiredScreenCandidate
open ComplexFeedback ComplexFeedbackFull WiredScreenChild
set_option maxHeartbeats 2000000
variable {C : Config} {S : Public C}

def extend {X : ArrayAt C (S.i+1)} {base : ℕ} {src : Mem} {us : List (Code C)}
    (I : S.Input X base src us) (gs : List Gt) :
    S.Input X (base+gs.length) (SLC.run src base gs) us where
  inW := I.inW
  mag := I.mag
  inputs := I.inputs
  sourceEq := I.sourceEq
  ct := I.ct
  hz := I.hz.trans_le (Nat.le_add_right ..)
  ho := I.ho.trans_le (Nat.le_add_right ..)
  v0 := (run_lt _ _ _ I.hz).trans I.v0
  v1 := (run_lt _ _ _ I.ho).trans I.v1
  fine := I.fine
  dim := I.dim
  kernelWidth := I.kernelWidth
  fits := I.fits
  numSize := I.numSize
  pos := I.pos
  data := fun i j a => ⟨(I.data i j a).1.run (I.data i j a).2.1 gs,
    (I.data i j a).2.1.mono (Nat.le_add_right ..),(I.data i j a).2.2⟩
  outPos := I.outPos
  wide := I.wide

structure Stage (S : Public C) where
  kernel : Kernel
  c : ℕ
  padded : side (dim C S.i) S.s+side (dim C S.i) S.s ≤ kernel.k^kernel.h

namespace Stage
variable (A : Stage S)
def template (S : Public C) (base : ℕ) : WiredPhase.Layout :=
  ⟨C.K,C.L,S.s,C.prime,C.tolerance S.i+1,base,S.z,fun _ _ => 0⟩
def phase (S : Public C) (base : ℕ) (grid : List ℕ) := (template S base).numbered grid
def next (S : Public C) (base : ℕ) (grid : List ℕ) := base+(phase S base grid).gates.length
def hor (base : ℕ) (grid : List ℕ) : Horner S :=
  let P := phase S base grid
  ⟨A.kernel,P.e,P.refs,A.c,A.padded⟩
def lay (base : ℕ) (grid : List ℕ) (us : List (Code C)) := (A.hor base grid).lay (next S base grid) us
def gs (base : ℕ) (grid : List ℕ) (us : List (Code C)) :=
  (phase S base grid).gates ++ (A.hor base grid).circ (next S base grid) us

theorem level (X : ArrayAt C (S.i+1)) (base : ℕ) (src : Mem) (us : List (Code C)) (I : S.Input X base src us)
    (pt : Grid (2^C.K) C.L) (grid : List ℕ) (B : ℕ)
    (big : C.K*(C.L+1)≤B) (atGrid : Holds src grid B (WiredPhaseGrid.number pt:ℤ))
    (below : Below base grid) (ct : Certified A.kernel) (dim : side (dim C S.i) S.s≤2^A.c)
    (hw : guard (A.lay base grid us).e (max S.outW 1) A.c (A.lay base grid us).m≤A.kernel.w)
    (V : ℕ) (hv : (A.lay base grid us).b+mag (max S.outW 1) A.c (A.lay base grid us).m+4≤V)
    (g : ℕ) (rows : ∀ u∈us,(S.bank.rows S.i u).length≤g) :
    let G := A.gs base grid us
    let after := next S base grid
    let L := A.lay base grid us
    let x := SLC.run src base G
    WF base G ∧ G.length ≤ (template S base).cap+
       (2+us.length*((S.U+1)*S.K.cost+WiredScreenCost.rowsAndFlags S g+3*WiredScreenCost.muxWidth S)
        +(S.d*S.d+S.s*S.s)*(6*A.kernel.W)+(L.m+2)*A.kernel.cost) ∧
      S.passWire after us<base+G.length ∧ (x (S.passWire after us)=1 ↔ (chooseList S.bank S.i X us).isSome) ∧
      ArrayAtPins V (base+G.length) L.b (mag (max S.outW 1) A.c L.m+2)
        (OracleRecords.child S.bank S.i (S.actual X us) pt) ((A.hor base grid).afterPins after us V) x := by
  let P := phase S base grid
  let N := next S base grid
  let R := A.hor base grid
  let x := SLC.run src base P.gates
  obtain ⟨wf,size,whereIs⟩ := (template S base).from_number grid B pt src I.v0 I.hz big atGrid below
  have phaseProof : ArrayAtPins P.W N R.ez 1 ((R.lay N us).Z pt) R.phase x := whereIs
  obtain ⟨wf',size',flag,value,buf⟩ := R.child X N x us (extend I P.gates) pt P.W 1 phaseProof ct dim hw V hv g rows
  have bound : (A.gs base grid us).length=P.gates.length+(R.circ N us).length := List.length_append ..
  have endPos : base+(A.gs base grid us).length=N+(R.circ N us).length := by rw [bound,←Nat.add_assoc];rfl
  have comp : SLC.run src base (A.gs base grid us) = SLC.run x N (R.circ N us) := run_append ..
  dsimp only
  rw [endPos,comp,bound]
  exact ⟨WF_append wf wf',Nat.add_le_add size size',flag,value,buf⟩

end Stage
end LinearQuerySynthesis.RandomSubcubic.WiredScreenNumber
