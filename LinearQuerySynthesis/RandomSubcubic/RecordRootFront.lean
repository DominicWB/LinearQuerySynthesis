import LinearQuerySynthesis.RandomSubcubic.RecordRootMux
import LinearQuerySynthesis.RandomSubcubic.RecordRootChild
import LinearQuerySynthesis.RandomSubcubic.RecordDispatchLocal
/-! Checked local ports after the physical parent fit test and winner guard.
The guard applies to *all* immediate queries, even those at a current level
for which the speculative feedback overflows. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRoot.ChildFrame
noncomputable section
open SLC Exec WiredProduct OracleRecords ComplexWireChain ComplexFeedbackInput RecursiveSchedule
open WiredPhaseAddressIndex WiredScreenNumber
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

def beginMux := Stage.next H.F.layout (H.base+H.Q.qG.length) H.Q.qr
def pass := H.F.layout.passWire H.beginMux H.ds
def winner := RecordWordUndo.pins H.F.layout H.beginMux H.ds
def chosen := H.F.layout.slices H.beginMux H.ds
def M₂ := H.base+H.allG.length
def capG := WiredArrayCap.gates H.M₂ (H.e+4) H.e (matrix H.d H.W H.e)
def capBit := WiredArrayCap.flag H.M₂ H.d (H.e+4) H.e
def active := H.M₂+H.capG.length
def front := H.allG++(H.capG++[Gt.and H.capBit H.pass])
def capCharge := let x := WiredArrayCap.dimW (H.e+4) H.e
  WiredArrayCap.N H.d*x+3+6*x^2*(12*WiredArrayCap.N H.d+1)+1

theorem input_ports (hi : i<H.C.J) (ct : Certified H.F.K)
    (s : WiredChainOracle.State H.C (i+1)) (adm : admissible H.C (exponent C₀ n p) (i+1) s) :
    let x := state H.C (exponent C₀ n p) (i+1) s
    let v := run x H.base H.allG
    H.pass<H.M₂ ∧ (v H.pass=1 ↔ (chooseList H.F.bank i s.1 H.ds).isSome) ∧
      ArrayAtPins H.F.layout.outW H.M₂ H.F.layout.b H.F.layout.outW (H.F.layout.actual s.1 H.ds) H.chosen v ∧
      Below H.M₂ H.winner ∧ H.winner.map v=List.ofFn (RecordWordUndo.word (chooseList H.F.bank i s.1 H.ds)) := by
  let x := state H.C (exponent C₀ n p) (i+1) s
  let _ : NeZero H.C.Q := inferInstanceAs (NeZero (config n p).Q)
  obtain ⟨zval,oval,_,_,_,_,_,_,a⟩ := request H.C (exponent C₀ n p) (i+1) hi s adm
  let I := H.F.input hi (grid_le hi) ct (Enum.equiv (z H.d H.W H.e)).isLt (Enum.equiv (o H.d H.W H.e)).isLt zval oval a H.ds
  obtain ⟨bp,act,mat,wb,wv⟩ := RecordRootMux.addressed H.F.stage s.1 H.base H.W H.regW x H.ds I H.V
  change H.pass<H.M at bp
  change Below H.M H.winner at wb
  change ArrayAtPins _ H.M _ _ _ H.chosen (run x H.base H.co) at mat
  change H.winner.map (run x H.base H.co)=_ at wv
  change (run x H.base H.co H.pass=1 ↔ _) at act
  have e : H.M₂=H.M+H.tailG.length := by change H.base+(H.co++H.tailG).length=_; rw [List.length_append,←Nat.add_assoc];rfl
  have ev : run x H.base H.allG=run (run x H.base H.co) H.M H.tailG := run_append ..
  dsimp only
  rw [e,ev]
  have hold := RecordWordUndo.append wb wv H.tailG
  exact ⟨bp.trans_le (Nat.le_add_right ..),(by rw [run_lt _ _ _ bp];exact act),mat.persist H.tailG,hold.1,hold.2⟩

private theorem wf_and_one {a b top : ℕ} (ha : a<top) (hb : b<top) : WF top [Gt.and a b] := by
  intro j hj
  have n : j<1 := hj
  have e : j=0 := by omega
  subst j
  exact ⟨ha,hb⟩

theorem parent (hi : i<H.C.J) (ct : Certified H.F.K)
    (s : WiredChainOracle.State H.C (i+1)) (adm : admissible H.C (exponent C₀ n p) (i+1) s) :
    let x := state H.C (exponent C₀ n p) (i+1) s
    let post := run x H.base H.front
    let pick := if fits s.1 then chooseList H.F.bank i s.1 H.ds else none
    WF H.base H.front ∧ H.front.length≤H.bill+(H.W+3+132*H.W^2)+H.capCharge ∧
      H.active<H.base+H.front.length ∧ (post H.active=1 ↔ pick.isSome) ∧
      ArrayAtPins H.F.layout.outW (H.base+H.front.length) H.F.layout.b H.F.layout.outW
        (H.F.layout.actual s.1 H.ds) H.chosen post ∧ Below (H.base+H.front.length) H.winner ∧
        H.winner.map post=List.ofFn (RecordWordUndo.word (chooseList H.F.bank i s.1 H.ds)) := by
  let x := state H.C (exponent C₀ n p) (i+1) s
  let y := run x H.base H.allG
  let z := run y H.M₂ H.capG
  let g := Gt.and H.capBit H.pass
  obtain ⟨wp,ok,arr,wpins,wbits⟩ := H.input_ports hi ct s adm
  obtain ⟨wf,sz,_,_,_,_,_,_⟩ := H.circuit hi ct s adm
  have raw := (matrix_read (W:=H.W) s.1 (tagNat s.2.1) s.2.2 adm.1).persist H.allG
  obtain ⟨capwf,cp,cs,cv⟩ := WiredArrayCap.physical s.1 (matrix H.d H.W H.e) y raw
  change WF H.M₂ H.capG at capwf
  change H.capBit<H.active at cp
  change z H.capBit=if fits s.1 then 1 else 0 at cv
  have gl : WF H.active [g] := wf_and_one cp (wp.trans_le (Nat.le_add_right H.M₂ H.capG.length))
  have len : H.base+H.front.length=H.M₂+(H.capG++[g]).length := by
    change H.base+(H.allG++(H.capG++[g])).length=_
    rw [List.length_append,←Nat.add_assoc];rfl
  have endG : H.M₂+(H.capG++[g]).length=H.active+1 := by
    change H.M₂+(H.capG++[g]).length=(H.M₂+H.capG.length)+1
    rw [List.length_append,Nat.add_assoc];rfl
  have ev : run x H.base H.front=run y H.M₂ (H.capG++[g]) := run_append ..
  have ev2 : run y H.M₂ (H.capG++[g])=run z H.active [g] := run_append ..
  have layout : WF H.base H.front := @WF_append H.base H.allG (H.capG++[g]) wf
    (@WF_append H.M₂ H.capG [g] capwf gl)
  have ncode : H.front.length≤H.bill+(H.W+3+132*H.W^2)+H.capCharge := by
    change (H.allG++(H.capG++[g])).length≤_
    have f : (H.capG.length+1)≤H.capCharge := Nat.succ_le_succ cs
    rw [List.length_append,List.length_append]; exact Nat.add_le_add sz f
  have live : H.active<H.base+H.front.length := (len.trans endG).symm ▸ Nat.lt_succ_self H.active
  have mat := arr.persist (H.capG++[g])
  obtain ⟨wpb,wpv⟩ := RecordWordUndo.append wpins wbits (H.capG++[g])
  refine ⟨layout,ncode,live,?_,?_,?_,?_⟩
  · change (run x H.base H.front H.active=1 ↔ _)
    have get : run z H.active [g] H.active=z H.capBit*z H.pass := run_cons_self ..
    have pv : z H.pass=y H.pass := run_lt y H.M₂ H.capG wp
    rw [ev,ev2,get,cv,pv]
    by_cases fit : fits s.1=true
    · simpa only [fit,ite_true,one_mul] using ok
    · simp [fit]
  · change ArrayAtPins _ (H.base+H.front.length) _ _ _ _ (run x H.base H.front)
    rw [len,ev];exact mat
  · exact len.symm ▸ wpb
  · change H.winner.map (run x H.base H.front)=_
    rw [ev]; exact wpv

end
end LinearQuerySynthesis.RandomSubcubic.RecordRoot.ChildFrame
