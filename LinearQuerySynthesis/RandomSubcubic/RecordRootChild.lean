import LinearQuerySynthesis.RandomSubcubic.RecordRootRemainder
/-! Actual numerical child, its reduced register and its complete outgoing
state in the agreed one-child ABI. Gates are independent of the parent
state, not merely of its tag. An overflow or miss has a false continuation
bit; callers must not interpret its reset entries as a live descent. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRoot
noncomputable section
open SLC Exec WiredProduct OracleRecords ComplexWireChain ComplexFeedbackInput RecursiveSchedule
open WiredPhaseAddressIndex
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

structure ChildFrame (C₀ n p i : ℕ) (T : Config) where
  recipe : Recipe T
  ds : List (Code T)

namespace ChildFrame
variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))
abbrev C (_H : ChildFrame C₀ n p i (final C₀ n p)) := final C₀ n p
abbrev W := AssembledBit.W H.C
abbrev e (_H : ChildFrame C₀ n p i (final C₀ n p)) := exponent C₀ n p (i+1)
abbrev d := dim H.C (i+1)
abbrev F := recipeLevel H.recipe i
abbrev base := cap H.d H.W H.e
def co := numerical H.recipe i H.ds
def tagW := word (@tag H.d H.W H.e)
def regW := word (@reg H.d H.W H.e)
def Q := AddressedStep.src H.F.layout H.base H.W H.regW
def M := H.base+H.co.length
def tailG := remG H.M (AssembledBit.D H.C) (card H.C i) H.regW
def allG := H.co++H.tailG
def refs := remPins H.M (AssembledBit.D H.C) (card H.C i) H.regW
def V (_H : ChildFrame C₀ n p i (final C₀ n p)) := ScheduledAddress.wide C₀ n p
def P := WiredScreenStep.output H.F.stage (H.base+H.Q.qG.length) H.Q.qr H.ds H.V
def flag := WiredScreenStep.live H.F.stage (H.base+H.Q.qG.length) H.Q.qr H.ds H.V
def fullChild := slots (plug (W:=H.W) (e:=exponent C₀ n p i) (num (z H.d H.W H.e))
  (num (o H.d H.W H.e)) H.tagW H.refs H.P)
def bill := SignedDivision.width H.Q.d+(2+42*(SignedDivision.width H.Q.d)^2)+1+
  WiredScreenStep.budget H.F.stage (H.base+H.Q.qG.length) H.Q.qr H.ds H.V (ComplexStageSchedule.G C₀ n)

theorem circuit (hi : i<H.C.J) (ct : Certified H.F.K)
    (s : WiredChainOracle.State H.C (i+1)) (adm : admissible H.C (exponent C₀ n p) (i+1) s) :
    letI : NeZero H.C.Q := inferInstanceAs (NeZero (config n p).Q)
    let x := state H.C (exponent C₀ n p) (i+1) s
    let res := WiredScreenStep.reference H.F.layout s.1 H.ds (point H.C i s.2.2
      (ScheduledAddress.validIndex H.C i s.2.2 adm.2))
    let next : WiredChainOracle.State H.C i :=
      (res.getD (QArr.ofMat 0),s.2.1,s.2.2%card H.C i)
    let out := run x H.base H.allG
    WF H.base H.allG ∧ H.allG.length≤H.bill+(H.W+3+132*H.W^2) ∧
      H.flag<H.base+H.allG.length ∧ (out H.flag=1 ↔ res.isSome) ∧
      H.fullChild.length=cap (dim H.C i) H.W (exponent C₀ n p i) ∧
      Below (H.base+H.allG.length) H.fullChild ∧
      input out H.fullChild=state H.C (exponent C₀ n p) i next ∧
      admissible H.C (exponent C₀ n p) i next := by
  let _ : NeZero H.C.Q := inferInstanceAs (NeZero (config n p).Q)
  let x := state H.C (exponent C₀ n p) (i+1) s
  let y := run x H.base H.co
  let zz := num (z H.d H.W H.e)
  let oo := num (o H.d H.W H.e)
  have zlo : zz<H.base := (Enum.equiv (z H.d H.W H.e)).isLt
  have olo : oo<H.base := (Enum.equiv (o H.d H.W H.e)).isLt
  obtain ⟨zval,oval,tv,tb,_,rv,rb,_,_⟩ := request H.C (exponent C₀ n p) (i+1) hi s adm
  obtain ⟨wf,sz,fl,fv,array⟩ := descent (C₀:=C₀) (n:=n) (p:=p) (i:=i) H.recipe hi H.ds ct s adm
  change WF H.base H.co at wf
  change H.co.length≤H.bill at sz
  change H.flag<H.M at fl
  change y H.flag=1 ↔ _ at fv
  change ArrayAtPins _ H.M _ _ _ H.P y at array
  have ib : H.base≤H.M := Nat.le_add_right _ _
  have r0 := AssembledBit.card_pos H.C i
  have cr := (AssembledBit.caps H.C).2.2.2.1
  have bR := (card_mono H.C (i:=i) (j:=H.C.J) hi.le).trans cr
  have bV := (adm.2.trans_le ((card_mono H.C hi).trans cr)).le
  have dv : 0<AssembledBit.D H.C := Nat.zero_lt_succ _
  obtain ⟨wfR,szR,remV,remB⟩ := remainder y H.regW dv r0 bR bV (rv.run rb H.co) (rb.mono ib)
  let last := run y H.M H.tailG
  have iend : H.M ≤ H.M+H.tailG.length := Nat.le_add_right _ _
  have cc := array.persist H.tailG
  have tz : last zz=0 := (run_lt y H.M H.tailG (zlo.trans_le ib)).trans ((run_lt x H.base H.co zlo).trans zval)
  have to' : last oo=1 := (run_lt y H.M H.tailG (olo.trans_le ib)).trans ((run_lt x H.base H.co olo).trans oval)
  have tr := (tv.run tb H.co).run (tb.mono ib) H.tailG
  obtain ⟨l,b,eq⟩ := replug (d:=dim H.C i) (W:=H.W) (e:=exponent C₀ n p i) _ (tagNat s.2.1) _ last (H.M+H.tailG.length) zz oo H.tagW H.refs H.P
    (zlo.trans_le (ib.trans iend)) (olo.trans_le (ib.trans iend)) tz to' tr remV
    (tb.mono (ib.trans iend)) remB cc
  have endEq : H.base+H.allG.length=H.M+H.tailG.length := by
    change H.base+(H.co++H.tailG).length=(H.base+H.co.length)+H.tailG.length
    rw [List.length_append,Nat.add_assoc]
  have eqrun : run x H.base H.allG=last := run_append ..
  have Cfl : last H.flag=y H.flag := run_lt y H.M H.tailG fl
  refine ⟨WF_append wf wfR,?_,endEq.symm ▸ fl.trans_le iend,?_,l,endEq.symm ▸ b,?_,⟨cc.fits,Nat.mod_lt _ r0⟩⟩
  · change (H.co++H.tailG).length≤_
    rw [List.length_append]; exact Nat.add_le_add sz szR
  · change (run x H.base H.allG H.flag=1 ↔ _)
    rw [eqrun,Cfl]; exact fv
  · change input (run x H.base H.allG) H.fullChild=_
    rw [eqrun]; exact eq

end ChildFrame
end
end LinearQuerySynthesis.RandomSubcubic.RecordRoot
