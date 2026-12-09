import LinearQuerySynthesis.RandomSubcubic.RecordDispatchTags
import LinearQuerySynthesis.RandomSubcubic.RecordDispatchFile
import LinearQuerySynthesis.RandomSubcubic.RecordRootLink

/-! Guarded, tagged stages on the canonical root/child ports. Only the
numerical/payload prefix is supplied. Numbered-tag tests and control gates
are actually emitted here; their costs are additive. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatchStage
open SLC Exec OracleRecords WiredChain WiredProduct RecordDispatchGates WiredChainOracle
variable {C : Config} [NeZero C.Q]
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

def width (C : Config) (es : ℕ→ℕ) (j : ℕ) :=
  RecordRoot.cap (dim C j) (AssembledBit.W C) (es j)
def tagPins (C : Config) (es : ℕ→ℕ) (j : ℕ) :=
  RecordRoot.word (@RecordRoot.tag (dim C j) (AssembledBit.W C) (es j))

structure Body where
  code : List Gt
  active : ℕ
  childOK : ℕ
  winner : List ℕ
  payload : List ℕ
  child : List ℕ

namespace Body
variable (B : Body)
def base (C : Config) (es : ℕ→ℕ) (i : ℕ) := width C es (i+1)+B.code.length
def tests (C : Config) (es : ℕ→ℕ) (i : ℕ) :=
  RecordDispatchTags.gates C i (B.base C es i) (tagPins C es (i+1))
def port (C : Config) (es : ℕ→ℕ) (i : ℕ) : Inputs :=
  ⟨B.active,RecordDispatchTags.undoPin C i (B.base C es i) (tagPins C es (i+1)),
   RecordDispatchTags.recPin C i (B.base C es i) (tagPins C es (i+1)),B.childOK,B.winner,B.payload,B.child⟩
def step (C : Config) (es : ℕ→ℕ) (i : ℕ) := RecordDispatchLocal.composed
  (width C es (i+1)) (AssembledBit.K C) (B.code++B.tests C es i) (B.port C es i)

/-- Runtime payload and child pins, before the generated tag and control gates.
The current test can pass even if the prospective child's test fails. -/
structure Layout (C : Config) (es : ℕ→ℕ) (i : ℕ) (B : Body) : Prop where
  wf : WF (width C es (i+1)) B.code
  active : B.active<B.base C es i
  live : B.childOK<B.base C es i
  winner : Below (B.base C es i) B.winner
  payload : Below (B.base C es i) B.payload
  child : Below (B.base C es i) B.child
  nw : B.winner.length=AssembledBit.K C
  np : B.payload.length=AssembledBit.K C
  nc : B.child.length=width C es i

theorem decoded (es : ℕ→ℕ) (i : ℕ) (x : State C (i+1)) :
    let _ps := tagPins C es (i+1)
    let v := run (RecordRoot.state C es (i+1) x) (width C es (i+1)) B.code
    let sg := B.tests C es i
    let f := run v (B.base C es i) sg
    let p := B.port C es i
    WF (B.base C es i) sg ∧ sg.length≤4*(AssembledBit.W C)+2 ∧
      p.undo<B.base C es i+sg.length ∧ p.record<B.base C es i+sg.length ∧
      (f p.undo=1 ↔ x.2.1=undoTag C (i+1)) ∧ (f p.record=1 ↔ x.2.1=recordTag C (i+1) x.2.1.2) := by
  let q := RecordRoot.tagNat x.2.1
  let n := width C es (i+1)
  let ps := tagPins C es (i+1)
  let v := run (RecordRoot.state C es (i+1) x) n B.code
  have f := (RecordRoot.fields (W:=AssembledBit.W C) (e:=es (i+1)) x.1 q x.2.2).2.2.1
  have iv : Holds v ps (AssembledBit.W C) (q:ℤ) := f.1.run f.2 B.code
  have qa : q < (AssembledBit.Jt C+1)*8 := (Enum.equiv x.2.1).isLt
  have bd := qa.trans_le (AssembledBit.caps C).2.2.2.2
  have wp : AssembledBit.D C≤AssembledBit.W C := by unfold AssembledBit.W SignedDivision.width;omega
  have qb := bd.trans_le (Nat.pow_le_pow_right (by decide : 0<2) wp)
  have int := iv.2
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast qb)] at int
  have tag : numW v ps=(Enum.equiv x.2.1).val := by exact_mod_cast int
  obtain ⟨hw,hn,hr,hu,rv,uv⟩ := RecordDispatchTags.decode C i (B.base C es i) v x.2.1 ps
    (f.2.mono (Nat.le_add_right ..)) tag
  rw [iv.1] at hn
  exact ⟨hw,hn,hu,hr,uv,rv⟩

/-- Against an arbitrary representable canonical state, including ones from
bad tapes, no address or computed child-correctness theorem about the entire
word reader appears in the premises. -/
def Words (b : Bank C) (E : Engine C) (es : ℕ→ℕ) (i : ℕ) (B : Body) : Prop :=
  ∀ x (hx : RecordRoot.admissible C es (i+1) x),
    let v := run (RecordRoot.state C es (i+1) x) (width C es (i+1)) B.code
    let h := (Nat.div_lt_iff_lt_mul (AssembledBit.card_pos C i)).mpr hx.2
    let z : LocalRecordWords.Reg C i := Enum.equiv.symm ⟨x.2.2/card C i,h⟩
    letI : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
    (v B.active=1 ↔ (RecordDispatchLocal.picked E i x).isSome=true) ∧
    ∀ w A, RecordDispatchLocal.picked E i x=some (w,A) →
      (x.2.1=undoTag C (i+1) → B.winner.map v=List.ofFn w) ∧
      (x.2.1=recordTag C (i+1) x.2.1.2 → B.payload.map v=List.ofFn
        (LocalRecordWords.recWordC C (pre (C:=C) (i:=i) A) (b.perm i) x.2.1 z).val) ∧
      let y := E.next i A z.2.1.1.1
      (v B.childOK=1 ↔ fits y=true) ∧
      (fits y=true → input v B.child=RecordRoot.state C es i (y,x.2.1,x.2.2%card C i) ∧
          RecordRoot.admissible C es i (y,x.2.1,x.2.2%card C i))

theorem assembled (b : Bank C) (E : Engine C) (es : ℕ→ℕ) (i : ℕ)
    (layout : Layout C es i B) (payloads : Words b E es i B) :
    StepOK (width C es (i+1)) (width C es i) (AssembledBit.K C) (B.step C es i) ∧
    (B.step C es i).code.length≤B.code.length+4*(AssembledBit.W C)+2+(9+6*(AssembledBit.K C)) ∧
    RecordDispatch.Local b E i (width C es) (B.step C es i) (RecordRoot.state C es) (RecordRoot.admissible C es) := by
  let n := width C es (i+1)
  let a := B.base C es i
  let sg := B.tests C es i
  let p := B.port C es i
  let pre := B.code++sg
  have add : n+pre.length=a+sg.length := by
    dsimp [a,base,n,pre];simp [Nat.add_assoc]
  let demo : State C (i+1) := (QArr.ofMat 0,recordTag C (i+1) 0,0)
  obtain ⟨tw,ts,tu,tr,_,_⟩ := B.decoded es i demo
  have extb : a≤n+pre.length := by rw [add];omega
  have ps : Fits (n+pre.length) (width C es i) (AssembledBit.K C) p :=
    ⟨layout.active.trans_le extb,add.symm ▸ tu,add.symm ▸ tr,layout.live.trans_le extb,
     layout.winner.mono extb,layout.payload.mono extb,layout.child.mono extb,layout.nw,layout.np,layout.nc⟩
  obtain ⟨ok,sz⟩ := RecordDispatchLocal.layout pre (WF_append layout.wf tw) ps
  refine ⟨ok,?_,?_⟩
  · change (RecordDispatchLocal.composed n _ pre p).code.length≤_
    rw [sz,List.length_append];change sg.length≤4*(AssembledBit.W C)+2 at ts;omega
  refine RecordDispatchLocal.stage b E i (width C es) p pre _ _ ps
    (fun x hx => (Nat.div_lt_iff_lt_mul (AssembledBit.card_pos C i)).mpr hx.2) ?_
  intro x hx
  obtain ⟨_,_,_,_,undo,rec⟩ := B.decoded es i x
  obtain ⟨active,words⟩ := payloads x hx
  let v := run (RecordRoot.state C es (i+1) x) n B.code
  let f := run v a sg
  have old {j : ℕ} (hj : j<a) : f j=v j := run_lt _ _ _ hj
  have maps {ls : List ℕ} (hl : Below a ls) : ls.map f=ls.map v := List.map_congr_left (fun j hj => old (hl j hj))
  have childMap : input f B.child=input v B.child := by
    funext j
    unfold input
    by_cases hj : j<B.child.length
    · simp only [dite_eq_left hj]; exact old (layout.child _ (List.getElem_mem ..))
    · simp only [dite_eq_right hj]
  simp only [pre,run_append]
  refine ⟨by change f B.active=1 ↔ _;rw [old layout.active];exact active,undo,rec,?_⟩
  intro w A H
  obtain ⟨u,r,c,s⟩ := words w A H
  exact ⟨fun ht => (maps layout.winner).trans (u ht), fun ht => (maps layout.payload).trans (r ht),
    by change f B.childOK=1 ↔ _;rw [old layout.live];exact c,fun hy => ⟨childMap.trans (s hy).1,(s hy).2⟩⟩
end Body
end LinearQuerySynthesis.RandomSubcubic.RecordDispatchStage
