import LinearQuerySynthesis.RandomSubcubic.RecordDispatchGates

/-! Lift bitwise payload obligations to a whole local proof, for valid
registers on every tape. The record payload is required only when its tag
is selected, and the child ports only on a representable actual descent. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatchLocal
open SLC Exec OracleRecords WiredProduct WiredChain WiredChainOracle RecordDispatchGates
variable {C : Config} [NeZero C.Q]

def picked (E : Engine C) (i : ℕ) (x : State C (i+1)) :=
  if fits x.1 then E.select i x.1 else none

def routed (b : Bank C) (E : Engine C) (i : ℕ) (x : State C (i+1))
    (hr : x.2.2/card C i < Enum.card (LocalRecordWords.Reg C i)) : Code C ⊕ State C i :=
  haveI : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
  let z : LocalRecordWords.Reg C i := Enum.equiv.symm ⟨x.2.2/card C i,hr⟩
  match picked E i x with
  | none => .inl 0
  | some (w,A) =>
    if x.2.1=undoTag C (i+1) then .inl w
    else if x.2.1=recordTag C (i+1) x.2.1.2 then
      .inl (LocalRecordWords.recWordC C (pre (C:=C) (i:=i) A) (b.perm i) x.2.1 z).val
    else let y := E.next i A z.2.1.1.1
         if fits y then .inr (y,x.2.1,x.2.2%card C i) else .inl 0

theorem routed_eq (b : Bank C) (E : Engine C) (i : ℕ) (x : State C (i+1))
    (hr : x.2.2/card C i < Enum.card (LocalRecordWords.Reg C i)) :
    RecordDispatch.advanceC b E i x=routed b E i x hr := by
  rw [RecordDispatch.numeric]
  let _ : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
  by_cases hf : fits x.1=true
  · cases h : E.select i x.1 with
    | none => simp [LocalRecordWords.dispatch,routed,picked,hf,h,RecordDispatch.clip]
    | some pair =>
      obtain ⟨w,A⟩ := pair
      simp only [LocalRecordWords.dispatch,routed,picked,hf,ite_true,h,dite_eq_left hr]
      split
      · rfl
      · split <;> rfl
  · simp [LocalRecordWords.dispatch,routed,picked,hf,RecordDispatch.clip]

def composed (n K : ℕ) (prefixG : List Gt) (P : Inputs) : Step :=
  let s := suffix (n+prefixG.length) K P
  {s with code:=prefixG++s.code}

theorem layout {n m K : ℕ} {P : Inputs} (gs : List Gt) (h : WF n gs) (ps : Fits (n+gs.length) m K P) :
    StepOK n m K (composed n K gs P) ∧ (composed n K gs P).code.length=gs.length+(9+6*K) := by
  obtain ⟨ok,sz⟩ := RecordDispatchGates.layout ps
  have E : n+(composed n K gs P).code.length = (n+gs.length)+(suffix (n+gs.length) K P).code.length := by
    simp [composed,Nat.add_assoc]
  refine ⟨⟨WF_append h ok.wf,E.symm ▸ ok.flag,E.symm ▸ ok.answer,ok.width,E.symm ▸ ok.child,ok.next⟩,?_⟩
  simp [composed,sz]

/-- The local proof takes semantic claims about individual numerical ports,
not a copy of the local decision tree as a premise. Active is *current*
fit and selection, independent of the next array's fit. -/
theorem stage (b : Bank C) (E : Engine C) (i : ℕ) (n : ℕ → ℕ) (P : Inputs)
    (gs : List Gt) (enc : ∀ j, State C j → Mem) (adm : ∀ j, State C j → Prop)
    (ps : Fits (n (i+1)+gs.length) (n i) (AssembledBit.K C) P)
    (idx : ∀ x, adm (i+1) x → x.2.2/card C i < Enum.card (LocalRecordWords.Reg C i))
    (ports : ∀ x (hx : adm (i+1) x),
      let v := run (enc (i+1) x) (n (i+1)) gs
      let z : LocalRecordWords.Reg C i := Enum.equiv.symm ⟨x.2.2/card C i,idx x hx⟩
      letI : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
      (v P.active=1 ↔ (picked E i x).isSome=true) ∧
      (v P.undo=1 ↔ x.2.1=undoTag C (i+1)) ∧
      (v P.record=1 ↔ x.2.1=recordTag C (i+1) x.2.1.2) ∧
      ∀ w A, picked E i x=some (w,A) →
        (x.2.1=undoTag C (i+1) → P.winner.map v=List.ofFn w) ∧
        (x.2.1=recordTag C (i+1) x.2.1.2 → P.payload.map v=List.ofFn
          (LocalRecordWords.recWordC C (pre (C:=C) (i:=i) A) (b.perm i) x.2.1 z).val) ∧
        let y := E.next i A z.2.1.1.1
        (v P.childOK=1 ↔ fits y=true) ∧
        (fits y=true → input v P.child=enc i (y,x.2.1,x.2.2%card C i) ∧
            adm i (y,x.2.1,x.2.2%card C i))) :
    RecordDispatch.Local b E i n (composed (n (i+1)) (AssembledBit.K C) gs P) enc adm := by
  intro x hx
  let v := run (enc (i+1) x) (n (i+1)) gs
  let s := suffix (n (i+1)+gs.length) (AssembledBit.K C) P
  let v' := run v (n (i+1)+gs.length) s.code
  obtain ⟨hl,ha,hc⟩ := physical ps v
  change (v' s.flag≠1 ↔ _) at hl
  change s.answer.map v'=_ at ha
  change input v' s.child=input v P.child at hc
  obtain ⟨active,undo,rec,payload⟩ := ports x hx
  change (v P.active=1 ↔ _) at active
  change (v P.undo=1 ↔ _) at undo
  change (v P.record=1 ↔ _) at rec
  have on {u : ZMod 2} (h : ¬u≠1) : u=1 := not_not.mp h
  have stop (h : ¬(v P.active=1 ∧ v P.undo≠1 ∧ v P.record≠1 ∧ v P.childOK=1)) : v' s.flag=1 :=
    on (fun hh => h (hl.mp hh))
  have zer : List.ofFn (0:Code C)=List.replicate (AssembledBit.K C) 0 := List.ofFn_const _ _
  dsimp only
  change (match RecordDispatch.advanceC b E i x with
     | .inl u => run (enc (i+1) x) (n (i+1)) (gs++s.code) s.flag=1 ∧
         s.answer.map (run (enc (i+1) x) (n (i+1)) (gs++s.code))=List.ofFn u
     | .inr y => run (enc (i+1) x) (n (i+1)) (gs++s.code) s.flag≠1 ∧
         input (run (enc (i+1) x) (n (i+1)) (gs++s.code)) s.child=enc i y ∧ adm i y)
  rw [run_append,RecordDispatchLocal.routed_eq b E i x (idx x hx)]
  change (match routed b E i x _ with
    | .inl u => v' s.flag=1 ∧ s.answer.map v'=List.ofFn u
    | .inr y => v' s.flag≠1 ∧ input v' s.child=enc i y ∧ adm i y)
  unfold routed
  cases hp : picked E i x with
  | none =>
    have no : v P.active≠1 := by simp [hp] at active; exact active
    simp only
    exact ⟨stop (fun h => no h.1),by rw [ha,ite_eq_right (fun h => no h.1),ite_eq_right (fun h => no h.1),zer]⟩
  | some pair =>
    obtain ⟨w,A⟩ := pair
    have a : v P.active=1 := active.mpr (by simp [hp])
    obtain ⟨ansU,ansR,ok,child⟩ := payload w A hp
    by_cases hu : x.2.1=undoTag C (i+1)
    · have u := undo.mpr hu
      simp only [ite_eq_left hu]
      exact ⟨stop (fun h => h.2.1 u),by rw [ha,ite_eq_left ⟨a,u⟩];exact ansU hu⟩
    · have u : v P.undo≠1 := fun h => hu (undo.mp h)
      simp only [ite_eq_right hu]
      by_cases hr : x.2.1=recordTag C (i+1) x.2.1.2
      · have r := rec.mpr hr
        simp only [ite_eq_left hr]
        exact ⟨stop (fun h => h.2.2.1 r),by rw [ha,ite_eq_right (fun h => u h.2),ite_eq_left ⟨a,r⟩];exact ansR hr⟩
      · have r : v P.record≠1 := fun h => hr (rec.mp h)
        simp only [ite_eq_right hr]
        let z : LocalRecordWords.Reg C i := Enum.equiv.symm ⟨x.2.2/card C i,idx x hx⟩
        by_cases fit : fits (E.next i A z.2.1.1.1)=true
        · dsimp only [z] at fit
          rw [ite_eq_left fit]
          obtain ⟨hpins,ad⟩ := child fit
          exact ⟨hl.mpr ⟨a,u,r,ok.mpr fit⟩,hc.trans hpins,ad⟩
        · dsimp only [z] at fit
          rw [ite_eq_right fit]
          exact ⟨stop (fun h => fit (ok.mp h.2.2.2)),by rw [ha,ite_eq_right (fun h => u h.2),
            ite_eq_right (fun h => r h.2),zer]⟩

end LinearQuerySynthesis.RandomSubcubic.RecordDispatchLocal
