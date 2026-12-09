import LinearQuerySynthesis.RandomSubcubic.RecordDispatch
import LinearQuerySynthesis.RandomSubcubic.SelectArray

/-! Numbered gates combining the chosen word, the current-level record, and
the bounded child transition. Active means *this* matrix fitted and a winner
was found. Child validity has no influence on current-level word answers. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatchGates
open SLC WiredProduct WiredChain
structure Inputs where
  active : ℕ
  undo : ℕ
  record : ℕ
  childOK : ℕ
  winner : List ℕ
  payload : List ℕ
  child : List ℕ

structure Fits (n m K : ℕ) (P : Inputs) : Prop where
  active : P.active<n
  undo : P.undo<n
  record : P.record<n
  childOK : P.childOK<n
  winner : Below n P.winner
  payload : Below n P.payload
  child : Below n P.child
  winner_len : P.winner.length=K
  payload_len : P.payload.length=K
  child_len : P.child.length=m

def flags (n : ℕ) (P : Inputs) : List Gt :=
  [.and P.active P.undo,.and P.active P.record,.not P.undo,.not P.record,
   .and (n+2) (n+3),.and P.active (n+4),.and (n+5) P.childOK,.not (n+6),.const 0]
def CS (n : ℕ) (P : Inputs) : List SelectArray.Candidate := [⟨n,P.winner⟩,⟨n+1,P.payload⟩]
def plan (n K : ℕ) (P : Inputs) := SelectArray.select (n+9) (List.replicate K (n+8)) (CS n P)
def suffix (n K : ℕ) (P : Inputs) : Step :=
  ⟨flags n P++SelectArray.gates (plan n K P),n+7,(plan n K P).out,P.child⟩

private theorem fw {n m K : ℕ} {P : Inputs} (h : Fits n m K P) : WF n (flags n P) := by
  intro j hj
  change j<9 at hj
  have a := h.active; have u := h.undo; have r := h.record; have c := h.childOK
  interval_cases j <;> simp [flags,Gt.Reads] <;> omega

private theorem pre {n m K : ℕ} {P : Inputs} (h : Fits n m K P) (x : Mem) :
    let f := run x n (flags n P)
    (f n=1 ↔ x P.active=1 ∧ x P.undo=1) ∧
    (f (n+1)=1 ↔ x P.active=1 ∧ x P.record=1) ∧
    (f (n+7)≠1 ↔ x P.active=1 ∧ x P.undo≠1 ∧ x P.record≠1 ∧ x P.childOK=1) ∧
    f (n+8)=0 := by
  let f := run x n (flags n P)
  have H (j : ℕ) (hj : j<9) := run_spec x n (flags n P) (fw h) j hj
  have h0 := H 0 (by decide); have h1 := H 1 (by decide); have h2 := H 2 (by decide)
  have h3 := H 3 (by decide); have h4 := H 4 (by decide); have h5 := H 5 (by decide)
  have h6 := H 6 (by decide); have h7 := H 7 (by decide); have h8 := H 8 (by decide)
  change f n=f P.active*f P.undo at h0
  change f (n+1)=f P.active*f P.record at h1
  change f (n+2)=1+f P.undo at h2
  change f (n+3)=1+f P.record at h3
  change f (n+4)=f (n+2)*f (n+3) at h4
  change f (n+5)=f P.active*f (n+4) at h5
  change f (n+6)=f (n+5)*f P.childOK at h6
  change f (n+7)=1+f (n+6) at h7
  change f (n+8)=0 at h8
  have old {j : ℕ} (hj : j<n) : f j=x j := run_lt x n _ hj
  simp only [old h.active,old h.undo,old h.record,old h.childOK] at h0 h1 h2 h3 h5 h6
  dsimp only
  refine ⟨?_,?_,?_,h8⟩
  · change f n=1 ↔ _
    rw [h0]; rcases BF.zmod2_cases (x P.active) with a|a <;> simp [a]
  · change f (n+1)=1 ↔ _
    rw [h1]; rcases BF.zmod2_cases (x P.active) with a|a <;> simp [a]
  · change f (n+7)≠1 ↔ _
    rw [h7,h6,h5,h4,h3,h2]
    rcases BF.zmod2_cases (x P.active) with a|a <;>
      rcases BF.zmod2_cases (x P.undo) with u|u <;>
      rcases BF.zmod2_cases (x P.record) with r|r <;>
      rcases BF.zmod2_cases (x P.childOK) with c|c <;>
      simp only [a,u,r,c] <;> decide

private theorem selections {n m K : ℕ} {P : Inputs} (h : Fits n m K P) (x : Mem) :
    let f := run x n (flags n P)
    let cs := CS n P
    let p := plan n K P
    SelectArray.Correct (n+9) K 2 p ∧
    numW (run f (n+9) (SelectArray.gates p)) p.out =
      numW f (SelectArray.first f (List.replicate K (n+8)) cs) := by
  refine SelectArray.select_spec (base:=n+9) (width:=K) (run x n (flags n P)) (List.replicate K (n+8)) ?_ ?_ (CS n P) ?_
  · exact List.length_replicate ..
  · intro j hj
    have e := (List.mem_replicate.mp hj).2
    omega
  · intro c hc
    simp only [CS,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact ⟨by change n<n+9;omega,h.winner.mono (by omega),h.winner_len⟩
    · exact ⟨by change n+1<n+9;omega,h.payload.mono (by omega),h.payload_len⟩

theorem layout {n m K : ℕ} {P : Inputs} (h : Fits n m K P) :
    StepOK n m K (suffix n K P) ∧ (suffix n K P).code.length=9+6*K := by
  let p := plan n K P
  have d := (selections h (fun _ => 0)).1
  have sz := d.size; have hp := d.below
  rw [d.next] at hp
  have f : (flags n P).length=9 := rfl
  have full : (suffix n K P).code.length=9+6*K := by
    change ((flags n P)++SelectArray.gates p).length=_
    rw [List.length_append,f,sz]; omega
  refine ⟨⟨WF_append (fw h) d.wf,?_,?_,d.width_out,?_,h.child_len⟩,full⟩
  · change n+7<n+_; rw [full];omega
  · exact hp.mono (by rw [full,sz];omega)
  · exact h.child.mono (Nat.le_add_right ..)

private theorem map_bits {v w : Mem} {as bs : List ℕ}
    (l : as.length=bs.length) (e : numW v as=numW w bs) : as.map v=bs.map w := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at l
    | cons b bs =>
      have h := ZMod.val_lt (v a); have h' := ZMod.val_lt (w b)
      simp only [numW] at e
      exact List.cons_eq_cons.mpr ⟨ZMod.val_injective 2 (by omega),ih (by simpa using l) (by omega)⟩

theorem physical {n m K : ℕ} {P : Inputs} (h : Fits n m K P) (x : Mem) :
    let s := suffix n K P
    let v := run x n s.code
    (v s.flag≠1 ↔ x P.active=1 ∧ x P.undo≠1 ∧ x P.record≠1 ∧ x P.childOK=1) ∧
    s.answer.map v =
      (if x P.active=1 ∧ x P.undo=1 then P.winner.map x
       else if x P.active=1 ∧ x P.record=1 then P.payload.map x else List.replicate K 0) ∧
    input v s.child=input x P.child := by
  let p := plan n K P
  let f := run x n (flags n P)
  obtain ⟨hu,hr,hl,hz⟩ := pre h x
  obtain ⟨wf,ev⟩ := selections h x
  have old {j : ℕ} (hj : j<n) : f j=x j := run_lt _ _ _ hj
  have sel : p.out.map (run f (n+9) (SelectArray.gates p)) =
      (SelectArray.first f (List.replicate K (n+8)) (CS n P)).map f := by
    apply map_bits _ ev
    rw [wf.width_out]
    simp only [CS,SelectArray.first]
    split_ifs <;> simp [h.winner_len,h.payload_len]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · change run x n ((flags n P)++SelectArray.gates p) (n+7)≠1 ↔ _
    rw [run_append,run_lt _ _ _ (show n+7<n+(flags n P).length by change n+7<n+9;omega)]
    exact hl
  · change p.out.map (run x n ((flags n P)++SelectArray.gates p))=_
    rw [run_append,show (flags n P).length=9 from rfl,sel]
    change (if f n=1 then P.winner else if f (n+1)=1 then P.payload else List.replicate K (n+8)).map f = _
    rw [if_congr hu rfl rfl,if_congr hr rfl rfl]
    split_ifs
    · exact List.map_congr_left (fun j hj => old (h.winner j hj))
    · exact List.map_congr_left (fun j hj => old (h.payload j hj))
    · simp [hz,f]
  · funext j
    change input (run x n ((flags n P)++SelectArray.gates p)) P.child j = input x P.child j
    unfold input
    by_cases H : j<P.child.length
    · simp only [dite_eq_left H]; exact run_lt _ _ _ (h.child _ (List.getElem_mem ..))
    · simp only [dite_eq_right H]

end LinearQuerySynthesis.RandomSubcubic.RecordDispatchGates
