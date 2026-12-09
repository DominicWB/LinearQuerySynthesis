import LinearQuerySynthesis.RandomSubcubic.RecordDispatchLocal

/-! Decode the current record level and the undo tag directly from arbitrary
live pins holding an enumerated tag. The eight low tags are the low three
bits. A too-large constant never wraps to an accidental match. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatchTags
open SLC OracleRecords WiredProduct
/-- One equality test: the leaf checks the non-represented high bits; each
level tests one more actual wire and ANDs it with the result to its right. -/
def test (b : ℕ) : List ℕ → ℕ → List Gt
  | [],c => [.const (if c=0 then 1 else 0)]
  | j::js,c =>
    let a := test b js (c/2)
    let z := b+a.length
    a++[.not j,.and (z-1) (if c%2=1 then j else z)]

theorem length (b : ℕ) (ps : List ℕ) (c : ℕ) : (test b ps c).length=2*ps.length+1 := by
  induction ps generalizing c with
  | nil => simp [test]
  | cons j js ih => simp [test,ih];omega

theorem compare (src : Mem) (b : ℕ) (ps : List ℕ) (c : ℕ) (bd : Below b ps) :
    WF b (test b ps c) ∧
      run src b (test b ps c) (b+(test b ps c).length-1) = if numW src ps=c then 1 else 0 := by
  induction ps generalizing c with
  | nil =>
    refine ⟨?_,?_⟩
    · intro i hi
      have e : i=0 := by change i<1 at hi;omega
      subst i;trivial
    · simp [test,numW,run_cons_self,Gt.val,eq_comm]
  | cons j js ih =>
    let a := test b js (c/2)
    let z := b+a.length
    have jlt := bd j (.head _)
    have jz : j<z := jlt.trans_le (Nat.le_add_right ..)
    obtain ⟨wf,val⟩ := ih (c/2) (fun t ht => bd t (List.mem_cons_of_mem _ ht))
    have apos : 0<a.length := by rw [show a.length=2*js.length+1 from length ..];omega
    have zz : z-1<z := by dsimp [z];omega
    let f := run src b a
    let tail : List Gt := [.not j,.and (z-1) (if c%2=1 then j else z)]
    have tw : WF z tail := by
      intro i hi
      change i<2 at hi
      interval_cases i
      · exact jz
      · change z-1<z+1 ∧ (if c%2=1 then j else z)<z+1
        constructor <;> first | omega | split <;> omega
    have fall : test b (j::js) c=a++tail := rfl
    rw [fall]
    refine ⟨WF_append wf tw,?_⟩
    have hpos : b+(a++tail).length-1=z+1 := by
      rw [List.length_append,show tail.length=2 from rfl];dsimp [z];omega
    rw [hpos,run_append]
    let y := run f z tail
    change y (z+1)=_
    have Q := run_spec f z tail tw 1 (show 1<2 from by decide)
    change y (z+1)=y (z-1)*y (if c%2=1 then j else z) at Q
    have vj : y j=src j := (run_lt _ _ _ jz).trans (run_lt _ _ _ jlt)
    have vneg : y z=1+src j := (run_cons_self f z _ _).trans
      (congrArg (fun u => 1+u) (run_lt src b a jlt))
    have vz : y (z-1)=(if numW src js=c/2 then 1 else 0) := (run_lt _ _ _ zz).trans val
    rw [Q,vz]
    have small := ZMod.val_lt (src j)
    rcases BF.zmod2_cases (src j) with hj|hj <;> rcases Nat.mod_two_eq_zero_or_one c with h|h <;>
      simp only [h,zero_ne_one,ite_false,ite_true,vj,vneg,hj,numW,ZMod.val_zero,ZMod.val_one,
        zero_add,mul_zero,mul_one,add_zero] <;>
      split_ifs <;> first | rfl | omega

def record (C : Config) (i : ℕ) := (recordTag C (i+1) 0).1.val
def undo (C : Config) (i : ℕ) : ℕ := Enum.equiv (undoTag C (i+1))

def recG (C : Config) (i b : ℕ) (ps : List ℕ) := test b (ps.drop 3) (record C i)
def undoG (C : Config) (i b : ℕ) (ps : List ℕ) :=
  test (b+(recG C i b ps).length) ps (undo C i)
def gates (C : Config) (i b : ℕ) (ps : List ℕ) := recG C i b ps++undoG C i b ps
def recPin (C : Config) (i b : ℕ) (ps : List ℕ) := b+(recG C i b ps).length-1
def undoPin (C : Config) (i b : ℕ) (ps : List ℕ) := b+(gates C i b ps).length-1

theorem decode (C : Config) (i b : ℕ) (src : Mem) (t : Tag C) (ps : List ℕ)
    (live : Below b ps) (tag : numW src ps=(Enum.equiv t).val) :
    let gs := gates C i b ps
    let v := run src b gs
    WF b gs ∧ gs.length ≤ 4*ps.length+2 ∧
    recPin C i b ps<b+gs.length ∧ undoPin C i b ps<b+gs.length ∧
    (v (recPin C i b ps)=1 ↔ t=recordTag C (i+1) t.2) ∧
    (v (undoPin C i b ps)=1 ↔ t=undoTag C (i+1)) := by
  let g := recG C i b ps
  let z := b+g.length
  let f := run src b g
  let u := undoG C i b ps
  have bd : Below b (ps.drop 3) := fun j hj => live j (List.mem_of_mem_drop hj)
  obtain ⟨hw,hv⟩ := compare src b (ps.drop 3) (record C i) bd
  obtain ⟨kw,kv⟩ := compare f z ps (undo C i) (live.mono (Nat.le_add_right ..))
  have lg : g.length=2*(ps.drop 3).length+1 := length ..
  have lu : u.length=2*ps.length+1 := length ..
  have prev : recPin C i b ps<z := by change b+g.length-1<b+g.length;omega
  have rt : numW src (ps.drop 3)=t.1.val := by
    rw [numW_drop,tag]
    change (t.2.val+8*t.1.val)/8=t.1.val
    have lt := t.2.isLt
    omega
  have regEq : t.1.val=record C i ↔ t=recordTag C (i+1) t.2 := by
    constructor
    · intro h; exact Prod.ext (Fin.ext h) rfl
    · intro h; exact (show t.1.val=(recordTag C (i+1) t.2).1.val from congrArg (fun x : Tag C => x.1.val) h)
  have undoEq : numW f ps=undo C i ↔ t=undoTag C (i+1) := by
    rw [show numW f ps=numW src ps from numW_run _ _ live,tag]
    exact ⟨fun eq => Enum.equiv.injective (Fin.ext eq),fun eq => by subst t;rfl⟩
  have rv : run src b (g++u) (recPin C i b ps)=if t=recordTag C (i+1) t.2 then 1 else 0 := by
    rw [run_append,run_lt _ _ _ prev]
    change f (b+g.length-1)=_
    change f (b+g.length-1)=_ at hv
    rw [rt] at hv
    simpa only [if_congr regEq rfl rfl] using hv
  have uv : run src b (g++u) (undoPin C i b ps)=if t=undoTag C (i+1) then 1 else 0 := by
    rw [run_append]
    have pos : undoPin C i b ps=z+u.length-1 := by change b+(g++u).length-1=_;rw [List.length_append];dsimp [z];omega
    rw [pos]
    change run f z (test z ps (undo C i)) (z+(test z ps (undo C i)).length-1)=_
    simpa only [if_congr undoEq rfl rfl] using kv
  dsimp only
  have splitLen : (gates C i b ps).length=g.length+u.length := List.length_append
  refine ⟨WF_append hw kw,?_,?_,?_,?_,?_⟩
  · rw [splitLen,lg,lu,List.length_drop];omega
  · rw [splitLen];change b+g.length-1<b+(g.length+u.length);omega
  · rw [undoPin,splitLen];omega
  · change run src b (g++u) _=1 ↔ _
    rw [rv]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false zero_ne_one h
  · change run src b (g++u) _=1 ↔ _
    rw [uv]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false zero_ne_one h
end LinearQuerySynthesis.RandomSubcubic.RecordDispatchTags
