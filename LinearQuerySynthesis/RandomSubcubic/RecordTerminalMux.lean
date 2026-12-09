import LinearQuerySynthesis.RandomSubcubic.RecordTerminalTable
import LinearQuerySynthesis.RandomSubcubic.SelectArray
import LinearQuerySynthesis.RandomSubcubic.WiredTerminalPhase
import LinearQuerySynthesis.RandomSubcubic.WiredPhasePins

/-! Terminal record publication. Read the selected data even on a failed
tape, and return zero only for a rejected first word or an inactive tag. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalMux
open SLC WiredProduct WiredChain RecordTerminalTable Exec TermS WiredTerminal ComplexWireChain
set_option maxHeartbeats 1300000

def write (base w z f g : ℕ) (I J : List ℕ) (firstRows secondRows : ℕ → List ℕ) : Circuit :=
  let l := emit base firstRows I
  let n := base+l.code.length
  let r := emit n secondRows J
  let m := n+r.code.length
  let p := SelectArray.select m (List.replicate w z) [⟨f,l.out⟩,⟨g,r.out⟩]
  ⟨l.code++(r.code++SelectArray.gates p),p.out⟩

theorem write_spec (base w z f g : ℕ) (I J : List ℕ) (firstRows secondRows : ℕ → List ℕ) (x : Mem)
    (hz : z<base) (zv : x z=0) (hf : f<base) (hg : g<base) (bi : Below base I) (bj : Below base J)
    (hr : ∀ i<2^I.length,Below base (firstRows i) ∧ (firstRows i).length=w)
    (hs : ∀ i<2^J.length,Below base (secondRows i) ∧ (secondRows i).length=w) :
    let c := write base w z f g I J firstRows secondRows
    CircuitOK base w c ∧ c.code.length=3*w*(2^I.length-1)+3*w*(2^J.length-1)+6*w ∧
      evaluate base c x = if x f=1 then bits x (firstRows (numW x I))
        else if x g=1 then bits x (secondRows (numW x J)) else List.replicate w 0 := by
  let l := emit base firstRows I
  let n := base+l.code.length
  let y := run x base l.code
  let r := emit n secondRows J
  let m := n+r.code.length
  let v := run y n r.code
  let rows : List SelectArray.Candidate := [⟨f,l.out⟩,⟨g,r.out⟩]
  let fb := List.replicate w z
  let p := SelectArray.select m fb rows
  obtain ⟨hL,sL,vl⟩ := circuit x I base w firstRows bi hr
  have bn : base≤n := Nat.le_add_right .. 
  have nm : n≤m := Nat.le_add_right ..
  obtain ⟨hR,sR,vr⟩ := circuit y J n w secondRows (bj.mono bn)
    (fun j h => ⟨(hs j h).1.mono bn,(hs j h).2⟩)
  have hm : base≤m := bn.trans nm
  have hfb : Below m fb := fun _ h => (List.mem_replicate.mp h).2 ▸ hz.trans_le hm
  have hrows (item) (h:item∈rows) : SelectArray.Fits m w item := by
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨hf.trans_le hm,hL.live.mono nm,hL.width⟩
    rcases List.mem_singleton.mp h with rfl
    exact ⟨hg.trans_le hm,hR.live,hR.width⟩
  obtain ⟨S,vs⟩ := SelectArray.select_spec v fb (List.length_replicate ..) hfb rows hrows
  change SelectArray.Correct m w 2 p at S
  have body : (l.code++(r.code++SelectArray.gates p)).length=l.code.length+r.code.length+6*w := by
    rw [List.length_append,List.length_append,S.size];ring
  have kept (q : ℕ) (hq:q<base) : v q=x q :=
    (run_lt _ _ _ (hq.trans_le bn)).trans (run_lt _ _ _ hq)
  have vf : v f=x f := kept _ hf
  have vg : v g=x g := kept _ hg
  have vz : v z=0 := (kept _ hz).trans zv
  have Vl : bits v l.out=bits x (firstRows (numW x I)) := (preserved r.code hL.live).trans vl
  have Vj : numW y J=numW x J := numW_run _ _ bj
  have Vr : bits v r.out=bits x (secondRows (numW x J)) := by
    change evaluate n r y=_
    rw [vr,Vj];exact preserved l.code (hs _ (numW_lt x J)).1
  refine ⟨⟨WF_append hL.wf (WF_append hR.wf S.wf),?_,S.width_out⟩,body.trans ?_,?_⟩
  · intro i hi
    have bound := S.below i hi
    rw [S.next] at bound
    change i<base+(l.code++(r.code++SelectArray.gates p)).length
    simp only [List.length_append]; dsimp only [m,n] at bound;omega
  · change l.code.length=_ at sL;change r.code.length=_ at sR
    rw [sL,sR]
  · change bits (run x base (l.code++(r.code++SelectArray.gates p))) p.out=_
    rw [run_append,run_append]
    change numW (run v m (SelectArray.gates p)) p.out=numW v (SelectArray.first v fb rows) at vs
    simp only [rows,SelectArray.first,vf,vg] at vs
    by_cases a:x f=1
    · rw [ite_eq_left a] at vs ⊢;exact (same (S.width_out.trans hL.width.symm) vs).trans Vl
    · rw [ite_eq_right a] at vs ⊢
      by_cases b:x g=1
      · rw [ite_eq_left b] at vs ⊢;exact (same (S.width_out.trans hR.width.symm) vs).trans Vr
      · rw [ite_eq_right b] at vs ⊢
        exact (same (S.width_out.trans (List.length_replicate ..).symm) vs).trans (by simp [bits,vz])

/-- The padded bit pattern has the same failure-label convention as the
manuscript, including odd patterns within the apparent label range. -/
theorem label_second (d N : ℕ) :
    label (d:=d) (RecordTerminalIndex.sel (d:=d) N)=
      (if h:N<2*d ∧ N%2=0 then .inl ⟨N/2,by omega⟩ else .inr ()) := by
  by_cases h:N<2*d ∧ N%2=0
  · have h':N/2<d := by omega
    simp [RecordTerminalIndex.sel,h,label,h']
  · simp [RecordTerminalIndex.sel,h,label]

/-- Exact publication as a list of individual output bits, with both first
and second operations on the same table of live record digits. Row layout,
rather than an unevaluated callback for the whole answer, is the premise. -/
theorem terminal {d K₁ K₂ Q B : ℕ} (ms : Fin d → ℚ) (ph : Fin d → ℕ)
    (offset N base z f g : ℕ) (I J : List ℕ) (r s : ℕ → List ℕ) (x : Mem)
    (hz : z<base) (zv : x z=0) (hf : f<base) (hg : g<base) (bi : Below base I) (bj : Below base J)
    (hr : ∀ i<2^I.length,Below base (r i) ∧ (r i).length=K₁+K₂)
    (hs : ∀ i<2^J.length,Below base (s i) ∧ (s i).length=K₁+K₂)
    (ix : numW x I=pick d offset (cumF Q ms)) (jx : numW x J=RecordTerminalIndex.sel (d:=d) N)
    (rv : ∀ i≤d, let a := label (d:=d) i
      bits x (r i)=List.ofFn (Fin.append (natBits K₁ (codeOf a)) (natBits K₂ (digits Q B ms ph a))))
    (sv : ∀ i≤d, let a := label (d:=d) i
      bits x (s i)=List.ofFn (Fin.append (0:Fin K₁→ZMod 2) (natBits K₂ (digits Q B ms ph a))))
    (tag : ℕ) (fok : x f=1 ↔ tag=1 ∧ cumF Q ms d≤Q) (gok : x g=1 ↔ tag=2) :
    let c := write base (K₁+K₂) z f g I J r s
    CircuitOK base (K₁+K₂) c ∧ c.code.length=3*(K₁+K₂)*(2^I.length-1)+3*(K₁+K₂)*(2^J.length-1)+6*(K₁+K₂) ∧
      evaluate base c x=List.ofFn (if tag=1 then first K₁ K₂ Q B ms ph offset
        else if tag=2 then second K₁ K₂ Q B ms ph N else 0) := by
  obtain ⟨hc,hn,h⟩ := write_spec base (K₁+K₂) z f g I J r s x hz zv hf hg bi bj hr hs
  refine ⟨hc,hn,?_⟩
  rw [h,ix,jx,rv (pick d offset (cumF Q ms)) (Nat.findGreatest_le _),sv (RecordTerminalIndex.sel (d:=d) N) (by unfold RecordTerminalIndex.sel;split <;> omega),label_second]
  simp only [fok,gok]
  by_cases one : tag=1
  · have two : tag≠2 := by omega
    by_cases fit : cumF Q ms d≤Q
    · simp [one,fit,WiredTerminal.first]
    · simp [one,fit,WiredTerminal.first];exact (List.ofFn_const _ _).symm
  · by_cases two : tag=2
    · simp [two,WiredTerminal.second]
    · simp [one,two];exact (List.ofFn_const _ _).symm

end LinearQuerySynthesis.RandomSubcubic.RecordTerminalMux
