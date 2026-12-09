import LinearQuerySynthesis.RandomSubcubic.RecordTerminalBatch

/-! Share a single array of modular payloads between the two terminal
lookups. Only the label prefix differs, and those prefix wires are aliases
of two existing constants. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalWriter
open SLC Exec TermS WiredProduct WiredTerminal RecordTerminalBatch RecordTerminalTable WiredChain
set_option maxHeartbeats 1300000

def labelPins (d K z o i : ℕ) : List ℕ :=
  List.ofFn (fun k : Fin K => if (natBits K (codeOf (label (d:=d) i))) k = 1 then o else z)
theorem label_spec {d K z o base : ℕ} (x : Mem) (i : ℕ) (hb:z<base) (hc:o<base) (h0:x z=0) (h1:x o=1) :
    Below base (labelPins d K z o i) ∧ bits x (labelPins d K z o i)=List.ofFn (natBits K (codeOf (label (d:=d) i))) := by
  refine ⟨?_,?_⟩
  · intro j hj;obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hj;split <;> assumption
  · simp only [labelPins,bits,List.map_ofFn]
    apply congrArg List.ofFn;funext k
    change x (if (natBits K (codeOf (label (d:=d) i))) k=1 then o else z)=(natBits K (codeOf (label (d:=d) i))) k
    generalize (natBits K (codeOf (label (d:=d) i))) k=t
    fin_cases t <;> first | exact h0 | exact h1

def row (first : Bool) (a d Q B K₁ K₂ base z o k : ℕ) :=
  let j:=min k d
  let ps := (loc a Q B (base+j*cost a Q B)).take K₂
  (if first then labelPins d K₁ z o j else List.replicate K₁ z) ++ ps

def circuit (a d Q B K₁ K₂ base z o f g : ℕ) (I J : List ℕ) (P : ℕ → ℕ → List ℕ) : Circuit :=
  let G := layer a Q B base P (d+1)
  let rs := RecordTerminalMux.write (base+G.length) (K₁+K₂) z f g I J
    (row true a d Q B K₁ K₂ base z o) (row false a d Q B K₁ K₂ base z o)
  ⟨G++rs.code,rs.out⟩

theorem word {a d Q B K₁ K₂ base z o f g offset N tag : ℕ}
    (x : Mem) (ms : Fin d → ℚ) (ph : Fin d → ℕ) (P : ℕ → ℕ → List ℕ) (I J : List ℕ)
    (ha:0<a) (hq:Q+1≤2^a) (hB:0<B) (hb:B≤2^a) (hw:K₂≤RecordTerminalPayload.width a)
    (hv : ∀ k≤d,∀ j<3,fields Q ms ph k j≤2^a)
    (H : ∀ k≤d,∀ j<3,Holds x (P k j) (RecordTerminalPayload.width a) (fields Q ms ph k j:ℤ) ∧ Below base (P k j))
    (hz:z<base) (ho:o<base) (h0:x z=0) (h1:x o=1) (hf:f<base) (hg:g<base)
    (bi : Below base I) (bj : Below base J) (ix : numW x I=pick d offset (cumF Q ms))
    (jx : numW x J=RecordTerminalIndex.sel (d:=d) N)
    (fok : x f=1 ↔ tag=1 ∧ cumF Q ms d≤Q) (gok : x g=1 ↔ tag=2) :
    let c := circuit a d Q B K₁ K₂ base z o f g I J P
    CircuitOK base (K₁+K₂) c ∧ c.code.length=(d+1)*cost a Q B+
      (3*(K₁+K₂)*(2^I.length-1)+3*(K₁+K₂)*(2^J.length-1)+6*(K₁+K₂)) ∧
    evaluate base c x=List.ofFn (if tag=1 then first K₁ K₂ Q B ms ph offset
        else if tag=2 then second K₁ K₂ Q B ms ph N else 0) := by
  let G := layer a Q B base P (d+1)
  let top := base+G.length
  let y := run x base G
  let R := row true a d Q B K₁ K₂ base z o
  let S := row false a d Q B K₁ K₂ base z o
  let C := RecordTerminalMux.write top (K₁+K₂) z f g I J R S
  have topb : base≤top := Nat.le_add_right ..
  obtain ⟨wf,cnt,vals⟩ := records x ms ph P ha hq hB hb hv H
  have yy0 : y z=0 := (run_lt _ _ _ hz).trans h0
  have yy1 : y o=1 := (run_lt _ _ _ ho).trans h1
  have data (i : ℕ) (first : Bool) :
      let j:=min i d
      let ws:=row first a d Q B K₁ K₂ base z o i
      let a':=label (d:=d) j
      Below top ws ∧ ws.length=K₁+K₂ ∧ bits y ws=List.ofFn
        (Fin.append (if first then natBits K₁ (codeOf a') else 0) (natBits K₂ (digits Q B ms ph a'))) := by
    let j:=min i d
    obtain ⟨hp,bp⟩ := vals j (Nat.min_le_right ..)
    obtain ⟨bl,vl⟩ := label_spec (d:=d) (K:=K₁) y j (hz.trans_le topb) (ho.trans_le topb) yy0 yy1
    let ps := (loc a Q B (base+j*cost a Q B)).take K₂
    have pl : ps.length=K₂ := by simp [ps,List.length_take,hp.1,Nat.min_eq_left hw]
    have bv : Below top ps := fun k h => bp k (List.mem_of_mem_take h)
    have pp := RecordWordPerm.code_bits y hp hw
    let lab := if first then labelPins d K₁ z o j else List.replicate K₁ z
    have label_l : Below top lab ∧ lab.length=K₁ ∧ bits y lab=List.ofFn
      (if first then natBits K₁ (codeOf (label (d:=d) j)) else 0) := by
      cases first with
      | true => exact ⟨bl,List.length_ofFn,vl⟩
      | false =>
        refine ⟨fun k h => (List.mem_replicate.mp h).2 ▸ hz.trans_le topb,List.length_replicate,?_⟩
        simp only [lab,Bool.false_eq_true,ite_false,bits,List.map_replicate,yy0]
        exact (List.ofFn_const _ _).symm
    change Below top (lab++ps) ∧ (lab++ps).length=_ ∧ bits y (lab++ps)=_
    refine ⟨fun k h => (List.mem_append.mp h).elim (label_l.1 k) (bv k),by simp [label_l.2.1,pl],?_⟩
    rw [List.ofFn_fin_append,show bits y (lab++ps)=bits y lab++bits y ps from List.map_append ..,
      label_l.2.2,show bits y ps=List.ofFn (natBits K₂ (digits Q B ms ph (label (d:=d) j))) from pp]
  obtain ⟨ss,sn,sv⟩ := RecordTerminalMux.terminal (B:=B) ms ph offset N top z f g I J R S y
    (hz.trans_le topb) yy0 (hf.trans_le topb) (hg.trans_le topb) (bi.mono topb) (bj.mono topb)
    (fun i _ => ⟨(data i true).1,(data i true).2.1⟩) (fun i _=>⟨(data i false).1,(data i false).2.1⟩)
    ((numW_run _ _ bi).trans ix) ((numW_run _ _ bj).trans jx)
    (fun i hi => by simpa only [decide_true,ite_true,Nat.min_eq_left hi] using (data i true).2.2)
    (fun i hi => by simpa only [Bool.false_eq_true,ite_false,Nat.min_eq_left hi] using (data i false).2.2)
    tag (by rw [show y f=x f from run_lt _ _ _ hf];exact fok)
    (by rw [show y g=x g from run_lt _ _ _ hg];exact gok)
  refine ⟨⟨WF_append wf ss.wf,?_,ss.width⟩,?_,?_⟩
  · change Below (base+(G++C.code).length) C.out
    rw [List.length_append,←Nat.add_assoc];exact ss.live
  · change (G++C.code).length=_
    rw [List.length_append,show G.length=_ from cnt,show C.code.length=_ from sn]
  · change C.out.map (run x base (G++C.code))=_
    rw [run_append];exact sv

end LinearQuerySynthesis.RandomSubcubic.RecordTerminalWriter
