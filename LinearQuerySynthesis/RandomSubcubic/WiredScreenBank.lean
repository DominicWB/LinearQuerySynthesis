import LinearQuerySynthesis.RandomSubcubic.WiredChoice

/-! Sequentially link actual candidate circuits to the first-passing selector.
Candidate circuits all read the same earlier source wires. Earlier flags and
full-precision outputs stay live. No candidate flag is an external input. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreenBank
open SLC WiredChoice OracleRecords
set_option maxHeartbeats 1000000

structure Piece where
  gs : List Gt
  flag : ℕ
  payload : List ℕ

def Piece.lane {C : Config} (T : Piece) (u : Code C) : Lane (C.K₁+C.K₂) :=
  ⟨u,T.flag,T.payload⟩

structure Batch (K : ℕ) where
  gs : List Gt
  lanes : List (Lane K)

variable {C : Config}
abbrev Builder (C : Config) := ℕ → Code C → Piece

def batch (f : Builder C) (base : ℕ) : List (Code C) → Batch (C.K₁+C.K₂)
  | [] => ⟨[],[]⟩
  | u :: tail =>
    let p := f base u
    let r := batch f (base+p.gs.length) tail
    ⟨p.gs ++ r.gs, p.lane u :: r.lanes⟩

abbrev Mem := ℕ → ZMod 2

structure Spec {i : ℕ} (b : Bank C) (X : ArrayAt C (i+1))
    (e W front : ℕ) (src : Mem) (f : Builder C) (B : Code C → ℕ) : Prop where
  candidate (base : ℕ) (hf : front≤base) (mem : Mem) (older : ∀ t<front, mem t=src t) (u : Code C) :
    let p := f base u
    let v := run mem base p.gs
    WF base p.gs ∧ p.gs.length ≤ B u ∧ fits (base+p.gs.length) (matrixWidth (dim C (i+1)) W) (p.lane u) ∧
      (v p.flag=1 ↔ passed b i (mixed b i X u)=true) ∧
      p.payload.map v=matrixBits e W (mixed b i X u)

structure Ready {i : ℕ} (b : Bank C) (X : ArrayAt C (i+1)) (e W base : ℕ) (mem : Mem)
    (r : Batch (C.K₁+C.K₂)) (B : Code C → ℕ) (us : List (Code C)) : Prop where
  wf : WF base r.gs
  size : r.gs.length ≤ (us.map B).sum
  words : r.lanes.map Lane.word=us
  layout : ∀ t∈r.lanes, fits (base+r.gs.length) (matrixWidth (dim C (i+1)) W) t
  test : ∀ t∈r.lanes, run mem base r.gs t.flag=1 ↔ passed b i (mixed b i X t.word)=true
  value : ∀ t∈r.lanes, t.payload.map (run mem base r.gs)=matrixBits e W (mixed b i X t.word)

theorem batch_ready {i e W front : ℕ} {b : Bank C} {X : ArrayAt C (i+1)} {src : Mem}
    {f : Builder C} {B : Code C → ℕ} (s : Spec b X e W front src f B) (us : List (Code C))
    (base : ℕ) (hf : front≤base) (mem : Mem) (older : ∀ t<front, mem t=src t) :
    Ready b X e W base mem (batch f base us) B us := by
  induction us generalizing base mem with
  | nil => exact ⟨(by intro j hj; simp [batch] at hj), by simp [batch], rfl, by simp [batch], by simp [batch], by simp [batch]⟩
  | cons u us ih =>
    let p := f base u
    let next := base+p.gs.length
    let v := run mem base p.gs
    let r := batch f next us
    have ⟨hw,hB,hl,ht,hv⟩ := s.candidate base hf mem older u
    have hf' : front≤next := hf.trans (Nat.le_add_right ..)
    have ok : Ready b X e W next v r B us :=
      ih next hf' v (fun t tlt => (run_lt _ _ _ (tlt.trans_le hf)).trans (older _ tlt))
    change Ready _ _ _ _ _ _ ⟨p.gs ++ r.gs,p.lane u :: r.lanes⟩ _ _
    refine ⟨WF_append hw ok.wf, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [List.length_append,List.map_cons,List.sum_cons] using Nat.add_le_add hB ok.size
    · simp only [List.map_cons,ok.words,Piece.lane]
    · intro t h
      change fits (base+(p.gs++r.gs).length) _ t
      rw [List.length_append,←Nat.add_assoc]
      rcases List.mem_cons.mp h with h'|h'
      · subst t
        exact ⟨Nat.lt_of_lt_of_le hl.1 (Nat.le_add_right ..),
          fun j hj => Nat.lt_of_lt_of_le (hl.2.1 j hj) (Nat.le_add_right ..), hl.2.2⟩
      · exact ok.layout t h'
    · intro t h
      change run mem base (p.gs++r.gs) t.flag=1 ↔ _
      rw [run_append]
      rcases List.mem_cons.mp h with h'|h'
      · subst t
        rw [run_lt _ _ _ hl.1]
        exact ht
      · exact ok.test t h'
    · intro t h
      change t.payload.map (run mem base (p.gs++r.gs))=_
      rw [run_append]
      rcases List.mem_cons.mp h with h'|h'
      · subst t
        exact (List.map_congr_left (fun j hj => run_lt _ _ _ (hl.2.1 j hj))).trans hv
      · exact ok.value t h'

structure Output where
  gs : List Gt
  pins : List ℕ

def choose (f : Builder C) (base m : ℕ) (us : List (Code C)) : Output :=
  let r := batch f base us
  let t := base+r.gs.length
  ⟨r.gs ++ gates t m r.lanes,(plan t m r.lanes).out⟩

theorem choose_spec {i e W base : ℕ} {b : Bank C} {X : ArrayAt C (i+1)}
    {f : Builder C} {B : Code C → ℕ} (mem : Mem) (s : Spec b X e W base mem f B)
    (us : List (Code C)) :
    let m := matrixWidth (dim C (i+1)) W
    let F := choose f base m us
    WF base F.gs ∧ Below (base+F.gs.length) F.pins ∧ F.pins.length=width (C.K₁+C.K₂) m ∧
      F.gs.length ≤ (us.map B).sum+2+3*width (C.K₁+C.K₂) m*us.length ∧
      F.pins.map (run mem base F.gs)=result e W (chooseList b i X us) := by
  let m := matrixWidth (dim C (i+1)) W
  let r := batch f base us
  let next := base+r.gs.length
  have ok : Ready b X e W base mem r B us := batch_ready s us base (by rfl) mem (fun _ _ => rfl)
  obtain ⟨hw,hs,hl,hb⟩ := structure_spec r.lanes ok.layout
  have hlen : r.lanes.length=us.length := by simpa using congrArg List.length ok.words
  have he := chooseList_value b X e W next (run mem base r.gs) r.lanes ok.layout ok.test ok.value
  rw [ok.words] at he
  change WF base (r.gs++gates next m r.lanes) ∧ Below (base+(r.gs++gates next m r.lanes).length) _ ∧
    _ ∧ (r.gs++gates next m r.lanes).length ≤ _ ∧ _
  rw [List.length_append,←Nat.add_assoc]
  refine ⟨WF_append ok.wf hw,hb,hl,?_,?_⟩
  · change r.gs.length+(gates (base+r.gs.length) m r.lanes).length ≤ _
    rw [hs,hlen]
    have := ok.size
    omega
  · simpa only [choose,run_append] using he

end LinearQuerySynthesis.RandomSubcubic.WiredScreenBank
