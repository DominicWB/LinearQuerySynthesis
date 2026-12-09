import LinearQuerySynthesis.RandomSubcubic.LocalRecordWords
import LinearQuerySynthesis.RandomSubcubic.PublishedBit

/-! A bounded child state cannot directly store an overflowing numerical child.
Return the zero *answer* on that descent instead of treating the reset zero
matrix as an ordinary valid child. Current-level records and undo words are
preserved before this check. The change is exact even on a failing tape. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatch
open SLC OracleRecords WiredChain WiredChainOracle WiredProduct
variable {C : Config} [NeZero C.Q]

def clip {i : ℕ} : Code C ⊕ State C i → Code C ⊕ State C i
  | .inl u => .inl u
  | .inr y => if fits y.1 then .inr y else .inl 0

def advanceC (b : Bank C) (E : Engine C) (i : ℕ) (x : State C (i+1)) :=
  clip (advance b E i x)

theorem numeric (b : Bank C) (E : Engine C) (i : ℕ) (x : State C (i+1)) :
    advanceC b E i x = clip (LocalRecordWords.dispatch C b E i x.1 x.2.1 x.2.2) := by
  rw [advanceC,LocalRecordWords.advance_eq]

theorem overflow (b : Bank C) (E : Engine C) (i : ℕ) (x : State C i) (h : fits x.1=false) :
    OracleRecords.readWord b E i x.1 x.2.1 x.2.2=0 := by cases i <;> simp [OracleRecords.readWord,h]

theorem read_step (b : Bank C) (E : Engine C) (i : ℕ) (x : State C (i+1)) :
    OracleRecords.readWord b E (i+1) x.1 x.2.1 x.2.2 =
      (advanceC b E i x).elim id (fun y => OracleRecords.readWord b E i y.1 y.2.1 y.2.2) := by
  have H := SinglePath.step_spec b E i x.1 x.2.1 x.2.2
  rw [H,advanceC,advance]
  cases e : SinglePath.step b E i x.1 x.2.1 x.2.2 with
  | inl u => rfl
  | inr y =>
    cases h : fits y.1 with
    | true => simp [clip,h]
    | false =>
      simpa only [Sum.map_inr,clip,h,Bool.false_eq_true,ite_false,Sum.elim_inr,Sum.elim_inl,id_eq]
        using (overflow b E i (y.1,x.2.1,y.2) h)

theorem total (b : Bank C) (E : Engine C) (i : ℕ) (x : State C i) :
    solve (advanceC b E) (leaf b E) i x=OracleRecords.readWord b E i x.1 x.2.1 x.2.2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [solve,read_step]
    cases advanceC b E i x with
    | inl u => rfl
    | inr y => exact ih y

/-- The next stage only ever has to encode a child within the word cap. -/
theorem descent {b : Bank C} {E : Engine C} {i : ℕ} {x : State C (i+1)} {y : State C i}
    (h : advanceC b E i x=.inr y) : fits y.1=true ∧ y.2.1=x.2.1 ∧ y.2.2<card C i := by
  rw [numeric] at h
  let _ : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
  unfold LocalRecordWords.dispatch at h
  split at h
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · split at h
          · contradiction
          · simp only [clip] at h
            split at h
            · cases h; exact ⟨by assumption,rfl,Nat.mod_lt _ (AssembledBit.card_pos C i)⟩
            · contradiction
        · contradiction
  · contradiction

/-- The contract used by physical saturated circuits. It requires exact ports
only on a valid descent, not an encoding of the out-of-range matrix. -/
def Local (b : Bank C) (E : Engine C) (i : ℕ) (n : ℕ → ℕ) (s : Step)
    (enc : ∀ j, State C j → Mem) (adm : ∀ j, State C j → Prop) : Prop :=
  ∀ x, adm (i+1) x →
    let a := run (enc (i+1) x) (n (i+1)) s.code
    match advanceC b E i x with
    | .inl u => a s.flag=1 ∧ s.answer.map a=List.ofFn u
    | .inr y => a s.flag≠1 ∧ input a s.child=enc i y ∧ adm i y

theorem finite (b : Bank C) (E : Engine C) (n : ℕ → ℕ) (st : ℕ → Step) (t : Circuit)
    (enc : ∀ i, State C i → Mem) (adm : ∀ i, State C i → Prop)
    (ht : CircuitOK (n 0) (AssembledBit.K C) t)
    (hs : ∀ i<C.J, StepOK (n (i+1)) (n i) (AssembledBit.K C) (st i))
    (h₀ : ∀ x, adm 0 x → evaluate (n 0) t (enc 0 x)=List.ofFn (leaf b E x))
    (h₁ : ∀ i<C.J, Local b E i n (st i) enc adm)
    (j : ℕ) (hj : j≤C.J) :
    CircuitOK (n j) (AssembledBit.K C) (build n st t j) ∧
    (build n st t j).code.length=count n (AssembledBit.K C) st t j ∧
    ∀ x, adm j x → evaluate (n j) (build n st t j) (enc j x) =
      List.ofFn (OracleRecords.readWord b E j x.1 x.2.1 x.2.2) := by
  induction j with
  | zero => exact ⟨ht,rfl,h₀⟩
  | succ j ih =>
    have hz : j<C.J := by omega
    obtain ⟨hc,hl,hv⟩ := ih hz.le
    obtain ⟨hc',hl'⟩ := node_layout (hs j hz) hc
    refine ⟨hc',hl'.trans (by rw [hl];rfl),?_⟩
    intro x hx
    rw [read_step,build,node_value (hs j hz) hc]
    have h := h₁ j hz x hx
    cases e : advanceC b E j x with
    | inl u => simp only [e] at h; exact (ite_eq_left h.1).trans h.2
    | inr y =>
      simp only [e] at h
      rw [ite_eq_right h.1,h.2.1]
      exact hv y h.2.2

end LinearQuerySynthesis.RandomSubcubic.RecordDispatch
