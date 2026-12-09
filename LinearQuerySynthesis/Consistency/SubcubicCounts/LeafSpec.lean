import LinearQuerySynthesis.Consistency.SubcubicCounts.LeafCore

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.LeafSpec` (`run_circuit`, `circuit_length`, `shape`, `leaf_spec`). -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalLeaf
open SLC Exec TermS WiredProduct WiredChain OracleRecords ComplexFeedbackInput RecordRoot
attribute [local instance 2000] Enum.instPi
attribute [local irreducible] tagP
set_option synthInstance.maxSize 8192

section
variable (C : Config) [NeZero C.Q] (es : ℕ → ℕ)

omit [NeZero C.Q] in
theorem run_circuit (x : WiredChainOracle.State C 0) :
    run (m₀ C es x) (base₀ C es) (circuit C es).code=run (m₈ C es x) (base₈ C es) (maskG C es) := by
  show run (m₀ C es x) (base₀ C es) (pre C es++((sel C es).code++((stack C es).code++maskG C es)))=_
  rw [run_append,pre_run,pre_len,run_append,run_append]
  rfl

omit [NeZero C.Q] in
theorem circuit_length : (circuit C es).code.length=(capG C es).length+(t1G C es).length+
    (t2G C es).length+(jG C es).length+(tG C es).length+(nG C es).length+(sel C es).code.length+
    (stack C es).code.length+(maskG C es).length := by
  show (pre C es++((sel C es).code++((stack C es).code++maskG C es))).length=_
  simp only [pre,List.length_append]
  omega

/-- Structure of the circuit, read off the canonical admissible state `demo`. -/
theorem shape (hp : 7≤C.prec) (hb : 1≤C.Bbits) :
    CircuitOK (base₀ C es) (C.K₁+C.K₂) (circuit C es) ∧ (stack C es).out.length=C.K₁+C.K₂ ∧
    Below (base₈ C es) (stack C es).out ∧ (circuit C es).code.length≤bound C es := by
  have hx := demo_adm C es
  have hf := demo_fits C
  obtain ⟨w1,f1,l1,_⟩ := stage₁ C es (demo C) hx
  obtain ⟨w2,l2,_,_⟩ := stage₂ C es (demo C) hx
  obtain ⟨w3,l3,_,_⟩ := stage₃ C es (demo C) hx
  obtain ⟨w4,l4,_,_,_⟩ := stage₄ C es (demo C) hx
  obtain ⟨w5,l5,_,_⟩ := stage₅ C es (demo C) hx
  obtain ⟨w6,l6,_,_⟩ := stage₆ C es (demo C) hx
  obtain ⟨sOK,sl,_⟩ := sel_facts C es (demo C) hx
  obtain ⟨kOK,kl,_⟩ := stack_spec C es hp hb (demo C) hx hf
  have f8 : flagP C es<base₈ C es := f1.trans_le ((b12 C es).trans ((b23 C es).trans ((b34 C es).trans
    ((b45 C es).trans ((b56 C es).trans ((b67 C es).trans (b78 C es)))))))
  obtain ⟨wm,lm,bm,_⟩ := RecordWordMask.physical (m₈ C es (demo C)) (base₈ C es) (flagP C es)
    (stack C es).out f8 kOK.live
  have wPre : WF (base₀ C es) (pre C es) :=
    WF_append w1 (WF_append w2 (WF_append w3 (WF_append w4 (WF_append w5 w6))))
  have wAll : WF (base₀ C es) (circuit C es).code := by
    refine WF_append wPre ?_
    rw [pre_len]
    exact WF_append sOK.wf (WF_append kOK.wf wm)
  have mL : (maskG C es).length=C.K₁+C.K₂ := lm.trans kOK.width
  have total : base₀ C es+(circuit C es).code.length=base₈ C es+(maskG C es).length := by
    rw [circuit_length]
    unfold base₈ base₇ base₆ base₅ base₄ base₃ base₂ base₁
    omega
  refine ⟨⟨wAll,?_,?_⟩,kOK.width,kOK.live,?_⟩
  · rw [total]
    exact bm
  · show (RecordWordMask.pins (base₈ C es) (stack C es).out.length).length=_
    rw [RecordWordMask.pins,List.length_map,List.length_range]
    exact kOK.width
  · have sl' : (sel C es).code.length=3*(2*C.d₀*(es 0+4))*(2^colBits C-1) := sl
    rw [circuit_length]
    dsimp only [bound]
    omega

/-- The level-0 terminal circuit computes the leaf word. -/
theorem leaf_spec (hp : 7≤C.prec) (hb : 1≤C.Bbits) (b : Bank C) (E : Engine C) :
    CircuitOK (RecordDispatchStage.width C es 0) (AssembledBit.K C) (circuit C es) ∧
    ∀ x,admissible C es 0 x →
      evaluate (RecordDispatchStage.width C es 0) (circuit C es) (state C es 0 x)=
        List.ofFn (WiredChainOracle.leaf b E x) := by
  obtain ⟨ok,oL,sB,_⟩ := shape C es hp hb
  refine ⟨ok,fun x hx => ?_⟩
  obtain ⟨_,f1,_,fv⟩ := stage₁ C es x hx
  have f8 : flagP C es<base₈ C es := f1.trans_le ((b12 C es).trans ((b23 C es).trans ((b34 C es).trans
    ((b45 C es).trans ((b56 C es).trans ((b67 C es).trans (b78 C es)))))))
  obtain ⟨_,_,_,mv⟩ := RecordWordMask.physical (m₈ C es x) (base₈ C es) (flagP C es)
    (stack C es).out f8 sB
  have e : evaluate (RecordDispatchStage.width C es 0) (circuit C es) (state C es 0 x)=
      (RecordWordMask.pins (base₈ C es) (stack C es).out.length).map
        (run (m₈ C es x) (base₈ C es) (RecordWordMask.gates (flagP C es) (stack C es).out)) := by
    show (circuit C es).out.map (run (m₀ C es x) (base₀ C es) (circuit C es).code)=_
    rw [run_circuit]
    rfl
  rw [e,mv,m₈_of₁ C es x f1,fv]
  unfold WiredChainOracle.leaf
  rw [←WiredTerminal.numeric_eq b E]
  by_cases h : fits x.1=true
  · simp only [h,↓reduceIte]
    exact (stack_spec C es hp hb x hx h).2.2
  · have h0 : fits x.1=false := Bool.eq_false_iff.mpr h
    simp only [↓reduceIte,WiredTerminal.numeric,h0,Bool.false_eq_true]
    rw [oL]
    exact (List.ofFn_const _ _).symm

end
end LinearQuerySynthesis.RandomSubcubic.RecordTerminalLeaf
