import LinearQuerySynthesis.RandomSubcubic.RecordDispatch

/-! The guarded step plugs into the same file writer and evaluator as the
original step: one child per level; all binary addresses, including failure. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatch
open SLC OracleRecords WiredChain WiredProduct AssembledBit ProductSerial
variable {C : Config} [NeZero C.Q] {k rank : ℕ}

/-- Instantiating the local payload writers remains a separate circuit task. -/
theorem file {sch : Bilinear.Scheme k rank} {hk : 1<k} (b : Bank C)
    (X : ArrayAt C C.J) (n : ℕ → ℕ) (st : ℕ → Step) (t : Circuit)
    (enc : ∀ i, WiredChainOracle.State C i → Mem) (adm : ∀ i, WiredChainOracle.State C i → Prop)
    (ps : List (RootPins.Pin (W C))) (len : ps.length=n C.J)
    (ht : CircuitOK (n 0) (K C) t) (hs : ∀ i<C.J, StepOK (n (i+1)) (n i) (K C) (st i)) :
    let E := engine b (ExactQArr.fastKernel sch hk)
    (∀ x, adm 0 x → evaluate (n 0) t (enc 0 x)=List.ofFn (WiredChainOracle.leaf b E x)) →
    (∀ i<C.J, Local b E i n (st i) enc adm) →
    (∀ q (hq : q<(Jt C+1)*8) r, r<R C →
      let x : WiredChainOracle.State C C.J := (X,Enum.equiv.symm ⟨q,hq⟩,r)
      adm C.J x ∧ RootPins.code ps q r = enc C.J x) →
    let gs := AssembledBit.emit C ps (build n st t C.J)
    let g := gs.length
    let w := EvaluateBit.width (K C+A C) g
    let bytes := ProductSerial.emit w gs
    WF (K C+A C) gs ∧ g≤count n (K C) st t C.J + ps.length + 7 + W C +132*(W C)^2 + 2*K C+2 ∧
    parse w g bytes.val=(gs,[]) ∧ bytes.val.length=g*(3+2*w) ∧ bytes.cost≤g*gateCharge w ∧
    ∀ a, let ans := EvaluateBit.evaluate w g bytes.val (PublishedBit.cells a)
         ans.val=fastBit sch hk b X a ∧ ans.cost≤(K C+A C+g+4)*Gen.cB w+g*(1024*(w+1)^3) := by
  intro E h₀ h₁ root
  let gs := AssembledBit.emit C ps (build n st t C.J)
  let g := gs.length
  let w := EvaluateBit.width (K C+A C) g
  obtain ⟨hw,hg,ha⟩ := AssembledBit.raw_of_word b sch hk X n st t enc adm ps len
    (finite b E n st t enc adm ht hs h₀ h₁ C.J le_rfl) root
  change WF (K C+A C) gs at hw
  have cap : K C+A C+g≤2^w :=
    (Nat.le_succ _).trans ((Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 (K C+A C+g+1)≤w by unfold w EvaluateBit.width; omega)))
  have hv : 2<2^w := (by decide : 2<2^3).trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold w EvaluateBit.width; omega))
  have every (a : Gt) (hm : a∈gs) : a.Reads (2^w) := by
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
    subst a
    have h := hw i hi
    change i<g at hi
    have lt : K C+A C+i<2^w := by omega
    generalize gs[i]=z at h ⊢
    cases z with
    | const _ => trivial
    | not _ => exact h.trans lt
    | and _ _ | xor _ _ => exact ⟨h.1.trans lt,h.2.trans lt⟩
  obtain ⟨sp,sz,sc⟩ := serialises _ _ hv every
  refine ⟨hw,hg,sp,sz,sc,?_⟩
  intro a
  let cells := PublishedBit.cells a
  have size : cells.size=K C+A C := by simp [cells,PublishedBit.cells]
  have load : WiredEvaluation.load cells=RawFields.memory a := by
    funext j
    by_cases h : j<K C+A C <;> simp [WiredEvaluation.load,cells,PublishedBit.cells,RawFields.memory,h]
  have H := EvaluateBit.correct_cost cells gs (size.symm ▸ hw)
  dsimp only at H
  rw [size,load] at H
  exact ⟨H.1.trans (ha a),H.2⟩

end LinearQuerySynthesis.RandomSubcubic.RecordDispatch
