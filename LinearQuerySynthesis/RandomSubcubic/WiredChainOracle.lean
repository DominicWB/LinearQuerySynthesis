import LinearQuerySynthesis.RandomSubcubic.WiredChain

/-! Specialising the primitive bit-level chain to the actual addressed word
reader. Inputs need encode only the admissible finite-precision states
reached by this evaluator; the semantic contract for a child is used only
when the actual parent descends. The same stage circuits serve every tag. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredChainOracle
open OracleRecords WiredChain WiredProduct
variable {C : Config} [NeZero C.Q]

abbrev State (C : Config) (i : ℕ) := ArrayAt C i × Tag C × ℕ

def advance (b : Bank C) (E : Engine C) (i : ℕ) (x : State C (i+1)) :
    Code C ⊕ State C i :=
  (SinglePath.step b E i x.1 x.2.1 x.2.2).map id (fun yz => (yz.1,x.2.1,yz.2))

def leaf (b : Bank C) (E : Engine C) (x : State C 0) := readWord b E 0 x.1 x.2.1 x.2.2

theorem solve_word (b : Bank C) (E : Engine C) (i : ℕ) (x : State C i) :
    solve (advance b E) (leaf b E) i x = readWord b E i x.1 x.2.1 x.2.2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [SinglePath.step_spec,solve]
    unfold advance
    cases hs : SinglePath.step b E i x.1 x.2.1 x.2.2 with
    | inl y => rfl
    | inr z => exact ih (z.1,x.2.1,z.2)

/-- Per-level implementation requirements, valid on an invariant set of
representable states. The output is bitwise exact. No descendant or complete
history circuit appears in the contract. -/
def Local (b : Bank C) (E : Engine C) (i : ℕ) (n : ℕ → ℕ) (s : Step)
    (enc : ∀ i, State C i → Mem) (adm : ∀ i, State C i → Prop) : Prop :=
  ∀ x, adm (i+1) x →
    let a := SLC.run (enc (i+1) x) (n (i+1)) s.code
    match advance b E i x with
    | .inl u => a s.flag=1 ∧ s.answer.map a=List.ofFn u
    | .inr y => a s.flag≠1 ∧ input a s.child=enc i y ∧ adm i y

theorem readWord (b : Bank C) (E : Engine C) (n : ℕ → ℕ)
    (st : ℕ → Step) (t : Circuit) (enc : ∀ i, State C i → Mem) (adm : ∀ i, State C i → Prop)
    (ht : CircuitOK (n 0) (C.K₁+C.K₂) t)
    (hs : ∀ i, StepOK (n (i+1)) (n i) (C.K₁+C.K₂) (st i))
    (h₀ : ∀ x, adm 0 x → evaluate (n 0) t (enc 0 x) = List.ofFn (leaf b E x))
    (h₁ : ∀ i, Local b E i n (st i) enc adm) (i : ℕ) (x : State C i) (hx : adm i x) :
    evaluate (n i) (build n st t i) (enc i x) = List.ofFn (OracleRecords.readWord b E i x.1 x.2.1 x.2.2) := by
  rw [←solve_word b E i x]
  induction i with
  | zero => exact h₀ x hx
  | succ i ih =>
    rw [build,node_value (hs i) (build_layout n _ st t ht hs i).1,solve]
    have hh := h₁ i x hx
    cases e : advance b E i x with
    | inl u =>
      simp only [e] at hh
      exact (ite_eq_left hh.1).trans hh.2
    | inr y =>
      simp only [e] at hh
      rw [ite_eq_right hh.1,hh.2.1]
      exact ih y hh.2.2

/-- Only active stages need local contracts: never require representing
arbitrarily large rational arrays or proving anything beyond the root. -/
theorem finite (b : Bank C) (E : Engine C) (n : ℕ → ℕ) (st : ℕ → Step) (t : Circuit)
    (enc : ∀ i, State C i → Mem) (adm : ∀ i, State C i → Prop)
    (ht : CircuitOK (n 0) (C.K₁+C.K₂) t)
    (hs : ∀ i<C.J, StepOK (n (i+1)) (n i) (C.K₁+C.K₂) (st i))
    (h₀ : ∀ x, adm 0 x → evaluate (n 0) t (enc 0 x) = List.ofFn (leaf b E x))
    (h₁ : ∀ i<C.J, Local b E i n (st i) enc adm) :
    CircuitOK (n C.J) (C.K₁+C.K₂) (build n st t C.J) ∧
    (build n st t C.J).code.length=count n (C.K₁+C.K₂) st t C.J ∧
    ∀ x, adm C.J x → evaluate (n C.J) (build n st t C.J) (enc C.J x) =
      List.ofFn (OracleRecords.readWord b E C.J x.1 x.2.1 x.2.2) := by
  have step (j : ℕ) (hj : j≤C.J) :
      CircuitOK (n j) (C.K₁+C.K₂) (build n st t j) ∧
      (build n st t j).code.length=count n (C.K₁+C.K₂) st t j ∧
      ∀ x, adm j x → evaluate (n j) (build n st t j) (enc j x) =
        List.ofFn (solve (advance b E) (leaf b E) j x) := by
    induction j with
    | zero => exact ⟨ht,rfl,h₀⟩
    | succ j ih =>
      have hz : j<C.J := by omega
      obtain ⟨hC,hL,hV⟩ := ih hz.le
      obtain ⟨hC',hL'⟩ := node_layout (hs j hz) hC
      refine ⟨hC',hL'.trans (by rw [hL]; rfl),?_⟩
      intro x hx
      rw [build,node_value (hs j hz) hC,solve]
      have hh := h₁ j hz x hx
      cases e : advance b E j x with
      | inl u =>
        simp only [e] at hh
        exact (ite_eq_left hh.1).trans hh.2
      | inr y =>
        simp only [e] at hh
        rw [ite_eq_right hh.1,hh.2.1]
        exact hV y hh.2.2
  obtain ⟨hc,hl,hv⟩ := step C.J le_rfl
  exact ⟨hc,hl,fun x hx => (hv x hx).trans (congrArg List.ofFn (solve_word b E C.J x))⟩

end LinearQuerySynthesis.RandomSubcubic.WiredChainOracle
