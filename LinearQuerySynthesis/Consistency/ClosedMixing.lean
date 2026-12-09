import LinearQuerySynthesis.RandomSubcubic

/-!
# Theorem J.1: the quantum endpoints of the randomised appendix with the walk constant fixed once

* `RandomSubcubic.ClosedMixing.probability`, `oracle`, `strassen`, `quantum_and_product`: the endpoints
  `JointOutputSchedule.probability`, `DenseInputGuarantee.oracle`, `RecursiveSchedule.strassen` and
  `SameFormula.quantum_and_product` in the form `(∃ C₀, Nonempty (Mixing C₀)) → ∃ C₀, ∀ n p r, …`, as
  Theorem J.1 uses one fixed walk-length constant. The hypothesis `Mixing` is unchanged.
* This module imports the randomised root `LinearQuerySynthesis.RandomSubcubic`.
-/

/-! Closed forms of the main quantum endpoints of the randomised appendix.

`ScheduledBank.Mixing C₀` is a `Type` (a family of `WalkInput` structures that
carry a measure), so the existential premise is `∃ C₀, Nonempty (Mixing C₀)`.
The constant `C₀` is fixed once, before `n`, `p`, `r`, the target and the
input; every schedule, register bound and seed length below is the one for
that `C₀`. The old theorems (`JointOutputSchedule.probability`,
`DenseInputGuarantee.oracle`, `RecursiveSchedule.strassen`,
`SameFormula.quantum_and_product`) are unchanged; these are corollaries. -/
namespace LinearQuerySynthesis.RandomSubcubic.ClosedMixing
noncomputable section
open Matrix Exec OracleRecords RecordHistory RecursiveSchedule RecursiveCircuit JointOutputSchedule
open scoped Matrix Matrix.Norms.L2Operator

/-- The published mixing estimate, as one closed proposition: some natural
constant works for the public eleven-slot walk at every admissible size. -/
def MixingHolds : Prop := ∃ C₀ : ℕ, Nonempty (ScheduledBank.Mixing C₀)

/-- `JointOutputSchedule.probability` with the walk constant bound once. -/
theorem probability (h : MixingHolds) :
    ∃ C₀ : ℕ, ∀ (n p r : ℕ) (X : Data C₀ n p) (U : Target C₀ n p), U ∈ unitaryGroup _ ℂ →
      ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget (u n p+8) (scheduled C₀ n p).J →
      ∀ {ε δ : ℝ}, (1/2:ℝ)^p ≤ ε → (1/2:ℝ)^r ≤ δ →
      (badCount C₀ n p r (event Strassen.formula (by decide) C₀ n p X U ε) : ℝ) /
        2^(RecursiveTape.fairBits C₀ n p r) ≤ δ := by
  obtain ⟨C₀,⟨mix⟩⟩ := h
  exact ⟨C₀, fun n p r X U hU hin _ _ hp hr =>
    JointOutputSchedule.probability C₀ n p r mix X U hU hin hp hr⟩

/-- The dense-input endpoint in closed form, together with the query count,
the logical register bound and the input precision for the same constant:
`DenseInputGuarantee.oracle`, `JointOutputSchedule.queries`,
`QuantumRegisterCount.registers` and `RecursiveSchedule.inputBits_bound`. -/
theorem oracle (h : MixingHolds) :
    ∃ C₀ : ℕ, ∀ (n p r : ℕ),
      3*singleBudget C₀ n p ≤ 11010048*n+786462 ∧
      (let C := final C₀ n p
       letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
       let g := ScheduledBank.steps (scheduled C₀ n p) C₀
       Nat.clog 2 (Fintype.card (QuantumRegisterCount.one C PublicDepth.cutoff g)) ≤
          QuantumRegisterCount.envelope C₀ n p ∧
       Nat.clog 2 (Fintype.card (QuantumRegisterCount.three C PublicDepth.cutoff g)) ≤
          QuantumRegisterCount.envelope C₀ n p) ∧
      inputBits C₀ n p ≤ 655369*n+4*p+4*Nat.clog 2 (RecursiveAccuracy.lipBound
        (FixedTerminal.rounds PublicDepth.cutoff)+33)+108 ∧
      ∀ (U : Target C₀ n p), U ∈ unitaryGroup _ ℂ →
      ∀ (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p)),
      DenseInputGuarantee.Near y U → ∀ {ε δ : ℝ}, (1/2:ℝ)^p ≤ ε → (1/2:ℝ)^r ≤ δ →
      StageWidths.Fits (inputBits C₀ n p) 2 (DenseInputGuarantee.data y).get ∧
      (badCount C₀ n p r (event Strassen.formula (by decide) C₀ n p (DenseInputGuarantee.data y) U ε) : ℝ) /
        2^(RecursiveTape.fairBits C₀ n p r) ≤ δ := by
  obtain ⟨C₀,⟨mix⟩⟩ := h
  refine ⟨C₀, fun n p r => ⟨JointOutputSchedule.queries C₀ n p,
    QuantumRegisterCount.registers C₀ n p, RecursiveSchedule.inputBits_bound C₀ n p, ?_⟩⟩
  intro U hU y near ε δ hp hr
  exact DenseInputGuarantee.oracle C₀ n p r mix U hU y near hp hr

/-- `RecursiveSchedule.strassen` (rounded exact target) in closed form. -/
theorem strassen (h : MixingHolds) :
    ∃ C₀ : ℕ, ∀ (n p r : ℕ) (U : Mat (scheduled C₀ n p) (scheduled C₀ n p).J), U ∈ unitaryGroup _ ℂ →
    let D := scheduled C₀ n p
    let g := ScheduledBank.steps D C₀
    let C := final C₀ n p
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
    let bits := ScheduledBank.seedBits C₀ n
    let X := rounded C₀ n p U
    let S := PhysicalBank.setup C g bits X
    let R := D.K*(D.L+1)*D.J+Nat.clog 2 (D.J+1)+r+2
    let bad := fun t => @decide (¬RecursiveAccuracy.Passes Strassen.formula (by decide) g
      (SampledCodeBank.fill S t) PublicDepth.cutoff (11010048*n+786462) p X U) (Classical.propDecidable _)
    2^r * Pipeline.paths (List.range (2^bits)) R (fun t => History.bit (bad t)) D.J [] ≤
      (((List.range (2^bits)).length)^R)^D.J := by
  obtain ⟨C₀,⟨mix⟩⟩ := h
  exact ⟨C₀, fun n p r U hU => RecursiveSchedule.strassen C₀ n p r mix U hU⟩

/-- The rational-formula endpoint with both outside inputs as closed
propositions: for each slack one fixed formula serves the probability
statement, for one walk constant. -/
theorem quantum_and_product (h : MixingHolds) (extRank : Exponent.RationalNineQuarters)
    (γ : ℝ) (hg : 0<γ) :
    ∃ (C₀ : ℕ) (f : Exponent.Fixed (9/4+γ)), ∀ (n p r : ℕ) (U : Target C₀ n p),
      U ∈ unitaryGroup _ ℂ →
      ∀ (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p)),
      DenseInputGuarantee.Near y U → ∀ (ε δ : ℝ), (1/2:ℝ)^p≤ε → (1/2:ℝ)^r≤δ →
      (badCount C₀ n p r (event (Rational.clear f.formula) f.side C₀ n p (DenseInputGuarantee.data y) U ε):ℝ) /
        2^(RecursiveTape.fairBits C₀ n p r) ≤ δ := by
  obtain ⟨C₀,⟨mix⟩⟩ := h
  obtain ⟨f,_,_,_,works,_⟩ := SameFormula.quantum_and_product extRank γ hg
  exact ⟨C₀,f,fun n p r U hU y near ε δ hp hr => works C₀ n p r mix U hU y near ε δ hp hr⟩

end
end LinearQuerySynthesis.RandomSubcubic.ClosedMixing
