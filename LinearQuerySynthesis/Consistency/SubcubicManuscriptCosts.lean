import LinearQuerySynthesis.Consistency.SubcubicCounts.MCount
import LinearQuerySynthesis.Consistency.CitedU7
import LinearQuerySynthesis.RandomSubcubic.DenseInputGuarantee

/-!
# Public classical-cost endpoint for the randomised subcubic compiler

This module publicly exports the logical-oracle classical gate-count and single-address
indexed-evaluation cost bounds of Theorem J.1 (certifying `PhysicalBank.oracle`, rather than
the elementary circuit's `ElemJ1.fastBitE` whose address carries `Kh + bF` extra mask bits)
for every supplied half-cell dyadic input near a target unitary and every finite fair-bit
sample table, conditionally only on the published matrix-multiplication exponent bound
`Cited.AVZ_Theorem_1_1` (`ω_ℚ ≤ 9/4`).

* `RandomSubcubic.SubcubicFile.table`: converts a sample table of `b`-bit seeds at each
  level and candidate slot into a `Pipeline.SeedPrefix`.
* `RandomSubcubic.SubcubicFile.table_legal`: every such sample table satisfies the
  `Legal` predicate on `List.range (2 ^ b)`.
* `RandomSubcubic.SubcubicFile.manuscript_costs_of_rationalNineQuarters`: public
  gate-count, well-formedness, and all-address evaluation-cost endpoint parameterized
  by `Exponent.RationalNineQuarters`.
* `RandomSubcubic.SubcubicFile.manuscript_costs`: the same public endpoint
  parameterized directly by `Cited.AVZ_Theorem_1_1`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile

open Matrix SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
open JointOutputSchedule RecursiveCircuit

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

attribute [local instance] instQ

/-- Converts a finite fair-bit sample table into the compiler's `Pipeline.SeedPrefix`. -/
def table {j r b : ℕ} (x : Fin j → Fin r → Fin (2 ^ b)) : Pipeline.SeedPrefix :=
  List.ofFn (fun i => List.ofFn (fun k => (x i k).val))

/-- Every finite sample table of `b`-bit seeds is legal for the range `List.range (2 ^ b)`. -/
theorem table_legal {j r b : ℕ} (x : Fin j → Fin r → Fin (2 ^ b)) :
    Legal (List.range (2 ^ b)) r (table x) := by
  intro row hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  refine ⟨List.length_ofFn, ?_⟩
  intro s hs
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
  exact List.mem_range.mpr (x i k).isLt

/-- Public Theorem J.1 logical-oracle classical cost contract (gate list well-formedness, gate
count, and all-address indexed evaluation correctness and cost for `PhysicalBank.oracle`, not
the elementary `ElemJ1.fastBitE` with `Kh + bF` extra mask bits) on every supplied half-cell
dyadic input of a unitary and every finite fair-bit sample table, given
`Exponent.RationalNineQuarters`. -/
theorem manuscript_costs_of_rationalNineQuarters (rank : RationalNineQuarters) (γ : ℝ)
    (hγ : 0 < γ) :
    ∃ (f : Fixed (9 / 4 + γ)) (cf S : ℕ), SameFormula.Works f ∧
    ∀ C₀ : ℕ, ∃ (K : ℝ) (c : ℕ), ∀ (n p r : ℕ) (U : Target C₀ n p), U ∈ unitaryGroup _ ℂ →
    ∀ (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p)),
    DenseInputGuarantee.Near y U →
    ∀ x : Fin (scheduled C₀ n p).J → Fin (RecursiveTape.candidates C₀ n p r) →
      Fin (2 ^ ScheduledBank.seedBits C₀ n),
    let C := final C₀ n p
    let X := DenseInputGuarantee.data y
    let es := exponent C₀ n p
    let t := table x
    let R := recipe f cf S C₀ n p X t
    let gl := gateList C es X (bodies R) (terminal R)
    let G := gl.length
    let width := EvaluateBit.width (AssembledBit.K C + AssembledBit.A C) G
    WF (AssembledBit.K C + AssembledBit.A C) gl ∧
    (G : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ (9 / 4 + γ) * (((1 + n + p + r : ℕ) : ℝ)) ^ c ∧
    ∀ a, let ans := EvaluateBit.evaluate width G (encoded C es X (bodies R) (terminal R)).val
          (PublishedBit.cells a)
      ans.val = PhysicalBank.oracle C (walk C₀ n p) (ScheduledBank.seedBits C₀ n) X t a ∧
      (ans.cost : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ (9 / 4 + γ) * (((1 + n + p + r : ℕ) : ℝ)) ^ c := by
  obtain ⟨f, cf, S, works, spec⟩ := count_eval rank γ hγ
  refine ⟨f, cf, S, works, fun C₀ => ?_⟩
  obtain ⟨K, c, allInputs⟩ := spec C₀
  refine ⟨K, c, fun n p r U hU y near x => ?_⟩
  apply allInputs n p r (DenseInputGuarantee.data y) (table x)
  · rw [root_grid]
    exact DenseInputGuarantee.fit hU near
  · exact table_legal x

/-- Public Theorem J.1 logical-oracle classical cost contract (gate list well-formedness, gate
count, and all-address indexed evaluation correctness and cost for `PhysicalBank.oracle`, not
the elementary `ElemJ1.fastBitE` with `Kh + bF` extra mask bits) on every supplied half-cell
dyadic input of a unitary and every finite fair-bit sample table, conditionally only on the
published bound `Cited.AVZ_Theorem_1_1` (`ω_ℚ ≤ 9/4`). -/
theorem manuscript_costs (avz : Cited.AVZ_Theorem_1_1) (γ : ℝ) (hγ : 0 < γ) :
    ∃ (f : Fixed (9 / 4 + γ)) (cf S : ℕ), SameFormula.Works f ∧
    ∀ C₀ : ℕ, ∃ (K : ℝ) (c : ℕ), ∀ (n p r : ℕ) (U : Target C₀ n p), U ∈ unitaryGroup _ ℂ →
    ∀ (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p)),
    DenseInputGuarantee.Near y U →
    ∀ x : Fin (scheduled C₀ n p).J → Fin (RecursiveTape.candidates C₀ n p r) →
      Fin (2 ^ ScheduledBank.seedBits C₀ n),
    let C := final C₀ n p
    let X := DenseInputGuarantee.data y
    let es := exponent C₀ n p
    let t := table x
    let R := recipe f cf S C₀ n p X t
    let gl := gateList C es X (bodies R) (terminal R)
    let G := gl.length
    let width := EvaluateBit.width (AssembledBit.K C + AssembledBit.A C) G
    WF (AssembledBit.K C + AssembledBit.A C) gl ∧
    (G : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ (9 / 4 + γ) * (((1 + n + p + r : ℕ) : ℝ)) ^ c ∧
    ∀ a, let ans := EvaluateBit.evaluate width G (encoded C es X (bodies R) (terminal R)).val
          (PublishedBit.cells a)
      ans.val = PhysicalBank.oracle C (walk C₀ n p) (ScheduledBank.seedBits C₀ n) X t a ∧
      (ans.cost : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ (9 / 4 + γ) * (((1 + n + p + r : ℕ) : ℝ)) ^ c :=
  manuscript_costs_of_rationalNineQuarters (Cited.rationalNineQuarters_of_published avz) γ hγ

end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
