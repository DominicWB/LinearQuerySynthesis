import LinearQuerySynthesis.Consistency.SubcubicManuscriptTol
import LinearQuerySynthesis.Consistency.SubcubicHeader.File

/-!
# The self-describing oracle file of Theorem J.1: a header with gate count and width

`oracle_synthesis_10-12-26.tex:2940` (Appendix J): "We include the gate count and operand-index
width in the file header so the evaluator can read the gate list without any auxiliary input beyond
the oracle input string."

The existing file is the bare gate bitstream `ProductSerial.emit v gs` (`RecordDispatchStage.encoded`,
`PublishedBit.file`, `RecordCostOracle.write`), and `EvaluateBit.evaluate v G data a` takes the
operand width `v` and the gate count `G` as separate arguments. This module and
`SubcubicHeader/File.lean` state the manuscript's form in the same counted model `Exec.Cnt` (the
`Gen` monad: an operation on naturals `a, b` costs `cN a b`, a bit read by `WiredEvaluation.readC`
costs `2` plus its two counted additions, a cell written by `ProductSerial.bitsC` costs `3` plus its
counted division and remainder):

* `SubcubicHeader.header v G`: `v` one-bits, a zero bit, then `G` in `v` little-endian bits; it is
  self-delimiting. `SubcubicHeader.fileH v gs = header v gs.length ++ (ProductSerial.emit v gs).val`.
* `SubcubicHeader.evaluateH data a`: its only inputs are the file and the address. It reads `v` and
  `G` from the header with charged reads and runs `EvaluateBit.evaluate v G` on the rest.
* `SubcubicHeader.correct_cost_header` (from `EvaluateBit.correct_cost`, same hypotheses): the same
  value, and the same cost bound plus `headerCharge v = 2 (v + 1) + v cB v + readCharge v v`, which
  is `O(v³)` for `v = 3 + ⌈log₂(k + G + 1)⌉` (`headerCharge_le`: at most three times the first term
  `(k + G + 4) cB v` of the bound, so `evaluateH` costs at most four times `EvaluateBit.evaluate`,
  `evaluateH_width`).
* `SubcubicHeader.spec_header` (from `PublishedBit.spec`): the header file of `PublishedBit.file`
  evaluates to `fastBit` at every raw address.
* `SubcubicHeader.writeH_val`, `SubcubicHeader.writeH_cost` (from `RecordCostOracle.write_val` and
  `RecordCostOracle.write_cost`, same hypotheses): the counted writer that computes the width from the
  gate count also writes the header, at `Exec.Cnt` cost at most the existing bound plus
  `headerWriteCharge v`. `RecordCostGuarded.writing`, `RecordDispatchProgram.generated` and
  `SubcubicFile.G6.classical_claim_machine` (whose `ClaimAt` takes its file from
  `RecordCostOracle.write`) are not changed: they still concern the header-less bitstream.
* `SubcubicFile.count_eval_header`, `SubcubicFile.manuscript_costs_operator_header`,
  `SubcubicFile.manuscript_costs_of_tauMs_header` (this module): the endpoints `count_eval`,
  `manuscript_costs_operator` and `manuscript_costs_of_tauMs` for the header file and `evaluateH`,
  with the same hypotheses, the same well-formedness and gate count, the same oracle bit at every
  address, and evaluation cost at most `K N^{9/4+γ} (1 + n + p + r)^c` (with `4K` for the existing
  `K`, the same `c` and the same exponent `9/4 + γ`).
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option autoImplicit false
set_option synthInstance.maxSize 8192

namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile

open Matrix SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
open JointOutputSchedule RecursiveCircuit

attribute [local instance] instQ

/-- **Gate count and header-file evaluation (`count_eval` for the self-describing file)**, with the
hypotheses of `count_eval`. The file is `SubcubicHeader.header w G` followed by exactly the bits of
`encoded`; `SubcubicHeader.evaluateH` reads `w` and `G` from it and takes only the file and the
address. Well-formedness and gate count as in `count_eval`; at every address the oracle bit
`PhysicalBank.oracle`, at an `Exec.Cnt` cost (everything `EvaluateBit.evaluate` charges plus every
header bit read and counter step) at most `envelope K c γ n p r`. The constant is four times that of
`count_eval`; `c` and the exponent `9/4 + γ` are unchanged. -/
theorem count_eval_header (rank : RationalNineQuarters) (γ : ℝ) (hγ : 0 < γ) :
    ∃ (f : Fixed (9 / 4 + γ)) (cf S : ℕ), SameFormula.Works f ∧ ∀ C₀ : ℕ, ∃ (K : ℝ) (c : ℕ),
    ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      StageWidths.Fits (exponent C₀ n p (final C₀ n p).J) 2 X.get → LegalTape C₀ n p r tape →
      let C := final C₀ n p
      let es := exponent C₀ n p
      let R := recipe f cf S C₀ n p X tape
      let gl := gateList C es X (bodies R) (terminal R)
      let G := gl.length
      let w := EvaluateBit.width (AssembledBit.K C + AssembledBit.A C) G
      let file := SubcubicHeader.header w G ++ (encoded C es X (bodies R) (terminal R)).val
      WF (AssembledBit.K C + AssembledBit.A C) gl ∧
      (G : ℝ) ≤ envelope K c γ n p r ∧
      ∀ a, let ans := SubcubicHeader.evaluateH file (PublishedBit.cells a)
        ans.val = PhysicalBank.oracle C (walk C₀ n p) (ScheduledBank.seedBits C₀ n) X tape a ∧
        (ans.cost : ℝ) ≤ envelope K c γ n p r := by
  obtain ⟨f, cf, S, wk, h⟩ := count_eval rank γ hγ
  refine ⟨f, cf, S, wk, fun C₀ => ?_⟩
  obtain ⟨K, c, hK⟩ := h C₀
  refine ⟨4 * K, c, fun n p r X tape fits legal => ?_⟩
  obtain ⟨wf, hG, hev⟩ := hK n p r X tape fits legal
  refine ⟨wf, ?_, fun a => ?_⟩
  · unfold envelope at hG ⊢
    exact SubcubicHeader.four_mul_le (Nat.cast_nonneg _) hG
  · have T := SubcubicHeader.header_transfer _ (PublishedBit.cells a)
      (by simp [PublishedBit.cells]) (hev a).1 (hev a).2
    refine ⟨T.1, T.2.trans (le_of_eq ?_)⟩
    unfold envelope
    ring

/-- **Public Theorem J.1 logical-oracle classical gate-count and single-address evaluation contract
for the self-describing file** (`manuscript_costs_operator` with a file header; for
`PhysicalBank.oracle`, distinct from generation and writing cost and from the elementary
`ElemJ1.fastBitE` oracle), with the hypotheses of `manuscript_costs_operator` (`Cited.AVZ_Theorem_1_1`,
`γ > 0`, operator-norm error at most `3`). The file is `SubcubicHeader.header width G` followed by
exactly the bits of `encoded`; `SubcubicHeader.evaluateH` takes only the file and the address and
reads the width and gate count from the header. Well-formedness and the gate count
`G ≤ K N^{9/4+γ} (1 + n + p + r)^c` as in `manuscript_costs_operator`; at every address the bit
`PhysicalBank.oracle`, at an `Exec.Cnt` cost (everything `EvaluateBit.evaluate` charges plus every
header bit read and counter step) at most `K N^{9/4+γ} (1 + n + p + r)^c`. The constant `K` is four
times that of `manuscript_costs_operator`; `c` and the exponent are unchanged. -/
theorem manuscript_costs_operator_header (avz : Cited.AVZ_Theorem_1_1) (γ : ℝ) (hγ : 0 < γ) :
    ∃ (f : Fixed (9 / 4 + γ)) (cf S : ℕ), SameFormula.Works f ∧
    ∀ C₀ : ℕ, ∃ (K : ℝ) (c : ℕ), ∀ (n p r : ℕ) (U : Target C₀ n p), U ∈ unitaryGroup _ ℂ →
    ∀ (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p)),
    ‖Exec.cm (DenseInputGuarantee.data y).get - U‖ ≤ 3 →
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
    let file := SubcubicHeader.header width G ++ (encoded C es X (bodies R) (terminal R)).val
    WF (AssembledBit.K C + AssembledBit.A C) gl ∧
    (G : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ (9 / 4 + γ) * (((1 + n + p + r : ℕ) : ℝ)) ^ c ∧
    ∀ a, let ans := SubcubicHeader.evaluateH file (PublishedBit.cells a)
      ans.val = PhysicalBank.oracle C (walk C₀ n p) (ScheduledBank.seedBits C₀ n) X t a ∧
      (ans.cost : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ (9 / 4 + γ) * (((1 + n + p + r : ℕ) : ℝ)) ^ c := by
  obtain ⟨f, cf, S, works, hC⟩ := manuscript_costs_operator avz γ hγ
  refine ⟨f, cf, S, works, fun C₀ => ?_⟩
  obtain ⟨K, c, hAll⟩ := hC C₀
  refine ⟨4 * K, c, fun n p r U hU y hop x => ?_⟩
  obtain ⟨wf, hG, hev⟩ := hAll n p r U hU y hop x
  refine ⟨wf, SubcubicHeader.four_mul_le (Nat.cast_nonneg _) hG, fun a => ?_⟩
  have T := SubcubicHeader.header_transfer _ (PublishedBit.cells a)
    (by simp [PublishedBit.cells]) (hev a).1 (hev a).2
  exact ⟨T.1, T.2.trans (le_of_eq (by ring))⟩

/-- **Public Theorem J.1 logical-oracle classical gate-count and single-address evaluation contract
for the self-describing file at the verbatim manuscript tolerance** (`manuscript_costs_of_tauMs` with a
file header; for `PhysicalBank.oracle`, distinct from generation and writing cost and from the
elementary `ElemJ1.fastBitE` oracle), with the hypotheses of
`manuscript_costs_of_tauMs` (`Cited.AVZ_Theorem_1_1`, `γ > 0`, operator-norm error at most
`ManuscriptTol.tauMs n p`). The file, the evaluator, the charges and the constants are those of
`manuscript_costs_operator_header`. -/
theorem manuscript_costs_of_tauMs_header (avz : Cited.AVZ_Theorem_1_1) (γ : ℝ) (hγ : 0 < γ) :
    ∃ (f : Fixed (9 / 4 + γ)) (cf S : ℕ), SameFormula.Works f ∧
    ∀ C₀ : ℕ, ∃ (K : ℝ) (c : ℕ), ∀ (n p r : ℕ) (U : Target C₀ n p), U ∈ unitaryGroup _ ℂ →
    ∀ (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p)),
    ‖Exec.cm (DenseInputGuarantee.data y).get - U‖ ≤ ManuscriptTol.tauMs n p →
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
    let file := SubcubicHeader.header width G ++ (encoded C es X (bodies R) (terminal R)).val
    WF (AssembledBit.K C + AssembledBit.A C) gl ∧
    (G : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ (9 / 4 + γ) * (((1 + n + p + r : ℕ) : ℝ)) ^ c ∧
    ∀ a, let ans := SubcubicHeader.evaluateH file (PublishedBit.cells a)
      ans.val = PhysicalBank.oracle C (walk C₀ n p) (ScheduledBank.seedBits C₀ n) X t a ∧
      (ans.cost : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ (9 / 4 + γ) * (((1 + n + p + r : ℕ) : ℝ)) ^ c := by
  obtain ⟨f, cf, S, works, hC⟩ := manuscript_costs_of_tauMs avz γ hγ
  refine ⟨f, cf, S, works, fun C₀ => ?_⟩
  obtain ⟨K, c, hAll⟩ := hC C₀
  refine ⟨4 * K, c, fun n p r U hU y htau x => ?_⟩
  obtain ⟨wf, hG, hev⟩ := hAll n p r U hU y htau x
  refine ⟨wf, SubcubicHeader.four_mul_le (Nat.cast_nonneg _) hG, fun a => ?_⟩
  have T := SubcubicHeader.header_transfer _ (PublishedBit.cells a)
    (by simp [PublishedBit.cells]) (hev a).1 (hev a).2
  exact ⟨T.1, T.2.trans (le_of_eq (by ring))⟩

end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
