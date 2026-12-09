import LinearQuerySynthesis.Consistency.SubcubicManuscriptCosts
import LinearQuerySynthesis.Consistency.MixingBridge.MixingClosure

/-!
# Operator-norm input bridges for the randomised subcubic compiler

This module removes the entrywise half-cell condition `DenseInputGuarantee.Near` from the
classical cost contract (`SubcubicFile.manuscript_costs`) and upgrades the published-premise
formula-selected probability endpoint (`Published.quantum_and_product_of_published`) to full
combined quantum/product endpoints exporting the certified `N^{9/4 + γ}` product-kernel witnesses:

1. `RandomSubcubic.SubcubicFile.fit_of_op_norm`: any dyadic matrix `y : Fin d → Fin d → DyC e`
   within operator norm `3` of a unitary `U` satisfies `StageWidths.Fits e 2 (data y).get`
   (since every entry satisfies `‖(y i j).toC‖ ≤ ‖(y i j).toC - U i j‖ + ‖U i j‖ ≤ 3 + 1 = 2^2`).
2. `RandomSubcubic.SubcubicFile.manuscript_costs_operator`: gate-list well-formedness, gate count
   `O(N^{9/4 + γ} poly(1 + n + p + r))`, all-address agreement with `PhysicalBank.oracle`, and
   indexed evaluation cost `O(N^{9/4 + γ} poly(1 + n + p + r))` for every dyadic matrix `y` on the
   `inputBits` grid with operator-norm error `‖Exec.cm (data y).get - U‖ ≤ 3`, conditionally only
   on `Cited.AVZ_Theorem_1_1` and `γ > 0`.
3. `RandomSubcubic.MixingBridge.quantum_and_product_of_published_op` (re-exported in
   `RandomSubcubic.Published`): replaces `DenseInputGuarantee.Near y U` with the pure operator-norm
   budget `‖Exec.cm (data y).get - U‖ ≤ PrecisionSchedule.budget (u n p + 8) (scheduled C₀ n p).J`,
   exporting both the certified `N^{9/4 + γ}` product-kernel witnesses and the failure-probability
   bound for the same formula, under `Cited.Boykin_Sec3`, `Published.BourgainGamburd_Theorem1`,
   `Published.BHH_Theorem5_Item1`, `Exponent.RationalNineQuarters`, and `γ > 0`.

Every declaration depends only on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile

open Matrix SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
open JointOutputSchedule RecursiveCircuit

attribute [local instance] instQ

/-- Any dyadic matrix `y` within operator norm `3` of a unitary matrix `U` satisfies
`StageWidths.Fits e 2 (DenseInputGuarantee.data y).get`. -/
theorem fit_of_op_norm {d e : ℕ} {y : Fin d → Fin d → DyC e} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ)
    (hop : ‖Exec.cm (DenseInputGuarantee.data y).get - U‖ ≤ 3) :
    StageWidths.Fits e 2 (DenseInputGuarantee.data y).get := by
  intro i j
  rw [show (DenseInputGuarantee.data y).get i j = (y i j).toQC from QArr.get_ofMat_apply ..]
  refine ⟨DyC.denC_toQC _, ?_⟩
  have hdist : ‖(y i j).toC - U i j‖ ≤ 3 := by
    have h1 := norm_apply_le_norm (Exec.cm (DenseInputGuarantee.data y).get - U) i j
    rw [Matrix.sub_apply, Exec.cm_apply,
      show (DenseInputGuarantee.data y).get i j = (y i j).toQC from QArr.get_ofMat_apply ..] at h1
    exact h1.trans hop
  have hnorm : ‖U i j‖ ≤ 1 :=
    (norm_apply_le_norm U i j).trans (norm_le_one_of_mem_unitaryGroup hU)
  have hn := norm_sub_norm_le (y i j).toC (U i j)
  change ‖(y i j).toC‖ ≤ (2 : ℝ) ^ 2
  nlinarith

/-- Public Theorem J.1 logical-oracle classical gate-count and single-address evaluation contract
for `PhysicalBank.oracle` under the operator-norm condition `‖Exec.cm (DenseInputGuarantee.data y).get - U‖ ≤ 3`
(removing `DenseInputGuarantee.Near`), parameterized by `Exponent.RationalNineQuarters` and `γ > 0`
(distinct from generation cost in `SubcubicFile.G6.classical_claim_machine` / `G6.kernel_emitted_machine` and from the elementary `ElemJ1.fastBitE` oracle with `Kh + bF` extra mask bits). -/
theorem manuscript_costs_operator_of_rationalNineQuarters (rank : RationalNineQuarters) (γ : ℝ)
    (hγ : 0 < γ) :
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
    WF (AssembledBit.K C + AssembledBit.A C) gl ∧
    (G : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ (9 / 4 + γ) * (((1 + n + p + r : ℕ) : ℝ)) ^ c ∧
    ∀ a, let ans := EvaluateBit.evaluate width G (encoded C es X (bodies R) (terminal R)).val
          (PublishedBit.cells a)
      ans.val = PhysicalBank.oracle C (walk C₀ n p) (ScheduledBank.seedBits C₀ n) X t a ∧
      (ans.cost : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ (9 / 4 + γ) * (((1 + n + p + r : ℕ) : ℝ)) ^ c := by
  obtain ⟨f, cf, S, works, spec⟩ := count_eval rank γ hγ
  refine ⟨f, cf, S, works, fun C₀ => ?_⟩
  obtain ⟨K, c, allInputs⟩ := spec C₀
  refine ⟨K, c, fun n p r U hU y hop x => ?_⟩
  apply allInputs n p r (DenseInputGuarantee.data y) (table x)
  · rw [root_grid]
    exact fit_of_op_norm hU hop
  · exact table_legal x

/-- Public Theorem J.1 logical-oracle classical gate-count and single-address evaluation contract
for `PhysicalBank.oracle` under the operator-norm condition `‖Exec.cm (DenseInputGuarantee.data y).get - U‖ ≤ 3`
(removing `DenseInputGuarantee.Near`), conditionally only on `Cited.AVZ_Theorem_1_1` (`ω_ℚ ≤ 9/4`) and `γ > 0`
(distinct from generation cost in `SubcubicFile.G6.classical_claim_machine` / `G6.kernel_emitted_machine` and from the elementary `ElemJ1.fastBitE` oracle with `Kh + bF` extra mask bits). -/
theorem manuscript_costs_operator (avz : Cited.AVZ_Theorem_1_1) (γ : ℝ) (hγ : 0 < γ) :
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
    WF (AssembledBit.K C + AssembledBit.A C) gl ∧
    (G : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ (9 / 4 + γ) * (((1 + n + p + r : ℕ) : ℝ)) ^ c ∧
    ∀ a, let ans := EvaluateBit.evaluate width G (encoded C es X (bodies R) (terminal R)).val
          (PublishedBit.cells a)
      ans.val = PhysicalBank.oracle C (walk C₀ n p) (ScheduledBank.seedBits C₀ n) X t a ∧
      (ans.cost : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ (9 / 4 + γ) * (((1 + n + p + r : ℕ) : ℝ)) ^ c :=
  manuscript_costs_operator_of_rationalNineQuarters (Cited.rationalNineQuarters_of_published avz) γ hγ

end LinearQuerySynthesis.RandomSubcubic.SubcubicFile

namespace LinearQuerySynthesis.RandomSubcubic.MixingBridge

noncomputable section
open Matrix Exec OracleRecords RecordHistory RecursiveSchedule RecursiveCircuit JointOutputSchedule
open ComplexStageSchedule ComplexStageKernel ComplexWireChain Bilinear BilinearEmit IndexCost
open Exponent ComplexStageExponent

/-- Combined quantum and product endpoint with `DenseInputGuarantee.Near` replaced by the pure
operator-norm budget `‖Exec.cm (DenseInputGuarantee.data y).get - U‖ ≤
PrecisionSchedule.budget (u n p + 8) (scheduled C₀ n p).J`, exporting both the certified
`N^{9/4 + γ}` product-kernel cost bound and the logical failure-probability inequality for the
same bilinear formula `f`, under the published mixing premises (`Cited.Boykin_Sec3`,
`Published.BourgainGamburd_Theorem1`, `Published.BHH_Theorem5_Item1`),
`Exponent.RationalNineQuarters`, and `γ > 0`. -/
theorem quantum_and_product_of_published_op
    (hB : Cited.Boykin_Sec3)
    (hBG : Published.BourgainGamburd_Theorem1)
    (hBHH5 : Published.BHH_Theorem5_Item1)
    (extRank : Exponent.RationalNineQuarters) (γ : ℝ) (hg : 0 < γ) :
    ∃ (C₀ : ℕ) (f : Exponent.Fixed (9 / 4 + γ)) (C S : ℕ) (B : ℝ),
      0 < B ∧
      (∀ (n p i : ℕ), i < PublicDepth.levels n →
        let A := shape C₀ n p i
        let q := Rational.clear f.formula
        let K := A.kernel q f.side (Nat.zero_lt_of_lt (lt_of_lt_of_le
          (Nat.one_lt_pow (by decide : (2 : ℕ) ≠ 0) f.side) (by simpa [pow_two] using f.dense))) C S
        Certified K ∧ (K.cost : ℝ) ≤
          2 * (f.k * (xsize n) : ℕ) ^ 2 * (coeff q C S * (ysize C₀ n p) : ℕ) + 1 +
          B * ((xsize n : ℕ) : ℝ) ^ (9 / 4 + γ) * ((ysize C₀ n p : ℕ) : ℝ) ^ 3) ∧
      ∀ (n p r : ℕ) (U : Target C₀ n p),
        U ∈ unitaryGroup _ ℂ →
        ∀ (y : D (RecursiveSchedule.scheduled C₀ n p) → D (RecursiveSchedule.scheduled C₀ n p) →
            DyC (inputBits C₀ n p)),
        ‖Exec.cm (DenseInputGuarantee.data y).get - U‖ ≤
          PrecisionSchedule.budget (u n p + 8) (RecursiveSchedule.scheduled C₀ n p).J →
        ∀ (ε δ : ℝ), (1 / 2 : ℝ) ^ p ≤ ε → (1 / 2 : ℝ) ^ r ≤ δ →
        (badCount C₀ n p r
            (event (Rational.clear f.formula) f.side C₀ n p (DenseInputGuarantee.data y) U ε) : ℝ) /
          2 ^ (RecursiveTape.fairBits C₀ n p r) ≤ δ := by
  obtain ⟨C₀, ⟨mix⟩⟩ := Published.mixingHolds_of_published hB hBG hBHH5
  obtain ⟨f, C, S, B, -, hBpos, hKern⟩ := SameFormula.quantum_and_product extRank γ hg
  refine ⟨C₀, f, C, S, B, hBpos, fun n p i hi => hKern C₀ n p i hi,
    fun n p r U hU y hin ε δ hp hr => ?_⟩
  have br := JointOutputSchedule.supplied (Rational.clear f.formula)
    (Bilinear.base_of_certificate _ (Rational.certificate_clear _ f.coeffs)) f.side C₀ n p r mix
    (DenseInputGuarantee.data y) U hU hin hp
  refine le_trans ?_ hr
  rw [one_div, inv_pow, ← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul, mul_comm]
  exact_mod_cast br

/-- Same operator-norm combined quantum and product endpoint parameterized directly by
`Cited.AVZ_Theorem_1_1` (`ω_ℚ ≤ 9/4`). -/
theorem quantum_and_product_of_published_avz_op
    (hB : Cited.Boykin_Sec3)
    (hBG : Published.BourgainGamburd_Theorem1)
    (hBHH5 : Published.BHH_Theorem5_Item1)
    (avz : Cited.AVZ_Theorem_1_1) (γ : ℝ) (hg : 0 < γ) :
    ∃ (C₀ : ℕ) (f : Exponent.Fixed (9 / 4 + γ)) (C S : ℕ) (B : ℝ),
      0 < B ∧
      (∀ (n p i : ℕ), i < PublicDepth.levels n →
        let A := shape C₀ n p i
        let q := Rational.clear f.formula
        let K := A.kernel q f.side (Nat.zero_lt_of_lt (lt_of_lt_of_le
          (Nat.one_lt_pow (by decide : (2 : ℕ) ≠ 0) f.side) (by simpa [pow_two] using f.dense))) C S
        Certified K ∧ (K.cost : ℝ) ≤
          2 * (f.k * (xsize n) : ℕ) ^ 2 * (coeff q C S * (ysize C₀ n p) : ℕ) + 1 +
          B * ((xsize n : ℕ) : ℝ) ^ (9 / 4 + γ) * ((ysize C₀ n p : ℕ) : ℝ) ^ 3) ∧
      ∀ (n p r : ℕ) (U : Target C₀ n p),
        U ∈ unitaryGroup _ ℂ →
        ∀ (y : D (RecursiveSchedule.scheduled C₀ n p) → D (RecursiveSchedule.scheduled C₀ n p) →
            DyC (inputBits C₀ n p)),
        ‖Exec.cm (DenseInputGuarantee.data y).get - U‖ ≤
          PrecisionSchedule.budget (u n p + 8) (RecursiveSchedule.scheduled C₀ n p).J →
        ∀ (ε δ : ℝ), (1 / 2 : ℝ) ^ p ≤ ε → (1 / 2 : ℝ) ^ r ≤ δ →
        (badCount C₀ n p r
            (event (Rational.clear f.formula) f.side C₀ n p (DenseInputGuarantee.data y) U ε) : ℝ) /
          2 ^ (RecursiveTape.fairBits C₀ n p r) ≤ δ :=
  quantum_and_product_of_published_op hB hBG hBHH5
    (Cited.rationalNineQuarters_of_published avz) γ hg

end

end LinearQuerySynthesis.RandomSubcubic.MixingBridge

namespace LinearQuerySynthesis.RandomSubcubic.Published

/-- Re-export of `MixingBridge.quantum_and_product_of_published_op` in `RandomSubcubic.Published`
alongside `quantum_and_product_of_published`. -/
abbrev quantum_and_product_of_published_op :=
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.quantum_and_product_of_published_op

/-- Re-export of `MixingBridge.quantum_and_product_of_published_avz_op` in
`RandomSubcubic.Published`. -/
abbrev quantum_and_product_of_published_avz_op :=
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.quantum_and_product_of_published_avz_op

end LinearQuerySynthesis.RandomSubcubic.Published
