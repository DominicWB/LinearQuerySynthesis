import LinearQuerySynthesis.Consistency.MixingBridge.MixingOrbit
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Haar measure uniqueness on compact unitary groups and `SU(d)`-to-`U(d)` reduction

This module proves:
1. On any compact, Hausdorff, second-countable topological group `G`, the
   normalized left Haar measure `haarProb G` is the unique left-invariant Borel
   probability measure and the unique right-invariant Borel probability measure;
   it is automatically bi-invariant, inversion-invariant, and open-positive.
2. For any finite nonempty index type `ι`, the continuous surjective group
   homomorphism `π : unitary ℂ × SU(ι) → U(ι)`, `(z, V) ↦ z • V`, pushes the
   product Haar measure forward to the normalized Haar measure on `U(ι)`.
3. Consequently, for every continuous `U(1)`-invariant map `F : U(ι) → E`,
   the Haar integral of `F` over `U(ι)` equals its Haar integral over `SU(ι)`.
-/

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section
namespace LinearQuerySynthesis.RandomSubcubic.Published

section CompactHaar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The canonical normalized Haar probability measure on a compact topological group. -/
def haarProb (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)

instance instIsProbabilityMeasureHaarProb : IsProbabilityMeasure (haarProb G) where
  measure_univ := by
    have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))
    simpa [haarProb] using h

instance instIsMulLeftInvariantHaarProb : (haarProb G).IsMulLeftInvariant := by
  unfold haarProb; infer_instance

instance instIsOpenPosMeasureHaarProb : (haarProb G).IsOpenPosMeasure := by
  unfold haarProb; infer_instance

/-- Every left-invariant Borel probability measure on compact second-countable `G` equals `haarProb G`. -/
theorem eq_haarProb_of_leftInvariant (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] : μ = haarProb G := by
  have h := Measure.haarMeasure_unique μ (⊤ : TopologicalSpace.PositiveCompacts G)
  have htop : μ (↑(⊤ : TopologicalSpace.PositiveCompacts G)) = 1 := by simp
  simpa [haarProb, htop] using h

instance instIsMulRightInvariantHaarProb : (haarProb G).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have hcont : Continuous (fun x : G => x * g) := continuous_id.mul continuous_const
    have hmeas : Measurable (fun x : G => x * g) := hcont.measurable
    have hprob : IsProbabilityMeasure ((haarProb G).map (fun x => x * g)) :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    have hleft : ((haarProb G).map (fun x => x * g)).IsMulLeftInvariant := by
      constructor
      intro a
      have ha : Measurable (fun x : G => a * x) := (continuous_const.mul continuous_id).measurable
      rw [Measure.map_map ha hmeas]
      have hcomm : (fun x : G => a * x) ∘ (fun x : G => x * g) =
          (fun x : G => x * g) ∘ (fun x : G => a * x) := by
        funext x; exact (mul_assoc a x g).symm
      rw [hcomm, ← Measure.map_map hmeas ha, map_mul_left_eq_self]
    exact eq_haarProb_of_leftInvariant _

instance instIsInvInvariantHaarProb : (haarProb G).IsInvInvariant where
  inv_eq_self := by
    have : IsProbabilityMeasure (haarProb G).inv := ⟨by
      rw [Measure.inv_apply, Set.inv_univ, measure_univ]⟩
    exact eq_haarProb_of_leftInvariant (haarProb G).inv

/-- Every right-invariant Borel probability measure on compact second-countable `G` equals `haarProb G`. -/
theorem eq_haarProb_of_rightInvariant (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] : μ = haarProb G := by
  have : IsProbabilityMeasure μ.inv := ⟨by
    rw [Measure.inv_apply, Set.inv_univ, measure_univ]⟩
  have h1 : μ.inv = haarProb G := eq_haarProb_of_leftInvariant μ.inv
  have h2 := congrArg Measure.inv h1
  rw [Measure.inv_inv, Measure.inv_eq_self (haarProb G)] at h2
  exact h2

end CompactHaar

section UnitaryGroups

instance instIsTopologicalGroupUnitaryScalar : IsTopologicalGroup (unitary ℂ) where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

instance instCompactSpaceUnitaryScalar : CompactSpace (unitary ℂ) := by
  apply isCompact_iff_compactSpace.mp
  have hclosed : IsClosed (unitary ℂ : Set ℂ) := isClosed_unitary (R := ℂ)
  apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hclosed
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : star z * z = 1 := Unitary.star_mul_self_of_mem hz
  have hsq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg z]

instance instIsTopologicalGroupUnitaryMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsTopologicalGroup (Matrix.unitaryGroup ι ℂ) where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

instance instCompactSpaceUnitaryMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] :
    CompactSpace (Matrix.unitaryGroup ι ℂ) := by
  apply isCompact_iff_compactSpace.mp
  have hclosed : IsClosed (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) :=
    isClosed_unitary (R := Matrix ι ι ℂ)
  apply (isCompact_closedBall (0 : Matrix ι ι ℂ) 1).of_isClosed_subset hclosed
  intro A hA
  simpa only [Metric.mem_closedBall, dist_zero_right] using norm_le_one_of_mem_unitaryGroup hA

/-- The covering homomorphism `(z, V) ↦ z • V` from `U(1) × SU(ι)` onto `U(ι)`. -/
def phaseMul (ι : Type*) [Fintype ι] [DecidableEq ι] :
    unitary ℂ × Matrix.specialUnitaryGroup ι ℂ →* Matrix.unitaryGroup ι ℂ where
  toFun p :=
    ⟨p.1.1 • p.2.1, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show p.1.1 * star p.1.1 = 1 from Unitary.mul_star_self_of_mem p.1.2, one_smul]
      exact Matrix.mem_unitaryGroup_iff.1 p.2.2.1⟩
  map_one' := by
    apply Subtype.ext
    change (1 : ℂ) • (1 : Matrix ι ι ℂ) = 1
    simp
  map_mul' p q := by
    apply Subtype.ext
    change (p.1.1 * q.1.1) • (p.2.1 * q.2.1) = (p.1.1 • p.2.1) * (q.1.1 • q.2.1)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem continuous_phaseMul (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Continuous (phaseMul ι) := by
  apply continuous_induced_rng.mpr
  exact (continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)

theorem surjective_phaseMul (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Function.Surjective (phaseMul ι) := by
  intro U
  have hd_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hdet : ‖U.1.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.2)
  obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff U.1.det).1 hdet
  let z : ℂ := Complex.exp (((φ / Fintype.card ι : ℝ) : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz_unit : z ∈ unitary ℂ := by
    rw [Unitary.mem_iff]
    have h1 : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]; norm_num
    exact ⟨by rwa [mul_comm], h1⟩
  have hsz_unit : star z * z = 1 := Unitary.star_mul_self_of_mem hz_unit
  let V : Matrix ι ι ℂ := star z • U.1
  have hV_mem : V ∈ Matrix.specialUnitaryGroup ι ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_star, hsz_unit, one_smul]
      exact Matrix.mem_unitaryGroup_iff.1 U.2
    · rw [Matrix.det_smul, ← hφ]
      have hsz : star z = Complex.exp (((-(φ / Fintype.card ι) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [z]
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; push_cast; ring
      rw [hsz, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have hexp0 : ((Fintype.card ι : ℕ) : ℂ) * (((-(φ / Fintype.card ι) : ℝ) : ℂ) * Complex.I) +
          (φ : ℂ) * Complex.I = 0 := by
        have hne : ((Fintype.card ι : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        push_cast
        field_simp [hne]
        ring
      rw [hexp0, Complex.exp_zero]
  refine ⟨(⟨z, hz_unit⟩, ⟨V, hV_mem⟩), ?_⟩
  apply Subtype.ext
  change z • (star z • U.1) = U.1
  rw [smul_smul, Unitary.mul_star_self_of_mem hz_unit, one_smul]

/-- Inclusion of `SU(ι)` into `U(ι)`. -/
def suToU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix.specialUnitaryGroup ι ℂ) : Matrix.unitaryGroup ι ℂ :=
  ⟨V.1, V.2.1⟩

/-- The pushforward of product Haar measure on `U(1) × SU(ι)` along `(z, V) ↦ z • V` is the
normalized Haar measure on `U(ι)`. -/
theorem map_phaseMul_haarProb (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace (unitary ℂ)] [BorelSpace (unitary ℂ)]
    [MeasurableSpace (Matrix.specialUnitaryGroup ι ℂ)] [BorelSpace (Matrix.specialUnitaryGroup ι ℂ)]
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)] [BorelSpace (Matrix.unitaryGroup ι ℂ)] :
    ((haarProb (unitary ℂ)).prod (haarProb (Matrix.specialUnitaryGroup ι ℂ))).map (phaseMul ι) =
      haarProb (Matrix.unitaryGroup ι ℂ) := by
  let μ₁ := haarProb (unitary ℂ)
  let μ₂ := haarProb (Matrix.specialUnitaryGroup ι ℂ)
  let μp := μ₁.prod μ₂
  have hmeas : Measurable (phaseMul ι) := (continuous_phaseMul ι).measurable
  have hprob_map : IsProbabilityMeasure (μp.map (phaseMul ι)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hleft_prod : μp.IsMulLeftInvariant := by
    constructor
    rintro ⟨a, b⟩
    have ha : Measurable (fun z : unitary ℂ => a * z) :=
      (continuous_const.mul continuous_id).measurable
    have hb : Measurable (fun V : Matrix.specialUnitaryGroup ι ℂ => b * V) :=
      (continuous_const.mul continuous_id).measurable
    change (μ₁.prod μ₂).map (Prod.map (fun z => a * z) (fun V => b * V)) = μ₁.prod μ₂
    rw [← Measure.map_prod_map μ₁ μ₂ ha hb, map_mul_left_eq_self, map_mul_left_eq_self]
  have hleft_map : (μp.map (phaseMul ι)).IsMulLeftInvariant := by
    constructor
    intro U₀
    obtain ⟨p₀, hp₀⟩ := surjective_phaseMul ι U₀
    have hU₀ : Measurable (fun U : Matrix.unitaryGroup ι ℂ => U₀ * U) :=
      (continuous_const.mul continuous_id).measurable
    have hp₀m : Measurable (fun p : unitary ℂ × Matrix.specialUnitaryGroup ι ℂ => p₀ * p) :=
      (continuous_const.mul continuous_id).measurable
    rw [Measure.map_map hU₀ hmeas]
    have hcomm : (fun U => U₀ * U) ∘ phaseMul ι = phaseMul ι ∘ (fun p => p₀ * p) := by
      funext p
      simp only [Function.comp_apply, map_mul, hp₀]
    rw [hcomm, ← Measure.map_map hmeas hp₀m, map_mul_left_eq_self]
  exact eq_haarProb_of_leftInvariant (μp.map (phaseMul ι))

/-- For any continuous `U(1)`-invariant map `F : U(ι) → E`, the normalized Haar integrals of `F`
over `U(ι)` and over `SU(ι)` are equal. -/
theorem integral_unitary_eq_specialUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace (Matrix.specialUnitaryGroup ι ℂ)] [BorelSpace (Matrix.specialUnitaryGroup ι ℂ)]
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)] [BorelSpace (Matrix.unitaryGroup ι ℂ)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (μU : Measure (Matrix.unitaryGroup ι ℂ)) [IsProbabilityMeasure μU] [μU.IsMulRightInvariant]
    (μSU : Measure (Matrix.specialUnitaryGroup ι ℂ)) [IsProbabilityMeasure μSU] [μSU.IsMulLeftInvariant]
    (F : Matrix.unitaryGroup ι ℂ → E) (hFc : Continuous F)
    (hinv : ∀ (z : unitary ℂ) (V : Matrix.specialUnitaryGroup ι ℂ),
      F (phaseMul ι (z, V)) = F (suToU V)) :
    (∫ U, F U ∂μU) = ∫ V, F (suToU V) ∂μSU := by
  borelize ↥(unitary ℂ)
  rw [eq_haarProb_of_rightInvariant μU, eq_haarProb_of_leftInvariant μSU,
    ← map_phaseMul_haarProb ι]
  have hmeas : Measurable (phaseMul ι) := (continuous_phaseMul ι).measurable
  rw [integral_map hmeas.aemeasurable hFc.aestronglyMeasurable]
  have hint : Integrable (fun p : unitary ℂ × Matrix.specialUnitaryGroup ι ℂ => F (phaseMul ι p))
      ((haarProb (unitary ℂ)).prod (haarProb (Matrix.specialUnitaryGroup ι ℂ))) :=
    (hFc.comp (continuous_phaseMul ι)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hint]
  simp only [hinv, integral_const, probReal_univ, one_smul]

end UnitaryGroups

end LinearQuerySynthesis.RandomSubcubic.Published
