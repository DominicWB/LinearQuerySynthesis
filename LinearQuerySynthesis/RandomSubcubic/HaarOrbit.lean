import LinearQuerySynthesis.RandomSubcubic.Cone
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # From unitary Haar orbits to unit-ball cone probabilities

There is no use of an independent Gaussian coordinate law. Right invariance
makes the cap probability constant over nonzero input directions; applying a
unitary preserves real volume on the unit ball. Fubini equates the two ways
of sampling the same event.
-/

namespace LinearQuerySynthesis.RandomSubcubic.HaarOrbit
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal InnerProductSpace

abbrev Space (q : ℕ) := EuclideanSpace ℂ (Fin q)
abbrev GroupU (q : ℕ) : Type := unitary (Space q →L[ℂ] Space q)

private theorem basis_at {q : ℕ} (j : Fin q) (x : Space q) (hx : ‖x‖ = 1) :
    ∃ b : OrthonormalBasis (Fin q) ℂ (Space q), b j = x := by
  let s : Set (Fin q) := {j}
  let v : Fin q → Space q := fun _ => x
  have hs : Orthonormal ℂ (s.domRestrict v) := by
    refine ⟨fun _ => hx, ?_⟩
    intro i k h
    exact False.elim (h (Subtype.ext (i.property.trans k.property.symm)))
  obtain ⟨b,hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  exact ⟨b, hb j rfl⟩

/-- The actual complex unitary group acts transitively on unit vectors. -/
theorem exists_send {q : ℕ} (j : Fin q) (x y : Space q) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ g : GroupU q, g.val x = y := by
  obtain ⟨a,ha⟩ := basis_at j x hx
  obtain ⟨b,hb⟩ := basis_at j y hy
  let f := a.equiv b (Equiv.refl _)
  refine ⟨Unitary.linearIsometryEquiv.symm f, ?_⟩
  change f x = y
  rw [← ha, ← hb]
  exact a.equiv_apply_basis b (Equiv.refl _) j

/-- Volume on the underlying real inner product space is preserved by a
complex unitary, by restriction of scalars of its real linear equivalence. -/
theorem preserves_volume {q : ℕ} [MeasurableSpace (Space q)] [BorelSpace (Space q)]
    (g : GroupU q) : MeasurePreserving g.val volume volume := by
  let f : Space q ≃ₗᵢ[ℂ] Space q := Unitary.linearIsometryEquiv g
  let e : Space q ≃ₗᵢ[ℝ] Space q :=
    {f.toLinearEquiv.restrictScalars ℝ with norm_map' := f.norm_map}
  exact e.measurePreserving

private def cone {q : ℕ} (z : Space q) (c : ℝ) : Set (Space q) :=
  {y | c * ‖y‖ < ‖inner ℂ z y‖}

private theorem cone_meas {q : ℕ} [MeasurableSpace (Space q)] [BorelSpace (Space q)]
    (z : Space q) (c : ℝ) : MeasurableSet (cone z c) :=
  (isOpen_lt (continuous_const.mul continuous_norm) ((Continuous.inner (𝕜 := ℂ) continuous_const continuous_id).norm)).measurableSet

private theorem cone_scale {q : ℕ} (z y : Space q) (c d : ℝ) (hd : 0 < d) :
    ((d:ℂ) • y) ∈ cone z c ↔ y ∈ cone z c := by
  simp only [cone, Set.mem_ofPred_eq, norm_smul, inner_smul_right, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  rw [← mul_left_comm, mul_lt_mul_iff_right₀ hd]

variable {q : ℕ} [MeasurableSpace (Space q)] [BorelSpace (Space q)]
    [MeasurableSpace (GroupU q)] [BorelSpace (GroupU q)]
    [MeasurableMul (GroupU q)]

omit [MeasurableMul (GroupU q)] in
private theorem joint : Measurable (fun p : GroupU q × Space q => p.1.val p.2) :=
  ((continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd).measurable

private theorem orbit_const (μ : Measure (GroupU q)) [μ.IsMulRightInvariant]
    (j : Fin q) (x z y : Space q) (hx : ‖x‖ = 1) (hy : y ≠ 0) (c : ℝ) :
    μ {g | g.val y ∈ cone z c} = μ {g | g.val x ∈ cone z c} := by
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let y' : Space q := ((‖y‖⁻¹:ℝ):ℂ) • y
  have hs : ‖y'‖ = 1 := by simp [y', norm_smul, hp.ne']
  obtain ⟨u,hu⟩ := exists_send j x y' hx hs
  have hu' : (‖y‖:ℂ) • u.val x = y := by
    rw [hu]; simp [y', smul_smul, hp.ne']
  have he : {g : GroupU q | g.val y ∈ cone z c} =
      (· * u) ⁻¹' {g : GroupU q | g.val x ∈ cone z c} := by
    ext g
    change (g.val y ∈ cone z c) ↔ g.val (u.val x) ∈ cone z c
    conv_lhs => rw [← hu', map_smul]
    exact cone_scale _ _ _ _ hp
  rw [he]
  apply (measurePreserving_mul_right μ u).measure_preimage
  apply MeasurableSet.nullMeasurableSet
  exact (cone_meas z c).preimage (joint.comp (measurable_id.prodMk measurable_const))

/-- Exact Haar-orbit/unit-ball identity. This holds for every threshold and
does not assume the cap probability or positivity of any numerator. -/
theorem orbit_ball (μ : Measure (GroupU q)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (j : Fin q) (x z : Space q) (hx : ‖x‖ = 1) (c : ℝ) :
    μ {g | c < ‖inner ℂ z (g.val x)‖} * volume (ball (0 : Space q) 1) =
      volume {y : Space q | y ∈ ball 0 1 ∧ c * ‖y‖ < ‖inner ℂ z y‖} := by
  let _ : Nonempty (Fin q) := ⟨j⟩
  let B := ball (0 : Space q) 1
  let ν : Measure (Space q) := volume.restrict B
  let S : Set (GroupU q × Space q) := (fun p => p.1.val p.2) ⁻¹' cone z c
  have hS : MeasurableSet S := (cone_meas z c).preimage joint
  have hp (g : GroupU q) : ν (Prod.mk g ⁻¹' S) = ν (cone z c) := by
    have hv := preserves_volume g
    have H : g.val ⁻¹' B = B := by
      ext y
      simp [B, Unitary.norm_map]
    have hr := hv.restrict_preimage (show MeasurableSet B from measurableSet_ball)
    rw [H] at hr
    exact hr.measure_preimage (cone_meas z c).nullMeasurableSet
  have hc : ∀ᵐ y ∂ν, μ ((fun g : GroupU q => (g,y)) ⁻¹' S) = μ {g | g.val x ∈ cone z c} := by
    apply ae_restrict_of_ae
    filter_upwards [(volume : Measure (Space q)).ae_ne 0] with y hy
    exact orbit_const μ j x z y hx hy c
  have hprod : μ {g | g.val x ∈ cone z c} * ν univ = ν (cone z c) := by
    calc
      _ = ∫⁻ _ : Space q, μ {g | g.val x ∈ cone z c} ∂ν := (lintegral_const _).symm
      _ = (μ.prod ν) S := (lintegral_congr_ae (hc.mono (fun y he => he.symm))).trans (Measure.prod_apply_symm hS).symm
      _ = ∫⁻ _ : GroupU q, ν (cone z c) ∂μ :=
        (Measure.prod_apply hS).trans (lintegral_congr_ae (ae_of_all _ hp))
      _ = _ := by simp
  have hg : {g : GroupU q | g.val x ∈ cone z c} = {g | c < ‖inner ℂ z (g.val x)‖} := by
    ext g
    simp [cone, Unitary.norm_map, hx]
  rw [hg] at hprod
  calc
    _ = ν (cone z c) := by simpa only [ν, B, Measure.restrict_apply_univ] using hprod
    _ = volume (cone z c ∩ B) := Measure.restrict_apply (cone_meas z c)
    _ = _ := by rw [inter_comm]; rfl

/-- Explicit cap probability for unit vectors, derived from Haar invariance
and the elementary ball covering, with no spherical marginal as hypothesis. -/
theorem coordinate_bound (μ : Measure (GroupU q)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (j : Fin q) (x z : Space q) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    μ.real {g | 1/16 < ‖inner ℂ z (g.val x)‖} ≤ 4*(575/576:ℝ)^q := by
  have h := congrArg ENNReal.toReal (orbit_ball μ j x z hx (1/16))
  rw [ENNReal.toReal_mul] at h
  have hh := Cone.volume_cap q z hz (volume : Measure (Space q))
  have vp : 0 < volume.real (ball (0:Space q) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  apply (mul_le_mul_iff_left₀ vp).mp
  change ((μ _).toReal * (volume (ball (0:Space q) 1)).toReal) ≤ _
  rw [h]
  simpa only [measureReal_def, one_div, div_eq_inv_mul, mul_one] using hh

/-- Haar block-norm tail, now with the coordinate probability discharged. -/
theorem compressed_tail (μ : Measure (GroupU q)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (s : ℕ) (hq : 4096 ≤ q) (small : 32768*s ≤ q)
    (J Y : Space s →L[ℂ] Space q) (hj : ‖J‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    μ.real {g | 1/8 < ‖(ContinuousLinearMap.adjoint J).comp (g.val.comp Y)‖} ≤
      Real.exp (-(q:ℝ)/1024) := by
  apply Cone.compressed_tail μ q s hq small (fun g => g.val) J Y hj hy
  intro x z hx hz
  simp_rw [norm_inner_symm (x := (↑(_ : GroupU q) : Space q →L[ℂ] Space q) x) (y := z)]
  exact coordinate_bound μ ⟨0, by omega⟩ x z hx hz

end
end LinearQuerySynthesis.RandomSubcubic.HaarOrbit
