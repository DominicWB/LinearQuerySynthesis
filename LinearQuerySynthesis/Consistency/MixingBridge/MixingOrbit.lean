import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.Normed.Group.Real
import LinearQuerySynthesis.Consistency.MixingU1

/-!
# Orbit energy transfer and eleven-slot spectral bounds on `SU(4)`

This module packages the scalar-to-representation spectral transfer on compact
groups and its application to the eleven determinant-one physical gate slots in
`SU(4)`. Every nonzero eigenvector of the eleven-slot average orthogonal to the
invariant vectors yields a continuous, square-integrable, mean-zero scalar
eigenfunction of the unnormalized Bourgain-Gamburd Hecke operator on `SU(4)`,
while the idle slot (slot 8) gives the normalized lower bound `-9 / 11`.
-/

open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section
namespace LinearQuerySynthesis.RandomSubcubic.Published

section OrbitTransfer

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (μ : Measure G) [IsProbabilityMeasure μ]
  (ρ : G → V ≃ₗᵢ[ℂ] V)
  (hc : ∀ x, Continuous fun g => ρ g x)
include hc

omit [Group G] [IsTopologicalGroup G] [CompleteSpace V] in
/-- A finite orthonormal basis recovers a vector's squared norm from its scalar orbit functions. -/
private theorem orbit_parseval {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ V) (x : V) :
    (∑ i, ∫ g, ‖⟪b i, ρ g x⟫_ℂ‖ ^ 2 ∂μ) = ‖x‖ ^ 2 := by
  rw [← integral_finsetSum]
  · simp [b.sum_sq_norm_inner_right]
  · intro i _
    exact ((continuous_const.inner (hc x)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

omit [IsTopologicalGroup G] in
/-- The scalar Poincaré inequality for right translates transfers with the same constant
to the orbit of each vector of Haar mean zero. The generator tuple may contain repetitions. -/
theorem orbit_poincare {ι κ : Type*} [Fintype ι] [Fintype κ] (b : OrthonormalBasis ι ℂ V)
    (act : ∀ g h x, ρ (g * h) x = ρ g (ρ h x)) (s : κ → G) (c : ℝ)
    (scalar : ∀ f : G → ℂ, Continuous f → (∫ g, f g ∂μ) = 0 →
      c * (∫ g, ‖f g‖ ^ 2 ∂μ) ≤ ∑ j, ∫ g, ‖f (g * s j) - f g‖ ^ 2 ∂μ)
    (v : V) (mean : (∫ g, ρ g v ∂μ) = 0) :
    c * ‖v‖ ^ 2 ≤ ∑ j, ‖ρ (s j) v - v‖ ^ 2 := by
  classical
  have hI := (hc v).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have zero (i : ι) : (∫ g, ⟪b i, ρ g v⟫_ℂ ∂μ) = 0 := by
    change (∫ g, (innerSL ℂ (b i)) (ρ g v) ∂μ) = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hI, mean, map_zero]
  have each (i : ι) := scalar (fun g => ⟪b i, ρ g v⟫_ℂ) (continuous_const.inner (hc v)) (zero i)
  have step (i : ι) (j : κ) (g : G) :
      ⟪b i, ρ (g * s j) v⟫_ℂ - ⟪b i, ρ g v⟫_ℂ = ⟪b i, ρ g (ρ (s j) v - v)⟫_ℂ := by
    rw [act, map_sub, inner_sub_right]
  calc
    c * ‖v‖ ^ 2 = ∑ i, c * ∫ g, ‖⟪b i, ρ g v⟫_ℂ‖ ^ 2 ∂μ := by
      rw [← Finset.mul_sum, orbit_parseval μ ρ hc b v]
    _ ≤ ∑ i, ∑ j, ∫ g, ‖⟪b i, ρ (g * s j) v⟫_ℂ - ⟪b i, ρ g v⟫_ℂ‖ ^ 2 ∂μ :=
      Finset.sum_le_sum fun i _ => each i
    _ = ∑ j, ‖ρ (s j) v - v‖ ^ 2 := by
      simp only [step]
      rw [Finset.sum_comm]
      simp only [orbit_parseval μ ρ hc b]

/-- The Haar orbit mean vanishes on vectors orthogonal to every invariant vector. -/
theorem orbit_mean_zero_of_orthogonal [μ.IsMulLeftInvariant]
    (act : ∀ g h x, ρ (g * h) x = ρ g (ρ h x)) (v : V)
    (orth : ∀ w : V, (∀ g, ρ g w = w) → ⟪w, v⟫_ℂ = 0) :
    (∫ g, ρ g v ∂μ) = 0 := by
  let w := ∫ g, ρ g v ∂μ
  have hI := (hc v).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have fix (h : G) : ρ h w = w := by
    change (ρ h).toContinuousLinearEquiv.toContinuousLinearMap (∫ g, ρ g v ∂μ) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hI]
    change (∫ g, ρ h (ρ g v) ∂μ) = ∫ g, ρ g v ∂μ
    simpa only [act] using (integral_mul_left_eq_self (μ := μ) (fun g => ρ g v) h)
  have zero (g : G) : ⟪w, ρ g v⟫_ℂ = 0 := by
    calc
      _ = ⟪ρ g w, ρ g v⟫_ℂ := by rw [fix]
      _ = ⟪w, v⟫_ℂ := (ρ g).inner_map_map w v
      _ = 0 := orth w fix
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change (innerSL ℂ w) (∫ g, ρ g v ∂μ) = 0
  rw [← ContinuousLinearMap.integral_comp_comm _ hI]
  simp only [innerSL_apply_apply, zero, integral_zero]

/-- An eigenvector of a finite average gives a nonzero scalar eigenfunction for the left
translates in the Bourgain-Gamburd Hecke operator. -/
theorem hecke_eigenfunction [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (one : ∀ x, ρ 1 x = x) (act : ∀ g h x, ρ (g * h) x = ρ g (ρ h x))
    {κ : Type*} [Fintype κ] (s : κ → G) (a : ℝ) (v : V) (hv : v ≠ 0)
    (orth : ∀ w : V, (∀ g, ρ g w = w) → ⟪w, v⟫_ℂ = 0)
    (eig : (∑ i, ρ (s i) v) = (a : ℂ) • v) :
    ∃ f : G → ℂ, Continuous f ∧ MemLp f 2 μ ∧ ¬(f =ᵐ[μ] 0) ∧ (∫ g, f g ∂μ) = 0 ∧
      ∀ g, (∑ i, f ((s i)⁻¹ * g)) = (a : ℂ) * f g := by
  let f (g : G) := ⟪v, ρ g v⟫_ℂ
  have hfc : Continuous f := continuous_const.inner (hc v)
  refine ⟨f, hfc, hfc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_, ?_, ?_⟩
  · intro hz
    have eq := (hfc.ae_eq_iff_eq (μ := μ) continuous_zero).mp hz
    have at1 := congrFun eq 1
    change ⟪v, ρ 1 v⟫_ℂ = 0 at at1
    rw [one] at at1
    exact hv (inner_self_eq_zero.mp at1)
  · have hm := orbit_mean_zero_of_orthogonal μ ρ hc act v orth
    have hi := (hc v).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    change (∫ g, (innerSL ℂ v) (ρ g v) ∂μ) = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hi, hm, map_zero]
  · intro g
    have each (i : κ) : f ((s i)⁻¹ * g) = ⟪ρ (s i) v, ρ g v⟫_ℂ := by
      change ⟪v, ρ ((s i)⁻¹ * g) v⟫_ℂ = _
      rw [← (ρ (s i)).inner_map_map v (ρ ((s i)⁻¹ * g) v), ← act, mul_inv_cancel_left]
    simp only [each, ← sum_inner, eig, inner_smul_left, Complex.conj_ofReal, f]

end OrbitTransfer

section PhysicalSlots

abbrev LocalSU := Matrix.specialUnitaryGroup Two ℂ

def liftSlot (j : Fin 11) : LocalSU := ⟨G11 j, g11_special j⟩

theorem liftSlot_idle : liftSlot 8 = 1 := by
  apply Subtype.ext
  change G11 8 = 1
  change (1 : ℂ) • (1 : Matrix Two Two ℂ) = 1
  simp

theorem liftSlot_inv (j : Fin 11) : (liftSlot j)⁻¹ = liftSlot (SampledCodes.inverseSlot j) :=
  Subtype.ext (g11_inverse j).symm

def inversePerm : Equiv.Perm (Fin 11) :=
  ⟨SampledCodes.inverseSlot, SampledCodes.inverseSlot, SampledCodes.inverse_involutive,
    SampledCodes.inverse_involutive⟩

instance instIsTopologicalGroupSpecialUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsTopologicalGroup (Matrix.specialUnitaryGroup ι ℂ) where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

instance instCompactSpaceSpecialUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] :
    CompactSpace (Matrix.specialUnitaryGroup ι ℂ) := by
  apply isCompact_iff_compactSpace.mp
  have hdet : Continuous (fun A : Matrix ι ι ℂ => A.det) := continuous_id.matrix_det
  have hclosed : IsClosed (Matrix.specialUnitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
    change IsClosed ((unitary (Matrix ι ι ℂ) : Set _) ∩ {A : Matrix ι ι ℂ | A.det = 1})
    exact (isClosed_unitary (R := Matrix ι ι ℂ)).inter (isClosed_eq hdet continuous_const)
  apply (isCompact_closedBall (0 : Matrix ι ι ℂ) 1).of_isClosed_subset hclosed
  intro A hA
  simpa only [Metric.mem_closedBall, dist_zero_right] using norm_le_one_of_mem_unitaryGroup hA.1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : LocalSU → V ≃ₗᵢ[ℂ] V) (one : ∀ x, ρ 1 x = x)

include one in
/-- The idle gate gives a lower bound on every real eigenvalue of the unnormalized eleven-slot sum. -/
theorem g11_idle_lower (v : V) (hv : v ≠ 0) (a : ℝ)
    (eig : (∑ j, ρ (liftSlot j) v) = (a : ℂ) • v) : -9 ≤ a := by
  classical
  let t := Finset.univ.erase (8 : Fin 11)
  have sum_eq : (∑ j ∈ t, ρ (liftSlot j) v) = ((a - 1 : ℝ) : ℂ) • v := by
    apply add_right_cancel (b := v)
    calc
      _ = ∑ j, ρ (liftSlot j) v := by
        simpa only [t, liftSlot_idle, one] using
          Finset.sum_erase_add Finset.univ (fun j => ρ (liftSlot j) v) (Finset.mem_univ (8 : Fin 11))
      _ = _ := by rw [eig, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, sub_add_cancel]
  have bound := norm_sum_le t (fun j => ρ (liftSlot j) v)
  rw [sum_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs] at bound
  have hcard : t.card = 10 := by decide
  simp only [LinearIsometryEquiv.norm_map, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_ofNat] at bound
  have habs : |a - 1| ≤ 10 := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp bound
  have lo := (abs_le.mp habs).1
  linarith

/-- The sum over the eleven lifts and their inverses counts every physical slot twice. -/
theorem g11_hecke_sum (f : LocalSU → ℂ) (g : LocalSU) :
    (∑ j, (f (liftSlot j * g) + f ((liftSlot j)⁻¹ * g))) =
      2 * ∑ j, f ((liftSlot j)⁻¹ * g) := by
  have perm := Equiv.sum_comp inversePerm (fun j => f (liftSlot j * g))
  simp only [liftSlot_inv]
  change (∑ j, (f (liftSlot j * g) + f (liftSlot (inversePerm j) * g))) =
    2 * ∑ j, f (liftSlot (inversePerm j) * g)
  rw [Finset.sum_add_distrib, perm, two_mul]

include one in
/-- Bourgain-Gamburd's scalar upper eigenvalue bound at 22 and the idle lower bound give
both sides of the normalized physical spectral estimate, uniformly in the representation. -/
theorem g11_local_eigenvalue [CompleteSpace V] [MeasurableSpace LocalSU] [BorelSpace LocalSU]
    (μ : Measure LocalSU) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (hc : ∀ x, Continuous fun g => ρ g x) (act : ∀ g h x, ρ (g * h) x = ρ g (ρ h x))
    (L : ℝ) (hL : L < 22)
    (published : ∀ f : LocalSU → ℂ, Continuous f → MemLp f 2 μ → ¬(f =ᵐ[μ] 0) →
      (∫ g, f g ∂μ) = 0 → ∀ b : ℝ,
      (∀ g, (∑ j, (f (liftSlot j * g) + f ((liftSlot j)⁻¹ * g))) = (b : ℂ) * f g) → b ≤ L)
    (v : V) (hv : v ≠ 0) (orth : ∀ w : V, (∀ g, ρ g w = w) → ⟪w, v⟫_ℂ = 0)
    (a : ℝ) (eig : (∑ j, ρ (liftSlot j) v) = (a : ℂ) • v) :
    -9 / 11 ≤ a / 11 ∧ a / 11 ≤ L / 22 ∧ L / 22 < 1 := by
  obtain ⟨f, cont, lp, nz, mean, he⟩ := hecke_eigenfunction μ ρ hc one act liftSlot a v hv orth eig
  have bound := published f cont lp nz mean (2 * a) (fun g => by
    rw [g11_hecke_sum, he, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc])
  have lower := g11_idle_lower ρ one v hv a eig
  exact ⟨by linarith, by linarith, by linarith⟩

end PhysicalSlots

end LinearQuerySynthesis.RandomSubcubic.Published
