import LinearQuerySynthesis.RandomSubcubic.TwirlTrace
import LinearQuerySynthesis.RandomSubcubic.ScreenMatrix
import LinearQuerySynthesis.Channels.KrausDiamond
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Transfer from a diamond bound on the t-copy twirls

This file uses the trace norm and diamond norm of the host oracle project,
including its proved finite-dimensional trace-norm duality inequality. -/
namespace LinearQuerySynthesis.RandomSubcubic.TwirlChannel
open Matrix Channels TwirlTrace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

theorem induced_of_diamond (F : Matrix τ τ ℂ →ₗ[ℂ] Matrix τ τ ℂ) {c : ℝ}
    (hc : 0 ≤ c) (h : DiamondNormLE F c) (A : Matrix τ τ ℂ) :
    traceNorm (F A) ≤ c * traceNorm A := by
  let e : (τ × Unit) ≃ τ := Equiv.prodPUnit _
  let B := A.submatrix e e
  have heq : (ampliation F Unit B).submatrix e.symm e.symm = F A := by
    ext i j
    rfl
  calc
    _ = traceNorm ((ampliation F Unit B).submatrix e.symm e.symm) := by rw [heq]
    _ ≤ traceNorm (ampliation F Unit B) := traceNorm_submatrix_le _ _ _
    _ ≤ c * traceNorm B := h Unit B
    _ ≤ c * traceNorm A := mul_le_mul_of_nonneg_left (traceNorm_submatrix_le _ _ _) hc

theorem psd_traceNorm_le_trace (X : Matrix τ τ ℂ) (h : X.PosSemidef) :
    traceNorm X ≤ X.trace.re := (Channels.traceNorm_of_posSemidef X h).le

theorem input_traceNorm (Y : Matrix τ σ ℂ) (hY : ‖Y‖ ≤ 1) (t : ℕ) :
    traceNorm (tensor (Y*Yᴴ) t) ≤ (Fintype.card σ : ℝ)^t := by
  have hg := Matrix.posSemidef_conjTranspose_mul_self (tensor Y t)ᴴ
  rw [Matrix.conjTranspose_conjTranspose] at hg
  have hgram : (tensor (Y*Yᴴ) t).PosSemidef := by rw [tensor_mul, tensor_star]; exact hg
  have hbase := Matrix.posSemidef_conjTranspose_mul_self Y
  have hs := (ScreenMatrix.psd_trace_squeeze hbase).2
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hs
  have hn : ‖Y‖*‖Y‖ ≤ 1 := by nlinarith [norm_nonneg Y]
  have htr : (Yᴴ*Y).trace.re ≤ Fintype.card σ := by
    simpa using hs.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have hreal : (Yᴴ*Y).trace = ((Yᴴ*Y).trace.re : ℂ) := by
    apply Complex.ext <;> simp [(Complex.nonneg_iff.mp hbase.trace_nonneg).2]
  apply (psd_traceNorm_le_trace _ hgram).trans
  rw [trace_tensor, Matrix.trace_mul_comm Y, hreal, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact pow_le_pow_left₀ (Complex.nonneg_iff.mp hbase.trace_nonneg).1 htr _

/-- Any t-copy twirl difference with full diamond norm at most xi changes
the cyclic witness's test by at most xi*s^t, for the actual (Y Y†)^⊗t and
the actual observable P†⊗t·cyclic·P⊗t. -/
theorem diamond_test (P : Matrix σ τ ℂ) (hP : P*Pᴴ=1)
    (Y : Matrix τ σ ℂ) (hY : ‖Y‖ ≤ 1) (g : ℕ)
    (Δ : Matrix (Slots τ (g+1)) (Slots τ (g+1)) ℂ →ₗ[ℂ]
      Matrix (Slots τ (g+1)) (Slots τ (g+1)) ℂ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hΔ : DiamondNormLE Δ ξ) :
    ‖(Δ (tensor (Y*Yᴴ) (g+1)) * test P g).trace‖ ≤ ξ*(Fintype.card σ : ℝ)^(g+1) := by
  let X := tensor (Y*Yᴴ) (g+1)
  have hp := test_norm_le_one P hP g
  have hn := norm_trace_mul_le (test P g) (Δ X)
  rw [norm_toOp] at hn
  rw [Matrix.trace_mul_comm]
  calc
    _ ≤ ‖test P g‖ * traceNorm (Δ X) := hn
    _ ≤ 1 * traceNorm (Δ X) := mul_le_mul_of_nonneg_right hp (traceNorm_nonneg _)
    _ ≤ ξ * traceNorm X := by simpa only [one_mul] using induced_of_diamond Δ hξ hΔ X
    _ ≤ _ := mul_le_mul_of_nonneg_left (input_traceNorm Y hY _) hξ

open MeasureTheory
variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
abbrev Space (τ : Type) (t : ℕ) := Matrix (Slots τ t) (Slots τ t) ℂ

noncomputable def walkTwirl (W : ι → Matrix τ τ ℂ) (t : ℕ) :
    Space τ t →ₗ[ℂ] Space τ t :=
  (Fintype.card ι : ℂ)⁻¹ • ∑ i, conjMap (tensor (W i) t)

noncomputable def lawTwirl (μ : Measure Ω) (Q : Ω → Matrix τ τ ℂ) (t : ℕ)
    (hi : ∀ X, Integrable (fun z => conjMap (tensor (Q z) t) X) μ) :
    Space τ t →ₗ[ℂ] Space τ t where
  toFun X := ∫ z, conjMap (tensor (Q z) t) X ∂μ
  map_add' X Z := by simp only [map_add]; exact integral_add (hi _) (hi _)
  map_smul' c X := by simp only [map_smul, RingHom.id_apply]; exact integral_smul ..

noncomputable def probe (T : Matrix τ τ ℂ) : Matrix τ τ ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => (X*T).trace
      map_add' := by intros; simp [Matrix.add_mul]
      map_smul' := by intros; simp }

theorem point_probe (P : Matrix σ τ ℂ) (Q : Matrix τ τ ℂ) (Y : Matrix τ σ ℂ) (g : ℕ) :
    (probe (test P g) (conjMap (tensor Q (g+1)) (tensor (Y*Yᴴ) (g+1)))).re =
       ScreenMatrix.moment (P*Q*Y) (g+1) := by
  change ((tensor Q _ * tensor (Y*Yᴴ) _ * (tensor Q _)ᴴ) * test P g).trace.re = _
  rw [← tensor_star, ← tensor_mul, ← tensor_mul]
  exact congrArg Complex.re (twirl_witness P Q Y g).symm

/-- Comparison of the *actual* finite uniform moment and Haar moment from
the t-copy BHH diamond estimate. The continuous law need not be Haar for this
implication; the finite word family need not contain distinct matrices. -/
theorem walk_vs_law [Nonempty ι] (P : Matrix σ τ ℂ) (hP : P*Pᴴ=1)
    (Y : Matrix τ σ ℂ) (hY : ‖Y‖ ≤ 1) (g : ℕ) (W : ι → Matrix τ τ ℂ)
    (μ : Measure Ω) (Q : Ω → Matrix τ τ ℂ)
    (hi : ∀ X, Integrable (fun z => conjMap (tensor (Q z) (g+1)) X) μ)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hD : DiamondNormLE (walkTwirl W (g+1) - lawTwirl μ Q (g+1) hi) ξ) :
    (∑ i, ScreenMatrix.moment (P*W i*Y) (g+1)) ≤ (Fintype.card ι : ℝ) *
      ((∫ z, ScreenMatrix.moment (P*Q z*Y) (g+1) ∂μ) + ξ*(Fintype.card σ:ℝ)^(g+1)) := by
  let X := tensor (Y*Yᴴ) (g+1)
  let T := test P g
  let f := probe T
  have he := diamond_test P hP Y hY g _ hξ hD
  have hlaw :
      (f (lawTwirl μ Q (g+1) hi X)).re =
        ∫ z, ScreenMatrix.moment (P*Q z*Y) (g+1) ∂μ := by
    change (f (∫ z, conjMap (tensor (Q z) (g+1)) X ∂μ)).re = _
    rw [← f.integral_comp_comm (hi X)]
    change RCLike.re (∫ z, f (conjMap (tensor (Q z) (g+1)) X) ∂μ) = _
    rw [← integral_re (f.integrable_comp (hi X))]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => point_probe P (Q z) Y g
  have he' : (f (walkTwirl W (g+1) X)).re ≤ (f (lawTwirl μ Q (g+1) hi X)).re +
      ξ*(Fintype.card σ : ℝ)^(g+1) := by
    change ‖f ((walkTwirl W (g+1) - lawTwirl μ Q (g+1) hi) X)‖ ≤ _ at he
    rw [LinearMap.sub_apply, map_sub] at he
    have := (Complex.re_le_norm _).trans he
    rw [Complex.sub_re] at this
    linarith
  rw [hlaw] at he'
  have hw : (f (walkTwirl W (g+1) X)).re =
      (∑ i, ScreenMatrix.moment (P*W i*Y) (g+1)) / (Fintype.card ι : ℝ) := by
    simp only [walkTwirl, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    change (((Fintype.card ι : ℂ)⁻¹) * ∑ i, f (conjMap (tensor (W i) _) X)).re = _
    rw [show (Fintype.card ι : ℂ)⁻¹ = Complex.ofReal ((Fintype.card ι : ℝ)⁻¹) by simp,
        Complex.re_ofReal_mul, Complex.re_sum, div_eq_inv_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => point_probe P (W i) Y g
  rw [hw, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at he'
  rwa [mul_comm] at he'

end LinearQuerySynthesis.RandomSubcubic.TwirlChannel
