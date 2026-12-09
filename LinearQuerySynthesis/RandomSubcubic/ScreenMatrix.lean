import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import LinearQuerySynthesis.RandomSubcubic.Screen

/-! # Schatten trace test for an actual finite matrix

The norm in this file is the Euclidean operator norm. The proof uses unitary
diagonalisation and nonnegative eigenvalues. It neither estimates nor computes
a numerical matrix root. -/

namespace LinearQuerySynthesis.RandomSubcubic.ScreenMatrix
open Matrix
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem psd_trace_squeeze {X : Matrix σ σ ℂ} (hX : X.PosSemidef) :
    ‖X‖ ≤ X.trace.re ∧ X.trace.re ≤ Fintype.card σ * ‖X‖ := by
  classical
  have hnorm : ‖X‖ = ‖(RCLike.ofReal ∘ hX.1.eigenvalues : σ → ℂ)‖ := by
    conv_lhs => rw [hX.1.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  have htr : X.trace.re = ∑ i, hX.1.eigenvalues i := by
    rw [hX.1.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  have hentry (i : σ) : ‖(RCLike.ofReal ∘ hX.1.eigenvalues : σ → ℂ) i‖ =
      hX.1.eigenvalues i := by
    simp only [Function.comp_apply, RCLike.norm_ofReal, abs_of_nonneg (hX.eigenvalues_nonneg i)]
  rw [htr, hnorm]
  constructor
  · refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hX.eigenvalues_nonneg i)).2 ?_
    intro i
    rw [hentry]
    exact Finset.single_le_sum (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)
  · calc
      _ ≤ ∑ _ : σ, ‖(RCLike.ofReal ∘ hX.1.eigenvalues : σ → ℂ)‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [← hentry i]
        exact norm_le_pi_norm _ i
      _ = _ := by simp

/-- The exact trace test in the Appendix. -/
noncomputable def moment (D : Matrix σ σ ℂ) (u : ℕ) : ℝ :=
  ((Dᴴ * D)^u).trace.re

theorem schatten_squeeze (D : Matrix σ σ ℂ) (u : ℕ) (hu : u ≠ 0) :
    ‖D‖^(2*u) ≤ moment D u ∧ moment D u ≤ Fintype.card σ * ‖D‖^(2*u) := by
  have hpos := Matrix.posSemidef_conjTranspose_mul_self D
  have hpow := psd_trace_squeeze (hpos.pow u)
  have her : IsSelfAdjoint (Dᴴ * D) := Matrix.isHermitian_iff_isSelfAdjoint.mp hpos.1
  have hn : ‖(Dᴴ * D)^u‖ = ‖D‖^(2*u) := by
    rw [CFC.norm_pow ℝ _ _ hu her, Matrix.l2_opNorm_conjTranspose_mul_self, pow_mul, sq]
  simpa only [moment, hn] using hpow

/-- Perturbation at most 1/64 passes all 1/4-good blocks. The choice
u=4k exactly absorbs the dimension factor from the trace upper bound. -/
theorem good_passes {D R : Matrix σ σ ℂ} (k : ℕ) (hk : 0 < k)
    (hs : Fintype.card σ ≤ 2^k) (hD : ‖D‖ ≤ 1/4) (herr : ‖R - D‖ ≤ 1/64) :
    moment R (4*k) < (3/8:ℝ)^(8*k) := by
  have hR : ‖R‖ ≤ 17/64 := by
    have := norm_sub_norm_le R D
    linarith
  have htr := (schatten_squeeze R (4*k) (by omega)).2
  rw [show 2*(4*k) = 8*k by omega] at htr
  have hnat : Fintype.card σ * 17^(8*k) < 24^(8*k) := by
    calc _ ≤ 2^k * 17^(8*k) := Nat.mul_le_mul_right _ hs
         _ = (2 * 17^8)^k := by rw [Nat.mul_pow, Nat.pow_mul]
         _ < (24^8)^k := Nat.pow_lt_pow_left (by decide) (by omega)
         _ = _ := (Nat.pow_mul _ _ _).symm
  have hreal : (Fintype.card σ : ℝ) * 17^(8*k) < 24^(8*k) := by exact_mod_cast hnat
  calc
    _ ≤ Fintype.card σ * ‖R‖^(8*k) := htr
    _ ≤ Fintype.card σ * (17/64:ℝ)^(8*k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR _) (by positivity)
    _ < (3/8:ℝ)^(8*k) := by
      rw [show (3/8:ℝ) = 24/64 by norm_num, div_pow, div_pow, ← mul_div_assoc]
      exact div_lt_div_of_pos_right hreal (by positivity)

/-- Every passing rounded-matrix screen certifies the *exact* block norm < 1/2,
including when perturbation changes the choice between near-threshold words. -/
theorem pass_certifies {D R : Matrix σ σ ℂ} (u : ℕ) (hu : u ≠ 0)
    (herr : ‖R - D‖ ≤ 1/64) (hpass : moment R u < (3/8:ℝ)^(2*u)) :
    ‖D‖ < 1/2 := by
  have h := (schatten_squeeze R u hu).1.trans_lt hpass
  have hR : ‖R‖ < 3/8 := by
    by_contra! hn
    exact (not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hn _)) h
  have hd := norm_sub_norm_le D R
  rw [norm_sub_rev] at hd
  linarith

/-- The executable integer comparison is equivalent to comparing the real trace,
provided its dyadic arithmetic supplied the exact numerator and denominator. -/
theorem accepts_iff {D : Matrix σ σ ℂ} {u num den : ℕ} (hd : 0 < den)
    (hval : moment D u = (num:ℝ)/den) :
    Screen.accepts (2*u) num den = true ↔ moment D u < (3/8:ℝ)^(2*u) := by
  rw [hval, show (3/8:ℝ) = 24/64 by norm_num, div_pow,
      div_lt_div_iff₀ (by exact_mod_cast hd) (by positivity)]
  simp only [Screen.accepts, decide_eq_true_eq]
  rw [mul_comm (num:ℝ)]
  exact_mod_cast Iff.rfl

variable {α : Type*}

private theorem sumFloor_le (xs : List α) (f : α → ℝ) (h : ∀ x, 0 ≤ f x) :
    (Screen.scoreSum (fun x => ⌊f x⌋₊) xs : ℝ) ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp [Screen.scoreSum]
  | cons x xs ih =>
    simpa [Screen.scoreSum] using add_le_add (Nat.floor_le (h x)) ih

private theorem scaleSum (xs : List α) (c : ℝ) (f : α → ℝ) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

/-- The matrix-level finite-Markov step, with the real trace of each actual
candidate and without a discretisation assumption on the candidate matrices.
The only input on the law is its mean moment estimate, written without division
so multiplicities from the (potentially non-injective) word map are retained. -/
theorem word_bad_quarter (xs : List α) (D : α → Matrix σ σ ℂ) (k : ℕ)
    (hk : 0 < k) (hs : Fintype.card σ ≤ 2^k)
    (hm : (64:ℝ)^(3*k) * (xs.map fun x => moment (D x) (3*k)).sum ≤
      (2*(Fintype.card σ:ℝ)+1)*xs.length) :
    4 * Screen.badCount (fun x => decide (1/4 < ‖D x‖)) xs ≤ xs.length := by
  classical
  let t := 3*k
  have ht : t ≠ 0 := by dsimp [t]; omega
  let score (x : α) := (64:ℝ)^t * moment (D x) t
  have hpos (x : α) : 0 ≤ score x :=
    mul_nonneg (by positivity) ((by positivity : 0 ≤ ‖D x‖^(2*t)).trans
      (schatten_squeeze (D x) t ht).1)
  apply Screen.design_bad_quarter xs _ (fun x => ⌊score x⌋₊) hs hk
  · have hf := sumFloor_le xs score hpos
    dsimp only [score] at hf
    rw [scaleSum] at hf
    have hreal : (Screen.scoreSum (fun x => ⌊score x⌋₊) xs : ℝ) ≤
        (((2*Fintype.card σ+1)*xs.length : ℕ) : ℝ) := by
      push_cast
      exact hf.trans hm
    exact Nat.cast_le.mp hreal
  · intro x _ hx
    have hx' : (1:ℝ)/4 < ‖D x‖ := by simpa using hx
    apply Nat.le_floor
    push_cast
    calc
      (4:ℝ)^(3*k) = 64^t * (1/4:ℝ)^(2*t) := by
        rw [pow_mul (1/4:ℝ) 2 t, ← mul_pow]
        norm_num [t]
      _ ≤ 64^t * ‖D x‖^(2*t) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hx'.le _) (by positivity)
      _ ≤ score x := mul_le_mul_of_nonneg_left (schatten_squeeze (D x) t ht).1 (by positivity)

/-- From the two analytic inputs in the Appendix to the actual finite-word
failure bound. H is the Haar mean and tail bounds the Haar event. The third
hypothesis is the scalar consequence of moment-channel closeness, with exactly
the manuscript's `xi s^t` error, xi = (64s)^(-t). No Haar law or design is
postulated globally by this file. -/
theorem design_to_bad_quarter (xs : List α) (D : α → Matrix σ σ ℂ) (k : ℕ)
    (hk : 0 < k) (hs : Fintype.card σ ≤ 2^k) (hs0 : 0 < Fintype.card σ)
    (H tail : ℝ) (htail : tail ≤ 1/64^(3*k))
    (hHaar : H ≤ (Fintype.card σ : ℝ)*(1/64^(3*k) + tail))
    (hdesign : (xs.map fun x => moment (D x) (3*k)).sum ≤
      xs.length * (H + (Fintype.card σ : ℝ)^(3*k) / (64*(Fintype.card σ : ℝ))^(3*k))) :
    4 * Screen.badCount (fun x => decide (1/4 < ‖D x‖)) xs ≤ xs.length := by
  apply word_bad_quarter xs D k hk hs
  let s : ℝ := Fintype.card σ
  let scale : ℝ := 64^(3*k)
  have hp : 0 < scale := by dsimp [scale]; positivity
  have hsreal : 0 < s := by dsimp only [s]; exact_mod_cast hs0
  have hcancel : s^(3*k)/(64*s)^(3*k) = 1/scale := by
    rw [mul_pow]
    dsimp only [scale]
    field_simp [ne_of_gt hsreal]
  change (xs.map fun x => moment (D x) (3*k)).sum ≤
      xs.length * (H + s^(3*k) / (64*s)^(3*k)) at hdesign
  rw [hcancel] at hdesign
  have hH : H ≤ s*(1/scale+1/scale) :=
    hHaar.trans (mul_le_mul_of_nonneg_left (add_le_add_right htail _) hsreal.le)
  change scale * _ ≤ (2*s+1) * xs.length
  calc
    _ ≤ scale * (xs.length * (H + 1/scale)) :=
      mul_le_mul_of_nonneg_left hdesign hp.le
    _ ≤ scale * (xs.length * (s*(1/scale+1/scale) + 1/scale)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_left hH _) (by positivity)) hp.le
    _ = _ := by field_simp [hp.ne']; ring

open MeasureTheory

/-- The Haar expectation split as an actual Bochner integral. In fact the
identity holds for *any* probability law on contraction-valued candidates. The
only distribution-specific input is the probability of the norm tail; the
argument does not assume the desired moment estimate. -/
theorem haar_moment_split [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (D : α → Matrix σ σ ℂ) {t : ℕ} (ht : t ≠ 0)
    (hc : ∀ x, ‖D x‖ ≤ 1)
    (hi : Integrable (fun x => moment (D x) t) μ)
    (hset : MeasurableSet {x | 1/8 < ‖D x‖}) :
    ∫ x, moment (D x) t ∂μ ≤
      (Fintype.card σ : ℝ) * (1/64^t + μ.real {x | 1/8 < ‖D x‖}) := by
  classical
  let A : Set α := {x | 1/8 < ‖D x‖}
  let s : ℝ := Fintype.card σ
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  let a : ℝ := 1/64^t
  have ha : 0 ≤ a := by positivity
  have indInt : Integrable (A.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const 1).indicator hset
  have henv : Integrable (fun x => s * (a + A.indicator (fun _ => (1:ℝ)) x)) μ :=
    ((integrable_const a).add indInt).const_mul s
  have hpoint (x : α) : moment (D x) t ≤ s * (a + A.indicator (fun _ => (1:ℝ)) x) := by
    apply (schatten_squeeze (D x) t ht).2.trans
    apply mul_le_mul_of_nonneg_left _ hs
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h]
      have hx := pow_le_pow_left₀ (norm_nonneg _) (hc x) (2*t)
      simp only [one_pow] at hx
      linarith
    · rw [Set.indicator_of_notMem h, add_zero]
      have hx : ‖D x‖ ≤ 1/8 := by simpa [A] using h
      calc
        _ ≤ (1/8:ℝ)^(2*t) := pow_le_pow_left₀ (norm_nonneg _) hx _
        _ = a := by rw [pow_mul, show (1/8:ℝ)^2=1/64 by norm_num, div_pow]; simp [a]
  calc
    _ ≤ ∫ x, s * (a + A.indicator (fun _ => (1:ℝ)) x) ∂μ := integral_mono hi henv hpoint
    _ = _ := by
      have Hind : (∫ x, A.indicator (fun _ => (1:ℝ)) x ∂μ) = μ.real A :=
        integral_indicator_one (μ := μ) (s := A) hset
      rw [integral_const_mul, integral_add (integrable_const a) indInt, integral_const, Hind]
      simp [s, a, A]

end LinearQuerySynthesis.RandomSubcubic.ScreenMatrix
