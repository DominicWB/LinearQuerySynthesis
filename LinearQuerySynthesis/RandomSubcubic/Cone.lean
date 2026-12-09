import LinearQuerySynthesis.RandomSubcubic.SphereNet
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Fin.VecNotation

/-! A calibration of the Haar tail that avoids the beta-distribution identity.
Bound the complex cap by four translates of a slightly smaller real ball.
While this gives a weaker bound for one coordinate, the exponent still covers
the two quarter-nets at the previously fixed dyadic block fraction. -/
namespace LinearQuerySynthesis.RandomSubcubic.Cone
open MeasureTheory Metric Set Module

private def phases : Fin 4 → ℂ := ![1,-1,Complex.I,-Complex.I]
private theorem phase_unit (i : Fin 4) : ‖phases i‖ = 1 := by
  fin_cases i <;> simp [phases]

private theorem phase_detect (z:ℂ) (r:ℝ) (hr : 0 ≤ r) (big : r/16 < ‖z‖) :
    ∃ i, r/24 < (phases i * z).re := by
  by_contra! hf
  have h0 := hf 0
  have h1 := hf 1
  have h2 := hf 2
  have h3 := hf 3
  simp [phases, Complex.mul_re] at h0 h1 h2 h3
  have mag := (sq_lt_sq₀ (by positivity : (0:ℝ)≤r/16) (norm_nonneg z)).mpr big
  rw [Complex.sq_norm, Complex.normSq_apply] at mag
  nlinarith [mul_nonneg (sub_nonneg.mpr h0) (show 0 ≤ r/24 + z.re by linarith),
    mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ r/24 + z.im by linarith), sq_nonneg r]

private noncomputable def rad : ℝ := Real.sqrt (575/576)
private theorem rad_pos : 0 < rad := Real.sqrt_pos.mpr (by norm_num)
private theorem rad_sq : rad ^ 2 = 575/576 := Real.sq_sqrt (by norm_num)
private theorem rad_lt : rad < 1 := by nlinarith [rad_sq, rad_pos]

private theorem shifted {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x e:E) (he : ‖e‖ = 1) (hx : ‖x‖ < 1)
    (hcap : ‖x‖/24 < (inner ℂ x e).re) :
    x ∈ ball (((1:ℂ)/24) • e) rad := by
  rw [mem_ball, dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) rad_pos.le).mp
  rw [norm_sub_sq (𝕜:=ℂ), inner_smul_right, norm_smul, he, mul_one, rad_sq]
  norm_num [Complex.mul_re]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (norm_nonneg x), hx, hcap]

/-- The actual fixed-coordinate cone in a complex Hilbert space. Its reference
volume is the additive Haar measure of the whole unit ball. -/
theorem volume_cap (q : ℕ) (e : EuclideanSpace ℂ (Fin q)) (he : ‖e‖ = 1)
    [MeasurableSpace (EuclideanSpace ℂ (Fin q))] [BorelSpace (EuclideanSpace ℂ (Fin q))]
    (μ : Measure (EuclideanSpace ℂ (Fin q))) [μ.IsAddHaarMeasure] :
    μ.real {x | x ∈ ball 0 1 ∧ ‖x‖/16 < ‖inner ℂ e x‖} ≤
       (4*(575/576:ℝ)^q) * μ.real (ball 0 1) := by
  let E := EuclideanSpace ℂ (Fin q)
  let center := fun i => ((1:ℂ)/24) • (phases i • e)
  have hcenter (i : Fin 4) : ‖center i‖ = 1/24 := by
    simp [center, norm_smul, he, phase_unit]
  let balls := fun i => ball (center i) rad
  have capsub : {x | x ∈ ball 0 1 ∧ ‖x‖/16 < ‖inner ℂ e x‖} ⊆ ⋃ i, balls i := by
    rintro x ⟨h1,h2⟩
    rw [norm_inner_symm] at h2
    obtain ⟨i,hi⟩ := phase_detect _ _ (norm_nonneg x) h2
    refine mem_iUnion.mpr ⟨i, shifted x (phases i • e)
      (by rw [norm_smul, he, phase_unit, one_mul]) (by simpa using h1) ?_⟩
    simpa [inner_smul_right] using hi
  have balls_sub : (⋃ i, balls i) ⊆ ball (0 : E) 2 := by
    apply iUnion_subset
    intro i
    apply ball_subset_ball'
    rw [dist_zero_right, hcenter]
    linarith [rad_lt]
  have val (i : Fin 4) :
      μ.real (balls i) = (575/576:ℝ)^q * μ.real (ball 0 1) := by
    rw [show balls i = ball (center i) rad from rfl, measureReal_def,
      μ.addHaar_ball_of_pos _ rad_pos, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg rad_pos.le _)]
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin q)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin,
      pow_mul, rad_sq]
    rfl
  calc
    _ ≤ μ.real (⋃ i, balls i) :=
      measureReal_mono capsub (measure_ne_top_of_subset balls_sub measure_ball_lt_top.ne)
    _ ≤ _ := measureReal_iUnion_fintype_le _
    _ = _ := by simp only [val, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                           nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- The extra factor 4 in the geometric cap bound only changes the absolute
cutoff. The same c=1/32768 gives the same final exponent a=1/1024. -/
theorem weaken_net_prefactor {q s : ℕ} (hq : 4096 ≤ q) (small : 32768*s ≤ q) :
    (9:ℝ)^(4*s) * (4*(575/576:ℝ)^q) ≤ Real.exp (-(q:ℝ)/1024) := by
  have h9 : (9:ℝ) ≤ Real.exp 3 := by
    have h := Real.sum_le_exp_of_nonneg (show (0:ℝ)≤3 by norm_num) 4
    norm_num [Finset.sum_range_succ] at h
    linarith
  have h4 : (4:ℝ) ≤ Real.exp (3/2) := by
    have h := Real.sum_le_exp_of_nonneg (show (0:ℝ)≤3/2 by norm_num) 4
    norm_num [Finset.sum_range_succ] at h
    linarith
  have hb : (575/576:ℝ) ≤ Real.exp (-1/576) := by linarith [Real.add_one_le_exp (-1/576:ℝ)]
  have hqR : (4096:ℝ) ≤ q := by exact_mod_cast hq
  have hsR : (32768:ℝ)*s ≤ q := by exact_mod_cast small
  calc
    _ ≤ (Real.exp 3)^(4*s) * (Real.exp (3/2) * (Real.exp (-1/576))^q) := by gcongr
    _ = Real.exp (((4*s:ℕ):ℝ)*3 + (3/2+(q:ℝ)*(-1/576))) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
    _ ≤ _ := by apply Real.exp_le_exp.mpr; push_cast; linarith

/-- The geometric coordinate bound suffices in place of the sharper exact
Haar scalar marginal in the appendix. This is the same large-block tail
required by the trace moment induction. -/
theorem net_from_geometric {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (q s : ℕ)
    (hq : 4096 ≤ q) (small : 32768*s ≤ q)
    (A : Ω → EuclideanSpace ℂ (Fin s) →L[ℂ] EuclideanSpace ℂ (Fin s))
    (coord : ∀ x y : EuclideanSpace ℂ (Fin s), ‖x‖ = 1 → ‖y‖ = 1 →
      ν.real {w | (1:ℝ)/16 < ‖inner ℂ (A w x) y‖} ≤ 4*(575/576:ℝ)^q) :
    ν.real {w | (1:ℝ)/8 < ‖A w‖} ≤ Real.exp (-(q:ℝ)/1024) := by
  exact (SphereNet.norm_tail_raw ν s (by positivity) A coord).trans (weaken_net_prefactor hq small)

private theorem unit_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} (hx : x ≠ 0) (h1 : ‖x‖ ≤ 1) :
    ∃ (a : ℂ) (u : E), x = a • u ∧ ‖u‖ = 1 ∧ ‖a‖ ≤ 1 := by
  let a : ℂ := ‖x‖
  have hnorm : ‖a‖ = ‖x‖ := by simp [a]
  have ha : a ≠ 0 := by simpa [a] using hx
  refine ⟨a,a⁻¹ • x,?_,?_,hnorm.le.trans h1⟩
  · simp [smul_smul, ha]
  · rw [norm_smul, norm_inv, hnorm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Reduction for the genuine rectangular block: two contractions can be
put on either side of the random action at no probability cost, since each
of the two test vectors can be rescaled to unit norm. Thus this proof does
not need a polar extension of the columns. -/
theorem compressed_tail {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (q s : ℕ)
    (hq : 4096 ≤ q) (small : 32768*s ≤ q)
    (U : Ω → EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q))
    (J Y : EuclideanSpace ℂ (Fin s) →L[ℂ] EuclideanSpace ℂ (Fin q))
    (jle : ‖J‖ ≤ 1) (yle : ‖Y‖ ≤ 1)
    (coord : ∀ u v : EuclideanSpace ℂ (Fin q), ‖u‖ = 1 → ‖v‖ = 1 →
      ν.real {w | (1:ℝ)/16 < ‖inner ℂ (U w u) v‖} ≤ 4*(575/576:ℝ)^q) :
    ν.real {w | (1:ℝ)/8 < ‖(ContinuousLinearMap.adjoint J).comp ((U w).comp Y)‖} ≤
      Real.exp (-(q:ℝ)/1024) := by
  apply net_from_geometric ν q s hq small
  intro x y hx hy
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have hY : ‖Y x‖ ≤ 1 := (show ‖Y x‖ ≤ ‖Y‖ by simpa [hx] using Y.le_opNorm x).trans yle
  have hJ : ‖J y‖ ≤ 1 := (show ‖J y‖ ≤ ‖J‖ by simpa [hy] using J.le_opNorm y).trans jle
  by_cases yz : Y x = 0
  · norm_num [yz]
  by_cases jz : J y = 0
  · norm_num [jz]
  obtain ⟨a,u,hu,nu,ha⟩ := unit_factor yz hY
  obtain ⟨b,v,hv,nv,hb⟩ := unit_factor jz hJ
  refine (measureReal_mono (s₂ := {w | (1:ℝ)/16 < ‖inner ℂ (U w u) v‖}) ?_).trans (coord _ _ nu nv)
  intro w hw
  change (1:ℝ)/16 < ‖inner ℂ (U w (Y x)) (J y)‖ at hw
  rw [hu,hv,map_smul,inner_smul_right,inner_smul_left,norm_mul,norm_mul] at hw
  simp only [RCLike.norm_conj] at hw
  apply hw.trans_le
  calc
    _ ≤ 1 * (1 * ‖inner ℂ (U w u) v‖) := by gcongr
    _ = _ := by simp

end LinearQuerySynthesis.RandomSubcubic.Cone
