/-
* `en`: the Euclidean norm of a vector of `ℂ^N`, with the triangle inequality, Cauchy-Schwarz and
  `norm_le_sqrt_sum_cols` (operator norm at most the root of the summed squared column norms).
* `refl_mul_apply`: `(H_v A)_{ib} = A_{ib} - (2/‖v‖²) v_i (v†A_b)`.
* `stX`, `stS`, `stV`, `stVV`, `stBeta`, `stC`: the quantities computed by `qrStep`, and
  `qrStep_eq` (by `rfl`), `cm_qrStep_apply`, `toC_stV` (`v_* = x + s₀e_j`).
* `vec_bounds` (Eqs. (G.5) and (G.15)): if `s₀` is within `e` of
  `‖x‖e^{i arg x_j}` and `‖x‖ ≥ 1/2`, then `(7/5)‖x‖ - e ≤ ‖v_*‖ ≤ 2‖x‖ + e` and
  `|‖v_*‖² - 2v_*†x| ≤ e(4‖x‖ + e)`.
* `colj_bound`: for `e ≤ 1/8` the pivot-column residual `(2 v_*†x/‖v_*‖² - 1) v_*` has norm at
  most `4e`.
* `stS_err`: the stored pivot `s₀` is within `(2N+6)u` of `‖x‖e^{i arg x_j}`.
-/
import LinearQuerySynthesis.Consistency.HouseHH1
import LinearQuerySynthesis.Consistency.HouseHH2a
import LinearQuerySynthesis.Consistency.HouseHH2b

/-! # Proposition G.1: one QR step, part c (the stored vector) -/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

variable {N : ℕ}

/-! ### Euclidean norms of vectors -/

/-- The Euclidean norm of a vector of `ℂ^N`. -/
noncomputable def en (f : Fin N → ℂ) : ℝ := Real.sqrt (∑ i, ‖f i‖ ^ 2)

theorem en_eq (f : Fin N → ℂ) : en f = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Fin N))‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

theorem en_nonneg (f : Fin N → ℂ) : 0 ≤ en f := Real.sqrt_nonneg _

theorem en_sq (f : Fin N → ℂ) : en f ^ 2 = ∑ i, ‖f i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem en_add_le (f g : Fin N → ℂ) : en (f + g) ≤ en f + en g := by
  rw [en_eq, en_eq, en_eq, WithLp.toLp_add]; exact norm_add_le _ _

theorem en_smul (c : ℂ) (f : Fin N → ℂ) : en (c • f) = ‖c‖ * en f := by
  rw [en_eq, en_eq, WithLp.toLp_smul, norm_smul]

theorem en_neg (f : Fin N → ℂ) : en (-f) = en f := by
  unfold en; simp [norm_neg]

theorem en_le_add_sub (f g : Fin N → ℂ) : en f ≤ en g + en (f - g) := by
  have := en_add_le g (f - g); rwa [add_sub_cancel] at this

theorem en_single (j : Fin N) (c : ℂ) : en (Pi.single j c) = ‖c‖ := by
  unfold en
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
    Pi.single_eq_same, Real.sqrt_sq (norm_nonneg _)]

theorem en_le_of_le {f : Fin N → ℂ} {h : ℝ} (hh : 0 ≤ h) (hf : ∀ i, ‖f i‖ ≤ h) :
    en f ≤ Real.sqrt N * h := by
  unfold en
  rw [← Real.sqrt_sq hh, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ‖f i‖ ^ 2 ≤ ∑ _i : Fin N, h ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hf i) 2
    _ = N * h ^ 2 := by simp

/-- Cauchy-Schwarz: `|f†g| ≤ ‖f‖ ‖g‖`. -/
theorem inner_le_en (f g : Fin N → ℂ) : ‖∑ i, star (f i) * g i‖ ≤ en f * en g := by
  refine (norm_sum_le _ _).trans ?_
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖f i‖) (fun i => ‖g i‖)
  simpa [norm_mul, en] using this

/-- The operator norm is at most the root of the sum of the squared column norms. -/
theorem norm_le_sqrt_sum_cols (R : Matrix (Fin N) (Fin N) ℂ) :
    ‖R‖ ≤ Real.sqrt (∑ b, en (fun i => R i b) ^ 2) := by
  refine (norm_le_frobenius R).trans (le_of_eq ?_)
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => (en_sq _).symm

/-- A column of a matrix has Euclidean norm at most the operator norm. -/
theorem en_col_le (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N) : en (fun i => A i b) ≤ ‖A‖ := by
  unfold en
  calc Real.sqrt (∑ i, ‖A i b‖ ^ 2) ≤ Real.sqrt (‖A‖ ^ 2) := Real.sqrt_le_sqrt (col_normSq_le A b)
    _ = ‖A‖ := Real.sqrt_sq (norm_nonneg _)

/-- The entries of `H_v A`. -/
theorem refl_mul_apply (v : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (i b : Fin N) :
    (refl v * A) i b =
      A i b - ((2 / ∑ k, ‖v k‖ ^ 2 : ℝ) : ℂ) * v i * ∑ k, star (v k) * A k b := by
  rw [refl, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### The quantities of one step -/

section Step

variable (t : ℕ) (st : QRState N) (j : Fin N)

/-- The active column `x` (rows `i ≥ j`). -/
def stX : Fin N → QC := fun i => if j ≤ i then st.M i j else 0

/-- The stored pivot `s₀ = round(phase · ν)`. -/
def stS : QC := rndC t (hhPhase t (st.M j j) * QC.ofQ (hhNu t (stX st j)))

/-- The stored vector `v_* = x + s₀ e_j`. -/
def stV : Fin N → QC := fun i => if i = j then stX st j i + stS t st j else stX st j i

/-- `v_*†v_*`, exactly. -/
def stVV : ℚ := ∑ i, QC.normSq (stV t st j i)

/-- `β̂ = round(2/(v_*†v_*))`. -/
def stBeta : ℚ := rndQ t (2 / stVV t st j)

/-- `c_b = round(β̂ v_*†b)`. -/
def stC (b : Fin N) : QC :=
  rndC t (QC.ofQ (stBeta t st j) * ∑ i, star (stV t st j i) * st.M i b)

/-- `qrStep` in terms of the named quantities. -/
theorem qrStep_eq : qrStep t st j = if stVV t st j = 0 then st else
    { M := fun i b =>
        if b < j then st.M i b
        else if b = j then (if i = j then -stS t st j else if j < i then 0 else st.M i b)
        else st.M i b - rndC t (stC t st j b * stV t st j i)
      V := fun i b => if b = j then stV t st j i else st.V i b } := rfl

theorem toC_stX (i : Fin N) : QC.toC (stX st j i) = activeCol (cm st.M) j i := by
  unfold stX activeCol; split_ifs <;> simp [QC.toC_zero]

/-- `v_* = x + s₀ e_j` on the complex side. -/
theorem toC_stV :
    (fun i => QC.toC (stV t st j i)) = activeCol (cm st.M) j + Pi.single j (QC.toC (stS t st j)) := by
  funext i
  unfold stV
  by_cases h : i = j
  · subst h; simp [QC.toC_add, toC_stX]
  · simp [h, toC_stX]

theorem stVV_cast : ((stVV t st j : ℚ) : ℝ) = ∑ i, ‖QC.toC (stV t st j i)‖ ^ 2 := by
  unfold stVV; push_cast
  exact Finset.sum_congr rfl fun i _ => QC.normSq_eq _

theorem stV_of_lt {i : Fin N} (hi : i < j) : stV t st j i = 0 := by
  unfold stV stX
  simp [ne_of_lt hi, not_le.2 hi]

/-- The entries of the new matrix when the stored vector is nonzero. -/
theorem cm_qrStep_apply (h : stVV t st j ≠ 0) (i b : Fin N) :
    cm (qrStep t st j).M i b =
      if b < j then cm st.M i b
      else if b = j then
        (if i = j then -QC.toC (stS t st j) else if j < i then 0 else cm st.M i b)
      else cm st.M i b - QC.toC (rndC t (stC t st j b * stV t st j i)) := by
  rw [qrStep_eq, cm_apply]
  simp only [h, ↓reduceIte]
  split_ifs <;> simp [QC.toC_neg, QC.toC_sub, QC.toC_zero]

theorem qrStep_V (h : stVV t st j ≠ 0) (i b : Fin N) :
    (qrStep t st j).V i b = if b = j then stV t st j i else st.V i b := by
  rw [qrStep_eq]; simp only [h, ↓reduceIte]

theorem qrStep_M (h : stVV t st j ≠ 0) (i b : Fin N) :
    (qrStep t st j).M i b =
      if b < j then st.M i b
      else if b = j then (if i = j then -stS t st j else if j < i then 0 else st.M i b)
      else st.M i b - rndC t (stC t st j b * stV t st j i) := by
  rw [qrStep_eq]; simp only [h, ↓reduceIte]

end Step

/-! ### The stored vector and the pivot column -/

/-- **Eqs. (G.5) and (G.15)** and the pivot-column identity: with
`w = x + ‖x‖e^{i arg x_j}e_j` (`refl_maps_pivot`), `‖w‖² = 2‖x‖² + 2|x_j|‖x‖`, so the computed
`v_* = x + s₀e_j` with `|s₀ - ‖x‖e^{i arg x_j}| ≤ e` satisfies `(7/5)‖x‖ - e ≤ ‖v_*‖ ≤ 2‖x‖ + e`,
and `|‖v_*‖² - 2v_*†x| ≤ e(4‖x‖ + e)`. -/
theorem vec_bounds (x : Fin N → ℂ) (j : Fin N) (s : ℂ) {r e : ℝ} (hr : r = en x)
    (hr1 : 1 / 2 ≤ r) (he : ‖s - (r : ℂ) * phaseOf (x j)‖ ≤ e) :
    7 / 5 * r - e ≤ en (x + Pi.single j s) ∧ en (x + Pi.single j s) ≤ 2 * r + e ∧
      ‖((∑ k, ‖(x + Pi.single j s : Fin N → ℂ) k‖ ^ 2 : ℝ) : ℂ) -
          2 * ∑ k, star ((x + Pi.single j s : Fin N → ℂ) k) * x k‖ ≤ e * (4 * r + e) := by
  set φ := phaseOf (x j) with hφdef
  set a := x j with hadef
  have hφ : ‖φ‖ = 1 := norm_phaseOf _
  have ha : a = (‖a‖ : ℂ) * φ := eq_norm_mul_phaseOf _
  have hr0 : 0 ≤ r := by rw [hr]; exact en_nonneg _
  have hr2 : r ^ 2 = ∑ i, ‖x i‖ ^ 2 := by rw [hr, en_sq]
  have hal : ‖a‖ ≤ r := by
    have : ‖a‖ ^ 2 ≤ r ^ 2 := by
      rw [hr2]
      exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr0 two_ne_zero).1 this
  obtain ⟨hw2, -⟩ := refl_maps_pivot x j hr2 hr0 hφ ha
  set w := x + Pi.single j ((r : ℂ) * φ) with hw
  have hwl : 7 / 5 * r ≤ en w := by
    have h1 : (7 / 5 * r) ^ 2 ≤ en w ^ 2 := by
      rw [en_sq, hw2]; nlinarith [norm_nonneg a]
    exact (pow_le_pow_iff_left₀ (by positivity) (en_nonneg _) two_ne_zero).1 h1
  have hwu : en w ≤ 2 * r := by
    have h1 : en w ^ 2 ≤ (2 * r) ^ 2 := by
      rw [en_sq, hw2]; nlinarith [norm_nonneg a]
    exact (pow_le_pow_iff_left₀ (en_nonneg _) (by positivity) two_ne_zero).1 h1
  set v := x + Pi.single j s with hv
  set d := s - (r : ℂ) * φ with hd
  have hvw : v - w = Pi.single j d := by
    funext i
    simp only [hv, hw, hd, Pi.sub_apply, Pi.add_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hdn : en (v - w) ≤ e := by rw [hvw, en_single]; exact he
  have hdn' : en (w - v) ≤ e := by rw [← neg_sub, en_neg]; exact hdn
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  refine ⟨?_, ?_, ?_⟩
  · have := en_le_add_sub w v; linarith
  · have := en_le_add_sub v w; linarith
  -- the scalar identity `‖v‖² - 2 v†x = (|s|² - ‖x‖²) + (ā s - s̄ a)`
  have hk : ∀ k, star (v k) * v k - 2 * (star (v k) * x k) + star (x k) * x k =
      if k = j then star s * s + (star a * s - star s * a) else 0 := by
    intro k
    by_cases h : k = j
    · subst h
      simp only [hv, Pi.add_apply, Pi.single_eq_same, ↓reduceIte, hadef, star_add]
      ring
    · simp only [hv, Pi.add_apply, Pi.single_eq_of_ne h, add_zero, h, ↓reduceIte]
      ring
  have hsum : ((∑ k, ‖v k‖ ^ 2 : ℝ) : ℂ) - 2 * ∑ k, star (v k) * x k =
      (((‖s‖ ^ 2 - r ^ 2 : ℝ)) : ℂ) + (star a * s - star s * a) := by
    have h1 := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hk k
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have e1 : ∑ k, star (v k) * v k = ((∑ k, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun k _ => by rw [star_mul_self_eq]; push_cast; ring
    have e2 : ∑ k, star (x k) * x k = ((r ^ 2 : ℝ) : ℂ) := by
      rw [hr2]; push_cast
      exact Finset.sum_congr rfl fun k _ => by rw [star_mul_self_eq]; push_cast; ring
    have e3 : star s * s = ((‖s‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq s
    rw [e1, e2, e3] at h1
    push_cast at h1 ⊢
    linear_combination h1
  rw [hsum]
  -- the two terms
  have hsn1 : ‖s‖ ≤ r + ‖d‖ := by
    have : s = (r : ℂ) * φ + d := by rw [hd]; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, hφ, mul_one]
  have hsn2 : r - ‖d‖ ≤ ‖s‖ := by
    have : (r : ℂ) * φ = s - d := by rw [hd]; ring
    have h2 : ‖(r : ℂ) * φ‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, hφ, mul_one]
    have h3 := norm_sub_le s d
    rw [← this, h2] at h3
    linarith
  have hdn2 : ‖d‖ ≤ e := he
  have t1 : ‖(((‖s‖ ^ 2 - r ^ 2 : ℝ)) : ℂ)‖ ≤ e * (2 * r + e) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hd0 : 0 ≤ ‖d‖ := norm_nonneg _
    constructor <;> nlinarith [norm_nonneg s]
  have hstar_a : star a = (‖a‖ : ℂ) * star φ := by
    conv_lhs => rw [ha]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  have hs' : s = (r : ℂ) * φ + d := by rw [hd]; ring
  have hstar_s : star s = (r : ℂ) * star φ + star d := by
    rw [hs', star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
  have t2e : star a * s - star s * a = (‖a‖ : ℂ) * (star φ * d - star d * φ) := by
    linear_combination s * hstar_a + ((‖a‖ : ℂ) * star φ) * hs' + (-a) * hstar_s +
      (-((r : ℂ) * star φ + star d)) * ha
  have t2 : ‖star a * s - star s * a‖ ≤ 2 * r * e := by
    rw [t2e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    have : ‖star φ * d - star d * φ‖ ≤ 2 * e := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_star, norm_star, hφ]
      linarith
    calc ‖a‖ * ‖star φ * d - star d * φ‖ ≤ r * (2 * e) :=
          mul_le_mul hal this (norm_nonneg _) hr0
      _ = 2 * r * e := by ring
  calc ‖(((‖s‖ ^ 2 - r ^ 2 : ℝ)) : ℂ) + (star a * s - star s * a)‖
      ≤ ‖(((‖s‖ ^ 2 - r ^ 2 : ℝ)) : ℂ)‖ + ‖star a * s - star s * a‖ := norm_add_le _ _
    _ ≤ e * (2 * r + e) + 2 * r * e := add_le_add t1 t2
    _ = e * (4 * r + e) := by ring

/-- **The pivot column** (Appendix G.1, pivot-column estimate preceding Eq. (G.16)): the residual of the pivot column against the exact
reflection about `v_*` is `(2v_*†x/‖v_*‖² - 1) v_*`, of norm at most `4e`. -/
theorem colj_bound (x : Fin N → ℂ) (j : Fin N) (s : ℂ) {r e : ℝ} (hr : r = en x)
    (hr1 : 1 / 2 ≤ r) (he : ‖s - (r : ℂ) * phaseOf (x j)‖ ≤ e) (he1 : e ≤ 1 / 8) :
    ‖((2 / ∑ k, ‖(x + Pi.single j s : Fin N → ℂ) k‖ ^ 2 : ℝ) : ℂ) *
        (∑ k, star ((x + Pi.single j s : Fin N → ℂ) k) * x k) - 1‖ * en (x + Pi.single j s) ≤
      4 * e := by
  obtain ⟨hl, -, hsc⟩ := vec_bounds x j s hr hr1 he
  set v := x + Pi.single j s
  set g := ∑ k, star (v k) * x k
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hvpos : 0 < en v := by linarith
  have hS : (∑ k, ‖v k‖ ^ 2 : ℝ) = en v ^ 2 := (en_sq v).symm
  rw [hS]
  have hSpos : 0 < en v ^ 2 := by positivity
  have hne : (en v : ℂ) ≠ 0 := by exact_mod_cast hvpos.ne'
  have e1 : ((2 / en v ^ 2 : ℝ) : ℂ) * g - 1 = -(((en v ^ 2 : ℝ) : ℂ) - 2 * g) / ((en v ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [e1, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hSpos]
  rw [hS] at hsc
  have key : ‖((en v ^ 2 : ℝ) : ℂ) - 2 * g‖ ≤ 4 * e * en v := by
    refine hsc.trans ?_
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hSpos]
  calc ‖((en v ^ 2 : ℝ) : ℂ) - 2 * g‖ * en v ≤ 4 * e * en v * en v :=
        mul_le_mul_of_nonneg_right key hvpos.le
    _ = 4 * e * en v ^ 2 := by ring

/-- **The stored pivot** (using the active-column bounds in Eq. (G.13b)): `s₀ = round(phase · ν)` is within
`(2N + 6)u` of `‖x‖ e^{i arg x_j}` when `1/2 ≤ ‖x‖ ≤ 3/2`. -/
theorem stS_err (t : ℕ) (st : QRState N) (j : Fin N) {r : ℝ}
    (hr : r = en (activeCol (cm st.M) j)) (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 3 / 2) :
    ‖QC.toC (stS t st j) - (r : ℂ) * phaseOf (activeCol (cm st.M) j j)‖ ≤
      (2 * N + 6) * (1 / 2 : ℝ) ^ t := by
  set u : ℝ := (1 / 2 : ℝ) ^ t with hu
  have hu0 : 0 ≤ u := by positivity
  have hjj : activeCol (cm st.M) j j = QC.toC (st.M j j) := by simp [activeCol]
  rw [hjj]
  set ph : ℂ := QC.toC (hhPhase t (st.M j j)) with hph
  set ν : ℝ := ((hhNu t (stX st j) : ℚ) : ℝ) with hν
  have h1 : ‖QC.toC (stS t st j) - ph * (ν : ℂ)‖ ≤ 2 * u := by
    have := rndC_err t (hhPhase t (st.M j j) * QC.ofQ (hhNu t (stX st j)))
    rw [QC.toC_mul, QC.toC_ofQ] at this
    have e : (((hhNu t (stX st j) : ℚ)) : ℂ) = ((ν : ℝ) : ℂ) := by rw [hν]; push_cast; rfl
    rw [e] at this
    exact this
  have hr' : r = Real.sqrt (∑ i, ‖QC.toC (stX st j i)‖ ^ 2) := by
    rw [hr, en]; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [toC_stX]
  have h2 := hhNu_err t (stX st j) hr' (by linarith)
  have h2' : |ν - r| ≤ u + 2 * N * u := by
    refine h2.trans (add_le_add le_rfl ?_)
    rw [div_le_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ N * u := by positivity
    nlinarith
  obtain ⟨h3, h4⟩ := hhPhase_spec t (st.M j j)
  have e2 : ph * (ν : ℂ) - (r : ℂ) * phaseOf (QC.toC (st.M j j)) =
      ph * (((ν - r : ℝ)) : ℂ) + (r : ℂ) * (ph - phaseOf (QC.toC (st.M j j))) := by
    push_cast; ring
  have h5 : ‖ph * (ν : ℂ) - (r : ℂ) * phaseOf (QC.toC (st.M j j))‖ ≤ u + 2 * N * u + 3 * u := by
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r)]
    have hA : ‖ph‖ * |ν - r| ≤ u + 2 * N * u :=
      (mul_le_of_le_one_left (abs_nonneg _) h4).trans h2'
    have hB : r * ‖ph - phaseOf (QC.toC (st.M j j))‖ ≤ 3 * u := by
      calc r * ‖ph - phaseOf (QC.toC (st.M j j))‖ ≤ 3 / 2 * (2 * u) :=
            mul_le_mul hr2 h3 (norm_nonneg _) (by norm_num)
        _ = 3 * u := by ring
    linarith
  calc ‖QC.toC (stS t st j) - (r : ℂ) * phaseOf (QC.toC (st.M j j))‖
      ≤ ‖QC.toC (stS t st j) - ph * (ν : ℂ)‖ +
          ‖ph * (ν : ℂ) - (r : ℂ) * phaseOf (QC.toC (st.M j j))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * u + (u + 2 * N * u + 3 * u) := add_le_add h1 h5
    _ = (2 * N + 6) * u := by ring

end Householder

end LinearQuerySynthesis
