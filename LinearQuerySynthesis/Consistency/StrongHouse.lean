import LinearQuerySynthesis.Consistency.HouseMain

/-! # Proposition G.1: stronger forms of `vec_bounds`, `householder_error_of_qr` -/


open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Kronecker

set_option synthInstance.maxSize 8192

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

section Vec

variable {N : ℕ}

/-- **Eqs. (G.4) and (G.10) for every vector** (`vec_bounds` without `1 / 2 ≤ r`; proof text of
`vec_bounds`, which never uses that hypothesis). -/
theorem vec_bounds_strong (x : Fin N → ℂ) (j : Fin N) (s : ℂ) {r e : ℝ} (hr : r = en x)
     (he : ‖s - (r : ℂ) * phaseOf (x j)‖ ≤ e) :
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

theorem vec_bounds_of_strong (x : Fin N → ℂ) (j : Fin N) (s : ℂ) {r e : ℝ} (hr : r = en x)
    (_hr1 : 1 / 2 ≤ r) (he : ‖s - (r : ℂ) * phaseOf (x j)‖ ≤ e) :
    7 / 5 * r - e ≤ en (x + Pi.single j s) ∧ en (x + Pi.single j s) ≤ 2 * r + e ∧
      ‖((∑ k, ‖(x + Pi.single j s : Fin N → ℂ) k‖ ^ 2 : ℝ) : ℂ) -
          2 * ∑ k, star ((x + Pi.single j s : Fin N → ℂ) k) * x k‖ ≤ e * (4 * r + e) :=
  vec_bounds_strong x j s hr he

example : @vec_bounds_of_strong = @vec_bounds := rfl

end Vec

section Main

open _root_.LinearQuerySynthesis.Dense

/-- **The error clause of Proposition G.1 from the guarantee of the fixed-point QR, for every `K ≤ 12`**
(`householder_error_of_qr` without `0 ≤ K`: it follows from `hQR`). -/
theorem householder_error_of_qr_strong (n p : ℕ) (hp : 1 ≤ p) (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU : U ∈ unitaryGroup (Fin (2 ^ n)) ℂ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    {K : ℝ} (hK : K ≤ 12)
    (hup : (cm (qrRun (hhT n p) Uin).M).BlockTriangular id)
    (hVpos : ∀ j, 0 < ∑ i, ‖QC.toC ((qrRun (hhT n p) Uin).V i j)‖ ^ 2)
    (hQR : ‖qH (qrRun (hhT n p) Uin).V * cm (qrRun (hhT n p) Uin).M - U‖ ≤
      K * (1 / 2 : ℝ) ^ hhE n p) :
    ‖(hhCirc (2 ^ n) (hhE n p)).eval
          (hhOracle (2 ^ n) (hhE n p) (hhVecs n p Uin) (hhPhases n p Uin)) *
        hhEmb (2 ^ n) (hhE n p) - hhEmb (2 ^ n) (hhE n p) * U‖ ≤ (1 / 2 : ℝ) ^ p := by
  have hA : (0 : ℝ) < (1 / 2 : ℝ) ^ hhE n p := by positivity
  have hK0 : 0 ≤ K := by
    by_contra hneg
    have : K * (1 / 2 : ℝ) ^ hhE n p < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hA
    linarith [norm_nonneg (qH (qrRun (hhT n p) Uin).V * cm (qrRun (hhT n p) Uin).M - U)]
  exact householder_error_of_qr n p hp U hU Uin hK0 hK hup hVpos hQR

theorem householder_error_of_qr_of_strong (n p : ℕ) (hp : 1 ≤ p)
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU : U ∈ unitaryGroup (Fin (2 ^ n)) ℂ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    {K : ℝ} (_hK0 : 0 ≤ K) (hK : K ≤ 12)
    (hup : (cm (qrRun (hhT n p) Uin).M).BlockTriangular id)
    (hVpos : ∀ j, 0 < ∑ i, ‖QC.toC ((qrRun (hhT n p) Uin).V i j)‖ ^ 2)
    (hQR : ‖qH (qrRun (hhT n p) Uin).V * cm (qrRun (hhT n p) Uin).M - U‖ ≤
      K * (1 / 2 : ℝ) ^ hhE n p) :
    ‖(hhCirc (2 ^ n) (hhE n p)).eval
          (hhOracle (2 ^ n) (hhE n p) (hhVecs n p Uin) (hhPhases n p Uin)) *
        hhEmb (2 ^ n) (hhE n p) - hhEmb (2 ^ n) (hhE n p) * U‖ ≤ (1 / 2 : ℝ) ^ p :=
  householder_error_of_qr_strong n p hp U hU Uin hK hup hVpos hQR

example : @householder_error_of_qr_of_strong = @householder_error_of_qr := rfl

end Main

end Householder

end LinearQuerySynthesis
