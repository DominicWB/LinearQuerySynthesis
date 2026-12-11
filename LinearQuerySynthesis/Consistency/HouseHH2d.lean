/-
`qrStep_spec`: if the current matrix is within `η ≤ 1/2` of a unitary, is upper triangular in its
columns `b < j`, and `64 N u ≤ 1` (`u = 2^{-t}`), then the step at the pivot `j`
* stores a vector `v_*` with `1/16 ≤ ‖v_*‖² ≤ 16` (Eq. (G.15); in particular the step is not the
  identity), zero above the pivot;
* leaves the other stored vectors and the earlier columns unchanged and zeroes the pivot column
  below the pivot;
* differs from the exact reflection about `v_*` applied to the current matrix by at most
  `48 N u` in operator norm ("the operator error of a whole elimination step is `O(Nu)`",
  Appendix G.1, step-error estimate preceding Eq. (G.16), with the explicit constant `48`).

Per column: the pivot column within `4(2N+6)u`, each later column within `(32 + 2√N)u`, earlier
columns exactly; `step_const` sums the squares.
-/
import LinearQuerySynthesis.Consistency.HouseHH2c

/-! # Proposition G.1: one QR step, part d (the updated columns) -/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

variable {N : ℕ}

/-- The arithmetic of the step constant: `(8N + 24)² + N(32 + 2√N)² ≤ (48N)²` for `N ≥ 1`. -/
theorem step_const {N : ℕ} (hN : 1 ≤ N) :
    (8 * (N : ℝ) + 24) ^ 2 + N * (32 + 2 * Real.sqrt N) ^ 2 ≤ (48 * N) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set q := Real.sqrt (N : ℝ) with hq
  have hq2 : q ^ 2 = N := Real.sq_sqrt (by positivity)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqN : q ≤ N := by nlinarith
  have h1 : (N : ℝ) * q ≤ N * N := mul_le_mul_of_nonneg_left hqN (by positivity)
  have h2 : (N : ℝ) ≤ N * N := by nlinarith
  have h3 : (1 : ℝ) ≤ N * N := by nlinarith
  have e : (8 * (N : ℝ) + 24) ^ 2 + N * (32 + 2 * q) ^ 2 =
      68 * (N * N) + 1408 * N + 576 + 128 * (N * q) := by
    have : (N : ℝ) * q ^ 2 = N * N := by rw [hq2]
    nlinarith [this]
  rw [e]
  nlinarith

/-- **One step of the fixed-point Householder QR** (Eqs. (G.9)–(G.15)), with the
explicit step constant `48`: see the module docstring. -/
theorem qrStep_spec (t : ℕ) (st : QRState N) (j : Fin N)
    (hblk : ∀ i b : Fin N, b < j → b < i → st.M i b = 0)
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ unitaryGroup (Fin N) ℂ) {η : ℝ}
    (hη : ‖cm st.M - W‖ ≤ η) (hη2 : η ≤ 1 / 2) (hu : 64 * (N : ℝ) * (1 / 2 : ℝ) ^ t ≤ 1) :
    stVV t st j ≠ 0 ∧
    (1 / 16 ≤ ∑ i, ‖QC.toC ((qrStep t st j).V i j)‖ ^ 2 ∧
      ∑ i, ‖QC.toC ((qrStep t st j).V i j)‖ ^ 2 ≤ 16) ∧
    (∀ i : Fin N, i < j → (qrStep t st j).V i j = 0) ∧
    (∀ i b : Fin N, b ≠ j → (qrStep t st j).V i b = st.V i b) ∧
    (∀ i b : Fin N, b < j → (qrStep t st j).M i b = st.M i b) ∧
    (∀ i : Fin N, j < i → (qrStep t st j).M i j = 0) ∧
    ‖cm (qrStep t st j).M - refl (fun i => QC.toC ((qrStep t st j).V i j)) * cm st.M‖ ≤
      48 * N * (1 / 2 : ℝ) ^ t := by
  set u : ℝ := (1 / 2 : ℝ) ^ t with hudef
  have hu0 : 0 ≤ u := by positivity
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact j.elim0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set A := cm st.M with hAdef
  set x := activeCol A j with hxdef
  set r := en x with hrdef
  have hAn : ‖A‖ ≤ 3 / 2 := by have := norm_le_of_near_unitary hW hη; linarith
  have hblkA : ∀ i b : Fin N, b < j → j ≤ i → A i b = 0 := fun i b hb hi => by
    simp [hAdef, hblk i b hb (lt_of_lt_of_le hb hi), QC.toC_zero]
  have hlow := active_col_lower hW hη (by linarith) j hblkA
  have hr0 : 0 ≤ r := en_nonneg _
  have hr2 : r ^ 2 = ∑ i, ‖x i‖ ^ 2 := en_sq _
  have hr1 : 1 / 2 ≤ r := by
    have : (1 / 2 : ℝ) ^ 2 ≤ r ^ 2 := by
      rw [hr2]; nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hr0 two_ne_zero).1 this
  have hr3 : r ≤ 3 / 2 := by
    have h1 : r ^ 2 ≤ (3 / 2) ^ 2 := by
      rw [hr2]; have := active_col_upper A j; nlinarith [norm_nonneg A]
    exact (pow_le_pow_iff_left₀ hr0 (by norm_num) two_ne_zero).1 h1
  set s := QC.toC (stS t st j) with hsdef
  set e : ℝ := (2 * N + 6) * u with hedef
  have hse : ‖s - (r : ℂ) * phaseOf (x j)‖ ≤ e := stS_err t st j rfl hr1 hr3
  have he1 : e ≤ 1 / 8 := by rw [hedef]; nlinarith
  have he0 : 0 ≤ e := by positivity
  set vC : Fin N → ℂ := fun i => QC.toC (stV t st j i) with hvCdef
  have hvC : vC = x + Pi.single j s := toC_stV t st j
  obtain ⟨hvl, hvu, -⟩ := vec_bounds x j s rfl hr1 hse
  rw [← hvC] at hvl hvu
  have hvv : ((stVV t st j : ℚ) : ℝ) = en vC ^ 2 := by rw [stVV_cast, en_sq]
  have hvl' : 1 / 4 ≤ en vC := by nlinarith
  have hvu' : en vC ≤ 4 := by nlinarith
  have hne : stVV t st j ≠ 0 := by
    intro h0
    have : ((stVV t st j : ℚ) : ℝ) = 0 := by rw [h0]; simp
    rw [hvv] at this
    nlinarith
  have hVj : ∀ i, (qrStep t st j).V i j = stV t st j i := fun i => by
    rw [qrStep_V t st j hne]; simp
  have hVfun : (fun i => QC.toC ((qrStep t st j).V i j)) = vC := by
    funext i; rw [hVj]
  have hvC_lt : ∀ k, k < j → vC k = 0 := fun k hk => by
    simp only [hvCdef, stV_of_lt t st j hk, QC.toC_zero]
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Eq. (G.15)
    have e1 : ∑ i, ‖QC.toC ((qrStep t st j).V i j)‖ ^ 2 = en vC ^ 2 := by
      rw [en_sq]; exact Finset.sum_congr rfl fun i _ => by rw [hVj]
    rw [e1]
    constructor <;> nlinarith
  · intro i hi; rw [hVj, stV_of_lt t st j hi]
  · intro i b hb; rw [qrStep_V t st j hne]; simp [hb]
  · intro i b hb; rw [qrStep_M t st j hne]; simp [hb]
  · intro i hi
    rw [qrStep_M t st j hne]
    simp [ne_of_gt hi, hi]
  -- the residual
  rw [hVfun]
  set γ : ℂ := ((2 / ∑ k, ‖vC k‖ ^ 2 : ℝ) : ℂ) with hγ
  set g : Fin N → ℂ := fun b => ∑ k, star (vC k) * A k b with hg
  set R := cm (qrStep t st j).M - refl vC * A with hRdef
  have hR : ∀ i b, R i b = cm (qrStep t st j).M i b - (A i b - γ * vC i * g b) := fun i b => by
    rw [hRdef, Matrix.sub_apply, refl_mul_apply]
  have hvS : (∑ k, ‖vC k‖ ^ 2 : ℝ) = en vC ^ 2 := (en_sq vC).symm
  -- earlier columns
  have hcol_lt : ∀ b, b < j → en (fun i => R i b) = 0 := by
    intro b hb
    have hgb : g b = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k < j
      · rw [hvC_lt k hk, star_zero, zero_mul]
      · rw [hblkA k b hb (not_lt.1 hk), mul_zero]
    have : (fun i => R i b) = 0 := by
      funext i
      rw [hR, cm_qrStep_apply t st j hne, hgb]
      simp [hb, hAdef]
    rw [this]; simp [en]
  -- the pivot column
  have hgj : g j = ∑ k, star (vC k) * x k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k < j
    · rw [hvC_lt k hk, star_zero, zero_mul, zero_mul]
    · simp [hxdef, activeCol, not_lt.1 hk]
  have hcol_j : en (fun i => R i j) ≤ 4 * e := by
    have hfun : (fun i => R i j) = (γ * g j - 1) • vC := by
      funext i
      rw [hR, cm_qrStep_apply t st j hne]
      simp only [lt_irrefl, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        have hv : vC i = A i i + s := by
          rw [hvC]; simp [hxdef, activeCol]
        simp only [↓reduceIte]
        rw [hv]; ring
      · by_cases hji : j < i
        · have hv : vC i = A i j := by
            rw [hvC]; simp [hxdef, activeCol, hij, le_of_lt hji]
          simp only [hij, hji, ↓reduceIte]
          rw [hv]; ring
        · have hlt : i < j := lt_of_le_of_ne (not_lt.1 hji) hij
          simp only [hij, hji, ↓reduceIte]
          rw [hvC_lt i hlt]; ring
    rw [hfun, en_smul, hgj, hγ]
    have := colj_bound x j s rfl hr1 hse he1
    rw [← hvC] at this
    exact this
  -- later columns
  have hcol_gt : ∀ b, j < b → en (fun i => R i b) ≤ (32 + 2 * Real.sqrt N) * u := by
    intro b hb
    set Cb : ℂ := QC.toC (stC t st j b) with hCb
    set β : ℝ := ((stBeta t st j : ℚ) : ℝ) with hβ
    have hgq : QC.toC (∑ i, star (stV t st j i) * st.M i b) = g b := by
      rw [QC.toC_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [QC.toC_mul, QC.toC_star]; rfl
    have hC1 : ‖Cb - (β : ℂ) * g b‖ ≤ 2 * u := by
      have := rndC_err t (QC.ofQ (stBeta t st j) * ∑ i, star (stV t st j i) * st.M i b)
      rw [QC.toC_mul, QC.toC_ofQ, hgq] at this
      have e : (((stBeta t st j : ℚ)) : ℂ) = ((β : ℝ) : ℂ) := by rw [hβ]; push_cast; rfl
      rw [e] at this
      exact this
    have hβ1 : |β - 2 / ∑ k, ‖vC k‖ ^ 2| ≤ u := by
      have := rndQ_err t (2 / stVV t st j)
      have e : (((2 / stVV t st j : ℚ)) : ℝ) = 2 / ∑ k, ‖vC k‖ ^ 2 := by
        push_cast; rw [stVV_cast]
      rw [e] at this
      exact this
    have hgb : ‖g b‖ ≤ 6 := by
      refine (inner_le_en vC (fun k => A k b)).trans ?_
      have := en_col_le A b
      calc en vC * en (fun k => A k b) ≤ 4 * (3 / 2) :=
            mul_le_mul hvu' (this.trans hAn) (en_nonneg _) (by norm_num)
        _ = 6 := by norm_num
    have hcoef : ‖γ * g b - Cb‖ ≤ 8 * u := by
      have e : γ * g b - Cb = (((2 / ∑ k, ‖vC k‖ ^ 2 - β : ℝ)) : ℂ) * g b +
          ((β : ℂ) * g b - Cb) := by rw [hγ]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, norm_sub_rev]
      have h1 : |β - 2 / ∑ k, ‖vC k‖ ^ 2| * ‖g b‖ ≤ u * 6 :=
        mul_le_mul hβ1 hgb (norm_nonneg _) hu0
      linarith
    have hfun : (fun i => R i b) = (γ * g b - Cb) • vC +
        fun i => Cb * vC i - QC.toC (rndC t (stC t st j b * stV t st j i)) := by
      funext i
      rw [hR, cm_qrStep_apply t st j hne]
      simp only [not_lt.2 (le_of_lt hb), ne_of_gt hb, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [hfun]
    refine (en_add_le _ _).trans ?_
    rw [en_smul]
    have hρ : en (fun i => Cb * vC i - QC.toC (rndC t (stC t st j b * stV t st j i))) ≤
        Real.sqrt N * (2 * u) := by
      refine en_le_of_le (by positivity) fun i => ?_
      have := rndC_err t (stC t st j b * stV t st j i)
      rw [QC.toC_mul] at this
      rw [norm_sub_rev]; exact this
    have h1 : ‖γ * g b - Cb‖ * en vC ≤ 8 * u * 4 :=
      mul_le_mul hcoef hvu' (en_nonneg _) (by positivity)
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  -- Frobenius sum over the columns
  set K : ℝ := (32 + 2 * Real.sqrt N) * u with hK
  have hK0 : 0 ≤ K := by positivity
  have hcols : ∀ b, en (fun i => R i b) ^ 2 ≤ (if b = j then (4 * e) ^ 2 else 0) + K ^ 2 := by
    intro b
    rcases lt_trichotomy b j with hb | hb | hb
    · rw [hcol_lt b hb]; simp only [ne_of_lt hb, ↓reduceIte]; nlinarith [sq_nonneg K]
    · subst hb
      simp only [↓reduceIte]
      have := pow_le_pow_left₀ (en_nonneg _) hcol_j 2
      nlinarith [sq_nonneg K]
    · simp only [ne_of_gt hb, ↓reduceIte, zero_add]
      exact pow_le_pow_left₀ (en_nonneg _) (hcol_gt b hb) 2
  have hsum : ∑ b, en (fun i => R i b) ^ 2 ≤ (4 * e) ^ 2 + N * K ^ 2 := by
    refine (Finset.sum_le_sum fun b _ => hcols b).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
    simp
  have hfin : (4 * e) ^ 2 + N * K ^ 2 ≤ (48 * N * u) ^ 2 := by
    have hc := step_const hN
    have e1 : (4 * e) ^ 2 + N * K ^ 2 =
        ((8 * (N : ℝ) + 24) ^ 2 + N * (32 + 2 * Real.sqrt N) ^ 2) * u ^ 2 := by
      rw [hedef, hK]; ring
    rw [e1]
    calc ((8 * (N : ℝ) + 24) ^ 2 + N * (32 + 2 * Real.sqrt N) ^ 2) * u ^ 2
        ≤ (48 * N) ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg u)
      _ = (48 * N * u) ^ 2 := by ring
  refine (norm_le_sqrt_sum_cols R).trans ?_
  calc Real.sqrt (∑ b, en (fun i => R i b) ^ 2) ≤ Real.sqrt ((48 * N * u) ^ 2) :=
        Real.sqrt_le_sqrt (hsum.trans hfin)
    _ = 48 * N * u := Real.sqrt_sq (by positivity)

end Householder

end LinearQuerySynthesis
