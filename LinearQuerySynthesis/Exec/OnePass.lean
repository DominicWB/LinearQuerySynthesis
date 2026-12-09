/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.RowPerm
import LinearQuerySynthesis.Exec.Spectral

/-!
# One-pass row selection (Lemma H.1, `lem:stream-rows`)

The deterministic row choice of Appendix H. One scan of the rows, in the order `allRows k s`,
maintains an `s × s` stored inverse `R ≈ B_j⁻¹` of
`B_j = b₀ I + α Σ_{i ≤ j} x_i x_i† - Σ_{i ≤ j, accepted} x_i x_i†` (`b₀ = α = 1/16`), and accepts
the row `x†` when `w = l + ν‖y‖² ≤ 1/2`, where `y = R x`, `l = x† y` and `ν = 1/256`.

* `opStep`, `opScan`: the executable scan over Gaussian rationals. Each step makes the
  Sherman–Morrison update `R' = R - σ y y†/(1 + σ l)` (`σ = α - 1 = -15/16` on acceptance,
  `σ = α = 1/16` on rejection), rounds `R'` Hermitian to the mesh `h = 2^{-b}` (`hround`) and
  shifts it down by `2sh`.
* `upd_inv`, `upd_posDef`, `rdet_upd`, `rtr_upd`: the rank-one update inverts
  `R⁻¹ + σ x x†`, stays positive, and changes the determinant and trace as in the determinant
  lemma. The denominator `1 + σ l` exceeds `1/2` on acceptance and is at least one on rejection
  (`denom_bounds`).
* `round_step`: a downward perturbation `-4sh I ⪯ E ⪯ 0` of `R' ⪰ I` keeps positivity, moves the
  represented inverse by at most `8sh`, and does not increase the determinant or the trace.
* `OPInv`, `opInv_scan`: the prefix invariant. After `j` rows `‖R⁻¹ - B_j‖ ≤ 8 j s h`, and the
  potential `Ψ = ln det R⁻¹ - ν Tr R + A_j` has gained at least `j/33` (`gain_ge`,
  `accept_gain`: `2/17` per acceptance, `reject_gain`: `1/33` per rejection).
* `opScan_spec`: for `d ≥ 64 s` and `8 d s h ≤ 1/2048` the scan accepts at least `s` rows and the
  accepted Gram matrix is at most `(1/8 + 1/2048) I`.
* `opInv_rtr_le`, `opScan_words`: the stored inverse keeps `Tr R ≤ 256 (j + s)` after `j` rows, and
  each of its entries is `(m + n i)/2^b` with `|m|, |n| ≤ 256 (j + s) 2^b`; the stored words have
  `O(1 + log d)` bits.
* `onePassCopy`, `onePassRows`, `onePassPerm`: the selection copy `(7/8) round(V'_{:,S})`
  (`⌈log₂ d⌉ + 10` fractional bits), the first `s` rows the scan accepts at the mesh
  `h = 2^{-⌈log₂(2^14 d s)⌉}`, and the permutation moving them to the last `s` indices. Only the
  permutation is used afterwards: the full-precision matrix is permuted, not the selection copy.
* **`onePassRows_spec`**: for a contraction `U` with `‖V' - U‖ ≤ e ≤ 1/16`, `1 ≤ s` and
  `64 s ≤ d`, the chosen rows are distinct, there are `s` of them, and `‖U_{𝓘,S}‖ < 1/2`.
* **`onePassPerm_spec`**: under the hypotheses of `execPerm_spec` (`d ≥ 256`, `s = ⌊d/128⌋`),
  `‖D(P_π⁻¹ U)‖ < 1/2` for `π = onePassPerm V'`.

The potential is a proof device only; the scan never computes it. The Boolean gate count
`O(d s² (1 + log d)²)` of Lemma H.1 is not formalised in this file; `opScan_words` bounds the
words it acts on.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

namespace OnePass

open Matrix

section Det

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The real part of the determinant. -/
noncomputable def rdet (X : Matrix σ σ ℂ) : ℝ := (X.det).re

/-- The determinant of a Hermitian matrix is the real product of its eigenvalues. -/
theorem det_eq_ofReal_prod {X : Matrix σ σ ℂ} (hX : X.IsHermitian) :
    X.det = ((∏ i, hX.eigenvalues i : ℝ) : ℂ) := by
  rw [hX.det_eq_prod_eigenvalues, Complex.ofReal_prod]
  rfl

theorem rdet_eq_prod {X : Matrix σ σ ℂ} (hX : X.IsHermitian) :
    rdet X = ∏ i, hX.eigenvalues i := by
  rw [rdet, det_eq_ofReal_prod hX, Complex.ofReal_re]

theorem det_eq_ofReal_rdet {X : Matrix σ σ ℂ} (hX : X.IsHermitian) :
    X.det = ((rdet X : ℝ) : ℂ) := by
  rw [rdet_eq_prod hX, det_eq_ofReal_prod hX]

theorem rdet_pos {X : Matrix σ σ ℂ} (hX : X.PosDef) : 0 < rdet X := by
  rw [rdet_eq_prod hX.isHermitian]
  exact Finset.prod_pos fun i _ => hX.eigenvalues_pos i

theorem rdet_smul_one (c : ℝ) : rdet (c • (1 : Matrix σ σ ℂ)) = c ^ Fintype.card σ := by
  rw [rdet, ← Complex.coe_smul, det_smul, det_one, mul_one, ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- If `1 ≤ H` in the Loewner order then every eigenvalue of `H` is at least one. -/
theorem one_le_eigenvalues {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (h1 : 1 ≤ H) (i : σ) :
    1 ≤ hH.eigenvalues i := by
  have hsa : IsSelfAdjoint H := hH
  have hmem := hH.eigenvalues_mem_spectrum_real i
  have h1' : algebraMap ℝ (Matrix σ σ ℂ) 1 ≤ H := by simpa using h1
  exact ((algebraMap_le_iff_le_spectrum (a := H) (r := (1 : ℝ)) hsa).1 h1') _ hmem

/-- **Monotonicity of the determinant** in the Loewner order on positive definite matrices. -/
theorem rdet_mono {A B : Matrix σ σ ℂ} (hA : A.PosDef) (hAB : A ≤ B) : rdet A ≤ rdet B := by
  have hAsp : IsStrictlyPositive A := hA.isStrictlyPositive
  set S := CFC.sqrt A with hSdef
  have hSsp : IsStrictlyPositive S := hAsp.sqrt
  have hSpd : S.PosDef := hSsp.posDef
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).1 hSpd.isUnit
  set T := S⁻¹ with hTdef
  have hST : S * T = 1 := mul_nonsing_inv S hSdet
  have hTS : T * S = 1 := nonsing_inv_mul S hSdet
  have hTh : Tᴴ = T := hSpd.inv.isHermitian
  set H := T * B * T with hHdef
  have hBH : B = S * H * S := by
    have e : S * H * S = (S * T) * B * (T * S) := by simp only [hHdef, Matrix.mul_assoc]
    rw [e, hST, hTS, Matrix.one_mul, Matrix.mul_one]
  have hBh : B.IsHermitian := by
    have hBA : (B - A).IsHermitian := (Matrix.le_iff.1 hAB).isHermitian
    have : B = (B - A) + A := by abel
    rw [this]; exact hBA.add hA.isHermitian
  have hHh : H.IsHermitian := by
    rw [hHdef, IsHermitian, conjTranspose_mul, conjTranspose_mul, hTh, hBh.eq, Matrix.mul_assoc]
  have hH1 : 1 ≤ H := by
    rw [Matrix.le_iff]
    have hT1 : T * A * T = 1 := by
      rw [← hSS, ← Matrix.mul_assoc, hTS, Matrix.one_mul, hST]
    have e : H - 1 = Tᴴ * (B - A) * T := by
      rw [hTh, Matrix.mul_sub, Matrix.sub_mul, ← hT1]
    rw [e]
    exact (Matrix.le_iff.1 hAB).conjTranspose_mul_mul_same T
  have hdetB : B.det = A.det * H.det := by
    have e1 : B.det = S.det * H.det * S.det := by
      conv_lhs => rw [hBH]
      rw [det_mul, det_mul]
    have e2 : A.det = S.det * S.det := by rw [← hSS, det_mul]
    rw [e1, e2]; ring
  have hHpos : 1 ≤ rdet H := by
    rw [rdet_eq_prod hHh]
    exact Finset.one_le_prod₀ fun i _ => one_le_eigenvalues hHh hH1 i
  have hApos := rdet_pos hA
  have hrB : rdet B = rdet A * rdet H := by
    rw [rdet, hdetB, det_eq_ofReal_rdet hA.isHermitian, det_eq_ofReal_rdet hHh,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrB]
  nlinarith

end Det

section Step

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The quadratic form `l = r C r†` of a row `r` (a `1 × s` matrix). -/
noncomputable def quadL (C : Matrix σ σ ℂ) (r : Matrix Unit σ ℂ) : ℝ := rtr (r * C * rᴴ)

/-- `q = ‖C r†‖² = Tr (C r† r C)`. -/
noncomputable def quadQ (C : Matrix σ σ ℂ) (r : Matrix Unit σ ℂ) : ℝ := rtr (C * rᴴ * (r * C))

/-- The coefficient `t = σ/(1 + σ l)` of the rank-one update. -/
noncomputable def coefT (C : Matrix σ σ ℂ) (r : Matrix Unit σ ℂ) (sg : ℝ) : ℝ :=
  sg / (1 + sg * quadL C r)

/-- The exact rank-one update of the stored inverse, `C - t (C r†)(r C)` (Sherman–Morrison). -/
noncomputable def upd (C : Matrix σ σ ℂ) (r : Matrix Unit σ ℂ) (sg : ℝ) : Matrix σ σ ℂ :=
  C - ((coefT C r sg : ℝ) : ℂ) • (C * rᴴ * (r * C))

omit [DecidableEq σ] in
/-- For Hermitian `C` the `1 × 1` matrix `r C r†` is the real scalar `l`. -/
theorem quad_scalar {C : Matrix σ σ ℂ} (hC : C.IsHermitian) (r : Matrix Unit σ ℂ) :
    r * C * rᴴ = ((quadL C r : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  have hsa : (r * C * rᴴ)ᴴ = r * C * rᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hC.eq,
      Matrix.mul_assoc]
  have h1 : star ((r * C * rᴴ) () ()) = (r * C * rᴴ) () () := by
    have := congrArg (fun X : Matrix Unit Unit ℂ => X () ()) hsa
    simpa [conjTranspose_apply] using this
  have hre : (r * C * rᴴ) () () = ((quadL C r : ℝ) : ℂ) := by
    rw [quadL, rtr, trace, Fintype.univ_punit, Finset.sum_singleton, diag_apply]
    exact (Complex.conj_eq_iff_re.1 h1).symm
  ext ⟨⟩ ⟨⟩
  rw [hre]; simp

theorem quadL_nonneg {C : Matrix σ σ ℂ} (hC : C.PosDef) (r : Matrix Unit σ ℂ) :
    0 ≤ quadL C r := by
  have h := conj_nonneg (hC.posSemidef.nonneg) rᴴ
  rw [conjTranspose_conjTranspose] at h
  exact rtr_nonneg h

theorem quadQ_nonneg {C : Matrix σ σ ℂ} (hC : C.IsHermitian) (r : Matrix Unit σ ℂ) :
    0 ≤ quadQ C r := by
  have e : C * rᴴ * (r * C) = (r * C)ᴴ * (r * C) := by
    rw [conjTranspose_mul, hC.eq]
  rw [quadQ, e]
  exact rtr_nonneg (conjTranspose_mul_self_nonneg _)

/-- **Sherman–Morrison**: `upd C r σ` is the inverse of `C⁻¹ + σ r†r`. -/
theorem upd_mul {C : Matrix σ σ ℂ} (hC : C.PosDef) (r : Matrix Unit σ ℂ) {sg : ℝ}
    (hD : 1 + sg * quadL C r ≠ 0) :
    upd C r sg * (C⁻¹ + (sg : ℂ) • (rᴴ * r)) = 1 := by
  have hdet : IsUnit C.det := (isUnit_iff_isUnit_det C).1 hC.isUnit
  have hCC : C * C⁻¹ = 1 := mul_nonsing_inv C hdet
  have hq1 := quad_scalar hC.isHermitian r
  set l := quadL C r with hl
  set t : ℝ := coefT C r sg with ht
  have htD : t * (1 + sg * l) = sg := by rw [ht, coefT, ← hl]; exact div_mul_cancel₀ _ hD
  set X := C * rᴴ * r with hX
  have e1 : C * rᴴ * (r * C) * C⁻¹ = X := by
    rw [hX, Matrix.mul_assoc, Matrix.mul_assoc r, hCC, Matrix.mul_one, Matrix.mul_assoc]
  have e2 : C * rᴴ * (r * C) * (rᴴ * r) = (l : ℂ) • X := by
    calc C * rᴴ * (r * C) * (rᴴ * r) = C * rᴴ * (r * C * rᴴ) * r := by
          simp only [Matrix.mul_assoc]
      _ = (l : ℂ) • X := by
          rw [hq1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have e3 : C * (rᴴ * r) = X := by rw [hX, Matrix.mul_assoc]
  rw [upd, ← ht, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hCC, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, e1, e2, e3, smul_smul]
  have hzero : (sg : ℂ) - (t : ℂ) - (t : ℂ) * ((sg : ℂ) * (l : ℂ)) = 0 := by
    have : ((t * (1 + sg * l) : ℝ) : ℂ) = (sg : ℂ) := by rw [htD]
    push_cast at this
    linear_combination -this
  have e4 : (sg : ℂ) • X - ((t : ℂ) • X + ((t : ℂ) * sg) • (l : ℂ) • X) =
      ((sg : ℂ) - t - t * (sg * l)) • X := by module
  rw [add_sub_assoc, e4, hzero, zero_smul, add_zero]

theorem upd_inv {C : Matrix σ σ ℂ} (hC : C.PosDef) (r : Matrix Unit σ ℂ) {sg : ℝ}
    (hD : 1 + sg * quadL C r ≠ 0) :
    (upd C r sg)⁻¹ = C⁻¹ + (sg : ℂ) • (rᴴ * r) :=
  inv_eq_right_inv (upd_mul hC r hD)

/-- The updated matrix is positive definite when `1 + σ l > 0`. -/
theorem upd_posDef {C : Matrix σ σ ℂ} (hC : C.PosDef) (r : Matrix Unit σ ℂ) {sg : ℝ}
    (hD : 0 < 1 + sg * quadL C r) : (upd C r sg).PosDef := by
  rw [← Matrix.posDef_inv_iff, upd_inv hC r hD.ne']
  have hCi : C⁻¹.PosDef := hC.inv
  rcases le_or_gt 0 sg with hs | hs
  · have h1 : ((sg : ℂ) • (rᴴ * r)).PosSemidef := by
      rw [← Matrix.nonneg_iff_posSemidef, Complex.coe_smul]
      exact smul_nonneg hs (conjTranspose_mul_self_nonneg r)
    exact hCi.add_posSemidef h1
  · set v : Matrix Unit σ ℂ := ((Real.sqrt (-sg) : ℝ) : ℂ) • r with hv
    have hvv : vᴴ * v = ((-sg : ℝ) : ℂ) • (rᴴ * r) := by
      rw [hv, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by linarith)]
    have hdet : IsUnit C.det := (isUnit_iff_isUnit_det C).1 hC.isUnit
    have hq : (trace (v * C⁻¹⁻¹ * vᴴ)).re < 1 := by
      have e : v * C⁻¹⁻¹ * vᴴ = ((-sg : ℝ) : ℂ) • (r * C * rᴴ) := by
        rw [Matrix.nonsing_inv_nonsing_inv C hdet, hv, conjTranspose_smul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
      rw [e, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have : (trace (r * C * rᴴ)).re = quadL C r := rfl
      rw [this]
      nlinarith
    have h := (rankOne_update hCi v hq).1
    have e : C⁻¹ + (sg : ℂ) • (rᴴ * r) = C⁻¹ - vᴴ * v := by
      rw [hvv, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
    rw [e]; exact h

/-- **Matrix determinant lemma** for the update: `det (upd C r σ) = det C / (1 + σ l)`. -/
theorem rdet_upd {C : Matrix σ σ ℂ} (hC : C.PosDef) (r : Matrix Unit σ ℂ) {sg : ℝ}
    (hD : 0 < 1 + sg * quadL C r) :
    rdet (upd C r sg) = rdet C / (1 + sg * quadL C r) := by
  have hdet : IsUnit C.det := (isUnit_iff_isUnit_det C).1 hC.isUnit
  have hCC : C * C⁻¹ = 1 := mul_nonsing_inv C hdet
  have hq1 := quad_scalar hC.isHermitian r
  set l := quadL C r with hl
  set t : ℝ := coefT C r sg with ht
  have hUV : upd C r sg = C + (-((t : ℝ) : ℂ) • (C * rᴴ)) * (r * C) := by
    rw [upd, ← ht, Matrix.smul_mul, neg_smul, ← sub_eq_add_neg]
  have hV : r * C * C⁻¹ * (-((t : ℝ) : ℂ) • (C * rᴴ)) =
      ((-(t * l) : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    rw [Matrix.mul_assoc r C, hCC, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hq1,
      smul_smul]
    push_cast; ring_nf
  have hdetU : (upd C r sg).det = C.det * ((1 - t * l : ℝ) : ℂ) := by
    rw [hUV, det_add_mul _ _ hdet, hV]
    congr 1
    rw [det_unique]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    push_cast; ring
  have htl : 1 - t * l = 1 / (1 + sg * l) := by
    rw [ht, coefT, ← hl]; field_simp; ring
  rw [rdet, hdetU, det_eq_ofReal_rdet hC.isHermitian, ← Complex.ofReal_mul, Complex.ofReal_re,
    htl]
  ring

theorem rtr_upd (C : Matrix σ σ ℂ) (r : Matrix Unit σ ℂ) (sg : ℝ) :
    rtr (upd C r sg) = rtr C - coefT C r sg * quadQ C r := by
  rw [upd, rtr_sub, Complex.coe_smul, rtr_smul, quadQ]


/-- The potential `Ψ(C, A) = -log det C - ν Tr C + A` of the proof, with `ν = 1/256`
(the manuscript writes it with `R⁻¹ = C⁻¹`: `ln det R⁻¹ = -ln det C`). -/
noncomputable def pot (C : Matrix σ σ ℂ) (a : ℕ) : ℝ := -Real.log (rdet C) - rtr C / 256 + a

theorem pot_upd {C : Matrix σ σ ℂ} (hC : C.PosDef) (r : Matrix Unit σ ℂ) {sg : ℝ}
    (hD : 0 < 1 + sg * quadL C r) (a b : ℕ) :
    pot (upd C r sg) (a + b) - pot C a =
      Real.log (1 + sg * quadL C r) + coefT C r sg * quadQ C r / 256 + b := by
  rw [pot, pot, rdet_upd hC r hD, rtr_upd, Real.log_div (rdet_pos hC).ne' hD.ne']
  push_cast; ring

/-- `log D ≥ 1 - 1/D` turns the exact gain into `σ w / (1 + σ l)`. -/
theorem gain_ge {l q sg : ℝ} (hD : 0 < 1 + sg * l) :
    sg * (l + q / 256) / (1 + sg * l) ≤
      Real.log (1 + sg * l) + sg / (1 + sg * l) * q / 256 := by
  have h := Real.one_sub_inv_le_log_of_pos hD
  have e : 1 - (1 + sg * l)⁻¹ = sg * l / (1 + sg * l) := by field_simp; ring
  rw [e] at h
  have : sg * (l + q / 256) / (1 + sg * l) =
      sg * l / (1 + sg * l) + sg / (1 + sg * l) * q / 256 := by
    field_simp
  linarith

/-- An accepted row (`w ≤ 1/2`, `σ = α - 1 = -15/16`) gains at least `2/17`. -/
theorem accept_gain {l q : ℝ} (_hl : 0 ≤ l) (hq : 0 ≤ q) (hw : l + q / 256 ≤ 1 / 2) :
    0 < 1 + (-15 / 16 : ℝ) * l ∧
      2 / 17 ≤ (-15 / 16 : ℝ) * (l + q / 256) / (1 + (-15 / 16) * l) + 1 := by
  have hD : 0 < 1 + (-15 / 16 : ℝ) * l := by nlinarith
  refine ⟨hD, ?_⟩
  rw [div_add_one hD.ne', le_div_iff₀ hD]
  nlinarith

/-- **The denominator of the update**: `1 + σ l` exceeds `1/2` on acceptance (`w ≤ 1/2`) and is at
least one on rejection. -/
theorem denom_bounds {l q : ℝ} (hl : 0 ≤ l) (hq : 0 ≤ q) :
    (l + q / 256 ≤ 1 / 2 → 17 / 32 ≤ 1 + (-15 / 16 : ℝ) * l) ∧ 1 ≤ 1 + (1 / 16 : ℝ) * l := by
  refine ⟨fun hw => ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- A rejected row (`w > 1/2`, `σ = α = 1/16`) gains more than `1/33`. -/
theorem reject_gain {l q : ℝ} (hl : 0 ≤ l) (_hq : 0 ≤ q) (hw : 1 / 2 < l + q / 256) :
    0 < 1 + (1 / 16 : ℝ) * l ∧ 1 / 33 ≤ (1 / 16 : ℝ) * (l + q / 256) / (1 + (1 / 16) * l) := by
  have hD : 0 < 1 + (1 / 16 : ℝ) * l := by positivity
  refine ⟨hD, ?_⟩
  rw [le_div_iff₀ hD]
  nlinarith

/-- A Hermitian matrix lies within `‖X - Y‖` of `Y` in the Loewner order. -/
theorem le_add_norm_smul {X Y : Matrix σ σ ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    X ≤ Y + ‖X - Y‖ • (1 : Matrix σ σ ℂ) ∧ Y - ‖X - Y‖ • (1 : Matrix σ σ ℂ) ≤ X := by
  have hsa : IsSelfAdjoint (X - Y) := (hX.sub hY)
  have h1 := IsSelfAdjoint.le_algebraMap_norm_self (X - Y) hsa
  have h2 := IsSelfAdjoint.neg_algebraMap_norm_le_self (X - Y) hsa
  rw [Algebra.algebraMap_eq_smul_one] at h1 h2
  constructor
  · have := add_le_add_left h1 Y
    simpa [add_sub_cancel, add_comm] using this
  · have := add_le_add_left h2 Y
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this

/-- **Downward rounding**: if `1 ⪯ C'` and `-e I ⪯ E ⪯ 0` with `e ≤ 1/2`, then `C' + E` is
positive definite, its inverse moves by at most `2e`, and neither `det` nor `Tr` increases. -/
theorem round_step {C' E : Matrix σ σ ℂ} (hC' : (1 : Matrix σ σ ℂ) ≤ C') {e : ℝ} (he : 0 ≤ e)
    (he2 : e ≤ 1 / 2) (hElo : -(e • (1 : Matrix σ σ ℂ)) ≤ E) (hEhi : E ≤ 0) :
    (C' + E).PosDef ∧ ‖(C' + E)⁻¹ - C'⁻¹‖ ≤ 2 * e ∧ rdet (C' + E) ≤ rdet C' ∧
      rtr (C' + E) ≤ rtr C' := by
  have hlow : (1 - e) • (1 : Matrix σ σ ℂ) ≤ C' + E := by
    have : (1 - e) • (1 : Matrix σ σ ℂ) = 1 + -(e • 1) := by
      rw [sub_smul, one_smul, sub_eq_add_neg]
    rw [this]; exact add_le_add hC' hElo
  have he1 : 0 < 1 - e := by linarith
  have hpd : (C' + E).PosDef := posDef_of_smul_one_le he1 hlow
  have hn1 : ‖(C' + E)⁻¹‖ ≤ (1 - e)⁻¹ := norm_inv_le_of_smul_one_le he1 hlow
  have hC'1 : (1 : ℝ) • (1 : Matrix σ σ ℂ) ≤ C' := by rwa [one_smul]
  have hn2 : ‖C'⁻¹‖ ≤ 1 := by simpa using norm_inv_le_of_smul_one_le one_pos hC'1
  have hC'pd : C'.PosDef := posDef_of_smul_one_le one_pos hC'1
  have hnE : ‖E‖ ≤ e := by
    have h0 : 0 ≤ -E := neg_nonneg.2 hEhi
    have h1 : -E ≤ e • (1 : Matrix σ σ ℂ) := neg_le.1 hElo
    rw [← norm_neg]; exact (norm_le_iff_le_smul_one h0 he).2 h1
  have hu1 : IsUnit (C' + E).det := (isUnit_iff_isUnit_det _).1 hpd.isUnit
  have hu2 : IsUnit C'.det := (isUnit_iff_isUnit_det _).1 hC'pd.isUnit
  have hdiff : (C' + E)⁻¹ - C'⁻¹ = -((C' + E)⁻¹ * E * C'⁻¹) := by
    have e1 : (C' + E)⁻¹ * (C' - (C' + E)) * C'⁻¹ = (C' + E)⁻¹ - C'⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv C' hu2,
        Matrix.mul_one, nonsing_inv_mul _ hu1, Matrix.one_mul]
    rw [← e1, show C' - (C' + E) = -E by abel, Matrix.mul_neg, Matrix.neg_mul]
  have hinv2 : (1 - e)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ he1 two_pos]; linarith
  refine ⟨hpd, ?_, rdet_mono hpd (add_le_of_nonpos_right hEhi),
    rtr_mono (add_le_of_nonpos_right hEhi)⟩
  rw [hdiff, norm_neg]
  calc ‖(C' + E)⁻¹ * E * C'⁻¹‖ ≤ ‖(C' + E)⁻¹‖ * ‖E‖ * ‖C'⁻¹‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 2 * e * 1 := by
        gcongr
        exact hn1.trans hinv2
    _ = 2 * e := mul_one _

end Step

section Exec

/-! ### The executable scan -/

variable {ρ : Type*} {s : ℕ}

/-- Row `i` of a matrix of Gaussian rationals, as a `1 × s` matrix. -/
def qrow (X : Matrix ρ (Fin s) QC) (i : ρ) : Matrix Unit (Fin s) QC := Matrix.of fun _ a => X i a

theorem cm_qrow (X : Matrix ρ (Fin s) QC) (i : ρ) : cm (qrow X i) = rowVec (cm X) i := by
  ext ⟨⟩ a; rfl

theorem cm_smul_QC {m n : Type*} (c : QC) (M : Matrix m n QC) : cm (c • M) = QC.toC c • cm M := by
  ext i j
  simp [Matrix.smul_apply, QC.toC_mul]

theorem cm_ofQ_smul {m n : Type*} (q : ℚ) (M : Matrix m n QC) :
    cm (QC.ofQ q • M) = (q : ℝ) • cm M := by
  rw [cm_smul_QC, QC.toC_ofQ, ← Complex.ofReal_ratCast, Complex.coe_smul]

theorem cm_ofQ_smul_one (q : ℚ) :
    cm (QC.ofQ q • (1 : Matrix (Fin s) (Fin s) QC)) = (q : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
  rw [cm_ofQ_smul, cm_one]

/-- **Hermitian rounding** to `b` fractional bits: the upper triangle is rounded, the lower
triangle is its conjugate, and the diagonal keeps only its rounded real part. -/
def hround (b : ℕ) (M : Matrix (Fin s) (Fin s) QC) : Matrix (Fin s) (Fin s) QC :=
  Matrix.of fun a c =>
    if a < c then rndC b (M a c) else if c < a then star (rndC b (M c a))
    else ⟨rndQ b (M a a).re, 0⟩

theorem cm_hround_isHermitian (b : ℕ) (M : Matrix (Fin s) (Fin s) QC) :
    (cm (hround b M)).IsHermitian := by
  ext a c
  simp only [conjTranspose_apply, cm_apply, hround, Matrix.of_apply]
  rcases lt_trichotomy a c with h | h | h
  · simp [h, not_lt.2 h.le, QC.toC_star]
  · subst h
    simp only [lt_irrefl, ↓reduceIte]
    apply Complex.ext <;> simp [QC.toC]
  · simp [h, not_lt.2 h.le, QC.toC_star]

/-- The rounding error of a Hermitian matrix: every entry moves by at most `2·2^{-b}`. -/
theorem hround_entry_err (b : ℕ) (M : Matrix (Fin s) (Fin s) QC) (hM : (cm M).IsHermitian)
    (a c : Fin s) : ‖QC.toC (hround b M a c) - QC.toC (M a c)‖ ≤ 2 * (1 / 2 : ℝ) ^ b := by
  have hMac : QC.toC (M a c) = star (QC.toC (M c a)) := by
    have := congrFun (congrFun hM a) c
    simp only [conjTranspose_apply, cm_apply] at this
    exact this.symm
  simp only [hround, Matrix.of_apply]
  rcases lt_trichotomy a c with h | h | h
  · simp only [h, ↓reduceIte]
    exact rndC_err b (M a c)
  · subst h
    simp only [lt_irrefl, ↓reduceIte]
    have him : (M a a).im = 0 := by
      have h1 := congrArg Complex.im hMac
      simp only [QC.toC_im, Complex.star_def, Complex.conj_im] at h1
      have h2 : ((M a a).im : ℝ) = 0 := by linarith
      exact_mod_cast h2
    have e : QC.toC ⟨rndQ b (M a a).re, 0⟩ - QC.toC (M a a) =
        ((((rndQ b (M a a).re : ℚ) : ℝ) - ((M a a).re : ℝ) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [QC.toC, him]
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ b := by positivity
    linarith [rndQ_err b (M a a).re]
  · simp only [not_lt.2 h.le, h, ↓reduceIte]
    rw [QC.toC_star, hMac, ← star_sub, norm_star]
    exact rndC_err b (M c a)

theorem cm_hround_err (b : ℕ) (M : Matrix (Fin s) (Fin s) QC) (hM : (cm M).IsHermitian) :
    ‖cm (hround b M) - cm M‖ ≤ 2 * s * (1 / 2 : ℝ) ^ b := by
  have h := frobenius_entry_bound (X := cm (hround b M) - cm M) (h := 2 * (1 / 2 : ℝ) ^ b)
    (by positivity) (fun a c => by
      simpa only [Matrix.sub_apply, cm_apply] using hround_entry_err b M hM a c)
  calc _ ≤ _ := h
    _ = 2 * s * (1 / 2 : ℝ) ^ b := by rw [Fintype.card_fin]; ring

/-- The state of the scan: the stored inverse and the accepted rows in order. -/
structure OPState (ρ : Type*) (s : ℕ) where
  R : Matrix (Fin s) (Fin s) QC
  acc : List ρ

/-- The quadratic form `l = r R r†`. -/
def opL (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) : ℚ :=
  ((r * R * rᴴ) () ()).re

/-- `q = ‖R r†‖² = r R R r†` for Hermitian `R`. -/
def opQ (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) : ℚ :=
  ((r * R * (R * rᴴ)) () ()).re

/-- The acceptance quantity `w = l + ν q`, `ν = 1/256`. -/
def opW (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) : ℚ :=
  opL R r + opQ R r / 256

/-- `σ = α - 1 = -15/16` on acceptance (`w ≤ 1/2`), `σ = α = 1/16` on rejection. -/
def opSg (w : ℚ) : ℚ := if w ≤ 1 / 2 then -15 / 16 else 1 / 16

/-- The coefficient `t = σ / (1 + σ l)`. -/
def opT (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) : ℚ :=
  opSg (opW R r) / (1 + opSg (opW R r) * opL R r)

/-- The exact Sherman–Morrison update `R - t (R r†)(R r†)†`. -/
def opPre (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) :
    Matrix (Fin s) (Fin s) QC :=
  R - QC.ofQ (opT R r) • ((R * rᴴ) * (R * rᴴ)ᴴ)

/-- The diagonal shift `2 s h`, `h = 2^{-b}`. -/
def opShift (s b : ℕ) : ℚ := 2 * s * (1 / 2) ^ b

/-- **One step of the scan** on row `i`: decide on `w ≤ 1/2`, update the stored inverse by
Sherman–Morrison, round it Hermitian to `b` bits and shift it down by `2sh`. The new stored
inverse is memoised as an array (`QArr`), so each of its entries is computed once. -/
def opStep (b : ℕ) (X : Matrix ρ (Fin s) QC) (st : OPState ρ s) (i : ρ) : OPState ρ s where
  R := (QArr.ofMat (hround b (opPre st.R (qrow X i)) -
    QC.ofQ (opShift s b) • (1 : Matrix (Fin s) (Fin s) QC))).get
  acc := if opW st.R (qrow X i) ≤ 1 / 2 then st.acc ++ [i] else st.acc

/-- The initial state: `R = b₀⁻¹ I = 16 I`, nothing accepted. -/
def opInit : OPState ρ s := ⟨QC.ofQ 16 • (1 : Matrix (Fin s) (Fin s) QC), []⟩

/-- **The one-pass scan** of the rows in the given order. -/
def opScan (b : ℕ) (X : Matrix ρ (Fin s) QC) (rows : List ρ) : OPState ρ s :=
  rows.foldl (opStep b X) opInit

end Exec

section Correspondence

/-! ### The exact images of the executable quantities -/

variable {ρ : Type*} {s : ℕ}

theorem trace_unit (A : Matrix Unit Unit ℂ) : trace A = A () () := by
  simp [Matrix.trace]

theorem cm_opL (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) :
    ((opL R r : ℚ) : ℝ) = quadL (cm R) (cm r) := by
  rw [quadL, rtr, trace_unit, ← cm_conjTranspose, ← cm_mul, ← cm_mul, cm_apply, QC.toC_re, opL]

theorem cm_opQ (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) :
    ((opQ R r : ℚ) : ℝ) = quadQ (cm R) (cm r) := by
  rw [quadQ, rtr_mul_comm, trace_unit, ← cm_conjTranspose, ← cm_mul, ← cm_mul, ← cm_mul,
    cm_apply, QC.toC_re, opQ]

theorem cm_opW (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) :
    ((opW R r : ℚ) : ℝ) = quadL (cm R) (cm r) + quadQ (cm R) (cm r) / 256 := by
  rw [opW]; push_cast; rw [cm_opL, cm_opQ]

theorem cm_opPre (R : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC)
    (hR : (cm R).IsHermitian) :
    cm (opPre R r) = upd (cm R) (cm r) ((opSg (opW R r) : ℚ) : ℝ) := by
  have ht : ((opT R r : ℚ) : ℝ) = coefT (cm R) (cm r) ((opSg (opW R r) : ℚ) : ℝ) := by
    rw [coefT, ← cm_opL, opT]; push_cast; ring
  rw [opPre, upd, cm_sub, cm_ofQ_smul, ht, ← Complex.coe_smul]
  simp only [cm_mul, cm_conjTranspose]
  rw [conjTranspose_mul, conjTranspose_conjTranspose, hR.eq]

theorem cm_opStep_R (b : ℕ) (X : Matrix ρ (Fin s) QC) (st : OPState ρ s) (i : ρ) :
    cm (opStep b X st i).R =
      cm (hround b (opPre st.R (qrow X i))) - (2 * s * (1 / 2 : ℝ) ^ b) • 1 := by
  simp only [opStep, QArr.get_ofMat]
  rw [cm_sub, cm_ofQ_smul_one, opShift]
  push_cast; ring_nf

end Correspondence

section Invariant

/-! ### The prefix invariant -/

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {s : ℕ}

theorem smul_one_mono {a c : ℝ} (h : a ≤ c) : a • (1 : Matrix (Fin s) (Fin s) ℂ) ≤ c • 1 := by
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.2 h) zero_le_one

theorem rowGram_mono (Y : Matrix ρ (Fin s) ℂ) {I J : Finset ρ} (h : I ⊆ J) :
    rowGram Y I ≤ rowGram Y J := by
  have e : rowGram Y J = rowGram Y (J \ I) + rowGram Y I := by
    simp only [rowGram]; rw [Finset.sum_sdiff h]
  rw [e]
  exact le_add_of_nonneg_left (rowGram_nonneg Y _)

theorem rowGram_le_one {Y : Matrix ρ (Fin s) ℂ} (hY : ‖Y‖ ≤ 1) (P : Finset ρ) :
    rowGram Y P ≤ 1 := by
  calc rowGram Y P ≤ rowGram Y Finset.univ := rowGram_mono Y (Finset.subset_univ P)
    _ = Yᴴ * Y := rowGram_univ Y
    _ ≤ (‖Y‖ ^ 2) • (1 : Matrix (Fin s) (Fin s) ℂ) := conjTranspose_mul_self_le_norm_sq Y
    _ ≤ (1 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) :=
        smul_one_mono (by nlinarith [norm_nonneg Y])
    _ = 1 := one_smul _ _

/-- The target `B(P, A) = b₀ I + α Σ_{i∈P} x_i x_i† - Σ_{i∈A} x_i x_i†`, `b₀ = α = 1/16`. -/
noncomputable def btgt (Y : Matrix ρ (Fin s) ℂ) (P A : Finset ρ) : Matrix (Fin s) (Fin s) ℂ :=
  (1 / 16 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) + (1 / 16 : ℝ) • rowGram Y P - rowGram Y A

theorem btgt_isHermitian (Y : Matrix ρ (Fin s) ℂ) (P A : Finset ρ) : (btgt Y P A).IsHermitian := by
  have hG : ∀ I, (rowGram Y I).IsHermitian := fun I =>
    ((Matrix.nonneg_iff_posSemidef).1 (rowGram_nonneg Y I)).isHermitian
  exact ((isHermitian_one.smul (IsSelfAdjoint.all _)).add
    ((hG P).smul (IsSelfAdjoint.all _))).sub (hG A)

theorem btgt_le {Y : Matrix ρ (Fin s) ℂ} (hY : ‖Y‖ ≤ 1) (P A : Finset ρ) :
    btgt Y P A ≤ (1 / 8 : ℝ) • 1 := by
  rw [← sub_nonneg]
  have e : (1 / 8 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) - btgt Y P A =
      (1 / 16 : ℝ) • (1 - rowGram Y P) + rowGram Y A := by
    unfold btgt; module
  rw [e]
  exact add_nonneg (smul_nonneg (by norm_num) (sub_nonneg.2 (rowGram_le_one hY P)))
    (rowGram_nonneg Y A)

theorem shift_bounds {F : Matrix (Fin s) (Fin s) ℂ} (hF : F.IsHermitian) {a : ℝ} (hFa : ‖F‖ ≤ a) :
    -((2 * a) • (1 : Matrix (Fin s) (Fin s) ℂ)) ≤ F - a • 1 ∧ F - a • 1 ≤ 0 := by
  have h := le_add_norm_smul hF (isHermitian_zero (n := Fin s))
  simp only [sub_zero, zero_add, zero_sub] at h
  constructor
  · have h2 : -(‖F‖ • (1 : Matrix (Fin s) (Fin s) ℂ)) - a • 1 ≤ F - a • 1 := sub_le_sub_right h.2 _
    refine le_trans ?_ h2
    have h3 : ‖F‖ • (1 : Matrix (Fin s) (Fin s) ℂ) ≤ a • 1 := smul_one_mono hFa
    have e : -((2 * a) • (1 : Matrix (Fin s) (Fin s) ℂ)) = -(a • 1) - a • 1 := by module
    rw [e]
    exact sub_le_sub_right (neg_le_neg h3) _
  · rw [sub_nonpos]
    exact h.1.trans (smul_one_mono hFa)

/-- The initial potential `Ψ₀ = -s ln 16 - s/16`. -/
noncomputable def pot0 (s : ℕ) : ℝ := pot ((16 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ)) 0

/-- **The prefix invariant** after scanning the duplicate-free prefix `L`: the stored inverse
is positive definite, its inverse is within `8|L|sh` of `B(L, A)`, the potential has gained
`|L|/33`, and the accepted rows form a sublist of `L`. -/
structure OPInv (b : ℕ) (X : Matrix ρ (Fin s) QC) (L : List ρ) (st : OPState ρ s) :
    Prop where
  pd : (cm st.R).PosDef
  err : ‖(cm st.R)⁻¹ - btgt (cm X) L.toFinset st.acc.toFinset‖ ≤
    8 * L.length * s * (1 / 2 : ℝ) ^ b
  pot : pot0 s + (L.length : ℝ) / 33 ≤ pot (cm st.R) st.acc.length
  sub : st.acc.Sublist L

omit [Fintype ρ] in
theorem toFinset_append_singleton (L : List ρ) (i : ρ) :
    (L ++ [i]).toFinset = insert i L.toFinset := by
  ext x; simp

omit [Fintype ρ] in
theorem opInv_init (b : ℕ) (X : Matrix ρ (Fin s) QC) :
    OPInv b X [] (opInit : OPState ρ s) := by
  have hR : cm (opInit : OPState ρ s).R = (16 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
    simp only [opInit]; rw [cm_ofQ_smul_one]; norm_num
  have hB : btgt (cm X) ([] : List ρ).toFinset ([] : List ρ).toFinset =
      (1 / 16 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
    simp [btgt, rowGram]
  have hacc : (opInit : OPState ρ s).acc = [] := rfl
  refine ⟨?_, ?_, ?_, by rw [hacc]⟩
  · rw [hR]; exact posDef_smul_one (by norm_num)
  · rw [hR, hacc, inv_smul_one (by norm_num), hB]; norm_num
  · rw [hR, hacc]; simp [pot0]

/-- **One step preserves the invariant.** -/
theorem opInv_step {b : ℕ} {X : Matrix ρ (Fin s) QC}
    (hX : ‖cm X‖ ≤ 1) {L : List ρ} {st : OPState ρ s} (hI : OPInv b X L st) {i : ρ}
    (hi : i ∉ L) (hmesh : 8 * ((L.length : ℝ) + 1) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048) :
    OPInv b X (L ++ [i]) (opStep b X st i) := by
  set C := cm st.R with hCdef
  set rc := rowVec (cm X) i with hrcdef
  have hrc : cm (qrow X i) = rc := cm_qrow X i
  have hC : C.PosDef := hI.pd
  have hCh : C.IsHermitian := hC.isHermitian
  set l := quadL C rc with hldef
  set q := quadQ C rc with hqdef
  set h : ℝ := (1 / 2 : ℝ) ^ b with hhdef
  have hh0 : 0 ≤ h := by positivity
  have hl : 0 ≤ l := quadL_nonneg hC rc
  have hq : 0 ≤ q := quadQ_nonneg hCh rc
  have hw : ((opW st.R (qrow X i) : ℚ) : ℝ) = l + q / 256 := by rw [cm_opW, hrc]
  have hiL : i ∉ L.toFinset := fun h' => hi (List.mem_toFinset.1 h')
  have hiA : i ∉ st.acc.toFinset := fun h' => hi (hI.sub.subset (List.mem_toFinset.1 h'))
  set Bold := btgt (cm X) L.toFinset st.acc.toFinset with hBold
  set Bnew := btgt (cm X) (L ++ [i]).toFinset (opStep b X st i).acc.toFinset with hBnew
  -- the decision
  obtain ⟨sg, bacc, hsg, hD, hgain, hlen, hB, hsub⟩ : ∃ (sg : ℝ) (bacc : ℕ),
      ((opSg (opW st.R (qrow X i)) : ℚ) : ℝ) = sg ∧ 0 < 1 + sg * l ∧
      1 / 33 ≤ sg * (l + q / 256) / (1 + sg * l) + bacc ∧
      (opStep b X st i).acc.length = st.acc.length + bacc ∧
      Bnew = Bold + sg • (rcᴴ * rc) ∧ (opStep b X st i).acc.Sublist (L ++ [i]) := by
    by_cases ha : opW st.R (qrow X i) ≤ 1 / 2
    · have hacc : (opStep b X st i).acc = st.acc ++ [i] := by
        simp only [opStep, ha, ↓reduceIte]
      have hwr : l + q / 256 ≤ 1 / 2 := by
        have h1 : ((opW st.R (qrow X i) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.2 ha
        have h2 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
        rw [hw, h2] at h1; exact h1
      obtain ⟨hD, hg⟩ := accept_gain hl hq hwr
      refine ⟨-15 / 16, 1, by simp only [opSg, ha, ↓reduceIte]; norm_num, hD,
        by push_cast; linarith, by simp [hacc], ?_,
        by rw [hacc]; exact hI.sub.append (List.Sublist.refl _)⟩
      rw [hBnew, hBold, hacc, toFinset_append_singleton, toFinset_append_singleton, btgt, btgt,
        rowGram_insert _ hiL, rowGram_insert _ hiA]
      module
    · have hacc : (opStep b X st i).acc = st.acc := by
        simp only [opStep, ha, ↓reduceIte]
      have hwr : 1 / 2 < l + q / 256 := by
        have h1 : ((1 / 2 : ℚ) : ℝ) < ((opW st.R (qrow X i) : ℚ) : ℝ) :=
          Rat.cast_lt.2 (lt_of_not_ge ha)
        have h2 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
        rw [hw, h2] at h1; exact h1
      obtain ⟨hD, hg⟩ := reject_gain hl hq hwr
      refine ⟨1 / 16, 0, by simp only [opSg, ha, ↓reduceIte]; norm_num, hD,
        by push_cast; linarith, by simp [hacc], ?_,
        by rw [hacc]; exact hI.sub.trans (List.sublist_append_left L [i])⟩
      rw [hBnew, hBold, hacc, toFinset_append_singleton, btgt, btgt, rowGram_insert _ hiL]
      module
  -- the exact update
  set C' := upd C rc sg with hC'def
  have hpre : cm (opPre st.R (qrow X i)) = C' := by rw [cm_opPre _ _ hCh, hrc, hsg]
  have hC' : C'.PosDef := upd_posDef hC rc hD
  have hinv' : C'⁻¹ = C⁻¹ + (sg : ℂ) • (rcᴴ * rc) := upd_inv hC rc hD.ne'
  have hdiff : C'⁻¹ - Bnew = C⁻¹ - Bold := by
    rw [hinv', hB, Complex.coe_smul]; abel
  have hδ : 8 * (L.length : ℝ) * s * h ≤ 1 / 2048 := by
    have : 8 * (L.length : ℝ) * s * h ≤ 8 * ((L.length : ℝ) + 1) * s * h := by
      have : (0 : ℝ) ≤ 8 * s * h := by positivity
      nlinarith
    linarith
  -- `1 ≤ C'`
  have hge1 : (1 : Matrix (Fin s) (Fin s) ℂ) ≤ C' := by
    have hCi0 : 0 ≤ C'⁻¹ := (Matrix.nonneg_iff_posSemidef).2 hC'.inv.posSemidef
    have hBh : Bnew.IsHermitian := by rw [hBnew]; exact btgt_isHermitian _ _ _
    have h1 := (le_add_norm_smul hC'.inv.isHermitian hBh).1
    have h2 : ‖C'⁻¹ - Bnew‖ ≤ 1 / 2048 := by rw [hdiff]; exact hI.err.trans hδ
    have h3 : C'⁻¹ ≤ (1 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
      calc C'⁻¹ ≤ Bnew + ‖C'⁻¹ - Bnew‖ • 1 := h1
        _ ≤ (1 / 8 : ℝ) • 1 + (1 / 2048 : ℝ) • 1 :=
            add_le_add (btgt_le hX _ _) (smul_one_mono h2)
        _ ≤ (1 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
            rw [← add_smul]; exact smul_one_mono (by norm_num)
    have h4 : ‖C'⁻¹‖ ≤ 1 := norm_le_of_nonneg_of_le hCi0 zero_le_one h3
    simpa using smul_one_le_of_norm_inv_le hC' one_pos h4
  -- rounding
  set F := cm (hround b (opPre st.R (qrow X i))) - C' with hFdef
  have hFh : F.IsHermitian := (cm_hround_isHermitian b _).sub hC'.isHermitian
  have hF : ‖F‖ ≤ 2 * s * h := by
    have := cm_hround_err b (opPre st.R (qrow X i)) (by rw [hpre]; exact hC'.isHermitian)
    rwa [hpre] at this
  set E := F - (2 * s * h) • (1 : Matrix (Fin s) (Fin s) ℂ) with hEdef
  have hRn : cm (opStep b X st i).R = C' + E := by
    rw [cm_opStep_R, hEdef, hFdef]; abel
  obtain ⟨hElo, hEhi⟩ := shift_bounds hFh hF
  have he2 : 2 * (2 * (s : ℝ) * h) ≤ 1 / 2 := by
    have : (0 : ℝ) ≤ 8 * L.length * s * h := by positivity
    nlinarith
  obtain ⟨hpdn, hinvn, hdetn, htrn⟩ :=
    round_step hge1 (e := 2 * (2 * s * h)) (by positivity) he2 hElo hEhi
  refine ⟨hRn ▸ hpdn, ?_, ?_, hsub⟩
  · rw [hRn]
    calc ‖(C' + E)⁻¹ - Bnew‖ = ‖((C' + E)⁻¹ - C'⁻¹) + (C'⁻¹ - Bnew)‖ := by congr 1; abel
      _ ≤ ‖(C' + E)⁻¹ - C'⁻¹‖ + ‖C'⁻¹ - Bnew‖ := norm_add_le _ _
      _ ≤ 2 * (2 * (2 * s * h)) + 8 * L.length * s * h := by
          rw [hdiff]; exact add_le_add hinvn hI.err
      _ = 8 * ((L ++ [i]).length : ℕ) * s * h := by
          simp only [List.length_append, List.length_singleton]; push_cast; ring
  · rw [hRn, hlen]
    have h1 := pot_upd hC rc hD st.acc.length bacc
    have h2 := gain_ge (q := q) hD
    have h3 : pot C' (st.acc.length + bacc) ≤ pot (C' + E) (st.acc.length + bacc) := by
      have hl1 : Real.log (rdet (C' + E)) ≤ Real.log (rdet C') :=
        Real.log_le_log (rdet_pos hpdn) hdetn
      simp only [pot]
      linarith
    have h4 := hI.pot
    have h5 : coefT C rc sg * q / 256 = sg / (1 + sg * l) * q / 256 := rfl
    simp only [List.length_append, List.length_singleton]
    push_cast at h1 h4 ⊢
    linarith

/-- **The invariant along the scan.** -/
theorem opInv_scan {b : ℕ} {X : Matrix ρ (Fin s) QC}
    (hX : ‖cm X‖ ≤ 1) {d : ℕ} (hmesh : 8 * (d : ℝ) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048) :
    ∀ L : List ρ, L.Nodup → L.length ≤ d → OPInv b X L (opScan b X L) := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _ _; exact opInv_init b X
  | append_singleton L i ih =>
    intro hnd hlen
    have hnd' : L.Nodup := hnd.sublist (List.sublist_append_left L [i])
    have hi : i ∉ L := by
      intro h'
      exact (List.nodup_append.1 hnd).2.2 i h' i (List.mem_singleton_self i) rfl
    have hlen' : L.length + 1 ≤ d := by simpa using hlen
    have hstep := opInv_step hX (ih hnd' (by omega)) hi (by
      have hd : (L.length : ℝ) + 1 ≤ d := by exact_mod_cast hlen'
      have : (0 : ℝ) ≤ 8 * s * (1 / 2 : ℝ) ^ b := by positivity
      nlinarith)
    simpa only [opScan, List.foldl_append, List.foldl_cons, List.foldl_nil] using hstep

end Invariant

section Final

/-! ### Enough accepted rows, and the Gram bound -/

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {s : ℕ}

theorem rtr_one : rtr (1 : Matrix (Fin s) (Fin s) ℂ) = s := by
  simp [rtr, Matrix.trace_one]

theorem pot0_eq (s : ℕ) : pot0 s = -(s * Real.log 16) - s / 16 := by
  rw [pot0, pot, rdet_smul_one, rtr_smul, rtr_one, Fintype.card_fin, Real.log_pow]
  push_cast; ring

theorem log_257_128 : Real.log (257 / 128) ≤ 0.6931471808 + 1 / 256 := by
  have e : (257 / 128 : ℝ) = 2 * (257 / 256) := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num)]
  have h1 := Real.log_two_lt_d9
  have h2 : Real.log (257 / 256) ≤ 257 / 256 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith

/-- **The scan accepts at least `s` rows and the accepted Gram matrix is at most
`(1/8 + 1/2048) I`.** -/
theorem opScan_spec {b : ℕ} {X : Matrix ρ (Fin s) QC}
    (hX : ‖cm X‖ ≤ 1) {rows : List ρ} (hnd : rows.Nodup)
    (hmesh : 8 * (rows.length : ℝ) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048)
    (hd : 64 * s ≤ rows.length) :
    (opScan b X rows).acc.Sublist rows ∧ s ≤ (opScan b X rows).acc.length ∧
      rowGram (cm X) (opScan b X rows).acc.toFinset ≤
        (257 / 2048 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
  have hI := opInv_scan hX hmesh rows hnd le_rfl
  set st := opScan b X rows with hst
  set R := cm st.R with hRdef
  have hpd : R.PosDef := hI.pd
  have hRi0 : 0 ≤ R⁻¹ := (Matrix.nonneg_iff_posSemidef).2 hpd.inv.posSemidef
  have herr : ‖R⁻¹ - btgt (cm X) rows.toFinset st.acc.toFinset‖ ≤ 1 / 2048 := hI.err.trans hmesh
  have hup := (le_add_norm_smul hpd.inv.isHermitian
    (btgt_isHermitian (cm X) rows.toFinset st.acc.toFinset)).1
  refine ⟨hI.sub, ?_, ?_⟩
  · -- `R⁻¹ ≤ (257/2048) I`, so `det R ≥ (2048/257)^s`
    have hRi : R⁻¹ ≤ (257 / 2048 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
      calc R⁻¹ ≤ btgt (cm X) rows.toFinset st.acc.toFinset +
            ‖R⁻¹ - btgt (cm X) rows.toFinset st.acc.toFinset‖ • 1 := hup
        _ ≤ (1 / 8 : ℝ) • 1 + (1 / 2048 : ℝ) • 1 := add_le_add (btgt_le hX _ _) (smul_one_mono herr)
        _ = (257 / 2048 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by rw [← add_smul]; norm_num
    have hn : ‖R⁻¹‖ ≤ 257 / 2048 := norm_le_of_nonneg_of_le hRi0 (by norm_num) hRi
    have hge := smul_one_le_of_norm_inv_le hpd (by norm_num) hn
    have hdet := rdet_mono (posDef_smul_one (by norm_num)) hge
    rw [rdet_smul_one, Fintype.card_fin] at hdet
    have hlog : (s : ℝ) * Real.log (2048 / 257) ≤ Real.log (rdet R) := by
      have := Real.log_le_log (by positivity) hdet
      rwa [Real.log_pow, show ((257 / 2048 : ℝ))⁻¹ = 2048 / 257 by norm_num] at this
    have htr : 0 ≤ rtr R := rtr_nonneg ((Matrix.nonneg_iff_posSemidef).2 hpd.posSemidef)
    have hpot := hI.pot
    rw [pot0_eq, pot] at hpot
    have hlog16 : Real.log 16 + Real.log (257 / 2048) = Real.log (257 / 128) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hlogi : Real.log (2048 / 257) = -Real.log (257 / 2048) := by
      rw [← Real.log_inv]; norm_num
    have h257 := log_257_128
    have hd' : 64 * (s : ℝ) ≤ rows.length := by exact_mod_cast hd
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have key : (s : ℝ) ≤ st.acc.length := by
      rw [hlogi] at hlog
      nlinarith
    exact_mod_cast key
  · -- the Gram bound
    have h3 : 0 ≤ btgt (cm X) rows.toFinset st.acc.toFinset + (1 / 2048 : ℝ) • 1 :=
      calc (0 : Matrix (Fin s) (Fin s) ℂ) ≤ R⁻¹ := hRi0
        _ ≤ btgt (cm X) rows.toFinset st.acc.toFinset +
            ‖R⁻¹ - btgt (cm X) rows.toFinset st.acc.toFinset‖ • 1 := hup
        _ ≤ btgt (cm X) rows.toFinset st.acc.toFinset + (1 / 2048 : ℝ) • 1 :=
            add_le_add le_rfl (smul_one_mono herr)
    rw [← sub_nonneg]
    have e : (257 / 2048 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) - rowGram (cm X) st.acc.toFinset =
        (1 / 16 : ℝ) • (1 - rowGram (cm X) rows.toFinset) +
          (btgt (cm X) rows.toFinset st.acc.toFinset + (1 / 2048 : ℝ) • 1) := by
      unfold btgt; module
    rw [e]
    exact add_nonneg (smul_nonneg (by norm_num) (sub_nonneg.2 (rowGram_le_one hX _))) h3

/-- Along the scan the represented inverse stays below `(1/8 + 1/2048) I`. -/
theorem opInv_inv_le {b : ℕ} {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) {L : List ρ}
    {st : OPState ρ s} (hI : OPInv b X L st)
    (hmesh : 8 * (L.length : ℝ) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048) :
    (cm st.R)⁻¹ ≤ (257 / 2048 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
  have herr : ‖(cm st.R)⁻¹ - btgt (cm X) L.toFinset st.acc.toFinset‖ ≤ 1 / 2048 :=
    hI.err.trans hmesh
  have hup := (le_add_norm_smul hI.pd.inv.isHermitian
    (btgt_isHermitian (cm X) L.toFinset st.acc.toFinset)).1
  calc (cm st.R)⁻¹ ≤ btgt (cm X) L.toFinset st.acc.toFinset +
        ‖(cm st.R)⁻¹ - btgt (cm X) L.toFinset st.acc.toFinset‖ • 1 := hup
    _ ≤ (1 / 8 : ℝ) • 1 + (1 / 2048 : ℝ) • 1 := add_le_add (btgt_le hX _ _) (smul_one_mono herr)
    _ = (257 / 2048 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by rw [← add_smul]; norm_num

/-- **The stored inverse stays of size `O(d)`**: after `j` rows of the scan, `Tr R ≤ 256 (j + s)`.
With `R ⪰ 0` this bounds every entry of `R`, so the stored dyadic entries need `O(1 + log d)`
integer bits. -/
theorem opInv_rtr_le {b : ℕ} {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) {L : List ρ}
    {st : OPState ρ s} (hI : OPInv b X L st)
    (hmesh : 8 * (L.length : ℝ) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048) :
    rtr (cm st.R) ≤ 256 * ((L.length : ℝ) + s) := by
  set R := cm st.R with hRdef
  have hpd : R.PosDef := hI.pd
  have hRi0 : 0 ≤ R⁻¹ := (Matrix.nonneg_iff_posSemidef).2 hpd.inv.posSemidef
  have hn : ‖R⁻¹‖ ≤ 257 / 2048 :=
    norm_le_of_nonneg_of_le hRi0 (by norm_num) (opInv_inv_le hX hI hmesh)
  have hge := smul_one_le_of_norm_inv_le hpd (by norm_num) hn
  have hdet := rdet_mono (posDef_smul_one (by norm_num)) hge
  rw [rdet_smul_one, Fintype.card_fin] at hdet
  have hlog : (s : ℝ) * Real.log (2048 / 257) ≤ Real.log (rdet R) := by
    have := Real.log_le_log (by positivity) hdet
    rwa [Real.log_pow, show ((257 / 2048 : ℝ))⁻¹ = 2048 / 257 by norm_num] at this
  have hpot := hI.pot
  rw [pot0_eq, pot] at hpot
  have hA : (st.acc.length : ℝ) ≤ L.length := by exact_mod_cast hI.sub.length_le
  have hlog16 : Real.log 16 - Real.log (2048 / 257) = Real.log (257 / 128) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have h257 := log_257_128
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hL0 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  nlinarith

end Final

section Words

/-! ### The stored words: size and dyadic grid -/

variable {ρ : Type*} {s : ℕ}

/-- A Gaussian rational on the dyadic grid `2^{-b} ℤ[i]`. -/
def OnGrid (b : ℕ) (z : QC) : Prop := ∃ m n : ℤ, z.re = m / 2 ^ b ∧ z.im = n / 2 ^ b

theorem onGrid_hround (b : ℕ) (M : Matrix (Fin s) (Fin s) QC) (a c : Fin s) :
    OnGrid b (hround b M a c) := by
  simp only [hround, Matrix.of_apply]
  split_ifs
  · exact ⟨⌊(M a c).re * 2 ^ b⌋, ⌊(M a c).im * 2 ^ b⌋, rfl, rfl⟩
  · refine ⟨⌊(M c a).re * 2 ^ b⌋, -⌊(M c a).im * 2 ^ b⌋, rfl, ?_⟩
    simp [rndC, rndQ, neg_div]
  · exact ⟨⌊(M a a).re * 2 ^ b⌋, 0, rfl, by simp⟩

/-- Every entry of a stored inverse after a step lies on the grid `2^{-b} ℤ[i]`. -/
theorem opStep_onGrid (b : ℕ) (X : Matrix ρ (Fin s) QC) (st : OPState ρ s) (i : ρ)
    (a c : Fin s) : OnGrid b ((opStep b X st i).R a c) := by
  obtain ⟨m, n, hm, hn⟩ := onGrid_hround b (opPre st.R (qrow X i)) a c
  simp only [opStep, QArr.get_ofMat_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : a = c
  · subst h
    refine ⟨m - 2 * s, n, ?_, ?_⟩
    · simp only [QC.sub_re, QC.mul_re, Matrix.one_apply_eq, hm, opShift, QC.ofQ, QC.one_re,
        QC.one_im]
      rw [div_pow, one_pow]
      push_cast
      field_simp
      ring
    · simp only [QC.sub_im, QC.mul_im, Matrix.one_apply_eq, hn, QC.ofQ, QC.one_re, QC.one_im]
      ring
  · refine ⟨m, n, ?_, ?_⟩
    · simp only [QC.sub_re, QC.mul_re, Matrix.one_apply_ne h, hm, QC.zero_re, QC.zero_im]; ring
    · simp only [QC.sub_im, QC.mul_im, Matrix.one_apply_ne h, hn, QC.zero_re, QC.zero_im]; ring

theorem opInit_onGrid (b : ℕ) (a c : Fin s) : OnGrid b ((opInit : OPState ρ s).R a c) := by
  simp only [opInit, Matrix.smul_apply, smul_eq_mul]
  by_cases h : a = c
  · subst h
    refine ⟨16 * 2 ^ b, 0, ?_, ?_⟩
    · simp [QC.ofQ]
    · simp [QC.ofQ]
  · exact ⟨0, 0, by simp [Matrix.one_apply_ne h], by simp [Matrix.one_apply_ne h]⟩

/-- **The stored words of the scan.** After the prefix `L` every entry of the stored inverse lies
on the grid `2^{-b} ℤ[i]`. -/
theorem opScan_onGrid (b : ℕ) (X : Matrix ρ (Fin s) QC) (L : List ρ) (a c : Fin s) :
    OnGrid b ((opScan b X L).R a c) := by
  rcases List.eq_nil_or_concat L with h | ⟨L', i, h⟩
  · subst h; exact opInit_onGrid b a c
  · subst h
    simp only [opScan, List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact opStep_onGrid b X _ i a c


section Bounds

variable [Fintype ρ] [DecidableEq ρ]

/-- **Sizes of the stored words.** After a duplicate-free prefix of `j ≤ d` rows, with
`8 d s 2^{-b} ≤ 1/2048` and `‖X‖ ≤ 1`, every entry of the stored inverse is `(m + n i)/2^b` with
`|m|, |n| ≤ 256 (j + s) 2^b`. -/
theorem opScan_words {b : ℕ} {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) {d : ℕ}
    (hmesh : 8 * (d : ℝ) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048) {L : List ρ} (hnd : L.Nodup)
    (hlen : L.length ≤ d) (a c : Fin s) :
    ∃ m n : ℤ, (opScan b X L).R a c = ⟨m / 2 ^ b, n / 2 ^ b⟩ ∧
      |(m : ℝ)| ≤ 256 * ((L.length : ℝ) + s) * 2 ^ b ∧
      |(n : ℝ)| ≤ 256 * ((L.length : ℝ) + s) * 2 ^ b := by
  obtain ⟨m, n, hm, hn⟩ := opScan_onGrid b X L a c
  have hI := opInv_scan hX hmesh L hnd hlen
  have hmeshL : 8 * (L.length : ℝ) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048 := by
    refine le_trans ?_ hmesh
    have hl : (L.length : ℝ) ≤ d := by exact_mod_cast hlen
    have : (0 : ℝ) ≤ 8 * s * (1 / 2 : ℝ) ^ b := by positivity
    nlinarith
  have htr := opInv_rtr_le hX hI hmeshL
  have hR0 : 0 ≤ cm (opScan b X L).R := (Matrix.nonneg_iff_posSemidef).2 hI.pd.posSemidef
  have hent : ‖QC.toC ((opScan b X L).R a c)‖ ≤ 256 * ((L.length : ℝ) + s) :=
    (norm_apply_le_norm (cm (opScan b X L).R) a c).trans ((norm_le_rtr_of_nonneg hR0).trans htr)
  have hre : |((((opScan b X L).R a c).re : ℚ) : ℝ)| ≤ 256 * ((L.length : ℝ) + s) := by
    have := Complex.abs_re_le_norm (QC.toC ((opScan b X L).R a c))
    rw [QC.toC_re] at this
    exact this.trans hent
  have him : |((((opScan b X L).R a c).im : ℚ) : ℝ)| ≤ 256 * ((L.length : ℝ) + s) := by
    have := Complex.abs_im_le_norm (QC.toC ((opScan b X L).R a c))
    rw [QC.toC_im] at this
    exact this.trans hent
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  have hm' : (m : ℝ) = ((((opScan b X L).R a c).re : ℚ) : ℝ) * 2 ^ b := by
    rw [hm]; push_cast; field_simp
  have hn' : (n : ℝ) = ((((opScan b X L).R a c).im : ℚ) : ℝ) * 2 ^ b := by
    rw [hn]; push_cast; field_simp
  refine ⟨m, n, QC.ext hm hn, ?_, ?_⟩
  · rw [hm', abs_mul, abs_of_pos h2]; exact mul_le_mul_of_nonneg_right hre h2.le
  · rw [hn', abs_mul, abs_of_pos h2]; exact mul_le_mul_of_nonneg_right him h2.le

end Bounds

end Words

end OnePass

open OnePass

section Selector

/-! ### The one-pass row choice of a supplied matrix (Lemma H.1) -/

variable {k s : ℕ}

/-- Fractional bits of the coarse selection copy, `⌈log₂ d⌉ + 10`. -/
def onePassSelBits (d : ℕ) : ℕ := Nat.clog 2 d + 10

/-- Fractional bits of the stored inverse, `⌈log₂ (2^14 d s)⌉`. -/
def onePassMeshBits (d s : ℕ) : ℕ := Nat.clog 2 (2 ^ 14 * d * s)

/-- The coarse selection copy `(7/8) round(V'_{:,S})`, used only to choose rows. -/
def onePassCopy (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) :
    Matrix (Fin k ⊕ Fin s) (Fin s) QC :=
  QC.ofQ (7 / 8) • rndM (onePassSelBits (k + s)) (V'.submatrix id Sum.inr)

/-- **The one-pass row choice**: the first `s` rows accepted by one scan of the selection copy
in the order `allRows k s`. -/
def onePassRows (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) : List (Fin k ⊕ Fin s) :=
  (opScan (onePassMeshBits (k + s) s) (onePassCopy V') (allRows k s)).acc.take s

/-- The one-pass row permutation: the chosen rows go to the last `s` indices. -/
def onePassPerm (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) : Equiv.Perm (Fin k ⊕ Fin s) :=
  permOfList (onePassRows V')

theorem norm_ratC (q : ℚ) : ‖((q : ℚ) : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

/-- Lemma H.1 with the closeness hypothesis on the last `s` columns only. -/
theorem onePassRows_spec_cols (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    (h64 : 64 * s ≤ k + s) {Y : Matrix (Fin k ⊕ Fin s) (Fin s) ℂ} (hY : ‖Y‖ ≤ 1)
    {e : ℝ} (hYe : ‖(cm V').submatrix id Sum.inr - Y‖ ≤ e) (he1 : e ≤ 1 / 16) :
    (onePassRows V').Nodup ∧ (onePassRows V').length = s ∧
      ‖restrictRows Y (onePassRows V').toFinset‖ < 1 / 2 := by
  have hd0 : (0 : ℝ) < ((k + s : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + s by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hsd : (s : ℝ) ≤ ((k + s : ℕ) : ℝ) := by exact_mod_cast (show s ≤ k + s by omega)
  set Y' := (cm V').submatrix id Sum.inr with hY'def
  -- the rounded copy
  set Y0 := cm (rndM (onePassSelBits (k + s)) (V'.submatrix id Sum.inr)) with hY0def
  have hY0 : ‖Y0 - Y'‖ ≤ 1 / 512 := by
    have h1 := rndM_err (onePassSelBits (k + s)) (V'.submatrix id Sum.inr)
    rw [cm_submatrix] at h1
    have hcard : (Fintype.card (Fin k ⊕ Fin s) : ℝ) + Fintype.card (Fin s) =
        ((k + s : ℕ) : ℝ) + s := by simp
    rw [hcard] at h1
    refine h1.trans ?_
    have hpow : ((k + s : ℕ) : ℝ) ≤ 2 ^ Nat.clog 2 (k + s) := by
      exact_mod_cast Nat.le_pow_clog one_lt_two (k + s)
    have hh : (1 / 2 : ℝ) ^ Nat.clog 2 (k + s) ≤ 1 / ((k + s : ℕ) : ℝ) := by
      rw [one_div_pow]; exact one_div_le_one_div_of_le hd0 hpow
    have hh0 : (0 : ℝ) ≤ (1 / 2) ^ Nat.clog 2 (k + s) := by positivity
    have h2 : (((k + s : ℕ) : ℝ) + s) * (1 / 2) ^ Nat.clog 2 (k + s) ≤
        (2 * ((k + s : ℕ) : ℝ)) * (1 / ((k + s : ℕ) : ℝ)) :=
      mul_le_mul (by linarith) hh hh0 (by positivity)
    have h3 : (2 * ((k + s : ℕ) : ℝ)) * (1 / ((k + s : ℕ) : ℝ)) = 2 := by
      field_simp
    have e1 : (((k + s : ℕ) : ℝ) + s) * (1 / 2) ^ onePassSelBits (k + s) =
        ((((k + s : ℕ) : ℝ) + s) * (1 / 2) ^ Nat.clog 2 (k + s)) * (1 / 1024) := by
      rw [onePassSelBits, pow_add]; ring
    rw [e1]
    linarith
  -- the selection copy
  have hXc : cm (onePassCopy V') = ((7 / 8 : ℚ) : ℂ) • Y0 := by
    rw [onePassCopy, cm_smul_QC, QC.toC_ofQ]
  have hY0n : ‖Y0‖ ≤ 1 + 1 / 16 + 1 / 512 := by
    have e : Y0 = Y + (Y' - Y) + (Y0 - Y') := by abel
    rw [e]
    calc ‖Y + (Y' - Y) + (Y0 - Y')‖ ≤ ‖Y‖ + ‖Y' - Y‖ + ‖Y0 - Y'‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 + 1 / 16 + 1 / 512 := by linarith
  have hX : ‖cm (onePassCopy V')‖ ≤ 1 := by
    rw [hXc, norm_smul, norm_ratC]
    have : |((7 / 8 : ℚ) : ℝ)| = 7 / 8 := by norm_num
    rw [this]
    nlinarith [norm_nonneg Y0]
  -- the mesh
  set b := onePassMeshBits (k + s) s with hbdef
  have hlen : (allRows k s).length = k + s := by simp [allRows]
  have hmesh : 8 * ((allRows k s).length : ℝ) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048 := by
    rw [hlen]
    have hpowb : ((2 ^ 14 * (k + s) * s : ℕ) : ℝ) ≤ 2 ^ b := by
      exact_mod_cast Nat.le_pow_clog one_lt_two _
    have hpos : (0 : ℝ) < ((2 ^ 14 * (k + s) * s : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 ^ 14 * (k + s) * s by positivity)
    have hhb : (1 / 2 : ℝ) ^ b ≤ 1 / ((2 ^ 14 * (k + s) * s : ℕ) : ℝ) := by
      rw [one_div_pow]; exact one_div_le_one_div_of_le hpos hpowb
    have hc : (0 : ℝ) ≤ 8 * ((k + s : ℕ) : ℝ) * s := by positivity
    calc 8 * ((k + s : ℕ) : ℝ) * s * (1 / 2 : ℝ) ^ b ≤
          8 * ((k + s : ℕ) : ℝ) * s * (1 / ((2 ^ 14 * (k + s) * s : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hhb hc
      _ = 1 / 2048 := by
          have hne : ((k + s : ℕ) : ℝ) ≠ 0 := hd0.ne'
          have hsne : (s : ℝ) ≠ 0 := hs0.ne'
          push_cast at hne ⊢
          field_simp
          ring
  have hd64 : 64 * s ≤ (allRows k s).length := by rw [hlen]; omega
  obtain ⟨hsub, -, hgram⟩ := opScan_spec hX nodup_allRows hmesh hd64
  have hcount := (opScan_spec hX nodup_allRows hmesh hd64).2.1
  set acc := (opScan b (onePassCopy V') (allRows k s)).acc with haccdef
  have hrows : onePassRows V' = acc.take s := rfl
  have hInd : (acc.take s).Nodup :=
    (nodup_allRows.sublist hsub).sublist (List.take_sublist s acc)
  have hIlen : (acc.take s).length = s := by rw [List.length_take]; omega
  have hIsub : (acc.take s).toFinset ⊆ acc.toFinset := fun x hx =>
    List.mem_toFinset.2 ((List.take_sublist s acc).subset (List.mem_toFinset.1 hx))
  rw [hrows]
  refine ⟨hInd, hIlen, ?_⟩
  set I := (acc.take s).toFinset with hIdef
  -- the chosen rows of the selection copy
  have hGI := (rowGram_mono (cm (onePassCopy V')) hIsub).trans hgram
  have hXI : ‖restrictRows (cm (onePassCopy V')) I‖ ^ 2 ≤ 257 / 2048 := by
    rw [← norm_conjTranspose_mul_self', restrictRows_gram]
    exact norm_le_of_nonneg_of_le (rowGram_nonneg _ _) (by norm_num) hGI
  -- transfer to the exact columns
  have hsplit : restrictRows Y I =
      restrictRows (Y - Y0) I + ((8 / 7 : ℚ) : ℂ) • restrictRows (cm (onePassCopy V')) I := by
    rw [hXc]
    ext a c
    simp only [restrictRows, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, id]
    push_cast; ring
  have hR1 : ‖restrictRows (Y - Y0) I‖ ≤ e + 1 / 512 := by
    refine (norm_submatrix_le _ Subtype.val_injective Function.injective_id).trans ?_
    have e1 : Y - Y0 = -(Y' - Y) - (Y0 - Y') := by abel
    rw [e1]
    calc ‖-(Y' - Y) - (Y0 - Y')‖ ≤ ‖-(Y' - Y)‖ + ‖Y0 - Y'‖ := norm_sub_le _ _
      _ = ‖Y' - Y‖ + ‖Y0 - Y'‖ := by rw [norm_neg]
      _ ≤ e + 1 / 512 := add_le_add hYe hY0
  have hx0 := norm_nonneg (restrictRows (cm (onePassCopy V')) I)
  rw [hsplit]
  calc ‖restrictRows (Y - Y0) I + ((8 / 7 : ℚ) : ℂ) • restrictRows (cm (onePassCopy V')) I‖
      ≤ ‖restrictRows (Y - Y0) I‖ + ‖((8 / 7 : ℚ) : ℂ) • restrictRows (cm (onePassCopy V')) I‖ :=
        norm_add_le _ _
    _ = ‖restrictRows (Y - Y0) I‖ + 8 / 7 * ‖restrictRows (cm (onePassCopy V')) I‖ := by
        rw [norm_smul, norm_ratC]; norm_num
    _ < 1 / 2 := by nlinarith

/-- **Lemma H.1 (`lem:stream-rows`), executable form.** For `d = k + s`, `1 ≤ s`, `64 s ≤ d`, a
contraction `U` and a supplied `V'` with `‖V' - U‖ ≤ e ≤ 1/16`, the one-pass choice is a
duplicate-free list of `s` rows on which the exact columns `U_{:,S}` have norm below `1/2`. -/
theorem onePassRows_spec (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    (h64 : 64 * s ≤ k + s) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 16) :
    (onePassRows V').Nodup ∧ (onePassRows V').length = s ∧
      ‖restrictRows (U.submatrix id Sum.inr) (onePassRows V').toFinset‖ < 1 / 2 := by
  refine onePassRows_spec_cols V' hs1 h64
    ((norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU) ?_ he1
  have : (cm V').submatrix id Sum.inr - U.submatrix id Sum.inr = (cm V' - U).submatrix id Sum.inr := by
    ext a c; simp
  rw [this]; exact (norm_submatrix_le _ Function.injective_id Sum.inr_injective).trans hUe

/-- **The one-pass permutation works for every nearby exact matrix**: under the hypotheses of
`execPerm_spec`, `‖D(P_π⁻¹ U)‖ < 1/2` for `π = onePassPerm V'`. -/
theorem onePassPerm_spec (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hd : 256 ≤ k + s)
    (hs : s = (k + s) / 128) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 16) :
    ‖blkD (permMat (onePassPerm V')⁻¹ * U)‖ < 1 / 2 := by
  obtain ⟨hnd, hlen, hnorm⟩ := onePassRows_spec V' (by omega) (by omega) hU hUe he1
  exact (blkD_permOfList_le U hnd hlen).trans_lt hnorm

end Selector

end Exec

end LinearQuerySynthesis
