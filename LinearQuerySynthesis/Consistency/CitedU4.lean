import LinearQuerySynthesis.Consistency.CitedAngleDefs

/-! # Theorem F.1: the error of the flag-angle words (`angW_binCode`, `acute_err`, `clip_err`) -/

/-!
Error budget, in units of `2^{-m}`:
* angle search (`angleFloor_arg`): `2π/2^7 + 2(m+5)π·28·2^{-(m+24)} ≤ 1/16` (`angleFloor_arg_le`);
* the constant `2π` to `m + 4` bits and the rounding: `1/16 + 1/2`, and the cap is harmless since
  both angles are at most `1` (`angOut_err`, which accepts any search error up to `7/16`);
* clipped angle only: the square roots at `Q = P + m + 8` fractional bits move the sine by at most
  `3·2^{-Q}` (`clip_sine`) and the modulus by `2^{-Q}` (`sqrt_step`); `arcsin` is `5/3`-Lipschitz on
  `[0, 4/5]` (`abs_arcsin_sub_le`), so the argument is within `(20/3) 2^{-Q} ≤ (5/192) 2^{-m}` of
  the clipped angle.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Gates

namespace FlagAngleProof

open Exec FlagRotProof

/-- An `m`-bit word read as an angle. -/
theorem angW_binCode {m v : ℕ} (hv : v < 2 ^ m) : angW m (binCode m v) = (v : ℝ) / 2 ^ m := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (sum_testBit hv)
  simp only [Int.cast_sum, Int.cast_natCast] at h
  rw [angW, ← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [binCode]
  by_cases hb : v.testBit j <;> simp [hb]

/-! ### Elementary bounds -/

/-- `arcsin v ≤ 1` for `v ≤ 3/4`, since `sin 1 > 5/6`. -/
theorem arcsin_le_one_of_le {v : ℝ} (hv : v ≤ 3 / 4) : Real.arcsin v ≤ 1 := by
  have hpi := Real.pi_gt_three
  rw [Real.arcsin_le_iff_le_sin' ⟨by linarith, by linarith⟩]
  have := Real.sin_gt_sub_cube (x := 1) one_pos
  norm_num at this
  linarith

/-- The sine of the argument of `a + ib` with `0 ≤ b ≤ a`, `0 < a`, is at most `3/4`, so the
argument is at most `1`. -/
theorem arcsin_div_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) :
    Real.arcsin (b / Real.sqrt (a ^ 2 + b ^ 2)) ≤ 1 := by
  apply arcsin_le_one_of_le
  have hS : 0 < a ^ 2 + b ^ 2 := by positivity
  rw [div_le_iff₀ (Real.sqrt_pos.2 hS)]
  have h : 4 / 3 * b ≤ Real.sqrt (a ^ 2 + b ^ 2) :=
    (Real.le_sqrt (by positivity) hS.le).2 (by nlinarith)
  linarith

/-- The modulus of the encoded value `(X + iY)/2^P`. -/
theorem norm_scaled (X Y : ℤ) (P : ℕ) :
    ‖(⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ)‖ =
      Real.sqrt ((X : ℝ) ^ 2 + (Y : ℝ) ^ 2) / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have hS : (0 : ℝ) ≤ (X : ℝ) ^ 2 + (Y : ℝ) ^ 2 := by positivity
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  show Real.sqrt (((X : ℝ) / 2 ^ P) ^ 2 + ((Y : ℝ) / 2 ^ P) ^ 2) = _
  rw [show ((X : ℝ) / 2 ^ P) ^ 2 + ((Y : ℝ) / 2 ^ P) ^ 2 =
      ((X : ℝ) ^ 2 + (Y : ℝ) ^ 2) / (2 ^ P) ^ 2 by field_simp,
    Real.sqrt_div hS, Real.sqrt_sq hp.le]

/-! ### The angle search at `B = m + 7`, `prec = 2m + 24` -/

/-- **The angle-search error at the parameters of the construction.** For a point with positive
real and nonnegative imaginary part, `2π k/2^{m+7}` (`k` the floor residue) is within `2^{-m}/16` of
its argument. -/
theorem angleFloor_arg_le (m : ℕ) {z : QC} (hre : 0 < z.re) (him : 0 ≤ z.im) :
    |2 * Real.pi * (angleFloor (precA m) (bA m) z : ℕ) / 2 ^ bA m - Complex.arg (QC.toC z)| ≤
      1 / 16 / 2 ^ m := by
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  have hx1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hx0 : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / 2 ^ m := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 1 := by rw [hy, div_le_one hx0]; exact hx1
  have hxy : (2 : ℝ) ^ m * y = 1 := by rw [hy]; field_simp
  have hB2 : ((bA m - 2 : ℕ) : ℝ) = m + 5 := by
    rw [show bA m - 2 = m + 5 by simp only [bA]; omega]; push_cast; ring
  have hm : (m : ℝ) + 5 ≤ 8 * 2 ^ m := by
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have : m + 5 ≤ 8 * 2 ^ m := by omega
    exact_mod_cast this
  have hprec : (1 / 2 : ℝ) ^ precA m = y ^ 2 / 2 ^ 24 := by
    rw [precA, _root_.one_div_pow, hy, pow_add, pow_mul']; field_simp
  have hBx : (2 : ℝ) ^ bA m = 128 * 2 ^ m := by rw [bA, pow_add]; norm_num; ring
  have hmy : ((m : ℝ) + 5) * y ^ 2 ≤ 8 * y := by
    calc ((m : ℝ) + 5) * y ^ 2 ≤ 8 * 2 ^ m * y ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg y)
      _ = 8 * y * (2 ^ m * y) := by ring
      _ = 8 * y := by rw [hxy, mul_one]
  have hpy : Real.pi * (((m : ℝ) + 5) * y ^ 2) ≤ Real.pi * (8 * y) :=
    mul_le_mul_of_nonneg_left hmy Real.pi_pos.le
  have hpy' : Real.pi * y ≤ 3.15 * y := mul_le_mul_of_nonneg_right hpi'.le hy0.le
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hbε : ((bA m - 2 : ℕ) : ℝ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ precA m)) ≤ Real.pi / 8 := by
    rw [hB2, hprec]
    nlinarith
  have hε1 : 28 * (1 / 2 : ℝ) ^ precA m ≤ 1 / 2 := by
    rw [hprec]; nlinarith
  have h := angleFloor_arg (by simp only [precA]; omega) (by simp only [bA]; omega) hre him hbε hε1
  refine h.trans ?_
  rw [hB2, hprec, hBx]
  have e1 : 2 * Real.pi / (128 * 2 ^ m) = Real.pi * y / 64 := by rw [hy]; field_simp; ring
  have e2 : 1 / 16 / (2 : ℝ) ^ m = y / 16 := by rw [hy]; field_simp
  rw [e1, e2]
  nlinarith

/-! ### From the floor residue to the radian word -/

/-- The search error scaled by `2^{m+7}`: `|2πk - 2^{m+7} α| ≤ 56` when the error is at most
`(7/16) 2^{-m}`. -/
theorem scaled_err {m k : ℕ} {α E : ℝ}
    (hE : |2 * Real.pi * (k : ℝ) / 2 ^ bA m - α| ≤ E) (hEle : E ≤ 7 / 16 / 2 ^ m) :
    |2 * Real.pi * (k : ℝ) - 128 * 2 ^ m * α| ≤ 56 := by
  have hx0 : (0 : ℝ) < 2 ^ m := by positivity
  have h128 : (0 : ℝ) < 128 * 2 ^ m := by positivity
  have hBx : (2 : ℝ) ^ bA m = 128 * 2 ^ m := by rw [bA, pow_add]; norm_num; ring
  have e : 2 * Real.pi * (k : ℝ) / 2 ^ bA m - α =
      (2 * Real.pi * (k : ℝ) - 128 * 2 ^ m * α) / (128 * 2 ^ m) := by
    rw [hBx]; field_simp
  rw [e, abs_div, abs_of_pos h128, div_le_iff₀ h128] at hE
  have : 2 ^ m * E ≤ 7 / 16 := by
    rw [le_div_iff₀ hx0] at hEle; linarith
  linarith

/-- The rounded product before the cap: `⌊(k ⌊2π 2^{m+4}⌋ + 2^{m+10}) / 2^{m+11}⌋` is within `1` of
`2^m α` (the constant contributes `1/64`, the rounding `1/2`, the search at most `7/16`). -/
theorem round_err {m k : ℕ} {α : ℝ} (hα : α ≤ 1)
    (hE : |2 * Real.pi * (k : ℝ) - 128 * 2 ^ m * α| ≤ 56) :
    |(((k * twoPiNum m + 2 ^ (m + 10)) / 2 ^ (m + 11) : ℕ) : ℝ) - 2 ^ m * α| ≤ 1 := by
  have hpi := Real.pi_gt_three
  have hx0 : (0 : ℝ) < 2 ^ m := by positivity
  have hx1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hqx : (2 : ℝ) ^ qPi m = 16 * 2 ^ m := by rw [qPi, pow_add]; norm_num; ring
  have hK0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  obtain ⟨hE1, hE2⟩ := abs_le.1 hE
  have hT1 : (twoPiNum m : ℝ) ≤ 2 * Real.pi * (16 * 2 ^ m) := by
    rw [← hqx]; exact Nat.floor_le (by positivity)
  have hT2 : 2 * Real.pi * (16 * 2 ^ m) < twoPiNum m + 1 := by
    rw [← hqx]; exact Nat.lt_floor_add_one _
  generalize hN : (k * twoPiNum m + 2 ^ (m + 10)) / 2 ^ (m + 11) = N
  have hN1 : N * 2 ^ (m + 11) ≤ k * twoPiNum m + 2 ^ (m + 10) := by
    rw [← hN]; exact Nat.div_mul_le_self _ _
  have hN2 : k * twoPiNum m + 2 ^ (m + 10) < N * 2 ^ (m + 11) + 2 ^ (m + 11) := by
    rw [← hN]; exact Nat.lt_div_mul_add (by positivity)
  have e10 : ((2 ^ (m + 10) : ℕ) : ℝ) = 1024 * 2 ^ m := by push_cast; rw [pow_add]; norm_num; ring
  have e11 : ((2 ^ (m + 11) : ℕ) : ℝ) = 2048 * 2 ^ m := by push_cast; rw [pow_add]; norm_num; ring
  have hN1r : (N : ℝ) * (2048 * 2 ^ m) ≤ (k : ℝ) * twoPiNum m + 1024 * 2 ^ m := by
    have := (Nat.cast_le (α := ℝ)).2 hN1
    rw [Nat.cast_mul, e11, Nat.cast_add, Nat.cast_mul, e10] at this
    exact this
  have hN2r : (k : ℝ) * twoPiNum m + 1024 * 2 ^ m < (N : ℝ) * (2048 * 2 ^ m) + 2048 * 2 ^ m := by
    have := (Nat.cast_lt (α := ℝ)).2 hN2
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, e10, e11] at this
    exact this
  have hKT1 : (k : ℝ) * twoPiNum m ≤ (k : ℝ) * (2 * Real.pi * (16 * 2 ^ m)) :=
    mul_le_mul_of_nonneg_left hT1 hK0
  have hKT2 : (k : ℝ) * (2 * Real.pi * (16 * 2 ^ m) - 1) ≤ (k : ℝ) * twoPiNum m :=
    mul_le_mul_of_nonneg_left (by linarith) hK0
  have hxα : 2 ^ m * α ≤ 2 ^ m := mul_le_of_le_one_right hx0.le hα
  have h6K : 6 * (k : ℝ) ≤ 2 * Real.pi * k := by
    have := mul_le_mul_of_nonneg_right (show (6 : ℝ) ≤ 2 * Real.pi by linarith) hK0
    linarith
  have hKx : (k : ℝ) ≤ 31 * 2 ^ m := by linarith
  have hup : (N : ℝ) ≤ 2 ^ m * α + 1 := by
    have h : ((N : ℝ) * 2048) * 2 ^ m ≤ (32 * Real.pi * k + 1024) * 2 ^ m := by linarith
    have h' := le_of_mul_le_mul_right h hx0
    linarith
  have hlo : 2 ^ m * α - 1 ≤ (N : ℝ) := by
    have h : (32 * Real.pi * k - 1055) * 2 ^ m < ((N : ℝ) * 2048) * 2 ^ m := by linarith
    have h' := lt_of_mul_lt_mul_right h hx0.le
    linarith
  rw [abs_le]; constructor <;> linarith

/-- The cap at `2^m - 1` is harmless for an angle `α ≤ 1`. -/
theorem cap_err {m N : ℕ} {α : ℝ} (hα : α ≤ 1) (hN : |(N : ℝ) - 2 ^ m * α| ≤ 1) :
    |((min (2 ^ m - 1) N : ℕ) : ℝ) - 2 ^ m * α| ≤ 1 := by
  have hx0 : (0 : ℝ) < 2 ^ m := by positivity
  have hxα : 2 ^ m * α ≤ 2 ^ m := mul_le_of_le_one_right hx0.le hα
  obtain ⟨h1, h2⟩ := abs_le.1 hN
  rw [Nat.cast_min]
  have h2m : ((2 ^ m - 1 : ℕ) : ℝ) = 2 ^ m - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [h2m, abs_le]
  rcases le_total (N : ℝ) (2 ^ m - 1) with h | h
  · rw [min_eq_right h]; constructor <;> linarith
  · rw [min_eq_left h]; constructor <;> linarith

/-- **The output word.** If `2π k/2^{m+7}` is within `E ≤ (7/16) 2^{-m}` of an angle `α ≤ 1`, the
word `angOut m k` (product with `⌊2π 2^{m+4}⌋`, rounding to a multiple of `2^{-m}`, cap at
`2^m - 1`) is within `2^{-m}` of `α`. -/
theorem angOut_err {m k : ℕ} {α E : ℝ} (hα : α ≤ 1)
    (hE : |2 * Real.pi * (k : ℝ) / 2 ^ bA m - α| ≤ E) (hEle : E ≤ 7 / 16 / 2 ^ m) :
    |(angOut m k : ℝ) / 2 ^ m - α| ≤ 1 / 2 ^ m := by
  have hx0 : (0 : ℝ) < 2 ^ m := by positivity
  have hD1 : bA m + qPi m - m - 1 = m + 10 := by simp only [bA, qPi]; omega
  have hD : bA m + qPi m - m = m + 11 := by simp only [bA, qPi]; omega
  have hM : |((angOut m k : ℕ) : ℝ) - 2 ^ m * α| ≤ 1 := by
    rw [angOut, hD1, hD]
    exact cap_err hα (round_err hα (scaled_err hE hEle))
  have e : (angOut m k : ℝ) / 2 ^ m - α = ((angOut m k : ℝ) - 2 ^ m * α) / 2 ^ m := by
    rw [sub_div, mul_div_cancel_left₀ α hx0.ne']
  rw [e, abs_div, abs_of_pos hx0]
  exact (div_le_div_iff_of_pos_right hx0).2 hM

/-! ### The acute angle -/

/-- **The acute angle is computed to `2^{-m}`.** At the origin both sides are `0`; otherwise the
point `max(|X|,|Y|) + i min(|X|,|Y|)` has positive real part, its argument is the acute angle of
`(X + iY)/2^P` (at most `π/4 < 1`), and `angleFloor_arg_le` with `angOut_err` gives the bound.

Manuscript clause (`oracle_synthesis_10-12-26.tex:2112`): "We compute the acute angle
`arcsin(min{|a_re|,|a_im|}/|a_re + i a_im|)` using these rescaled components" and (line 2120)
"computes the angles to `O(ξ)`". -/
theorem acute_err (P m : ℕ) (X Y : ℤ) :
    |(alNum m X Y : ℝ) / 2 ^ m - acuteAngle (⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ)| ≤
      1 / 2 ^ m := by
  unfold alNum
  split_ifs with h0
  · obtain ⟨rfl, rfl⟩ := h0
    simp [acuteAngle]
  · have hx0 : (0 : ℝ) < 2 ^ m := by positivity
    have hmax : 0 < max |X| |Y| := by
      rcases not_and_or.1 h0 with hX | hY
      · exact lt_max_of_lt_left (abs_pos.2 hX)
      · exact lt_max_of_lt_right (abs_pos.2 hY)
    have hre : (0 : ℚ) < (acutePt X Y).re := by
      simp only [acutePt]; exact_mod_cast hmax
    have him : (0 : ℚ) ≤ (acutePt X Y).im := by
      simp only [acutePt]; exact_mod_cast le_min (abs_nonneg X) (abs_nonneg Y)
    have hre' : (0 : ℝ) ≤ (QC.toC (acutePt X Y)).re := by
      rw [QC.toC_re]; exact_mod_cast hre.le
    have hnorm : ‖QC.toC (acutePt X Y)‖ = Real.sqrt ((X : ℝ) ^ 2 + (Y : ℝ) ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      congr 1
      simp only [QC.toC_re, QC.toC_im, acutePt]
      push_cast
      rcases le_total |(X : ℝ)| |(Y : ℝ)| with h | h
      · rw [max_eq_right h, min_eq_left h, sq_abs, sq_abs]; ring
      · rw [max_eq_left h, min_eq_right h, sq_abs, sq_abs]
    have harg : Complex.arg (QC.toC (acutePt X Y)) =
        acuteAngle (⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ) := by
      rw [Complex.arg_of_re_nonneg hre', hnorm, acuteAngle, norm_scaled]
      congr 1
      simp only [QC.toC_im, acutePt]
      push_cast
      rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P),
        min_div_div_right (by positivity), div_div_div_cancel_right₀ (by positivity)]
    have hα : acuteAngle (⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ) ≤ 1 := by
      rw [← harg, Complex.arg_of_re_nonneg hre', Complex.norm_eq_sqrt_sq_add_sq]
      simp only [QC.toC_re, QC.toC_im, acutePt]
      push_cast
      exact arcsin_div_le_one (by exact_mod_cast hmax)
        (le_min (abs_nonneg _) (abs_nonneg _)) min_le_max
    have h1 := angleFloor_arg_le m hre him
    rw [harg] at h1
    exact angOut_err hα h1 ((div_le_div_iff_of_pos_right hx0).2 (by norm_num))

/-! ### The clipped angle -/

/-- **The clipped point.** With `D ≥ 256`, `0 ≤ s ≤ (3/4) D` and `c ≥ 0` the integer square root of
`D² - s²` (`c ≤ √(D² - s²) < c + 1`): `c > 0`, and the sine `s/√(c² + s²)` of the argument of
`c + i s` lies in `[0, 4/5]` and within `3/D` of `s/D`. -/
theorem clip_sine {D s c : ℝ} (hD : 256 ≤ D) (hs0 : 0 ≤ s) (hs1 : s ≤ 3 / 4 * D) (hc0 : 0 ≤ c)
    (hc1 : c ≤ Real.sqrt (D ^ 2 - s ^ 2)) (hc2 : Real.sqrt (D ^ 2 - s ^ 2) < c + 1) :
    0 < c ∧ 0 ≤ s / Real.sqrt (c ^ 2 + s ^ 2) ∧ s / Real.sqrt (c ^ 2 + s ^ 2) ≤ 4 / 5 ∧
      |s / Real.sqrt (c ^ 2 + s ^ 2) - s / D| ≤ 3 / D := by
  have hD0 : 0 < D := by linarith
  have hW2 : Real.sqrt (D ^ 2 - s ^ 2) ^ 2 = D ^ 2 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hW0 : 0 ≤ Real.sqrt (D ^ 2 - s ^ 2) := Real.sqrt_nonneg _
  have hWh : D / 2 ≤ Real.sqrt (D ^ 2 - s ^ 2) :=
    (Real.le_sqrt (by positivity) (by nlinarith)).2 (by nlinarith)
  have hWD : Real.sqrt (D ^ 2 - s ^ 2) ≤ D :=
    calc Real.sqrt (D ^ 2 - s ^ 2) ≤ Real.sqrt (D ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = D := Real.sqrt_sq hD0.le
  have hcpos : 0 < c := by linarith
  have hr2 : Real.sqrt (c ^ 2 + s ^ 2) ^ 2 = c ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ Real.sqrt (c ^ 2 + s ^ 2) := Real.sqrt_nonneg _
  have hcW : c ^ 2 ≤ Real.sqrt (D ^ 2 - s ^ 2) ^ 2 := pow_le_pow_left₀ hc0 hc1 2
  have hcW' : (Real.sqrt (D ^ 2 - s ^ 2) - 1) ^ 2 ≤ c ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hrD : Real.sqrt (c ^ 2 + s ^ 2) ≤ D :=
    calc Real.sqrt (c ^ 2 + s ^ 2) ≤ Real.sqrt (D ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = D := Real.sqrt_sq hD0.le
  have hr2lo : D ^ 2 - 2 * D ≤ Real.sqrt (c ^ 2 + s ^ 2) ^ 2 := by nlinarith
  have hDr : D - Real.sqrt (c ^ 2 + s ^ 2) ≤ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hrD) hr0]
  have hrp : D / 2 ≤ Real.sqrt (c ^ 2 + s ^ 2) := by linarith
  have hrpos : 0 < Real.sqrt (c ^ 2 + s ^ 2) := by linarith
  have e : s / Real.sqrt (c ^ 2 + s ^ 2) - s / D =
      s * (D - Real.sqrt (c ^ 2 + s ^ 2)) / (Real.sqrt (c ^ 2 + s ^ 2) * D) := by
    field_simp
  have hnum0 : 0 ≤ s * (D - Real.sqrt (c ^ 2 + s ^ 2)) := mul_nonneg hs0 (by linarith)
  have hnum : s * (D - Real.sqrt (c ^ 2 + s ^ 2)) ≤ 3 / D * (Real.sqrt (c ^ 2 + s ^ 2) * D) := by
    have h3 : 3 / D * (Real.sqrt (c ^ 2 + s ^ 2) * D) = 3 * Real.sqrt (c ^ 2 + s ^ 2) := by
      field_simp
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left hDr hs0]
  have hdiff : |s / Real.sqrt (c ^ 2 + s ^ 2) - s / D| ≤ 3 / D := by
    rw [e, abs_of_nonneg (div_nonneg hnum0 (by positivity)), div_le_iff₀ (by positivity)]
    exact hnum
  refine ⟨hcpos, div_nonneg hs0 hr0, ?_, hdiff⟩
  have h1 := (abs_le.1 hdiff).2
  have h2 : s / D ≤ 3 / 4 := by rw [div_le_iff₀ hD0]; linarith
  have h3 : 3 / D ≤ 3 / 256 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD
  linarith

/-- **The clipped angle is computed to `2^{-m}`.** The square root of `(X² + Y²) 4^t` gives the
modulus to `2^{-Q}` (`sqrt_step`, `Q = P + t`), the clip at `3/4` keeps that bound, the integer
square root of `4^Q - s²` gives the cosine, and the argument of `c + i s` is within `(20/3) 2^{-Q}`
of the clipped angle (`clip_sine`, `abs_arcsin_sub_le`); `angleFloor_arg_le` and `angOut_err`
finish.

Manuscript clause (`oracle_synthesis_10-12-26.tex:2107`): "`θ := arcsin min{|a_re + i a_im|, 3/4}`"
(clipping at `3/4` bounds the arcsine argument, while line 2118-2120 specifies the rounding and
first-quadrant argument construction). -/
theorem clip_err (P m : ℕ) (X Y : ℤ) :
    |(thNum P m X Y : ℝ) / 2 ^ m - clipAngle (⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ)| ≤
      1 / 2 ^ m := by
  have hx0 : (0 : ℝ) < 2 ^ m := by positivity
  have hx1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hDeq : (2 : ℝ) ^ (P + tQ m) = 2 ^ P * 2 ^ m * 256 := by
    rw [tQ, ← add_assoc, pow_add, pow_add]; norm_num
  have hP1 : (1 : ℝ) ≤ 2 ^ P := one_le_pow₀ (by norm_num)
  have hD256 : 256 * (2 : ℝ) ^ m ≤ 2 ^ (P + tQ m) := by
    rw [hDeq]; nlinarith
  have hD0 : (0 : ℝ) < 2 ^ (P + tQ m) := by positivity
  have hDge : (256 : ℝ) ≤ 2 ^ (P + tQ m) := by linarith
  have h4 : (4 : ℝ) ^ (P + tQ m) = (2 ^ (P + tQ m)) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  -- the clipped modulus `s`
  have hsI : ((sInt P m X Y : ℕ) : ℝ) =
      min ((Nat.sqrt ((X.natAbs ^ 2 + Y.natAbs ^ 2) * 4 ^ tQ m) : ℕ) : ℝ)
        (3 / 4 * 2 ^ (P + tQ m)) := by
    rw [sInt, Nat.cast_min]
    congr 1
    have hQ : P + tQ m = (P + tQ m - 2) + 2 := by simp only [tQ]; omega
    push_cast
    conv_rhs => rw [hQ, pow_add]
    ring
  have hRρ := sqrt_step X Y P (tQ m)
  generalize Nat.sqrt ((X.natAbs ^ 2 + Y.natAbs ^ 2) * 4 ^ tQ m) = R at hsI hRρ
  have hs0 : (0 : ℝ) ≤ (sInt P m X Y : ℝ) := Nat.cast_nonneg _
  have hs1 : (sInt P m X Y : ℝ) ≤ 3 / 4 * 2 ^ (P + tQ m) := by rw [hsI]; exact min_le_right _ _
  -- the cosine `c`
  have hsq : sInt P m X Y ^ 2 ≤ 4 ^ (P + tQ m) := by
    have h2 : ((sInt P m X Y ^ 2 : ℕ) : ℝ) ≤ ((4 ^ (P + tQ m) : ℕ) : ℝ) := by
      push_cast
      rw [h4]
      nlinarith
    exact_mod_cast h2
  have hcast : ((4 ^ (P + tQ m) - sInt P m X Y ^ 2 : ℕ) : ℝ) =
      ((2 : ℝ) ^ (P + tQ m)) ^ 2 - (sInt P m X Y : ℝ) ^ 2 := by
    rw [Nat.cast_sub hsq]; push_cast; rw [h4]
  have hc1 : (cInt P m X Y : ℝ) ≤
      Real.sqrt (((2 : ℝ) ^ (P + tQ m)) ^ 2 - (sInt P m X Y : ℝ) ^ 2) := by
    rw [← hcast]; exact Real.nat_sqrt_le_real_sqrt
  have hc2 : Real.sqrt (((2 : ℝ) ^ (P + tQ m)) ^ 2 - (sInt P m X Y : ℝ) ^ 2) <
      (cInt P m X Y : ℝ) + 1 := by
    rw [← hcast]; exact Real.real_sqrt_lt_nat_sqrt_succ
  obtain ⟨hcpos, hu0, hu1, hu⟩ := clip_sine hDge hs0 hs1 (Nat.cast_nonneg _) hc1 hc2
  -- the point `c + i s` and its argument
  have hre : (0 : ℚ) < (clipPt P m X Y).re := by
    simp only [clipPt]; exact_mod_cast hcpos
  have him : (0 : ℚ) ≤ (clipPt P m X Y).im := by
    simp only [clipPt]; positivity
  have harg : Complex.arg (QC.toC (clipPt P m X Y)) =
      Real.arcsin ((sInt P m X Y : ℝ) /
        Real.sqrt ((cInt P m X Y : ℝ) ^ 2 + (sInt P m X Y : ℝ) ^ 2)) := by
    rw [Complex.arg_of_re_nonneg (by simp only [QC.toC_re, clipPt]; positivity),
      Complex.norm_eq_sqrt_sq_add_sq]
    simp only [QC.toC_re, QC.toC_im, clipPt, Rat.cast_natCast]
  have h1 := angleFloor_arg_le m hre him
  rw [harg] at h1
  -- the clipped modulus against `min(|a|, 3/4)`
  have hsD : (sInt P m X Y : ℝ) / 2 ^ (P + tQ m) = min ((R : ℝ) / 2 ^ (P + tQ m)) (3 / 4) := by
    rw [hsI, ← min_div_div_right hD0.le, mul_div_cancel_right₀ _ hD0.ne']
  have hsρ : |(sInt P m X Y : ℝ) / 2 ^ (P + tQ m) -
      min ‖(⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ)‖ (3 / 4)| ≤ 1 / 2 ^ (P + tQ m) := by
    rw [hsD]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    exact max_le hRρ (by positivity)
  have hm0 : 0 ≤ min ‖(⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ)‖ (3 / 4 : ℝ) :=
    le_min (norm_nonneg _) (by norm_num)
  have hm1 : min ‖(⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ)‖ (3 / 4 : ℝ) ≤ 3 / 4 := min_le_right _ _
  have hsD0 : 0 ≤ (sInt P m X Y : ℝ) / 2 ^ (P + tQ m) := by positivity
  have hsD1 : (sInt P m X Y : ℝ) / 2 ^ (P + tQ m) ≤ 3 / 4 := by rw [hsD]; exact min_le_right _ _
  have L1 := abs_arcsin_sub_le hu0 hu1 hsD0 (by linarith)
  have L2 := abs_arcsin_sub_le hsD0 (by linarith) hm0 (by linarith)
  have htot : |Real.arcsin ((sInt P m X Y : ℝ) /
        Real.sqrt ((cInt P m X Y : ℝ) ^ 2 + (sInt P m X Y : ℝ) ^ 2)) -
      clipAngle (⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ)| ≤ 20 / 3 / 2 ^ (P + tQ m) := by
    show |_ - Real.arcsin (min ‖(⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ)‖ (3 / 4))| ≤ _
    refine (abs_sub_le _ (Real.arcsin ((sInt P m X Y : ℝ) / 2 ^ (P + tQ m))) _).trans ?_
    refine (add_le_add L1 L2).trans ?_
    have e : 20 / 3 / (2 : ℝ) ^ (P + tQ m) =
        5 / 3 * (3 / 2 ^ (P + tQ m)) + 5 / 3 * (1 / 2 ^ (P + tQ m)) := by ring
    rw [e]
    gcongr
  have hα : clipAngle (⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ) ≤ 1 :=
    arcsin_le_one_of_le (min_le_right _ _)
  unfold thNum
  refine angOut_err hα ((abs_sub_le _ _ _).trans (add_le_add h1 htot)) ?_
  have h5 : 20 / 3 / (2 : ℝ) ^ (P + tQ m) ≤ 20 / 3 / (256 * 2 ^ m) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hD256
  have e5 : 20 / 3 / (256 * (2 : ℝ) ^ m) = 5 / 192 / 2 ^ m := by field_simp; ring
  have e6 : 1 / 16 / (2 : ℝ) ^ m + 5 / 192 / 2 ^ m ≤ 7 / 16 / 2 ^ m := by
    rw [← add_div, div_le_div_iff_of_pos_right hx0]; norm_num
  linarith

end FlagAngleProof

end Sec6

end LinearQuerySynthesis
