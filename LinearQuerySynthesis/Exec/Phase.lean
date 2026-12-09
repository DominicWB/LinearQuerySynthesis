/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.RowPerm

/-!
# Executable phases

The feedback update needs the diagonal phases `Z(z)_{jj} = exp(2πi c_j / M)` to a prescribed
accuracy. For a phase grid of size `M = 2^K` the evaluator needs no approximation of `π`: the
root `ζ = exp(2πi/2^K)` comes from the half-angle recursion
`cos(θ/2) = √((1 + cos θ)/2)`, `sin(θ/2) = sin θ / (2 cos(θ/2))` started at `θ = π/2`, with
integer square roots, and `ζ^c` from rounded binary powering.

* `qsqrt b x = ⌊√⌊4^b x⌋⌋ / 2^b`: `|qsqrt b x - √x| ≤ 2^{-b}` for `x ≥ 0` (`qsqrt_err`).
* `halfAngle b n ≈ (cos θ_n, sin θ_n)`, `θ_n = (π/2)/2^n`, with errors at most `4·2^{-b}` and
  `24·2^{-b}` (`halfAngle_err`, for `b ≥ 7`).
* `rootQ b K ≈ exp(2πi/2^K)` within `28·2^{-b}` (`rootQ_err`).
* `qpow b w c ≈ w^c` by rounded binary powering: within `(4^m - 1)(ε₀ + 2·2^{-b})` of `ζ^c` for
  `c < 2^m` when `|w - ζ| ≤ ε₀ ≤ 1/16`, `|ζ| = 1` (`qpow_err`).
* `phaseQ b P z`: the approximate phase matrix; `phaseQ_err`:
  `‖Z̃(z) - Z(z)‖ ≤ s·4^K·30·2^{-b}` on the grid `M = 2^K`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

open Matrix

section Sqrt

/-- An integer square root at `b` fractional bits. -/
def qsqrt (b : ℕ) (x : ℚ) : ℚ := (Nat.sqrt ⌊x * 4 ^ b⌋₊ : ℚ) / 2 ^ b

theorem qsqrt_err (b : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    ((qsqrt b x : ℚ) : ℝ) ≤ Real.sqrt x ∧ Real.sqrt x - (1 / 2 : ℝ) ^ b < ((qsqrt b x : ℚ) : ℝ) := by
  set N := ⌊x * 4 ^ b⌋₊ with hN
  set r := Nat.sqrt N with hr
  have hx4 : (0 : ℚ) ≤ x * 4 ^ b := by positivity
  have hN1 : (N : ℚ) ≤ x * 4 ^ b := Nat.floor_le hx4
  have hN2 : x * 4 ^ b < N + 1 := Nat.lt_floor_add_one _
  have hr1 : r ^ 2 ≤ N := Nat.sqrt_le' N
  have hr2 : N < (r + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have h1 : ((r : ℝ)) ^ 2 ≤ (x : ℝ) * 4 ^ b := by
    have : ((r ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr1
    have h' : ((N : ℚ) : ℝ) ≤ ((x * 4 ^ b : ℚ) : ℝ) := by exact_mod_cast hN1
    push_cast at this h'
    linarith
  have h2 : (x : ℝ) * 4 ^ b < ((r : ℝ) + 1) ^ 2 := by
    have h' : ((x * 4 ^ b : ℚ) : ℝ) < (((N : ℚ) + 1 : ℚ) : ℝ) := by exact_mod_cast hN2
    have : ((N + 1 : ℕ) : ℝ) ≤ (((r + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hr2
    push_cast at this h'
    linarith
  have hs : Real.sqrt ((x : ℝ) * 4 ^ b) = 2 ^ b * Real.sqrt x := by
    rw [Real.sqrt_mul hxR, mul_comm]
    congr 1
    rw [show (4 : ℝ) ^ b = (2 ^ b) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h3 : (r : ℝ) ≤ 2 ^ b * Real.sqrt x := by
    rw [← hs]; exact Real.le_sqrt_of_sq_le h1
  have h4 : 2 ^ b * Real.sqrt x < r + 1 := by
    rw [← hs, Real.sqrt_lt' (by positivity)]; exact h2
  have h2b : (0 : ℝ) < 2 ^ b := by positivity
  have hq : ((qsqrt b x : ℚ) : ℝ) = (r : ℝ) / 2 ^ b := by
    simp [qsqrt, r, N]
  rw [hq]
  constructor
  · rw [div_le_iff₀ h2b]; linarith
  · rw [lt_div_iff₀ h2b, sub_mul, _root_.one_div_pow, one_div, inv_mul_cancel₀ h2b.ne']
    linarith

end Sqrt

section HalfAngle

/-- The half-angle table: `halfAngle b n ≈ (cos θ_n, sin θ_n)` with `θ_n = (π/2)/2^n`. -/
def halfAngle (b : ℕ) : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | n + 1 =>
    let p := halfAngle b n
    let c := qsqrt b ((1 + p.1) / 2)
    (c, rndQ b (p.2 / (2 * c)))

/-- The angles `θ_n = (π/2)/2^n`. -/
noncomputable def thetaN (n : ℕ) : ℝ := Real.pi / 2 / 2 ^ n

theorem thetaN_succ (n : ℕ) : thetaN (n + 1) = thetaN n / 2 := by
  simp only [thetaN, pow_succ]; field_simp

theorem thetaN_mem (n : ℕ) : 0 < thetaN n ∧ thetaN n ≤ Real.pi / 2 := by
  have hp := Real.pi_pos
  refine ⟨by unfold thetaN; positivity, ?_⟩
  unfold thetaN
  rw [div_le_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  nlinarith

theorem cos_thetaN_nonneg (n : ℕ) : 0 ≤ Real.cos (thetaN n) := by
  obtain ⟨h0, h1⟩ := thetaN_mem n
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩

theorem cos_thetaN_succ (n : ℕ) :
    Real.cos (thetaN (n + 1)) = Real.sqrt ((1 + Real.cos (thetaN n)) / 2) := by
  obtain ⟨h0, h1⟩ := thetaN_mem n
  rw [thetaN_succ]
  exact Real.cos_half (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem sin_thetaN_succ (n : ℕ) :
    Real.sin (thetaN n) = 2 * Real.sin (thetaN (n + 1)) * Real.cos (thetaN (n + 1)) := by
  rw [← Real.sin_two_mul, thetaN_succ]; ring_nf

theorem cos_thetaN_succ_ge (n : ℕ) : 7 / 10 ≤ Real.cos (thetaN (n + 1)) := by
  rw [cos_thetaN_succ]
  have h := cos_thetaN_nonneg n
  rw [Real.le_sqrt (by norm_num) (by linarith)]
  linarith

theorem sqrt_sub_le {a c : ℝ} (ha : 0 ≤ a) (hc : 1 / 2 ≤ c) :
    |Real.sqrt a - Real.sqrt c| ≤ |a - c| / (7 / 10) := by
  have hsc : 7 / 10 ≤ Real.sqrt c := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have e : Real.sqrt a - Real.sqrt c = (a - c) / (Real.sqrt a + Real.sqrt c) := by
    rw [eq_div_iff (by linarith)]
    have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ c)
    nlinarith
  rw [e, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt a + Real.sqrt c)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)

/-- **The half-angle table** is accurate: `|c̃_n - cos θ_n| ≤ 4·2^{-b}`,
`|s̃_n - sin θ_n| ≤ 24·2^{-b}` for `b ≥ 7`. -/
theorem halfAngle_err {b : ℕ} (hb : 7 ≤ b) (n : ℕ) :
    |((halfAngle b n).1 : ℝ) - Real.cos (thetaN n)| ≤ 4 * (1 / 2) ^ b ∧
      |((halfAngle b n).2 : ℝ) - Real.sin (thetaN n)| ≤ 24 * (1 / 2) ^ b := by
  set ε : ℝ := (1 / 2) ^ b with hε
  have hε0 : 0 < ε := by positivity
  have hε7 : ε ≤ 1 / 128 := by
    rw [hε]
    calc (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 7 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
      _ = 1 / 128 := by norm_num
  induction n with
  | zero =>
    have h0 : halfAngle b 0 = (0, 1) := rfl
    have hc : Real.cos (thetaN 0) = 0 := by simp [thetaN]
    have hs : Real.sin (thetaN 0) = 1 := by simp [thetaN]
    rw [h0, hc, hs]
    refine ⟨?_, ?_⟩
    · push_cast; rw [sub_zero, abs_zero]; linarith
    · push_cast; rw [sub_self, abs_zero]; linarith
  | succ n ih =>
    obtain ⟨ihc, ihs⟩ := ih
    set p := halfAngle b n
    have hstep : halfAngle b (n + 1) =
        (qsqrt b ((1 + p.1) / 2), rndQ b (p.2 / (2 * qsqrt b ((1 + p.1) / 2)))) := rfl
    rw [hstep]
    have hcn := cos_thetaN_nonneg n
    have hc1 := cos_thetaN_succ_ge n
    have hcs := cos_thetaN_succ n
    -- the cosine
    have hp1 : (0 : ℚ) ≤ (1 + p.1) / 2 := by
      have : (-1 / 2 : ℝ) ≤ (p.1 : ℝ) := by
        have := (abs_le.1 ihc).1; linarith
      have h' : ((-1 / 2 : ℚ) : ℝ) ≤ ((p.1 : ℚ) : ℝ) := by push_cast; linarith
      have := (Rat.cast_le (K := ℝ)).1 h'
      linarith
    obtain ⟨hq1, hq2⟩ := qsqrt_err b hp1
    have hp1R : (((1 + p.1) / 2 : ℚ) : ℝ) = (1 + (p.1 : ℝ)) / 2 := by push_cast; ring
    rw [hp1R] at hq1 hq2
    have hsq : |Real.sqrt ((1 + (p.1 : ℝ)) / 2) - Real.sqrt ((1 + Real.cos (thetaN n)) / 2)| ≤
        |(1 + (p.1 : ℝ)) / 2 - (1 + Real.cos (thetaN n)) / 2| / (7 / 10) :=
      sqrt_sub_le (by linarith [(abs_le.1 ihc).1]) (by linarith)
    have hcerr : |((qsqrt b ((1 + p.1) / 2) : ℚ) : ℝ) - Real.cos (thetaN (n + 1))| ≤ 4 * ε := by
      rw [hcs]
      have e1 : |(1 + (p.1 : ℝ)) / 2 - (1 + Real.cos (thetaN n)) / 2| =
          |(p.1 : ℝ) - Real.cos (thetaN n)| / 2 := by
        rw [show (1 + (p.1 : ℝ)) / 2 - (1 + Real.cos (thetaN n)) / 2 =
          ((p.1 : ℝ) - Real.cos (thetaN n)) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      rw [e1] at hsq
      have h1 : |((qsqrt b ((1 + p.1) / 2) : ℚ) : ℝ) - Real.sqrt ((1 + (p.1 : ℝ)) / 2)| ≤ ε := by
        rw [abs_le]; constructor <;> linarith
      calc |((qsqrt b ((1 + p.1) / 2) : ℚ) : ℝ) - Real.sqrt ((1 + Real.cos (thetaN n)) / 2)|
          ≤ |((qsqrt b ((1 + p.1) / 2) : ℚ) : ℝ) - Real.sqrt ((1 + (p.1 : ℝ)) / 2)| +
            |Real.sqrt ((1 + (p.1 : ℝ)) / 2) - Real.sqrt ((1 + Real.cos (thetaN n)) / 2)| :=
            abs_sub_le _ _ _
        _ ≤ ε + |(p.1 : ℝ) - Real.cos (thetaN n)| / 2 / (7 / 10) := add_le_add h1 hsq
        _ ≤ ε + 4 * ε / 2 / (7 / 10) := by gcongr
        _ ≤ 4 * ε := by nlinarith
    refine ⟨hcerr, ?_⟩
    -- the sine
    set c := qsqrt b ((1 + p.1) / 2)
    set C := Real.cos (thetaN (n + 1))
    have hcR : (2 / 3 : ℝ) ≤ (c : ℝ) := by
      have := (abs_le.1 hcerr).1; linarith
    have hsn : Real.sin (thetaN n) = 2 * Real.sin (thetaN (n + 1)) * C := sin_thetaN_succ n
    have hsC : Real.sin (thetaN (n + 1)) = Real.sin (thetaN n) / (2 * C) := by
      rw [hsn]; field_simp
    have hsin1 : |Real.sin (thetaN n)| ≤ 1 := Real.abs_sin_le_one _
    have hdiv : |((p.2 / (2 * c) : ℚ) : ℝ) - Real.sin (thetaN (n + 1))| ≤ 23 * ε := by
      rw [hsC]
      have e : ((p.2 / (2 * c) : ℚ) : ℝ) = (p.2 : ℝ) / (2 * (c : ℝ)) := by push_cast; ring
      rw [e]
      have hc0 : (0 : ℝ) < c := by linarith
      have hC0 : (0 : ℝ) < C := by linarith
      have e2 : (p.2 : ℝ) / (2 * (c : ℝ)) - Real.sin (thetaN n) / (2 * C) =
          ((p.2 : ℝ) - Real.sin (thetaN n)) / (2 * c) + Real.sin (thetaN n) * (C - c) / (2 * c * C) := by
        field_simp; ring
      rw [e2]
      have hA : |((p.2 : ℝ) - Real.sin (thetaN n)) / (2 * c)| ≤ 24 * ε * (3 / 4) := by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * c), div_le_iff₀ (by linarith)]
        nlinarith [abs_nonneg ((p.2 : ℝ) - Real.sin (thetaN n))]
      have hB : |Real.sin (thetaN n) * (C - c) / (2 * c * C)| ≤ 4 * ε * (15 / 14) := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * c * C),
          div_le_iff₀ (by positivity), abs_sub_comm]
        have h1 : |Real.sin (thetaN n)| * |(c : ℝ) - C| ≤ 1 * (4 * ε) :=
          mul_le_mul hsin1 hcerr (abs_nonneg _) (by norm_num)
        have h2 : (2 * (2 / 3) * (7 / 10) : ℝ) ≤ 2 * c * C := by
          have := mul_le_mul hcR hc1 (by norm_num) (by linarith)
          nlinarith
        nlinarith
      calc |((p.2 : ℝ) - Real.sin (thetaN n)) / (2 * c) +
            Real.sin (thetaN n) * (C - c) / (2 * c * C)|
          ≤ _ := abs_add_le _ _
        _ ≤ 24 * ε * (3 / 4) + 4 * ε * (15 / 14) := add_le_add hA hB
        _ ≤ 23 * ε := by nlinarith
    have hr := rndQ_err b (p.2 / (2 * c))
    calc |((rndQ b (p.2 / (2 * c)) : ℚ) : ℝ) - Real.sin (thetaN (n + 1))|
        ≤ |((rndQ b (p.2 / (2 * c)) : ℚ) : ℝ) - ((p.2 / (2 * c) : ℚ) : ℝ)| +
          |((p.2 / (2 * c) : ℚ) : ℝ) - Real.sin (thetaN (n + 1))| := abs_sub_le _ _ _
      _ ≤ ε + 23 * ε := add_le_add hr hdiv
      _ = 24 * ε := by ring

/-- The root `exp(2πi/2^K)`, approximately (`K ≥ 2`: the half-angle table at `K - 2`;
`K ≤ 1`: exactly). -/
def rootQ (b K : ℕ) : QC :=
  if K = 0 then 1 else if K = 1 then -1 else
    let p := halfAngle b (K - 2)
    ⟨p.1, p.2⟩

theorem exp_two_pi_div_pow (K : ℕ) (hK : 2 ≤ K) :
    Complex.exp (2 * Real.pi * Complex.I / 2 ^ K) =
      (Real.cos (thetaN (K - 2)) : ℂ) + (Real.sin (thetaN (K - 2)) : ℂ) * Complex.I := by
  have e : (2 * Real.pi * Complex.I / 2 ^ K : ℂ) = ((thetaN (K - 2) : ℝ) : ℂ) * Complex.I := by
    simp only [thetaN]
    have h4 : (2 : ℂ) ^ K = 4 * 2 ^ (K - 2) := by
      rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    rw [h4]
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem rootQ_err {b : ℕ} (hb : 7 ≤ b) (K : ℕ) :
    ‖QC.toC (rootQ b K) - Complex.exp (2 * Real.pi * Complex.I / 2 ^ K)‖ ≤ 28 * (1 / 2) ^ b := by
  have h28 : (0 : ℝ) ≤ 28 * (1 / 2) ^ b := by positivity
  rcases Nat.lt_or_ge K 2 with hK | hK
  · interval_cases K
    · have e : rootQ b 0 = 1 := rfl
      rw [e, QC.toC_one, pow_zero, div_one, Complex.exp_two_pi_mul_I, sub_self, norm_zero]
      exact h28
    · have e : rootQ b 1 = -1 := rfl
      rw [e, QC.toC_neg, QC.toC_one, pow_one,
        show (2 * Real.pi * Complex.I / 2 : ℂ) = Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I, sub_self, norm_zero]
      exact h28
  · have hK0 : K ≠ 0 := by omega
    have hK1 : K ≠ 1 := by omega
    simp only [rootQ, hK0, hK1, ite_false]
    rw [exp_two_pi_div_pow K hK]
    obtain ⟨hc, hs⟩ := halfAngle_err hb (K - 2)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, QC.toC_re, QC.toC_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
    linarith

end HalfAngle

section Power

/-- Rounded binary powering. -/
def qpow (b : ℕ) (w : QC) (c : ℕ) : QC :=
  if _h : c = 0 then 1 else
    let h2 := qpow b w (c / 2)
    rndC b (h2 * h2 * (if c % 2 = 1 then w else 1))
termination_by c
decreasing_by omega

theorem qpow_eq (b : ℕ) (w : QC) {c : ℕ} (hc : c ≠ 0) :
    qpow b w c = rndC b (qpow b w (c / 2) * qpow b w (c / 2) * (if c % 2 = 1 then w else 1)) := by
  rw [qpow, dite_eq_right_iff.mpr (fun h => absurd h hc)]

/-- **Binary powering is accurate**: for `|ζ| = 1`, `|w - ζ| ≤ ε₀` and `c < 2^m`,
`|w̃^c - ζ^c| ≤ (4^m - 1) η` with `η = ε₀ + 2·2^{-b}`, provided `ε₀ ≤ 1/16` and
`4^m η ≤ 1/8`. -/
theorem qpow_err (b : ℕ) {w : QC} {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ε₀ : ℝ} (hw : ‖QC.toC w - ζ‖ ≤ ε₀)
    (hε₀ : ε₀ ≤ 1 / 16) (m : ℕ) (hm : (4 : ℝ) ^ m * (ε₀ + 2 * (1 / 2) ^ b) ≤ 1 / 8) :
    ∀ c < 2 ^ m, ‖QC.toC (qpow b w c) - ζ ^ c‖ ≤ ((4 : ℝ) ^ m - 1) * (ε₀ + 2 * (1 / 2) ^ b) := by
  set η := ε₀ + 2 * (1 / 2 : ℝ) ^ b with hη
  have hε0 : 0 ≤ ε₀ := (norm_nonneg _).trans hw
  have hη0 : 0 ≤ η := by positivity
  induction m with
  | zero =>
    intro c hc
    have : c = 0 := by simpa using hc
    subst this
    rw [qpow, dite_eq_left rfl, QC.toC_one, pow_zero, sub_self, norm_zero]
    simp
  | succ m ih =>
    intro c hc
    have hm' : (4 : ℝ) ^ m * η ≤ 1 / 8 := by
      have : (4 : ℝ) ^ m ≤ 4 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
      nlinarith
    have h4m : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    by_cases hc0 : c = 0
    · subst hc0
      rw [qpow, dite_eq_left rfl, QC.toC_one, pow_zero, sub_self, norm_zero]
      have : (1 : ℝ) ≤ 4 ^ (m + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hc2 : c / 2 < 2 ^ m := by
      rw [pow_succ] at hc; omega
    have ihc := ih hm' (c / 2) hc2
    set h := QC.toC (qpow b w (c / 2))
    set z := ζ ^ (c / 2)
    set E := ((4 : ℝ) ^ m - 1) * η
    have hE0 : 0 ≤ E := mul_nonneg (by linarith) hη0
    have hE1 : E ≤ 1 / 8 := by simp only [E]; nlinarith
    have hz : ‖z‖ = 1 := by rw [norm_pow, hζ, one_pow]
    have hh : ‖h‖ ≤ 9 / 8 := by
      have := norm_sub_norm_le h z; linarith
    -- the exact identity
    have hc_eq : ζ ^ c = z * z * (if c % 2 = 1 then ζ else 1) := by
      rw [← sq, ← pow_mul]
      split_ifs with hodd
      · rw [← pow_succ]; congr 1; omega
      · rw [mul_one]; congr 1; omega
    rw [qpow_eq b w hc0, hc_eq]
    set t := qpow b w (c / 2) * qpow b w (c / 2) * (if c % 2 = 1 then w else 1)
    have ht : QC.toC t = h * h * (if c % 2 = 1 then QC.toC w else 1) := by
      simp only [t, h, QC.toC_mul]
      split_ifs <;> simp [QC.toC_one]
    have hsq : ‖h * h - z * z‖ ≤ (17 / 8) * E := by
      have e : h * h - z * z = h * (h - z) + (h - z) * z := by ring
      rw [e]
      calc ‖h * (h - z) + (h - z) * z‖ ≤ ‖h‖ * ‖h - z‖ + ‖h - z‖ * ‖z‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ 9 / 8 * E + E * 1 := by rw [hz]; gcongr
        _ = 17 / 8 * E := by ring
    have hprod : ‖QC.toC t - z * z * (if c % 2 = 1 then ζ else 1)‖ ≤ (17 / 8) * E * (17 / 16) + ε₀ := by
      rw [ht]
      split_ifs with hodd
      · have hw1 : ‖QC.toC w‖ ≤ 17 / 16 := by have := norm_sub_norm_le (QC.toC w) ζ; linarith
        have e : h * h * QC.toC w - z * z * ζ = (h * h - z * z) * QC.toC w + z * z * (QC.toC w - ζ) := by
          ring
        rw [e]
        calc ‖(h * h - z * z) * QC.toC w + z * z * (QC.toC w - ζ)‖
            ≤ ‖h * h - z * z‖ * ‖QC.toC w‖ + ‖z * z‖ * ‖QC.toC w - ζ‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ (17 / 8) * E * (17 / 16) + 1 * ε₀ := by
              rw [norm_mul, hz, one_mul]; gcongr
          _ = _ := by ring
      · rw [mul_one, mul_one]
        refine hsq.trans ?_
        nlinarith
    have hr := rndC_err b t
    calc ‖QC.toC (rndC b t) - z * z * (if c % 2 = 1 then ζ else 1)‖
        ≤ ‖QC.toC (rndC b t) - QC.toC t‖ + ‖QC.toC t - z * z * (if c % 2 = 1 then ζ else 1)‖ := by
          have := norm_add_le (QC.toC (rndC b t) - QC.toC t)
            (QC.toC t - z * z * (if c % 2 = 1 then ζ else 1))
          rwa [sub_add_sub_cancel] at this
      _ ≤ 2 * (1 / 2) ^ b + ((17 / 8) * E * (17 / 16) + ε₀) := add_le_add hr hprod
      _ ≤ ((4 : ℝ) ^ (m + 1) - 1) * η := by
          simp only [E, hη]
          rw [pow_succ]
          nlinarith

end Power

section PhaseMatrix

variable {L s : ℕ}

/-- The approximate phase matrix `Z̃(z)` on the grid `M = 2^K`. -/
def phaseQ (b K P : ℕ) (z : Grid (2 ^ K) L) : QArr s s :=
  QArr.ofMat (diagonal fun j => qpow b (rootQ b K) (pairing (freqVec (M := 2 ^ K) (L := L) P j) z).val)

theorem chi_eq_pow {K : ℕ} (w z : Grid (2 ^ K) L) :
    chi w z = Complex.exp (2 * Real.pi * Complex.I / 2 ^ K) ^ (pairing w z).val := by
  rw [chi, ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **The approximate phases**: `‖Z̃(z) - Z(z)‖ ≤ s·4^K·30·2^{-b}` for `b ≥ 9` and
`4^K·30·2^{-b} ≤ 1/8`. -/
theorem phaseQ_err {b K : ℕ} (hb : 9 ≤ b) (hK : (4 : ℝ) ^ K * (30 * (1 / 2) ^ b) ≤ 1 / 8) (P : ℕ)
    (z : Grid (2 ^ K) L) :
    ‖cm (phaseQ (s := s) b K P z).get - gridPhase P z‖ ≤ s * ((4 : ℝ) ^ K * (30 * (1 / 2) ^ b)) := by
  have hζ : ‖Complex.exp (2 * Real.pi * Complex.I / 2 ^ K)‖ = 1 := by
    rw [show (2 * Real.pi * Complex.I / 2 ^ K : ℂ) = ((2 * Real.pi / 2 ^ K : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  set ζ := Complex.exp (2 * Real.pi * Complex.I / 2 ^ K)
  have hw := rootQ_err (b := b) (by omega) K
  have h28 : 28 * (1 / 2 : ℝ) ^ b ≤ 1 / 16 := by
    have : (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 9 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
    norm_num at this ⊢
    linarith
  have hηe : 28 * (1 / 2 : ℝ) ^ b + 2 * (1 / 2) ^ b = 30 * (1 / 2) ^ b := by ring
  have hpow := qpow_err b hζ hw h28 K (by rw [hηe]; exact hK)
  have hentry : ∀ j j', ‖(cm (phaseQ (s := s) b K P z).get - gridPhase (s := s) P z :
      Matrix (Fin s) (Fin s) ℂ) j j'‖ ≤
      (4 : ℝ) ^ K * (30 * (1 / 2) ^ b) := by
    intro j j'
    by_cases hjj : j = j'
    · subst hjj
      simp only [Matrix.sub_apply, cm_apply, phaseQ, QArr.get_ofMat, diagonal_apply_eq, gridPhase]
      rw [chi_eq_pow]
      have hlt : (pairing (freqVec (M := 2 ^ K) (L := L) P j) z).val < 2 ^ K := ZMod.val_lt _
      refine (hpow _ hlt).trans ?_
      rw [hηe]
      have : (0 : ℝ) ≤ 30 * (1 / 2) ^ b := by positivity
      nlinarith
    · simp only [Matrix.sub_apply, cm_apply, phaseQ, QArr.get_ofMat, gridPhase, diagonal_apply_ne _ hjj,
        QC.toC_zero, sub_zero, norm_zero]
      positivity
  refine (frobenius_entry_bound (by positivity) hentry).trans ?_
  simp only [Fintype.card_fin]
  ring_nf
  rfl

end PhaseMatrix

end Exec

end LinearQuerySynthesis
