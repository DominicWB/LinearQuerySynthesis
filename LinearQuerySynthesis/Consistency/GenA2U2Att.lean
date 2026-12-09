import LinearQuerySynthesis.Consistency.GenA2U2Acc

/-! # Theorem A.2, generation: the computed attenuation and Givens coefficients -/

/-!
* `attQ_err`, `att_round`, and `attE_ok`: from `cosPi106_spec` (`cosPi106 (r + 20) ∈ [0.9985, cos(π/106)]`
  within `2^{-r-20}`), `attQ_err` bounds `|attQ r d - termAtt d| ≤ 1698·2^{-r-20}` and `att_round`
  bounds `√(1 - attQ²)` within `11321·2^{-r-20}` of `sin(arccos(termAtt d))` for `d < 256`;
  `attE_ok` concludes the rounded-coefficient magnitude and `2^{-r}` error bounds (`RefP.round_ok`)
  under `1 ≤ d < 256`.
* `gvE_ok'` (`k < d`) and `gvE_ok` (`k + 1 < d`): conclude the rounded Givens-coefficient magnitude
  and `2^{-r}` error bounds from `qsqrt (r + 4)` within `2^{-r-4}` of `cos(θ_k/2)` and `sin(θ_k/2)`
  (`cos_half_givens`, `sin_half_givens`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

theorem sin_pi_div_106_bounds :
    1 / 53 ≤ Real.sin (Real.pi / 106) ∧ Real.sin (Real.pi / 106) ≤ 3.15 / 106 := by
  have hpi := Real.pi_pos
  have h2 := Real.pi_lt_d2
  constructor
  · have h := Real.mul_le_sin (x := Real.pi / 106) (by positivity) (by linarith)
    have e : 2 / Real.pi * (Real.pi / 106) = 1 / 53 := by field_simp; norm_num
    linarith
  · have h := Real.sin_le (x := Real.pi / 106) (by positivity)
    linarith

theorem termAtt_eq (d : ℕ) : termAtt d = 2 * Real.sqrt d * Real.sin (Real.pi / 106) := by
  unfold termAtt
  norm_num

/-- The product of two approximations (pure real arithmetic). -/
theorem prod_err {q1 q2 v s ε : ℝ} (hq1 : 0 ≤ q1) (hv : v ≤ 16) (h1lo : v - ε < q1) (h1hi : q1 ≤ v)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h2lo : s - ε < q2) (h2hi : q2 ≤ s + 53 * ε) :
    |2 * q1 * q2 - 2 * v * s| ≤ 1698 * ε := by
  have e : 2 * q1 * q2 - 2 * v * s = 2 * (q1 * (q2 - s) + s * (q1 - v)) := by ring
  rw [e, abs_mul, abs_two]
  have h1 : |q1 * (q2 - s)| ≤ 16 * (53 * ε) := by
    rw [abs_mul, abs_of_nonneg hq1]
    have : |q2 - s| ≤ 53 * ε := by rw [abs_le]; constructor <;> linarith
    exact mul_le_mul (by linarith) this (abs_nonneg _) (by norm_num)
  have h2 : |s * (q1 - v)| ≤ 1 * ε := by
    rw [abs_mul, abs_of_nonneg hs0]
    have : |q1 - v| ≤ ε := by rw [abs_le]; constructor <;> linarith
    exact mul_le_mul hs1 this (abs_nonneg _) (by norm_num)
  have h3 := abs_add_le (q1 * (q2 - s)) (s * (q1 - v))
  linarith

/-- The square root of `1 - A²` near `√(1 - a²)` (pure real arithmetic). -/
theorem sqrt_step {A a q3 ε : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 951 / 1000) (hA0 : 0 ≤ A)
    (hAa : |A - a| ≤ 1698 * ε) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1048576)
    (h3a : q3 ≤ Real.sqrt (1 - A ^ 2)) (h3b : Real.sqrt (1 - A ^ 2) - ε < q3) :
    |q3 - Real.sqrt (1 - a ^ 2)| ≤ 11321 * ε := by
  have hAle : A ≤ 953 / 1000 := by linarith [(abs_le.1 hAa).2]
  have hy3R : (0 : ℝ) ≤ 1 - A ^ 2 := by nlinarith only [hA0, hAle]
  have ha2 : (0 : ℝ) ≤ 1 - a ^ 2 := by nlinarith only [ha0, ha1]
  have hv'0 : 3 / 10 ≤ Real.sqrt (1 - a ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [ha0, ha1])
  have hw0 : 0 ≤ Real.sqrt (1 - A ^ 2) := Real.sqrt_nonneg _
  have hw2 : Real.sqrt (1 - A ^ 2) ^ 2 = 1 - A ^ 2 := Real.sq_sqrt hy3R
  have hv'2 : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha2
  have hwv : |Real.sqrt (1 - A ^ 2) - Real.sqrt (1 - a ^ 2)| ≤ 11320 * ε := by
    have e : (Real.sqrt (1 - A ^ 2) - Real.sqrt (1 - a ^ 2)) *
        (Real.sqrt (1 - A ^ 2) + Real.sqrt (1 - a ^ 2)) = (a - A) * (a + A) := by
      linear_combination hw2 - hv'2
    have h1 : |Real.sqrt (1 - A ^ 2) - Real.sqrt (1 - a ^ 2)| *
        (Real.sqrt (1 - A ^ 2) + Real.sqrt (1 - a ^ 2)) ≤ 1698 * ε * 2 := by
      rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt (1 - A ^ 2) + Real.sqrt (1 - a ^ 2)),
        ← abs_mul, e, abs_mul, abs_sub_comm]
      exact mul_le_mul hAa (by rw [abs_of_nonneg (by linarith)]; linarith) (abs_nonneg _)
        (by positivity)
    have h2 : |Real.sqrt (1 - A ^ 2) - Real.sqrt (1 - a ^ 2)| * (3 / 10) ≤
        |Real.sqrt (1 - A ^ 2) - Real.sqrt (1 - a ^ 2)| *
          (Real.sqrt (1 - A ^ 2) + Real.sqrt (1 - a ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have h3 : |q3 - Real.sqrt (1 - A ^ 2)| ≤ ε := by rw [abs_le]; constructor <;> linarith
  have h4 := abs_sub_le q3 (Real.sqrt (1 - A ^ 2)) (Real.sqrt (1 - a ^ 2))
  linarith

/-- **The computed sine** `qsqrt B (1 - cq²)` for any `cq ∈ [0.9985, cos(π/106)]` within `2^{-B}`
of `cos(π/106)`: within `53·2^{-B}` of `sin(π/106)`, from below up to `2^{-B}`. -/
theorem sinQ_err (B : ℕ) {cq : ℚ} (hcq0 : (9985 / 10000 : ℚ) ≤ cq)
    (hcq1 : (cq : ℝ) ≤ Real.cos (Real.pi / 106))
    (hcq2 : Real.cos (Real.pi / 106) - (cq : ℝ) ≤ (1 / 2 : ℝ) ^ B) :
    Real.sin (Real.pi / 106) - (1 / 2 : ℝ) ^ B < ((Exec.qsqrt B (1 - cq ^ 2) : ℚ) : ℝ) ∧
      ((Exec.qsqrt B (1 - cq ^ 2) : ℚ) : ℝ) ≤ Real.sin (Real.pi / 106) + 53 * (1 / 2 : ℝ) ^ B := by
  obtain ⟨hs1, -⟩ := sin_pi_div_106_bounds
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / 106)
  have hc1 := Real.cos_le_one (Real.pi / 106)
  have hε0 : (0 : ℝ) < (1 / 2) ^ B := by positivity
  have hcq0R : (9985 / 10000 : ℝ) ≤ (cq : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hcq0
    push_cast at this
    exact this
  have hx2R : (0 : ℝ) ≤ 1 - (cq : ℝ) ^ 2 := by nlinarith only [hcq0R, hcq1, hc1]
  have hx2 : (0 : ℚ) ≤ 1 - cq ^ 2 := by
    have h' : ((0 : ℚ) : ℝ) ≤ ((1 - cq ^ 2 : ℚ) : ℝ) := by push_cast; exact hx2R
    exact_mod_cast h'
  have hcast : ((1 - cq ^ 2 : ℚ) : ℝ) = 1 - (cq : ℝ) ^ 2 := by push_cast; ring
  obtain ⟨ha, hb⟩ := Exec.qsqrt_err B hx2
  have ha' := ha.trans_eq (congrArg Real.sqrt hcast)
  have hb' : Real.sqrt (1 - (cq : ℝ) ^ 2) - (1 / 2 : ℝ) ^ B < ((Exec.qsqrt B (1 - cq ^ 2) : ℚ) : ℝ) :=
    (congrArg (fun y => Real.sqrt y - (1 / 2 : ℝ) ^ B) hcast).symm.trans_lt hb
  have hus : Real.sin (Real.pi / 106) ≤ Real.sqrt (1 - (cq : ℝ) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hsc, hcq1, hcq0R])
  have hu2 : Real.sqrt (1 - (cq : ℝ) ^ 2) ^ 2 = 1 - (cq : ℝ) ^ 2 := Real.sq_sqrt hx2R
  have e : (Real.sqrt (1 - (cq : ℝ) ^ 2) - Real.sin (Real.pi / 106)) *
      (Real.sqrt (1 - (cq : ℝ) ^ 2) + Real.sin (Real.pi / 106)) =
      (Real.cos (Real.pi / 106) - cq) * (Real.cos (Real.pi / 106) + cq) := by
    linear_combination hu2 - hsc
  have hprod : (Real.cos (Real.pi / 106) - cq) * (Real.cos (Real.pi / 106) + cq) ≤
      (1 / 2 : ℝ) ^ B * 2 := mul_le_mul hcq2 (by linarith) (by linarith) hε0.le
  have hsum : 2 / 53 ≤ Real.sqrt (1 - (cq : ℝ) ^ 2) + Real.sin (Real.pi / 106) := by linarith
  have hint := mul_le_mul_of_nonneg_left hsum
    (by linarith : (0 : ℝ) ≤ Real.sqrt (1 - (cq : ℝ) ^ 2) - Real.sin (Real.pi / 106))
  constructor <;> linarith

/-- **The computed attenuation** `2 qsqrt B d · qsqrt B (1 - cq²)` for any `cq ∈ [0.9985, cos(π/106)]`
within `2^{-B}` of `cos(π/106)`: within `1698·2^{-B}` of `termAtt d`, for `d < 256`. -/
theorem attQ_core {d : ℕ} (hd' : d < 256) (B : ℕ) {cq : ℚ} (hcq0 : (9985 / 10000 : ℚ) ≤ cq)
    (hcq1 : (cq : ℝ) ≤ Real.cos (Real.pi / 106))
    (hcq2 : Real.cos (Real.pi / 106) - (cq : ℝ) ≤ (1 / 2 : ℝ) ^ B) :
    (0 : ℝ) ≤ ((2 * Exec.qsqrt B d * Exec.qsqrt B (1 - cq ^ 2) : ℚ) : ℝ) ∧
      |((2 * Exec.qsqrt B d * Exec.qsqrt B (1 - cq ^ 2) : ℚ) : ℝ) - termAtt d| ≤
        1698 * (1 / 2 : ℝ) ^ B := by
  obtain ⟨hs1, hs2⟩ := sin_pi_div_106_bounds
  obtain ⟨h2lo, h2hi⟩ := sinQ_err B hcq0 hcq1 hcq2
  have hε0 : (0 : ℝ) < (1 / 2) ^ B := by positivity
  obtain ⟨hq1a, hq1b⟩ := Exec.qsqrt_err B (Nat.cast_nonneg d : (0 : ℚ) ≤ d)
  have hcastd : (((d : ℚ)) : ℝ) = (d : ℝ) := Rat.cast_natCast d
  have hq1a' := hq1a.trans_eq (congrArg Real.sqrt hcastd)
  have hq1b' : Real.sqrt (d : ℝ) - (1 / 2 : ℝ) ^ B < ((Exec.qsqrt B d : ℚ) : ℝ) :=
    (congrArg (fun y => Real.sqrt y - (1 / 2 : ℝ) ^ B) hcastd).symm.trans_lt hq1b
  have hv16 : Real.sqrt (d : ℝ) ≤ 16 := by
    have h256 : (d : ℝ) ≤ 256 := by exact_mod_cast hd'.le
    have := Real.sqrt_le_sqrt h256
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have hq1_0 : (0 : ℝ) ≤ ((Exec.qsqrt B d : ℚ) : ℝ) := by exact_mod_cast qsqrt_nonneg _ _
  have hq2_0 : (0 : ℝ) ≤ ((Exec.qsqrt B (1 - cq ^ 2) : ℚ) : ℝ) := by
    exact_mod_cast qsqrt_nonneg _ _
  have hcast : ((2 * Exec.qsqrt B d * Exec.qsqrt B (1 - cq ^ 2) : ℚ) : ℝ) =
      2 * ((Exec.qsqrt B d : ℚ) : ℝ) * ((Exec.qsqrt B (1 - cq ^ 2) : ℚ) : ℝ) := by push_cast; ring
  rw [hcast, termAtt_eq]
  exact ⟨by positivity, prod_err hq1_0 hv16 hq1b' hq1a' (by linarith) (by linarith) h2lo h2hi⟩

theorem attQ_err {d : ℕ} (hd' : d < 256) (r : ℕ) :
    (0 : ℝ) ≤ ((attQ r d : ℚ) : ℝ) ∧
      |((attQ r d : ℚ) : ℝ) - termAtt d| ≤ 1698 * (1 / 2 : ℝ) ^ (r + 20) := by
  obtain ⟨h0, h1, h2⟩ := cosPi106_spec (r + 20)
  unfold attQ sinPi106
  exact attQ_core hd' (r + 20) h0 h1 h2

/-- **The rounded attenuation coefficients** of any rational `A ≥ 0` within `1698·2^{-r-20}` of
`termAtt d`, `d < 256`. -/
theorem att_round (r : ℕ) {d : ℕ} (hd' : d < 256) {A : ℚ} (hA0 : (0 : ℝ) ≤ A)
    (hAa : |(A : ℝ) - termAtt d| ≤ 1698 * (1 / 2 : ℝ) ^ (r + 20)) :
    (rnd r A).natAbs ≤ 2 ^ r ∧ (rnd r (Exec.qsqrt (r + 20) (1 - A ^ 2))).natAbs ≤ 2 ^ r ∧
      |((rnd r A : ℤ) : ℝ) / 2 ^ r - Real.cos (Real.arccos (termAtt d))| ≤ 1 / 2 ^ r ∧
      |((rnd r (Exec.qsqrt (r + 20) (1 - A ^ 2)) : ℤ) : ℝ) / 2 ^ r -
        Real.sin (Real.arccos (termAtt d))| ≤ 1 / 2 ^ r := by
  have hq : (0 : ℝ) < (1 / 2) ^ r := by positivity
  have hq1 : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hεr : (1 / 2 : ℝ) ^ (r + 20) = (1 / 2) ^ r / 1048576 := by rw [pow_add]; ring
  have hε0 : (0 : ℝ) < (1 / 2) ^ (r + 20) := by positivity
  have hε1 : (1 / 2 : ℝ) ^ (r + 20) ≤ 1 / 1048576 := by rw [hεr]; linarith
  obtain ⟨hs1, hs2⟩ := sin_pi_div_106_bounds
  have ha0 : 0 ≤ termAtt d := by
    rw [termAtt_eq]; have := Real.sqrt_nonneg (d : ℝ); positivity
  have hv16 : Real.sqrt (d : ℝ) ≤ 16 := by
    have h256 : (d : ℝ) ≤ 256 := by exact_mod_cast hd'.le
    have := Real.sqrt_le_sqrt h256
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have ha1 : termAtt d ≤ 951 / 1000 := by
    rw [termAtt_eq]
    nlinarith only [mul_le_mul hv16 hs2 (by linarith : (0 : ℝ) ≤ Real.sin (Real.pi / 106))
      (by norm_num : (0 : ℝ) ≤ 16)]
  have hcosa : Real.cos (Real.arccos (termAtt d)) = termAtt d :=
    Real.cos_arccos (by linarith) (by linarith)
  have hA1 := rnd_ok r (x := A) (t := Real.cos (Real.arccos (termAtt d)))
    (by rw [hcosa, abs_of_nonneg ha0]; linarith) (by rw [hcosa]; linarith)
  have hAle : (A : ℝ) ≤ 953 / 1000 := by linarith [(abs_le.1 hAa).2]
  have hy3 : (0 : ℚ) ≤ 1 - A ^ 2 := by
    have h' : ((0 : ℚ) : ℝ) ≤ ((1 - A ^ 2 : ℚ) : ℝ) := by
      push_cast; nlinarith only [hA0, hAle]
    exact_mod_cast h'
  have hcast3 : ((1 - A ^ 2 : ℚ) : ℝ) = 1 - (A : ℝ) ^ 2 := by push_cast; ring
  obtain ⟨hq3a, hq3b⟩ := Exec.qsqrt_err (r + 20) hy3
  have hq3a' := hq3a.trans_eq (congrArg Real.sqrt hcast3)
  have hq3b' : Real.sqrt (1 - (A : ℝ) ^ 2) - (1 / 2 : ℝ) ^ (r + 20) <
      ((Exec.qsqrt (r + 20) (1 - A ^ 2) : ℚ) : ℝ) :=
    (congrArg (fun y => Real.sqrt y - (1 / 2 : ℝ) ^ (r + 20)) hcast3).symm.trans_lt hq3b
  have hstep := sqrt_step ha0 ha1 hA0 hAa hε0 hε1 hq3a' hq3b'
  have hsina : Real.sin (Real.arccos (termAtt d)) = Real.sqrt (1 - termAtt d ^ 2) :=
    Real.sin_arccos _
  have hv'1 : Real.sqrt (1 - termAtt d ^ 2) ≤ 1 := by
    have := Real.sqrt_le_sqrt (show 1 - termAtt d ^ 2 ≤ 1 by nlinarith only [ha0])
    rwa [Real.sqrt_one] at this
  have hB1 := rnd_ok r (x := Exec.qsqrt (r + 20) (1 - A ^ 2))
    (t := Real.sin (Real.arccos (termAtt d)))
    (by rw [hsina, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hv'1)
    (by rw [hsina]; linarith)
  exact ⟨hA1.1, hB1.1, hA1.2, hB1.2⟩

/-- **Stronger form of `attE_ok`**: the same bounds without the hypothesis `1 ≤ d` (at `d = 0`,
`termAtt 0 = 0` and the coefficients are those of the angle `π/2`). -/
theorem attE_ok' {d : ℕ} (hd' : d < 256) (r : ℕ) :
    (attAE r d).natAbs ≤ 2 ^ r ∧ (attBE r d).natAbs ≤ 2 ^ r ∧
      |((attAE r d : ℤ) : ℝ) / 2 ^ r - Real.cos (Real.arccos (termAtt d))| ≤ 1 / 2 ^ r ∧
      |((attBE r d : ℤ) : ℝ) / 2 ^ r - Real.sin (Real.arccos (termAtt d))| ≤ 1 / 2 ^ r := by
  obtain ⟨h0, h1⟩ := attQ_err hd' r
  unfold attAE attBE
  exact att_round r hd' h0 h1

/-- **Admissibility of computed terminal attenuation coefficients (`attE_ok`)**: establishes the
`RefP.round_ok` magnitude and `2^{-r}` accuracy bounds for `(attAE r d, attBE r d)` from `cosPi106_err`
and `Exec.qsqrt_err` (generalised without `1 ≤ d` in `attE_ok'`). -/
theorem attE_ok {d : ℕ} (hd : 1 ≤ d) (hd' : d < 256) (r : ℕ) :
    (attAE r d).natAbs ≤ 2 ^ r ∧ (attBE r d).natAbs ≤ 2 ^ r ∧
      |((attAE r d : ℤ) : ℝ) / 2 ^ r - Real.cos (Real.arccos (termAtt d))| ≤ 1 / 2 ^ r ∧
      |((attBE r d : ℤ) : ℝ) / 2 ^ r - Real.sin (Real.arccos (termAtt d))| ≤ 1 / 2 ^ r := by
  have _hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact attE_ok' hd' r

/-- **Stronger form of `gvE_ok`**: the same bounds for every `k < d` (in place of `k + 1 < d`; at
`k = d - 1` the angle is `0`). -/
theorem gvE_ok' {d k : ℕ} (hk : k < d) (r : ℕ) :
    (gvAE r d k).natAbs ≤ 2 ^ r ∧ (gvBE r d k).natAbs ≤ 2 ^ r ∧
      |((gvAE r d k : ℤ) : ℝ) / 2 ^ r - Real.cos (givensAngle d k / 2)| ≤ 1 / 2 ^ r ∧
      |((gvBE r d k : ℤ) : ℝ) / 2 ^ r - Real.sin (givensAngle d k / 2)| ≤ 1 / 2 ^ r := by
  have hkd : k < d := hk
  have hq : (0 : ℝ) < (1 / 2) ^ r := by positivity
  have h4 : (1 / 2 : ℝ) ^ (r + 4) = (1 / 2) ^ r / 16 := by rw [pow_add]; ring
  have hsq : ∀ {x : ℚ} {t : ℝ}, 0 ≤ x → Real.sqrt (x : ℝ) = t →
      |((Exec.qsqrt (r + 4) x : ℚ) : ℝ) - t| < 1 / 2 * (1 / 2) ^ r := by
    intro x t hx ht
    obtain ⟨h1, h2⟩ := Exec.qsqrt_err (r + 4) hx
    rw [ht] at h1 h2
    rw [h4] at h2
    rw [abs_lt]
    constructor <;> linarith
  have hdk1 : (1 : ℚ) ≤ ((d - k : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ d - k)
  have hA : |((Exec.qsqrt (r + 4) (1 / ((d - k : ℕ) : ℚ)) : ℚ) : ℝ) -
      Real.cos (givensAngle d k / 2)| < 1 / 2 * (1 / 2) ^ r := by
    refine hsq (by positivity) ?_
    rw [cos_half_givens d hkd]
    congr 1
    push_cast [Nat.cast_sub hkd.le]
    ring
  have hB : |((Exec.qsqrt (r + 4) ((((d - k : ℕ) : ℚ) - 1) / ((d - k : ℕ) : ℚ)) : ℚ) : ℝ) -
      Real.sin (givensAngle d k / 2)| < 1 / 2 * (1 / 2) ^ r := by
    refine hsq (div_nonneg (by linarith) (by linarith)) ?_
    rw [sin_half_givens d hkd]
    congr 1
    push_cast [Nat.cast_sub hkd.le]
    ring
  obtain ⟨a1, a2⟩ := rnd_ok r (Real.abs_cos_le_one _) hA
  obtain ⟨b1, b2⟩ := rnd_ok r (Real.abs_sin_le_one _) hB
  exact ⟨a1, b1, a2, b2⟩

/-- **Admissibility of computed Givens rotation coefficients (`gvE_ok`)**: establishes the `RefP.round_ok`
magnitude and `2^{-r}` accuracy bounds for `(gvAE r d k, gvBE r d k)` from `Exec.qsqrt_err` (generalised
to `k < d` in `gvE_ok'`). -/
theorem gvE_ok {d k : ℕ} (hk : k + 1 < d) (r : ℕ) :
    (gvAE r d k).natAbs ≤ 2 ^ r ∧ (gvBE r d k).natAbs ≤ 2 ^ r ∧
      |((gvAE r d k : ℤ) : ℝ) / 2 ^ r - Real.cos (givensAngle d k / 2)| ≤ 1 / 2 ^ r ∧
      |((gvBE r d k : ℤ) : ℝ) / 2 ^ r - Real.sin (givensAngle d k / 2)| ≤ 1 / 2 ^ r :=
  gvE_ok' (by omega) r

end GenA2

end RS

end Refined

end LinearQuerySynthesis
