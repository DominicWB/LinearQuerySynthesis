import LinearQuerySynthesis.Exec.ChildCost

/-! # Theorem A.2, generation: the half-angle chain at precision b >= 6 -/

/-!
Copies of `Exec.halfAngle_err`, `Exec.halfAngle_bd` and `Exec.halfAngleC_cost` with the hypothesis
`7 ≤ b` lowered to `6 ≤ b` (the precision `r + 6` of the computed reference coefficients `abE` at
`r = 0`); the sine error constant is `30` in place of `24`. The package's statements are the
special cases `b ≥ 7` up to the constant.
-/

namespace LinearQuerySynthesis

namespace Exec

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

open Matrix

/-- **The half-angle table** is accurate: `|c̃_n - cos θ_n| ≤ 4·2^{-b}`,
`|s̃_n - sin θ_n| ≤ 30·2^{-b}` for `b ≥ 6`. -/
theorem halfAngle_err6 {b : ℕ} (hb : 6 ≤ b) (n : ℕ) :
    |((halfAngle b n).1 : ℝ) - Real.cos (thetaN n)| ≤ 4 * (1 / 2) ^ b ∧
      |((halfAngle b n).2 : ℝ) - Real.sin (thetaN n)| ≤ 30 * (1 / 2) ^ b := by
  set ε : ℝ := (1 / 2) ^ b with hε
  have hε0 : 0 < ε := by positivity
  have hε7 : ε ≤ 1 / 64 := by
    rw [hε]
    calc (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
      _ = 1 / 64 := by norm_num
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
    have hcR : (5 / 8 : ℝ) ≤ (c : ℝ) := by
      have := (abs_le.1 hcerr).1; linarith
    have hsn : Real.sin (thetaN n) = 2 * Real.sin (thetaN (n + 1)) * C := sin_thetaN_succ n
    have hsC : Real.sin (thetaN (n + 1)) = Real.sin (thetaN n) / (2 * C) := by
      rw [hsn]; field_simp
    have hsin1 : |Real.sin (thetaN n)| ≤ 1 := Real.abs_sin_le_one _
    have hdiv : |((p.2 / (2 * c) : ℚ) : ℝ) - Real.sin (thetaN (n + 1))| ≤ 29 * ε := by
      rw [hsC]
      have e : ((p.2 / (2 * c) : ℚ) : ℝ) = (p.2 : ℝ) / (2 * (c : ℝ)) := by push_cast; ring
      rw [e]
      have hc0 : (0 : ℝ) < c := by linarith
      have hC0 : (0 : ℝ) < C := by linarith
      have e2 : (p.2 : ℝ) / (2 * (c : ℝ)) - Real.sin (thetaN n) / (2 * C) =
          ((p.2 : ℝ) - Real.sin (thetaN n)) / (2 * c) + Real.sin (thetaN n) * (C - c) / (2 * c * C) := by
        field_simp; ring
      rw [e2]
      have hA : |((p.2 : ℝ) - Real.sin (thetaN n)) / (2 * c)| ≤ 30 * ε * (4 / 5) := by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * c), div_le_iff₀ (by linarith)]
        nlinarith [abs_nonneg ((p.2 : ℝ) - Real.sin (thetaN n))]
      have hB : |Real.sin (thetaN n) * (C - c) / (2 * c * C)| ≤ 4 * ε * (8 / 7) := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * c * C),
          div_le_iff₀ (by positivity), abs_sub_comm]
        have h1 : |Real.sin (thetaN n)| * |(c : ℝ) - C| ≤ 1 * (4 * ε) :=
          mul_le_mul hsin1 hcerr (abs_nonneg _) (by norm_num)
        have h2 : (2 * (5 / 8) * (7 / 10) : ℝ) ≤ 2 * c * C := by
          have := mul_le_mul hcR hc1 (by norm_num) (by linarith)
          nlinarith
        nlinarith
      calc |((p.2 : ℝ) - Real.sin (thetaN n)) / (2 * c) +
            Real.sin (thetaN n) * (C - c) / (2 * c * C)|
          ≤ _ := abs_add_le _ _
        _ ≤ 30 * ε * (4 / 5) + 4 * ε * (8 / 7) := add_le_add hA hB
        _ ≤ 29 * ε := by nlinarith
    have hr := rndQ_err b (p.2 / (2 * c))
    calc |((rndQ b (p.2 / (2 * c)) : ℚ) : ℝ) - Real.sin (thetaN (n + 1))|
        ≤ |((rndQ b (p.2 / (2 * c)) : ℚ) : ℝ) - ((p.2 / (2 * c) : ℚ) : ℝ)| +
          |((p.2 / (2 * c) : ℚ) : ℝ) - Real.sin (thetaN (n + 1))| := abs_sub_le _ _ _
      _ ≤ ε + 29 * ε := add_le_add hr hdiv
      _ = 30 * ε := by ring

/-- The entries of the half-angle chain: denominators `2^b`, absolute values at most `2`. -/
theorem halfAngle_bd6 {b : ℕ} (hb : 6 ≤ b) (n : ℕ) :
    ((halfAngle b n).1.den ∣ 2 ^ b ∧ |((halfAngle b n).1 : ℝ)| ≤ 2) ∧
    ((halfAngle b n).2.den ∣ 2 ^ b ∧ |((halfAngle b n).2 : ℝ)| ≤ 2) := by
  rcases n with _ | n
  · simp [halfAngle]
  · have h := halfAngle_err6 hb (n + 1)
    have hε : (1 / 2 : ℝ) ^ b ≤ 1 / 64 := by
      calc (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
        _ = 1 / 64 := by norm_num
    have hc := Real.abs_cos_le_one (thetaN (n + 1))
    have hs := Real.abs_sin_le_one (thetaN (n + 1))
    have h1 := abs_sub_abs_le_abs_sub ((halfAngle b (n + 1)).1 : ℝ) (Real.cos (thetaN (n + 1)))
    have h2 := abs_sub_abs_le_abs_sub ((halfAngle b (n + 1)).2 : ℝ) (Real.sin (thetaN (n + 1)))
    refine ⟨⟨?_, by linarith [h.1]⟩, ⟨?_, by linarith [h.2]⟩⟩
    · simp only [halfAngle]; exact den_qsqrt_dvd b _
    · simp only [halfAngle]; exact den_rndQ_dvd b _

/-- **The cost of the half-angle chain**: `n` steps of at most `cHA b`. -/
theorem halfAngleC_cost6 {b : ℕ} (hb : 6 ≤ b) : ∀ n, (halfAngleC b n).cost ≤ n * cHA b
  | 0 => by simp [halfAngleC]
  | n + 1 => by
    have ih := halfAngleC_cost6 hb n
    obtain ⟨⟨hd1, hm1⟩, ⟨hd2, hm2⟩⟩ := halfAngle_bd6 hb n
    obtain ⟨⟨hd1', hm1'⟩, -⟩ := halfAngle_bd6 hb (n + 1)
    have hv := halfAngleC_val b n
    set p := halfAngleC b n with hp
    have s1 : szQ p.val.1 ≤ 2 * b + 4 := by rw [hv]; exact szQ_le_of_bd hd1 hm1
    have s2 : szQ p.val.2 ≤ 2 * b + 4 := by rw [hv]; exact szQ_le_of_bd hd2 hm2
    have hcq : qsqrt b ((1 + p.val.1) / 2) = (halfAngle b (n + 1)).1 := by
      rw [hv]; rfl
    have s3 : szQ (qsqrt b ((1 + p.val.1) / 2)) ≤ 2 * b + 4 := by
      rw [hcq]; exact szQ_le_of_bd hd1' hm1'
    have s4 : szQ (1 + p.val.1) ≤ 4 * b + 13 := by
      have := szQ_add_le 1 p.val.1; rw [szQ_one] at this; omega
    have s5 : szQ ((1 + p.val.1) / 2) ≤ 4 * b + 16 := by
      have := szQ_div_le (1 + p.val.1) 2; rw [szQ_two] at this; omega
    have s6 : szQ (2 * qsqrt b ((1 + p.val.1) / 2)) ≤ 8 * b + 17 := by
      have := szQ_two_mul (qsqrt b ((1 + p.val.1) / 2)); omega
    have s7 : szQ (p.val.2 / (2 * qsqrt b ((1 + p.val.1) / 2))) ≤ 10 * b + 21 := by
      have := szQ_div_le p.val.2 (2 * qsqrt b ((1 + p.val.1) / 2)); omega
    have hy : 1 ≤ 11 * b + 22 := by omega
    have c1 : cQ 1 p.val.1 ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold cQ; rw [szQ_one]; exact sq_le_cube (by omega) (by norm_num) hy
    have c2 : cQ (1 + p.val.1) 2 ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold cQ; rw [szQ_two]; exact sq_le_cube (by omega) (by norm_num) hy
    have c3 : cSqrt b ((1 + p.val.1) / 2) ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold cSqrt; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    have c4 : cQ 2 (qsqrt b ((1 + p.val.1) / 2)) ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold cQ; rw [szQ_two]; exact sq_le_cube (by omega) (by norm_num) hy
    have c5 : cQ p.val.2 (2 * qsqrt b ((1 + p.val.1) / 2)) ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold cQ; exact sq_le_cube (by omega) (by norm_num) hy
    have c6 : cRndQ b (p.val.2 / (2 * qsqrt b ((1 + p.val.1) / 2))) ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold cRndQ; exact sq_le_cube (by omega) (by norm_num) hy
    show p.cost + cQ 1 p.val.1 + cQ (1 + p.val.1) 2 + cSqrt b ((1 + p.val.1) / 2) +
      cQ 2 (qsqrt b ((1 + p.val.1) / 2)) + cQ p.val.2 (2 * qsqrt b ((1 + p.val.1) / 2)) +
      cRndQ b (p.val.2 / (2 * qsqrt b ((1 + p.val.1) / 2))) ≤ (n + 1) * cHA b
    have e : (n + 1) * cHA b = n * cHA b + cHA b := Nat.add_one_mul _ _
    unfold cHA at ih e ⊢
    omega

end Exec

end LinearQuerySynthesis
