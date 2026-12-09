import LinearQuerySynthesis

/-!
# Appendix H.4 coefficients: the flag bounds for every interval length

* `Refined.CoefR.flagCN_err_all`, `flagSN_err_all`: the flag cosine and sine numerators are within
  `2^{-r}` of `cos(θ_d/2)`, `sin(θ_d/2)` for every `d`, the empty interval included (the package
  theorems `flagCN_err`, `flagSN_err` assume `1 ≤ d`). States no numbered manuscript item.
-/

/-! ## Section definitions (`flagAngle_zero`, `flagSN_err_all`, `flagCN_err_all`) -/

namespace LinearQuerySynthesis

namespace Refined

namespace CoefR

theorem flagAngle_zero : flagAngle 0 = 0 := by
  simp [flagAngle]

/-- **The flag sine coefficient** is within `2^{-r}` of `sin(θ_d/2)` for every `d`. -/
theorem flagSN_err_all (r d : ℕ) :
    |(flagSN r d : ℝ) / 2 ^ r - Real.sin (flagAngle d / 2)| ≤ 1 / 2 ^ r := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [flagSN_zero, flagAngle_zero]
    simp only [Nat.cast_zero, zero_div, Real.sin_zero, sub_zero, abs_zero]
    positivity
  · exact flagSN_err r hd

/-- **The flag cosine coefficient** is within `2^{-r}` of `cos(θ_d/2)` for every `d`. -/
theorem flagCN_err_all (r d : ℕ) :
    |(flagCN r d : ℝ) / 2 ^ r - Real.cos (flagAngle d / 2)| ≤ 1 / 2 ^ r := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [flagCN_zero, flagAngle_zero]
    have h : ((2 ^ r : ℕ) : ℝ) / 2 ^ r = 1 := by
      push_cast
      exact div_self (by positivity)
    rw [h]
    simp only [zero_div, Real.cos_zero, sub_self, abs_zero]
    positivity
  · exact flagCN_err r hd

/-- The old statements as corollaries. -/
example (r : ℕ) {d : ℕ} (_hd : 1 ≤ d) :
    |(flagCN r d : ℝ) / 2 ^ r - Real.cos (flagAngle d / 2)| ≤ 1 / 2 ^ r :=
  flagCN_err_all r d

example (r : ℕ) {d : ℕ} (_hd : 1 ≤ d) :
    |(flagSN r d : ℝ) / 2 ^ r - Real.sin (flagAngle d / 2)| ≤ 1 / 2 ^ r :=
  flagSN_err_all r d

end CoefR

end Refined

end LinearQuerySynthesis
