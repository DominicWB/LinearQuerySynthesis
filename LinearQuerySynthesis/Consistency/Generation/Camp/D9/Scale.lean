import LinearQuerySynthesis.Refined.Coeffs

/-!
# K1 part: the phase coefficients are scale invariant

The circuit computes `Coeffs.phaseCoeffs` on the integer words of an entry, which are a positive
multiple of the numerators `CoefA.numXY` (common denominator); the coefficients do not depend on the
multiple (manuscript H.4, `oracle_synthesis_10-12-26.tex:2675`: the coefficients are those of
`z / |z|`). PROVED.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace CoefA

open Coeffs

theorem sgnI_mul {c : ℤ} (hc : 0 < c) (Z : ℤ) : sgnI (c * Z) = sgnI Z := by
  unfold sgnI
  have h : c * Z < 0 ↔ Z < 0 := by
    constructor
    · intro h
      by_contra h'
      have : 0 ≤ c * Z := mul_nonneg hc.le (not_lt.1 h')
      omega
    · intro h
      exact mul_neg_of_pos_of_neg hc h
  by_cases hz : Z < 0
  · have := h.2 hz
    simp [hz, this]
  · have : ¬ c * Z < 0 := fun h' => hz (h.1 h')
    simp [hz, this]

/-- **The phase coefficients of a positive multiple are those of the numerators.** -/
theorem phaseCoeffs_mul (r : ℕ) {c : ℤ} (hc : 0 < c) (X Y : ℤ) :
    phaseCoeffs r (c * X) (c * Y) = phaseCoeffs r X Y := by
  have hc0 : c.natAbs ≠ 0 := by omega
  have hm : 0 < c.natAbs ^ 2 := by positivity
  have hx : (c * X).natAbs ^ 2 = c.natAbs ^ 2 * X.natAbs ^ 2 := by rw [Int.natAbs_mul, mul_pow]
  have hy : (c * Y).natAbs ^ 2 = c.natAbs ^ 2 * Y.natAbs ^ 2 := by rw [Int.natAbs_mul, mul_pow]
  have hsr : ∀ P N : ℕ, sqrtRatio r (c.natAbs ^ 2 * P) (c.natAbs ^ 2 * N) = sqrtRatio r P N := by
    intro P N
    unfold sqrtRatio
    rw [mul_left_comm, Nat.mul_div_mul_left _ _ hm]
  unfold phaseCoeffs
  rw [hx, hy, ← mul_add, sgnI_mul hc, sgnI_mul hc, hsr, hsr]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by rcases Nat.mul_eq_zero.1 h1 with h | h <;> omega) h2
  · exact absurd (by rw [h2, mul_zero]) h1
  · rfl

end CoefA

end Refined

end LinearQuerySynthesis

