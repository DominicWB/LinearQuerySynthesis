import LinearQuerySynthesis.Consistency.LinCorL

/-! # Corollary D.2: `lin_le_quartic_strong` for every `K` -/

/-! ## Section definitions (`lin_le_quartic_strong`, `lin_le_quartic_of_strong`) -/

namespace LinearQuerySynthesis

namespace Elem

/-- `lin_le_quartic` for every `K` (no `1 ≤ K`). -/
theorem lin_le_quartic_strong (K ℓ : ℕ) :
    10 ^ 7 * K * (ℓ + 1) ≤ 10 ^ 7 * (K + ℓ) ^ 4 ∧ 610 * K ≤ 4000 * K ^ 3 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · exact lin_le_quartic K ℓ hK

theorem lin_le_quartic_of_strong (K ℓ : ℕ) (_hK : 1 ≤ K) :
    10 ^ 7 * K * (ℓ + 1) ≤ 10 ^ 7 * (K + ℓ) ^ 4 ∧ 610 * K ≤ 4000 * K ^ 3 :=
  lin_le_quartic_strong K ℓ

example : @lin_le_quartic_of_strong = @lin_le_quartic := rfl

end Elem

end LinearQuerySynthesis
