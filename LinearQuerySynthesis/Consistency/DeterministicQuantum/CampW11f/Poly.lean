import Mathlib.Tactic.Ring

/-! Supporting definitions and lemmas (`polyD_col`, `polyD_rd`, `polyD_lev`). -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace CostD


/-- A column block of `t` rows: `9 (t+1)²(m+1)² + 5 m³`. -/
theorem polyD_col (t m : ℕ) :
    t * (2 * (t + 1) + 1) + t * (t + 1) + t * (3 * m + 2) + (t + 1) * 2 + t * 1 + 1 + (t + 1) * m * (2 * t + 1) + (t + 1) * m * (2 * t + 1) + (5 * m ^ 3 + 2 * m ^ 2) + (t + 1) * (4 * m ^ 2) + t * ((t + 1) * m) * 3 + t * (t + 1) * (4 * m ^ 2 + m) + t * ((t + 1) * m) * 6 + (5 * (t + 1) + 1) ≤
      9 * ((t + 1) ^ 2 * (m + 1) ^ 2) + 5 * m ^ 3 := by
  exact le_of_le_of_eq (Nat.le_add_right _ (5 * t ^ 2 * m ^ 2 + 10 * t * m ^ 2 + 4 * t ^ 2 * m + 3 * m ^ 2 + 17 * t * m + 6 * t ^ 2 + 16 * m + 4 * t)) (by ring)

/-- A round, for `t ≤ s`: `13 (s+1)²(t+1)(m+1)² + 5 (t+1) m³ + 2 m s t (6j+7)`. -/
theorem polyD_rd (t s m j : ℕ) (h : t ≤ s) :
    2 * t * m * (s * (6 * j + 7) + (m + 1)) + 0 + (t + 1) * (9 * ((t + 1) ^ 2 * (m + 1) ^ 2) + 5 * m ^ 3) + (t + 2) * 1 + (t + 1) * 2 + s * ((t + 1) * m) * (t * m + 2) + s * (t + 1) * (3 * m + 2) + s * (2 * (t + 1) + 1) + 0 ≤
      13 * ((s + 1) ^ 2 * (t + 1) * (m + 1) ^ 2) + 5 * (t + 1) * m ^ 3 + 2 * m * s * (t * (6 * j + 7)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact le_of_le_of_eq (Nat.le_add_right _ (13 * t * d ^ 2 * m ^ 2 + 25 * t ^ 2 * d * m ^ 2 + 3 * t ^ 3 * m ^ 2 + 13 * d ^ 2 * m ^ 2 + 51 * t * d * m ^ 2 + 26 * t * d ^ 2 * m + 11 * t ^ 2 * m ^ 2 + 52 * t ^ 2 * d * m + 8 * t ^ 3 * m + 26 * d * m ^ 2 + 26 * d ^ 2 * m + 10 * t * m ^ 2 + 99 * t * d * m + 13 * t * d ^ 2 + 19 * t ^ 2 * m + 26 * t ^ 2 * d + 4 * t ^ 3 + 4 * m ^ 2 + 47 * d * m + 13 * d ^ 2 + 17 * t * m + 48 * t * d + 8 * t ^ 2 + 8 * m + 21 * d + 4 * t)) (by ring)

/-- The decoder (sharp constants `55` and `15`). -/
theorem polyD_lev (s L m : ℕ) :
    14 * (L * m) + 0 + (13 * ((s + 1) ^ 2 * (m + 1) ^ 2) * (3 * L + 1) + 5 * m ^ 3 * (3 * L + 1) + 2 * m * s * (26 * L)) + ((1 + s * (5 * (s + L + 1))) + (7 * (s + L + 1) + 10) + ((1 + 5 * (L + 1)) + (3 * (L + 1) + 2)) + (11 * (s * L * m) + 8 * (L * m)) + (L * m + 3) + s * (3 * (L + 1) + 1)) ≤
      55 * ((s + 1) ^ 2 * (L + 1) * (m + 1) ^ 2) + 15 * ((L + 1) * (m + 1) ^ 3) := by
  exact le_of_le_of_eq (Nat.le_add_right _ (16 * s ^ 2 * L * m ^ 2 + 32 * s * L * m ^ 2 + 42 * s ^ 2 * m ^ 2 + 32 * s ^ 2 * L * m + 10 * m ^ 3 + 61 * L * m ^ 2 + 84 * s * m ^ 2 + s * L * m + 84 * s ^ 2 * m + 16 * s ^ 2 * L + 87 * m ^ 2 + 54 * L * m + 168 * s * m + 24 * s * L + 37 * s ^ 2 + 129 * m + 16 * L + 68 * s + 25)) (by ring)

end CostD

end Refined

end LinearQuerySynthesis
