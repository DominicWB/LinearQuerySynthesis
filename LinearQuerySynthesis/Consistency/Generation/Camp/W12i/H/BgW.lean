import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.ToolV

set_option autoImplicit false

/-! # The arithmetic of the wide-constant charge at the entry and program nodes -/

/-! ## Section definitions (`bg_leW`, `sum_bgW`, `add_swW`) -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

namespace TwoW

namespace HV

/-- The wide-constant charge grows with the size. -/
theorem bg_leW {K s s' b c : ℕ} (hs : s ≤ s') : K * s * b * c ≤ K * s' * b * c :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs))


/-- The charges of the iterations of a loop are the charge of the list sum of their counts. -/
theorem sum_bgW (K s c : ℕ) (f : ℕ → ℕ) : ∀ M : ℕ,
    ∑ u ∈ Finset.range M, K * s * f u * c = K * s * ((List.range M).map f).sum * c
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, sum_bgW K s c f M, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring

/-- Two middle summands swap. -/
theorem add_swW {a b c d : ℕ} : a + b + c + d ≤ a + c + b + d := by omega

end HV

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis
