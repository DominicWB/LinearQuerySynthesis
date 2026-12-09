import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.ToolV

set_option autoImplicit false

/-!  # The arithmetic of the wide-constant charge `Kx · sz · bg · cB Zb` -/

/-! ## Section definitions (`bg_mono`, `bg_two`, `lsum_succ`) -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

namespace HV

/-- The wide-constant charge grows with the size and the count. -/
theorem bg_mono {K s s' b b' c : ℕ} (hs : s ≤ s') (hb : b ≤ b') : K * s * b * c ≤ K * s' * b' * c :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hb)

/-- Two charges fit in the charge of a node at least as large as each part. -/
theorem bg_two {K s1 s2 S b1 b2 c : ℕ} (h1 : s1 ≤ S) (h2 : s2 ≤ S) :
    K * s1 * b1 * c + K * s2 * b2 * c ≤ K * S * (b1 + b2) * c := by
  have e : K * S * (b1 + b2) * c = K * S * b1 * c + K * S * b2 * c := by ring
  rw [e]
  exact Nat.add_le_add (bg_mono h1 le_rfl) (bg_mono h2 le_rfl)

/-- A list sum over `range (u + 1)`. -/
theorem lsum_succ (f : ℕ → ℕ) (u : ℕ) :
    ((List.range (u + 1)).map f).sum = ((List.range u).map f).sum + f u := by
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

end HV

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis
