import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.TwoW
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX

set_option autoImplicit false

/-!
# The numbers read by the row-stage template outside `.cst`

* parameters `0, 1, 2, 3, 4, 5, 8, 9` (`W - 1, J, L, K₁, K_M, n_in, q, β`): not `6` (`c_WB = 2^{1+q+K₂+2K₁}`),
 `7` (`q + K₂ + K₁`, the exponent of a power read inside `.cst`), `10, 11, 12` (the strides of the decoder tables);
* number tables `1`–`4` (the decoder's exponents and rounds), `10`–`19` (decoder numbers), `20 + j` for the
 row-word numbers `j ∈ JR` (not the wide `B, c_WB, c_Wc, c_MA, Q, mg, X - 1, Q + 1, 2^…`), `70`–`89` (the
 coefficient blocks), `91`, `93`–`97` (level words): not table `0` (the multipliers `⌈2^{t_D}/(j+1)⌉`).

The wide numbers (`c_WB`, `Q`, `B`, the multipliers, the powers `2^y`, the roots) are all read inside `.cst`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12d

open Gen Refined

/-- The parameters read outside `.cst` by `progRBX`. -/
def snR (i : ℕ) : Bool := [0, 1, 2, 3, 4, 5, 8, 9].contains i

/-- The row-word numbers read outside `.cst` (table `20 + j`). -/
def JR : List ℕ :=
  [0, 1, 2, 3, 4, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 25, 28, 29, 30, 31, 32, 38, 39, 40, 41, 42, 43, 44, 45,
    46]

/-- The number tables read outside `.cst` by `progRBX`. -/
def stR (t : ℕ) : Bool :=
  [1, 2, 3, 4].contains t || (decide (10 ≤ t) && decide (t < 20)) || (decide (20 ≤ t) && decide (t < 70) &&
    JR.contains (t - 20)) || (decide (70 ≤ t) && decide (t < 90)) || [91, 93, 94, 95, 96, 97].contains t

/-- **The numbers read outside `.cst` by the row-stage template are the masked ones.** -/
theorem progRBX_xpOK : xpOK snR stR WRowBT.progRBX = true := by decide +kernel

/-- The parameters of the mask. -/
theorem snR_cases {i : ℕ} (h : snR i = true) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 8 ∨ i = 9 := by
  simp only [snR, List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at h
  omega

/-- The tables of the mask. -/
theorem stR_cases {t : ℕ} (h : stR t = true) :
    (1 ≤ t ∧ t ≤ 4) ∨ (10 ≤ t ∧ t < 20) ∨ (20 ≤ t ∧ t < 70 ∧ t - 20 ∈ JR) ∨ (70 ≤ t ∧ t < 90) ∨
      (91 ≤ t ∧ t < 98 ∧ t ≠ 92) := by
  unfold stR at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((h | h) | h) | h) | h
  · left
    simp only [List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at h
    omega
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, List.contains_iff_mem.1 h.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · right; right; right; right
    simp only [List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at h
    omega

end W12d

end D12

end IBC

end LinearQuerySynthesis

