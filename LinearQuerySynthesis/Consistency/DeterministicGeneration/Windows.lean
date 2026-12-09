import LinearQuerySynthesis.Consistency.DeterministicGeneration.Relocate
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.RegReloc

/-- Exchange equal-length, disjoint register windows at compilation time. -/
def swapWindows (lo hi len x : ℕ) : ℕ :=
  if lo ≤ x ∧ x < lo + len then hi + (x-lo)
  else if hi ≤ x ∧ x < hi + len then lo + (x-hi)
  else x

theorem swap_lo (lo hi len i : ℕ) (h : i < len) :
    swapWindows lo hi len (lo+i) = hi+i := by
  simp [swapWindows, h]

theorem swap_hi (lo hi len i : ℕ) (sep : lo+len ≤ hi) (h : i < len) :
    swapWindows lo hi len (hi+i) = lo+i := by
  simp [swapWindows, show ¬ (lo ≤ hi+i ∧ hi+i < lo+len) by omega, h]

theorem swap_involutive (lo hi len : ℕ) (sep : lo+len ≤ hi) :
    Function.Involutive (swapWindows lo hi len) := by
  intro x
  by_cases hl : lo ≤ x ∧ x < lo+len
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl.1
    rw [swap_lo _ _ _ _ (by omega), swap_hi _ _ _ _ sep (by omega)]
  by_cases hh : hi ≤ x ∧ x < hi+len
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hh.1
    rw [swap_hi _ _ _ _ sep (by omega), swap_lo _ _ _ _ (by omega)]
  simp [swapWindows, hl, hh]

/-- Register codes above the low window retain or decrease their indexed bit cost. -/
theorem size_swap (lo hi len r : ℕ) (sep : lo+len ≤ hi) (hr : lo+len ≤ r) :
    (swapWindows lo hi len r).size ≤ r.size := by
  obtain ⟨offset,rfl⟩ := Nat.exists_eq_add_of_le sep
  apply Nat.size_le_size
  unfold swapWindows
  split_ifs <;> omega

/-- State equivalence at all physical addresses, including the caller's registers. -/
theorem reg_at {lo hi len : ℕ} (sep : lo+len ≤ hi) (s : St) (r : ℕ) :
    (view (swapWindows lo hi len) s).reg (swapWindows lo hi len r) = s.reg r :=
  congrArg s.reg (swap_involutive lo hi len sep r)

end LinearQuerySynthesis.IBC.RegReloc
