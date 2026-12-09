import LinearQuerySynthesis.DenseState
import LinearQuerySynthesis.EvalMain
import LinearQuerySynthesis.Refined.BinaryGrid
import Mathlib.Data.Nat.Size
set_option autoImplicit false

/-!
* `clog_two_succ`: `⌈log₂(x + 1)⌉ = size x`; `one_add_log`: `1 + ⌊log₂ x⌋ = size x` for `x ≥ 1`.
* `size_step`: one halving step of the size loop.
* `sched_*`: the schedule from `2^n` counts `J` steps of size `≥ 256` and stops at `d₀`.
-/

namespace LinearQuerySynthesis

namespace TNA


/-- One step of the size loop: the count of nonzero halvings. -/
theorem size_step (x i : ℕ) :
    min (i + 1) (Nat.size x) = min i (Nat.size x) + (if 0 < x / 2 ^ i then 1 else 0) := by
  have hiff : 0 < x / 2 ^ i ↔ i < Nat.size x := by
    rw [Nat.div_pos_iff, Nat.lt_size]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨by positivity, h⟩
  split_ifs with h'
  · have := hiff.1 h'; omega
  · have : ¬ i < Nat.size x := fun h => h' (hiff.2 h)
    omega

theorem size_le_of_lt {x K : ℕ} (h : x < 2 ^ K) : Nat.size x ≤ K := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Dense.size_le_of_lt, *]







end TNA

end LinearQuerySynthesis

