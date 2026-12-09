import LinearQuerySynthesis.Consistency.GenA2U5aNum
import LinearQuerySynthesis.EvalMain
import LinearQuerySynthesis.Refined.BinaryGrid
import Mathlib.Data.Nat.Size
import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Arith
set_option autoImplicit false

/-!
* `clog_two_succ`: `⌈log₂(x + 1)⌉ = size x`; `one_add_log`: `1 + ⌊log₂ x⌋ = size x` for `x ≥ 1`.
* `size_step`: one halving step of the size loop.
* `sched_*`: the schedule from `2^n` counts `J` steps of size `≥ 256` and stops at `d₀`.
-/

namespace LinearQuerySynthesis

namespace TNA

theorem clog_two_succ (x : ℕ) : Nat.clog 2 (x + 1) = Nat.size x := by
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    have := Nat.lt_size_self x
    omega
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (x + 1)
    omega

theorem one_add_log {x : ℕ} (hx : 1 ≤ x) : 1 + Nat.log 2 x = Nat.size x := by
  apply le_antisymm
  · have h1 := Nat.pow_log_le_self 2 (by omega : x ≠ 0)
    have := (Nat.lt_size).2 h1
    omega
  · rw [Nat.size_le]
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    rw [pow_succ] at this
    rw [Nat.add_comm, pow_succ]
    exact this


/-! ### The schedule -/

theorem sched_fix {d : ℕ} (h : d < 256) : scheduleNext d = d := by
  have h' : ¬ 256 ≤ d := by omega
  simp only [scheduleNext, h', ↓reduceIte]

theorem sched_iter_fix (n : ℕ) : ∀ m, scheduleNext^[Prm.J n + m] (2 ^ n) = Prm.d₀ n
  | 0 => by
    simp only [Nat.add_zero, Prm.d₀, Prm.dim, Nat.sub_zero]
  | m + 1 => by
    rw [← Nat.add_assoc, Function.iterate_succ_apply', sched_iter_fix n m, sched_fix]
    have := Prm.J_spec n
    simpa [Prm.d₀, Prm.dim] using this

theorem sched_ge_iff (n i : ℕ) : 256 ≤ scheduleNext^[i] (2 ^ n) ↔ i < Prm.J n := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨m, rfl⟩ : ∃ m, i = Prm.J n + m := ⟨i - Prm.J n, by omega⟩
    rw [sched_iter_fix] at h
    have := Prm.J_spec n
    simp only [Prm.d₀, Prm.dim, Nat.sub_zero] at h
    omega
  · exact Prm.J_min n

/-- One step of the schedule loop: the count of large dimensions. -/
theorem sched_step (n i : ℕ) :
    min (i + 1) (Prm.J n) = min i (Prm.J n) +
      (if 256 ≤ scheduleNext^[i] (2 ^ n) then 1 else 0) := by
  split_ifs with h'
  · have := (sched_ge_iff n i).1 h'; omega
  · have : ¬ i < Prm.J n := fun h => h' ((sched_ge_iff n i).2 h)
    omega

theorem sched_end (n K : ℕ) (hK : Prm.J n ≤ K) : scheduleNext^[K] (2 ^ n) = Prm.d₀ n := by
  obtain ⟨m, rfl⟩ : ∃ m, K = Prm.J n + m := ⟨K - Prm.J n, by omega⟩
  exact sched_iter_fix n m

theorem sched_le (n : ℕ) : ∀ i, scheduleNext^[i] (2 ^ n) ≤ 2 ^ n
  | 0 => le_rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ (sched_le n i)
    unfold scheduleNext
    split_ifs <;> omega

/-- `scheduleNext` in the integers: `x - [256 ≤ x] ⌊x/128⌋`. -/
theorem sched_int (x : ℕ) :
    ((scheduleNext x : ℕ) : ℤ) = (x : ℤ) - (if (256 : ℤ) ≤ x then 1 else 0) * ((x : ℤ) / 128) := by
  by_cases h : 256 ≤ x
  · have h' : (256 : ℤ) ≤ x := by exact_mod_cast h
    simp only [scheduleNext, h, h', ↓reduceIte]
    push_cast [Nat.div_le_self x 128]
    ring
  · have h' : ¬ (256 : ℤ) ≤ x := by exact_mod_cast h
    simp only [scheduleNext, h, h', ↓reduceIte]
    ring

/-! ### The grid exponents -/

theorem eu_eq_size {L u : ℕ} (hu : 1 ≤ u) (huL : u ≤ L) : Refined.eu L u = Nat.size (L / u) := by
  unfold Refined.eu
  exact one_add_log ((Nat.one_le_div_iff (by omega)).2 huL)

/-! ### Sums of halvings -/

theorem size_sum (x B : ℕ) (h : x < 2 ^ B) :
    Nat.size x = ∑ j ∈ Finset.range B, (if 0 < x / 2 ^ j then 1 else 0) := by
  have key : ∀ i, min i (Nat.size x) = ∑ j ∈ Finset.range i, (if 0 < x / 2 ^ j then 1 else 0) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [Finset.sum_range_succ, ← ih, size_step]
  rw [← key, min_eq_right (size_le_of_lt h)]

theorem count_le (L M : ℕ) : ∑ u ∈ Finset.range L, (if u + 1 ≤ M then 1 else 0) = min L M := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

/-- **The sum of the grid exponents is the sum of the halvings of `L`.** -/
theorem sum_eu (L : ℕ) :
    ∑ u ∈ Finset.range L, Refined.eu L (u + 1) = ∑ j ∈ Finset.range L, L / 2 ^ j := by
  calc ∑ u ∈ Finset.range L, Refined.eu L (u + 1)
      = ∑ u ∈ Finset.range L, ∑ j ∈ Finset.range L, (if u + 1 ≤ L / 2 ^ j then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.mem_range] at hu
        rw [eu_eq_size (by omega) (by omega),
          size_sum (L / (u + 1)) L (lt_of_le_of_lt (Nat.div_le_self _ _) Nat.lt_two_pow_self)]
        apply Finset.sum_congr rfl
        intro j _
        have hiff : 0 < L / (u + 1) / 2 ^ j ↔ u + 1 ≤ L / 2 ^ j := by
          rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul, Nat.div_pos_iff]
          constructor
          · rintro ⟨-, h⟩; exact h
          · intro h; exact ⟨by omega, h⟩
        simp only [hiff]
    _ = ∑ j ∈ Finset.range L, ∑ u ∈ Finset.range L, (if u + 1 ≤ L / 2 ^ j then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range L, L / 2 ^ j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [count_le, min_eq_right (Nat.div_le_self _ _)]

theorem list_sum_map_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ u ∈ Finset.range m, f u := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.RS.GenA2.sum_map_range, *]

/-- The partial sums of the halvings stay below `2x`. -/
theorem halv_sum_le (x : ℕ) : ∀ i, (∑ j ∈ Finset.range i, x / 2 ^ j) + 2 * (x / 2 ^ i) ≤ 2 * x
  | 0 => by simp
  | i + 1 => by
    have ih := halv_sum_le x i
    rw [Finset.sum_range_succ, pow_succ, ← Nat.div_div_eq_div_mul]
    have : 2 * (x / 2 ^ i / 2) ≤ x / 2 ^ i := Nat.mul_div_le _ _
    omega

/-- `2^(size x) ≤ 2x` for `x ≥ 1`. -/
theorem two_pow_size_le {x : ℕ} (hx : 1 ≤ x) : 2 ^ Nat.size x ≤ 2 * x := by
  have h := one_add_log hx
  have h2 := Nat.pow_log_le_self 2 (by omega : x ≠ 0)
  rw [← h, pow_add]
  omega

end TNA

end LinearQuerySynthesis

