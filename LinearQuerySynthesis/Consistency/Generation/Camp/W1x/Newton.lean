import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.GenStmts

set_option autoImplicit false

/-!
`nwStep N x = min x ⌊(x + ⌊N/x⌋)/2⌋`, `nwStart N = 2^⌈size N / 2⌉` (`GenStmts.lean`).

* `sqrt_le_nwStep`: from `⌊√N⌋ ≤ x` the step stays at or above `⌊√N⌋` (AM-GM in integers);
 `nwStep_sqrt`, `nwStep_succ_sqrt`: `⌊√N⌋` is fixed and `⌊√N⌋ + 1` goes to it in one step.
* `iter_real`: with `r = √N` and `x ≤ 2r`, the `k`-th iterate `y_k` has `y_k · M_k ≤ r (M_k + 2)` where
 `M_k = 2^(2^k)` (the relative error `δ_k = y_k/r - 1` obeys `δ_{k+1} ≤ δ_k²/2` from `δ_0 ≤ 1`).
* **`newtonCount_strong`** (stronger than `NewtonCount`): `⌊log₂ (size N)⌋ + 2` steps suffice (one fewer), and the
 start may also be any `x ≤ 1` (needed at `N = 0`); **`newtonStart_strong`**: the same from `nwStart N`.
* `newtonCount: NewtonCount`, `newtonStart: NewtonStart` follow.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1x

open W1jB

theorem nwStep_le (N x : ℕ) : nwStep N x ≤ x := min_le_left _ _

/-- From `⌊√N⌋ ≤ x`, the averaged step `⌊(x + ⌊N/x⌋)/2⌋` is at least `⌊√N⌋`. -/
theorem sqrt_le_half (N x : ℕ) (hx : Nat.sqrt N ≤ x) : Nat.sqrt N ≤ (x + N / x) / 2 := by
  set s := Nat.sqrt N with hs
  have hss : s * s ≤ N := Nat.sqrt_le N
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  by_cases h2 : 2 * s ≤ x
  · calc s * 2 ≤ x := by omega
      _ ≤ x + N / x := Nat.le_add_right _ _
  · push Not at h2
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h
        have : s = 0 := by omega
        omega
      · exact h
    have hd : (2 * s - x) * x ≤ s * s := by
      have e : ((2 * s - x : ℕ) : ℤ) = 2 * (s : ℤ) - x := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have : ((2 * s - x : ℕ) : ℤ) * x ≤ (s : ℤ) * s := by
        rw [e]; nlinarith [sq_nonneg ((s : ℤ) - x)]
      exact_mod_cast this
    have h3 : 2 * s - x ≤ N / x := (Nat.le_div_iff_mul_le hx0).2 (hd.trans hss)
    omega

theorem sqrt_le_nwStep (N x : ℕ) (hx : Nat.sqrt N ≤ x) : Nat.sqrt N ≤ nwStep N x :=
  le_min hx (sqrt_le_half N x hx)

theorem nwStep_sqrt (N : ℕ) : nwStep N (Nat.sqrt N) = Nat.sqrt N :=
  le_antisymm (nwStep_le _ _) (sqrt_le_nwStep _ _ le_rfl)

theorem nwStep_succ_sqrt (N : ℕ) : nwStep N (Nat.sqrt N + 1) = Nat.sqrt N := by
  set s := Nat.sqrt N with hs
  have h1 : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  have h2 : N / (s + 1) < s + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 h1
  refine le_antisymm ?_ (sqrt_le_nwStep _ _ (by omega))
  exact (min_le_right _ _).trans (by omega)

/-- A start between `⌊√N⌋` and `⌊√N⌋ + 1` reaches `⌊√N⌋` in one step. -/
theorem nwStep_eq_sqrt (N y : ℕ) (h1 : Nat.sqrt N ≤ y) (h2 : y ≤ Nat.sqrt N + 1) :
    nwStep N y = Nat.sqrt N := by
  rcases Nat.lt_or_ge y (Nat.sqrt N + 1) with h | h
  · rw [show y = Nat.sqrt N by omega, nwStep_sqrt]
  · rw [show y = Nat.sqrt N + 1 by omega, nwStep_succ_sqrt]

theorem iter_ge (N x : ℕ) (hx : Nat.sqrt N ≤ x) : ∀ j, Nat.sqrt N ≤ (nwStep N)^[j] x
  | 0 => hx
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact sqrt_le_nwStep _ _ (iter_ge N x hx j)

theorem iter_le (N x : ℕ) : ∀ j, (nwStep N)^[j] x ≤ x
  | 0 => le_rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact (nwStep_le _ _).trans (iter_le N x j)

/-- `2 · y' · y ≤ y² + N` for `y' = nwStep N y`. -/
theorem two_mul_step_le (N y : ℕ) : 2 * nwStep N y * y ≤ y * y + N := by
  have h1 : nwStep N y ≤ (y + N / y) / 2 := min_le_right _ _
  have h2 : (y + N / y) / 2 * 2 ≤ y + N / y := Nat.div_mul_le_self _ _
  have h3 : N / y * y ≤ N := Nat.div_mul_le_self _ _
  calc 2 * nwStep N y * y ≤ ((y + N / y) / 2 * 2) * y := by
        apply Nat.mul_le_mul_right; omega
    _ ≤ (y + N / y) * y := Nat.mul_le_mul_right _ h2
    _ = y * y + N / y * y := by ring
    _ ≤ y * y + N := by omega

/-- **One Newton step squares the relative error** (bound form): `y M ≤ r (M + 2)` gives
`y' M² ≤ r (M² + 2)`, with `r = √N`. -/
theorem step_real (N y : ℕ) (M : ℝ) (hM : 0 < M) (h : (y : ℝ) * M ≤ Real.sqrt N * (M + 2)) :
    (nwStep N y : ℝ) * M ^ 2 ≤ Real.sqrt N * (M ^ 2 + 2) := by
  set r := Real.sqrt (N : ℝ) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r * r = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hle : (nwStep N y : ℝ) ≤ y := by exact_mod_cast nwStep_le N y
  have h2 : 2 * nwStep N y * y ≤ y * y + N := two_mul_step_le N y
  have h2' : 2 * (nwStep N y : ℝ) * y ≤ y * y + r * r := by rw [hrr]; exact_mod_cast h2
  set y' := (nwStep N y : ℝ) with hy'def
  set Y := (y : ℝ) with hYdef
  have hM2 : 0 < M ^ 2 := by positivity
  by_cases hy' : y' ≤ r
  · nlinarith [mul_le_mul_of_nonneg_right hy' hM2.le]
  push Not at hy'
  have hY : r < Y := lt_of_lt_of_le hy' hle
  have hD : (Y - r) * M ≤ 2 * r := by
    linarith [h, show (Y - r) * M = Y * M - r * M by ring, show r * (M + 2) = r * M + 2 * r by ring]
  have hD0 : 0 ≤ (Y - r) * M := mul_nonneg (by linarith) hM.le
  have hDsq : ((Y - r) * M) ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hD0 hD 2
  have hkey : (y' - r) * (2 * Y) ≤ (Y - r) ^ 2 := by nlinarith
  have hr_pos : 0 < r := by
    by_contra hc
    push Not at hc
    have h0 : r = 0 := le_antisymm hc hr0
    rw [h0] at hD hY
    nlinarith [mul_pos hY hM]
  have h4 : (y' - r) * M ^ 2 * (2 * r) ≤ (2 * r) * (2 * r) := by
    calc (y' - r) * M ^ 2 * (2 * r) ≤ (y' - r) * M ^ 2 * (2 * Y) := by
          apply mul_le_mul_of_nonneg_left (by linarith)
          exact mul_nonneg (by linarith) hM2.le
      _ = (y' - r) * (2 * Y) * M ^ 2 := by ring
      _ ≤ (Y - r) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right hkey hM2.le
      _ = ((Y - r) * M) ^ 2 := by ring
      _ ≤ (2 * r) ^ 2 := hDsq
      _ = (2 * r) * (2 * r) := by ring
  have h5 : (y' - r) * M ^ 2 ≤ 2 * r := le_of_mul_le_mul_right h4 (by linarith)
  linarith [h5, show (y' - r) * M ^ 2 = y' * M ^ 2 - r * M ^ 2 by ring,
    show r * (M ^ 2 + 2) = r * M ^ 2 + 2 * r by ring]

/-- **The quadratic convergence**: from `x ≤ 2√N`, `y_k · 2^(2^k) ≤ √N (2^(2^k) + 2)`. -/
theorem iter_real (N x : ℕ) (hx : (x : ℝ) * 2 ≤ Real.sqrt N * 4) :
    ∀ k : ℕ, ((nwStep N)^[k] x : ℝ) * 2 ^ (2 ^ k) ≤ Real.sqrt N * (2 ^ (2 ^ k) + 2)
  | 0 => by norm_num; linarith
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have h := step_real N ((nwStep N)^[k] x) (2 ^ (2 ^ k)) (by positivity) (iter_real N x hx k)
    have e : (2 : ℝ) ^ (2 ^ (k + 1)) = ((2 : ℝ) ^ (2 ^ k)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [e]
    exact h

/-- After `⌊log₂ (size N)⌋ + 1` steps from `x ≤ 2√N` the iterate is at most `⌊√N⌋ + 1`. -/
theorem iter_le_succ_sqrt (N x : ℕ) (hx : x * x ≤ 4 * N) :
    (nwStep N)^[Nat.log 2 (Nat.size N) + 1] x ≤ Nat.sqrt N + 1 := by
  set L := Nat.log 2 (Nat.size N) with hL
  set r := Real.sqrt (N : ℝ) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r * r = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hx2 : (x : ℝ) * 2 ≤ r * 4 := by
    have hxx : (x : ℝ) * x ≤ 4 * (r * r) := by rw [hrr]; exact_mod_cast hx
    by_contra hc
    push Not at hc
    have h2r : 2 * r < x := by linarith
    nlinarith [mul_self_lt_mul_self (by linarith : (0 : ℝ) ≤ 2 * r) h2r]
  have hit := iter_real N x hx2 (L + 1)
  set y := (nwStep N)^[L + 1] x with hy
  set M : ℝ := 2 ^ (2 ^ (L + 1)) with hM
  have hMpos : 0 < M := by positivity
  -- `4 N < M²`
  have hsz : Nat.size N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hN : N < 2 ^ Nat.size N := Nat.lt_size_self N
  have hp1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
  have hp2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [pow_succ]; ring
  have h4N : 4 * N < 2 ^ (2 ^ (L + 2)) := by
    calc 4 * N < 4 * 2 ^ Nat.size N := by omega
      _ = 2 ^ (Nat.size N + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ (2 ^ (L + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM2 : M * M = (2 : ℝ) ^ (2 ^ (L + 2)) := by
    rw [hM, ← pow_add, show 2 ^ (L + 2) = 2 ^ (L + 1) + 2 ^ (L + 1) by rw [hp2]; ring]
  have h4NR : 4 * (r * r) < M * M := by
    rw [hrr, hM2]; exact_mod_cast h4N
  have h2rM : 2 * r < M := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul hc hc hMpos.le (by linarith)]
  have hyr : (y : ℝ) < r + 1 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right hc hMpos.le]
  have hrs : r < (Nat.sqrt N : ℝ) + 1 := by
    rw [hr, Real.sqrt_lt' (by positivity)]
    have : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
    have : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1) * ((Nat.sqrt N : ℝ) + 1) := by exact_mod_cast this
    nlinarith
  have hys : (y : ℝ) < ((Nat.sqrt N + 2 : ℕ) : ℝ) := by push_cast; linarith
  have : y < Nat.sqrt N + 2 := by exact_mod_cast hys
  omega

/-- **Newton's iteration count, stronger form**: from `x` with `⌊√N⌋ ≤ x` and `x ≤ 2√N` or `x ≤ 1`,
`⌊log₂ (size N)⌋ + 2` steps or more reach `⌊√N⌋`. -/
theorem newtonCount_strong : ∀ N x k : ℕ, N < (x + 1) * (x + 1) → (x * x ≤ 4 * N ∨ x ≤ 1) →
    Nat.log 2 (Nat.size N) + 2 ≤ k → (nwStep N)^[k] x = Nat.sqrt N := by
  intro N x k h1 h2 hk
  have hsx : Nat.sqrt N ≤ x := Nat.lt_succ_iff.1 (Nat.sqrt_lt.2 h1)
  suffices H : ∃ j, j + 1 ≤ k ∧ (nwStep N)^[j] x ≤ Nat.sqrt N + 1 by
    obtain ⟨j, hj, hle⟩ := H
    have hge := iter_ge N x hsx j
    rw [show k = (k - (j + 1)) + 1 + j by omega, Function.iterate_add_apply,
      Function.iterate_succ_apply, nwStep_eq_sqrt N _ hge hle]
    exact Function.iterate_fixed (nwStep_sqrt N) _
  rcases h2 with h2 | h2
  · exact ⟨Nat.log 2 (Nat.size N) + 1, by omega, iter_le_succ_sqrt N x h2⟩
  · exact ⟨0, by omega, by simp only [Function.iterate_zero, id_eq]; omega⟩

/--  **`NewtonCount`**. -/
theorem newtonCount : NewtonCount := fun N x k h1 h2 hk =>
  newtonCount_strong N x k h1 (Or.inl h2) (by omega)

/-- **Newton from `2^⌈size N / 2⌉`, stronger form**: `⌊log₂ (size N)⌋ + 2` steps or more. -/
theorem newtonStart_strong : ∀ N k : ℕ, Nat.log 2 (Nat.size N) + 2 ≤ k →
    (nwStep N)^[k] (nwStart N) = Nat.sqrt N := by
  intro N k hk
  set e := (Nat.size N + 1) / 2 with he
  have hx : nwStart N = 2 ^ e := rfl
  have hxx : nwStart N * nwStart N = 2 ^ (e + e) := by rw [hx, pow_add]
  have hN : N < 2 ^ Nat.size N := Nat.lt_size_self N
  apply newtonCount_strong N (nwStart N) k _ _ hk
  · have h1 : 2 ^ Nat.size N ≤ 2 ^ (e + e) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  · rcases Nat.eq_zero_or_pos N with h0 | h0
    · right
      subst h0
      simp [hx, he]
    · left
      have hs0 : 0 < Nat.size N := Nat.size_pos.2 h0
      have h1 : 2 ^ (Nat.size N - 1) ≤ N := Nat.lt_size.1 (by omega)
      rw [hxx]
      calc 2 ^ (e + e) ≤ 2 ^ (Nat.size N - 1 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 * 2 ^ (Nat.size N - 1) := by rw [pow_add]; ring
        _ ≤ 4 * N := by omega

/--  **`NewtonStart`**. -/
theorem newtonStart : NewtonStart := fun N k hk => newtonStart_strong N k (by omega)

end W1x

end IBC

end LinearQuerySynthesis

