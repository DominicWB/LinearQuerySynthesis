/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.RowSelection

/-!
# The dimension schedule (Appendix B, after Lemma B.1; Appendix E.6)

* `rowSelection_quarter`: for `d ≥ 256` and `s = ⌊d/128⌋` the selected block has norm below
  `1/4` (Appendix B: "The lemma gives norm at most `1/4` in exact arithmetic").
* `schedule_step`: `256 (d - ⌊d/128⌋) ≤ 255 d` for `d ≥ 256` ("Since `s ≥ d/256`").
* `schedule_reaches`: starting from `N = 2^n`, the schedule `d ↦ d - ⌊d/128⌋` reaches a dimension
  below `256` within `180 n` stages ("a fixed dimension schedule reaches `d < 256` in
  `J = O(n+1)` stages").
* `cube_step`: `d² s ≤ d³ - (d - s)³` (Appendix E.6), and `sum_cube_steps`: the stage costs
  telescope to at most `N³`.
* `perturbed_margins`: the numerical margins of the perturbed row selection (Appendix E.6, "Choosing a row with a robust comparison").
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

/-- Appendix B: for `d ≥ 256` and `s = ⌊d/128⌋`, Lemma B.1 selects `s` rows with
`‖Y_𝓘‖ < 1/4`. -/
theorem rowSelection_quarter {ρ σ : Type*} [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]
    (Y : Matrix ρ σ ℂ) (hY : ‖Y‖ ≤ 1) (hd : 256 ≤ Fintype.card ρ)
    (hs : Fintype.card σ = Fintype.card ρ / 128) :
    ∃ I : Finset ρ, I.card = Fintype.card σ ∧ ‖restrictRows Y I‖ < 1 / 4 := by
  have hs1 : 1 ≤ Fintype.card σ := by rw [hs]; omega
  have hsd : 2 * Fintype.card σ ≤ Fintype.card ρ := by rw [hs]; omega
  obtain ⟨I, hIc, hI⟩ := lemma_2_1 Y hY hs1 hsd
  refine ⟨I, hIc, ?_⟩
  have hd' : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast (by omega : 0 < Fintype.card ρ)
  have h128 : (128 : ℝ) * Fintype.card σ ≤ Fintype.card ρ := by
    rw [hs]; exact_mod_cast Nat.mul_div_le (Fintype.card ρ) 128
  have h16 : 8 * (Fintype.card σ : ℝ) / Fintype.card ρ ≤ 1 / 16 := by
    rw [div_le_iff₀ hd']; linarith
  have hsq : ‖restrictRows Y I‖ ^ 2 < (1 / 4) ^ 2 := by nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 hsq

/-- One step of the schedule: `256 (d - ⌊d/128⌋) ≤ 255 d` for `d ≥ 256`. -/
theorem schedule_step {d : ℕ} (hd : 256 ≤ d) : 256 * (d - d / 128) ≤ 255 * d := by
  have h1 : d / 128 * 128 + d % 128 = d := Nat.div_add_mod' d 128
  have h2 : d % 128 < 128 := Nat.mod_lt _ (by norm_num)
  omega

/-- The schedule `d ↦ d - ⌊d/128⌋` above the cutoff `256`, and the identity below it. -/
def scheduleNext (d : ℕ) : ℕ := if 256 ≤ d then d - d / 128 else d

theorem schedule_iterate (N t : ℕ) :
    scheduleNext^[t] N < 256 ∨ 256 ^ t * scheduleNext^[t] N ≤ 255 ^ t * N := by
  induction t with
  | zero => right; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set d := scheduleNext^[t] N
    by_cases hd : 256 ≤ d
    · rcases ih with h | h
      · omega
      · right
        rw [scheduleNext, ite_eq_left hd, pow_succ, pow_succ]
        have := schedule_step hd
        calc 256 ^ t * 256 * (d - d / 128) = 256 ^ t * (256 * (d - d / 128)) := by ring
          _ ≤ 256 ^ t * (255 * d) := Nat.mul_le_mul_left _ this
          _ = 255 * (256 ^ t * d) := by ring
          _ ≤ 255 * (255 ^ t * N) := Nat.mul_le_mul_left _ h
          _ = 255 ^ t * 255 * N := by ring
    · left; rw [scheduleNext, ite_eq_right hd]; omega

/-- **The number of stages** (Appendix B: "a fixed dimension schedule reaches `d < 256` in
`J = O(n+1)` stages"): from `N = 2^n`, at most `180 n` stages. -/
theorem schedule_reaches (n : ℕ) : scheduleNext^[180 * n] (2 ^ n) < 256 := by
  rcases schedule_iterate (2 ^ n) (180 * n) with h | h
  · exact h
  · -- `256^{180n} d ≤ 255^{180n} 2^n < 256^{180n}`, so `d = 0`
    have key : 255 ^ (180 * n) * 2 ^ n ≤ 256 ^ (180 * n) := by
      have hb : 255 ^ 180 * 2 ≤ 256 ^ 180 := by norm_num
      calc 255 ^ (180 * n) * 2 ^ n = (255 ^ 180 * 2) ^ n := by rw [pow_mul, mul_pow]
        _ ≤ (256 ^ 180) ^ n := Nat.pow_le_pow_left hb n
        _ = 256 ^ (180 * n) := by rw [pow_mul]
    have hpos : 0 < 256 ^ (180 * n) := by positivity
    by_contra hge
    push Not at hge
    have : 256 ^ (180 * n) * 256 ≤ 256 ^ (180 * n) * scheduleNext^[180 * n] (2 ^ n) :=
      Nat.mul_le_mul_left _ hge
    have h255 : 255 ^ (180 * n) * 2 ^ n < 256 ^ (180 * n) * 256 := by
      calc 255 ^ (180 * n) * 2 ^ n ≤ 256 ^ (180 * n) := key
        _ < 256 ^ (180 * n) * 256 := by omega
    omega

/-- Appendix E.6: "A `d`-dimensional stage costs `O(d²s)`, and `d²s ≤ d³ - (d-s)³`". -/
theorem cube_step {d s : ℝ} (hs0 : 0 ≤ s) (hsd : s ≤ d) : d ^ 2 * s ≤ d ^ 3 - (d - s) ^ 3 := by
  have h : d ^ 3 - (d - s) ^ 3 - d ^ 2 * s = s * (2 * d - s) * (d - s) := by ring
  have : 0 ≤ s * (2 * d - s) * (d - s) := by
    apply mul_nonneg (mul_nonneg hs0 (by linarith)) (by linarith)
  linarith

/-- The stage costs telescope: for dimensions `d₀ ≥ d₁ ≥ ⋯ ≥ d_J ≥ 0` with `s_j = d_j - d_{j+1}`,
`∑ d_j² s_j ≤ d₀³` (Appendix E.6: "Given its bases, the matrix arithmetic … is cubic in `N`"). -/
theorem sum_cube_steps (J : ℕ) (d : ℕ → ℝ) (hmono : ∀ j < J, d (j + 1) ≤ d j)
    (hnonneg : ∀ j ≤ J, 0 ≤ d j) :
    ∑ j ∈ Finset.range J, d j ^ 2 * (d j - d (j + 1)) ≤ d 0 ^ 3 := by
  have hstep : ∀ j ∈ Finset.range J, d j ^ 2 * (d j - d (j + 1)) ≤ d j ^ 3 - d (j + 1) ^ 3 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have := cube_step (d := d j) (s := d j - d (j + 1)) (by linarith [hmono j hj'])
      (by linarith [hnonneg (j + 1) (by omega)])
    simpa using this
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_range_sub' (fun j => d j ^ 3) J]
  have := hnonneg J le_rfl
  nlinarith [pow_nonneg this 3]

/-- The margins of the perturbed row selection (Appendix E.6, "Choosing a row with a robust comparison"): with `e* = 1/16`,
`(1 + e*)/4 + e* < 1/2`; a reported score below `3/4` with error `1/16` has exact score below one;
and an exact score below `0.51` is reported below `3/4`. -/
theorem perturbed_margins :
    (1 + 1 / 16 : ℝ) / 4 + 1 / 16 < 1 / 2 ∧ (3 / 4 + 1 / 16 : ℝ) < 1 ∧ (0.51 + 1 / 16 : ℝ) < 3 / 4 := by
  norm_num

/-- The smallest unused score in Appendix E.6 is at most `(d/2)/(d - s + 1) < 0.51` on the schedule
`s = ⌊d/128⌋`, `d ≥ 256`. -/
theorem smallest_score_bound {d : ℕ} (hd : 256 ≤ d) :
    ((d : ℝ) / 2) / (d - d / 128 + 1 : ℕ) < 0.51 := by
  have _ := hd  -- not needed by this proof; kept in the statement
  have h1 : d / 128 * 128 ≤ d := Nat.div_mul_le_self d 128
  have hpos : (0 : ℝ) < (d - d / 128 + 1 : ℕ) := by positivity
  rw [div_lt_iff₀ hpos]
  have h2 : ((d - d / 128 + 1 : ℕ) : ℝ) = d - (d / 128 : ℕ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; simp
  rw [h2]
  have h3 : ((d / 128 : ℕ) : ℝ) * 128 ≤ d := by exact_mod_cast h1
  nlinarith

end LinearQuerySynthesis
