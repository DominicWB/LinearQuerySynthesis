/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.IntervalPrep
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Integer intervals and binary phases for a unit vector (Corollary D.2)

For a unit vector `v` on a finite label set, cut `[0, Q)` at the rounded cumulative masses
`l_i = ⌊Q c_i⌋` (in a fixed enumeration of the labels) and round each phase to a multiple of
`2π/B`. The resulting interval lengths `d_x` sum to `Q` (`sum_intervalLen`), and the prepared
vector `e^{2πi k_x/B} √(d_x/Q)` is within `π/B + √(2D₀/Q)` of `v` in Euclidean norm
(`discretize_error`), hence within `δ` once `Q ≥ 8D₀/δ²` and `B ≥ 2π/δ`
(`discretize_error_le`). Zero amplitudes give empty intervals. There is no assumption on the
phases of `v`.
-/

open scoped BigOperators

namespace LinearQuerySynthesis

variable {X : Type*} [Fintype X] [DecidableEq X]

section Intervals

/-- The cumulative mass of the first `i` labels in the enumeration `Fintype.equivFin`. -/
noncomputable def cumMass (v : X → ℂ) (i : ℕ) : ℝ :=
  ∑ j : Fin (Fintype.card X), if (j : ℕ) < i then ‖v ((Fintype.equivFin X).symm j)‖ ^ 2 else 0

/-- The rounded endpoints `l_i = ⌊Q c_i⌋`. -/
noncomputable def endPt (v : X → ℂ) (Q : ℕ) (i : ℕ) : ℕ := ⌊(Q : ℝ) * cumMass v i⌋₊

/-- The interval length of the label `x`. -/
noncomputable def intervalLen (v : X → ℂ) (Q : ℕ) (x : X) : ℕ :=
  endPt v Q ((Fintype.equivFin X x : ℕ) + 1) - endPt v Q (Fintype.equivFin X x)

theorem cumMass_nonneg (v : X → ℂ) (i : ℕ) : 0 ≤ cumMass v i :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

theorem cumMass_mono (v : X → ℂ) : Monotone (cumMass v) := by
  intro i i' h
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h1 : (j : ℕ) < i
  · rw [ite_eq_left h1, ite_eq_left (lt_of_lt_of_le h1 h)]
  · rw [ite_eq_right h1]; split_ifs <;> positivity

theorem cumMass_zero (v : X → ℂ) : cumMass v 0 = 0 := by simp [cumMass]

theorem cumMass_card (v : X → ℂ) : cumMass v (Fintype.card X) = ∑ x, ‖v x‖ ^ 2 := by
  rw [cumMass]
  simp only [Fin.is_lt, ite_true]
  exact Equiv.sum_comp (Fintype.equivFin X).symm (fun x => ‖v x‖ ^ 2)

theorem cumMass_succ (v : X → ℂ) (j : Fin (Fintype.card X)) :
    cumMass v (j + 1) = cumMass v j + ‖v ((Fintype.equivFin X).symm j)‖ ^ 2 := by
  rw [cumMass, cumMass, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), ite_eq_left (Nat.lt_succ_self _),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j), ite_eq_right (lt_irrefl _), add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : (i : ℕ) ≠ j := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
  by_cases h : (i : ℕ) < j
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem endPt_mono (v : X → ℂ) (Q : ℕ) : Monotone (endPt v Q) := fun _ _ h =>
  Nat.floor_le_floor (mul_le_mul_of_nonneg_left (cumMass_mono v h) (Nat.cast_nonneg Q))

theorem endPt_zero (v : X → ℂ) (Q : ℕ) : endPt v Q 0 = 0 := by simp [endPt, cumMass_zero]

theorem endPt_card {v : X → ℂ} (hv : ∑ x, ‖v x‖ ^ 2 = 1) (Q : ℕ) :
    endPt v Q (Fintype.card X) = Q := by
  rw [endPt, cumMass_card, hv, mul_one, Nat.floor_natCast]

/-- The interval lengths sum to `Q`. -/
theorem sum_intervalLen {v : X → ℂ} (hv : ∑ x, ‖v x‖ ^ 2 = 1) (Q : ℕ) :
    ∑ x, intervalLen v Q x = Q := by
  have h := Finset.sum_range_tsub (f := endPt v Q) (endPt_mono v Q) (Fintype.card X)
  rw [endPt_zero, tsub_zero, endPt_card hv] at h
  rw [← Fin.sum_univ_eq_sum_range (fun i => endPt v Q (i + 1) - endPt v Q i)] at h
  exact (Equiv.sum_comp (Fintype.equivFin X) (fun j : Fin _ => endPt v Q (j + 1) - endPt v Q j)).trans h

theorem endPt_err (v : X → ℂ) {Q : ℕ} (hQ : 0 < Q) (i : ℕ) :
    |(endPt v Q i : ℝ) / Q - cumMass v i| ≤ 1 / Q := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h0 : 0 ≤ (Q : ℝ) * cumMass v i := mul_nonneg hQ'.le (cumMass_nonneg v i)
  have h1 : (endPt v Q i : ℝ) ≤ Q * cumMass v i := Nat.floor_le h0
  have h2 : (Q : ℝ) * cumMass v i < endPt v Q i + 1 := Nat.lt_floor_add_one _
  have e : (endPt v Q i : ℝ) / Q - cumMass v i = ((endPt v Q i : ℝ) - Q * cumMass v i) / Q := by
    field_simp
  rw [e, abs_div, abs_of_pos hQ', div_le_div_iff_of_pos_right hQ', abs_le]
  constructor <;> linarith

/-- The total variation of the rounded probabilities is at most `2D₀/Q`. -/
theorem intervalLen_l1 {v : X → ℂ} {Q : ℕ} (hQ : 0 < Q) :
    ∑ x, |(intervalLen v Q x : ℝ) / Q - ‖v x‖ ^ 2| ≤ 2 * Fintype.card X / Q := by
  have hterm : ∀ x, |(intervalLen v Q x : ℝ) / Q - ‖v x‖ ^ 2| ≤ 2 / Q := by
    intro x
    set j := Fintype.equivFin X x
    have hx : x = (Fintype.equivFin X).symm j := by simp [j]
    have hmono := endPt_mono v Q (Nat.le_succ (j : ℕ))
    have hcast : ((intervalLen v Q x : ℕ) : ℝ) = (endPt v Q (j + 1) : ℝ) - endPt v Q j := by
      rw [intervalLen, Nat.cast_sub hmono]
    have hp : ‖v x‖ ^ 2 = cumMass v (j + 1) - cumMass v j := by
      rw [cumMass_succ, hx]; ring
    rw [hcast, hp, sub_div]
    have e1 := endPt_err v hQ (j + 1)
    have e2 := endPt_err v hQ j
    calc |(endPt v Q (j + 1) : ℝ) / Q - endPt v Q j / Q - (cumMass v (j + 1) - cumMass v j)|
        = |((endPt v Q (j + 1) : ℝ) / Q - cumMass v (j + 1)) -
            ((endPt v Q j : ℝ) / Q - cumMass v j)| := by ring_nf
      _ ≤ |(endPt v Q (j + 1) : ℝ) / Q - cumMass v (j + 1)| +
            |(endPt v Q j : ℝ) / Q - cumMass v j| := abs_sub _ _
      _ ≤ 1 / Q + 1 / Q := add_le_add e1 e2
      _ = 2 / Q := by ring
  refine (Finset.sum_le_sum fun x _ => hterm x).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring_nf; rfl

/-- A zero amplitude gives an empty interval. -/
theorem intervalLen_eq_zero {v : X → ℂ} {x : X} (hx : v x = 0) (Q : ℕ) : intervalLen v Q x = 0 := by
  have hp : cumMass v ((Fintype.equivFin X x : ℕ) + 1) = cumMass v (Fintype.equivFin X x) := by
    rw [cumMass_succ]; simp [hx]
  simp [intervalLen, endPt, hp]

end Intervals

section Phases

/-- The phase of `v x` rounded to a multiple of `2π/B`, as a residue `k_x mod B`. -/
noncomputable def phaseRound (B : ℕ) (z : ℂ) : ℤ := round (Complex.arg z * B / (2 * Real.pi))

/-- The binary phase `e^{2πik/B}`. -/
noncomputable def binPhase (B : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / B)

theorem norm_binPhase (B : ℕ) (k : ℤ) : ‖binPhase B k‖ = 1 := by
  rw [binPhase]
  have : 2 * Real.pi * Complex.I * (k : ℂ) / B = ((2 * Real.pi * k / B : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- `binPhase` only depends on `k mod B`. -/
theorem binPhase_emod {B : ℕ} (hB : 0 < B) (k : ℤ) : binPhase B (k % B) = binPhase B k := by
  rw [binPhase, binPhase]
  have hk : (k : ℂ) = ((k % B : ℤ) : ℂ) + B * ((k / B : ℤ) : ℂ) := by
    have := Int.emod_add_mul_ediv k B
    exact_mod_cast this.symm
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [hk, mul_add, add_div, Complex.exp_add]
  have : 2 * Real.pi * Complex.I * (B * ((k / B : ℤ) : ℂ)) / B = ((k / B : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp
  rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ≤ |a - b| := by
  have h : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; push_cast; ring_nf
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (by rw [Real.norm_eq_abs])

/-- The rounded phase is within `π/B` of the true phase. -/
theorem binPhase_err {B : ℕ} (hB : 0 < B) (z : ℂ) :
    ‖binPhase B (phaseRound B z) - Complex.exp (Complex.arg z * Complex.I)‖ ≤ Real.pi / B := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hpi := Real.pi_pos
  set m := phaseRound B z
  have e : binPhase B m = Complex.exp (((2 * Real.pi * m / B : ℝ) : ℂ) * Complex.I) := by
    rw [binPhase]; congr 1; push_cast; ring
  rw [e]
  refine (norm_exp_sub_exp_le _ _).trans ?_
  have hr : |(m : ℝ) - Complex.arg z * B / (2 * Real.pi)| ≤ 1 / 2 := by
    have := abs_sub_round (Complex.arg z * B / (2 * Real.pi))
    rw [abs_sub_comm]; exact this
  have : 2 * Real.pi * m / B - Complex.arg z = (2 * Real.pi / B) * ((m : ℝ) - Complex.arg z * B / (2 * Real.pi)) := by
    field_simp
  rw [this, abs_mul, abs_of_pos (by positivity)]
  calc 2 * Real.pi / B * |(m : ℝ) - Complex.arg z * B / (2 * Real.pi)| ≤ 2 * Real.pi / B * (1 / 2) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
    _ = Real.pi / B := by ring

end Phases

section Error

/-- The discretised amplitude `e^{2πi k_x/B} √(d_x/Q)`. -/
noncomputable def discAmp (v : X → ℂ) (Q B : ℕ) (x : X) : ℂ :=
  binPhase B (phaseRound B (v x)) * ((Real.sqrt ((intervalLen v Q x : ℝ) / Q) : ℝ) : ℂ)

theorem sum_sq_add_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ s, (a i + b i) ^ 2 ≤ (Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2 := by
  -- these hypotheses are not needed by this proof; they are kept in the statement
  have _ := ha
  have _ := hb
  have hA : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
    rw [← Real.sqrt_mul hA]
    apply Real.le_sqrt_of_sq_le
    exact Finset.sum_mul_sq_le_sq_mul_sq s a b
  have e : ∑ i ∈ s, (a i + b i) ^ 2 = ∑ i ∈ s, a i ^ 2 + ∑ i ∈ s, b i ^ 2 + 2 * ∑ i ∈ s, a i * b i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [e, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  nlinarith

/-- **Corollary D.2, the grid error**: the discretised vector is within `π/B + √(2D₀/Q)` of `v`. -/
theorem discretize_error {v : X → ℂ} (hv : ∑ x, ‖v x‖ ^ 2 = 1) {Q B : ℕ} (hQ : 0 < Q)
    (hB : 0 < B) :
    ∑ x, ‖discAmp v Q B x - v x‖ ^ 2 ≤ (Real.pi / B + Real.sqrt (2 * Fintype.card X / Q)) ^ 2 := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  set s : X → ℝ := fun x => Real.sqrt ((intervalLen v Q x : ℝ) / Q)
  set a : X → ℝ := fun x => Real.pi / B * s x
  set b : X → ℝ := fun x => |s x - ‖v x‖|
  have hpt : ∀ x, ‖discAmp v Q B x - v x‖ ≤ a x + b x := by
    intro x
    have hv' : v x = ((‖v x‖ : ℝ) : ℂ) * Complex.exp (Complex.arg (v x) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (v x)).symm
    have e : discAmp v Q B x - v x =
        (binPhase B (phaseRound B (v x)) - Complex.exp (Complex.arg (v x) * Complex.I)) * (s x : ℂ) +
          Complex.exp (Complex.arg (v x) * Complex.I) * (((s x - ‖v x‖ : ℝ)) : ℂ) := by
      rw [discAmp]
      have hs : ((Real.sqrt ((intervalLen v Q x : ℝ) / Q) : ℝ) : ℂ) = (s x : ℂ) := rfl
      rw [hs]
      conv_lhs => arg 2; rw [hv']
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (binPhase_err hB _) (Real.sqrt_nonneg _)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsq : ∀ x, ‖discAmp v Q B x - v x‖ ^ 2 ≤ (a x + b x) ^ 2 := fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2
  have hA : ∑ x, a x ^ 2 = (Real.pi / B) ^ 2 := by
    have : ∑ x, s x ^ 2 = 1 := by
      simp only [s]
      rw [Finset.sum_congr rfl fun x _ => Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hQ'.le),
        ← Finset.sum_div]
      rw [← Nat.cast_sum, sum_intervalLen hv, div_self hQ'.ne']
    simp only [a, mul_pow, ← Finset.mul_sum, this, mul_one]
  have hBsum : ∑ x, b x ^ 2 ≤ 2 * Fintype.card X / Q := by
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (intervalLen_l1 (v := v) hQ)
    simp only [b, sq_abs]
    have := sqrt_sub_sq_le (div_nonneg (Nat.cast_nonneg (intervalLen v Q x)) hQ'.le)
      (sq_nonneg ‖v x‖)
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  calc ∑ x, ‖discAmp v Q B x - v x‖ ^ 2 ≤ ∑ x, (a x + b x) ^ 2 := Finset.sum_le_sum fun x _ => hsq x
    _ ≤ (Real.sqrt (∑ x, a x ^ 2) + Real.sqrt (∑ x, b x ^ 2)) ^ 2 :=
        sum_sq_add_le _ a b (fun x => by positivity) (fun x => abs_nonneg _)
    _ ≤ (Real.pi / B + Real.sqrt (2 * Fintype.card X / Q)) ^ 2 := by
        rw [hA, Real.sqrt_sq (by positivity)]
        have h1 : Real.sqrt (∑ x, b x ^ 2) ≤ Real.sqrt (2 * Fintype.card X / Q) :=
          Real.sqrt_le_sqrt hBsum
        have h2 : 0 ≤ Real.sqrt (∑ x, b x ^ 2) := Real.sqrt_nonneg _
        have h3 : (0 : ℝ) ≤ Real.pi / B := by positivity
        nlinarith

/-- **The grid error at a prescribed tolerance**: with `Q ≥ 8D₀/δ²` and `B ≥ 2π/δ` the discretised
vector is within `δ` of `v`. -/
theorem discretize_error_le {v : X → ℂ} (hv : ∑ x, ‖v x‖ ^ 2 = 1) {Q B : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hQ : 8 * Fintype.card X / δ ^ 2 ≤ Q) (hB : 2 * Real.pi / δ ≤ B) :
    ∑ x, ‖discAmp v Q B x - v x‖ ^ 2 ≤ δ ^ 2 := by
  have hQ0 : (0 : ℝ) < Q := by
    refine lt_of_lt_of_le ?_ hQ
    have : (0 : ℝ) < Fintype.card X := by
      have : Nonempty X := by
        by_contra h; rw [not_nonempty_iff] at h; simp at hv
      exact_mod_cast Fintype.card_pos
    positivity
  have hB0 : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  have h := discretize_error hv (Q := Q) (B := B) (by exact_mod_cast hQ0) (by exact_mod_cast hB0)
  refine h.trans ?_
  have h1 : Real.pi / B ≤ δ / 2 := by
    rw [div_le_iff₀ hB0]; rw [div_le_iff₀ hδ] at hB; nlinarith
  have h2 : Real.sqrt (2 * Fintype.card X / Q) ≤ δ / 2 := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hQ0]
    rw [div_le_iff₀ (by positivity)] at hQ
    nlinarith
  have h3 : 0 ≤ Real.pi / B + Real.sqrt (2 * Fintype.card X / Q) := by positivity
  nlinarith

end Error

end LinearQuerySynthesis
