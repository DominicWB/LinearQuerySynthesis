/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinaryGrid
import LinearQuerySynthesis.Feedback
import LinearQuerySynthesis.Exec.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Counting and precision lemmas of the cubic compiler (Appendix H.5)

* Decoder work. At multiplicity bit `j` the Hankel system has `t_j = min(s, ⌊L/2^j⌋)` rows.
  `sum_decRank_lt`: `∑_{j ≤ L} t_j < 2L`, so the decoder makes `O(L)` field inversions;
  `sum_decRank_cube_le`: `∑_j t_j³ ≤ 2 s² L`, the field operations of the unrolled eliminations;
  `sum_subtract_lt`: the subtractions of lower multiplicity bits use `∑_j (j+1)⌊L/2^j⌋ < 6L`
  register digits.
* The table of roots of unity. `table_error`: if the primitive root and every complex product are
  computed to error `u`, the `k`-th entry obtained by successive multiplication has error at most
  `2((1+u)^k - 1)`; `table_error_le` bounds this by `4ku` when `ku ≤ 1/2`.
* The half-angle recursion `c' = √((1+c)/2)`, `s' = s/(2c')` from the angle `π/2`.
  `halfStep`: one rounded step from `θ ∈ [0, π/2]` turns errors `ε` into at most `ε + h` and
  `3ε + 3h`; `halfAngle_error`: after `k` rounded steps the errors are at most `2·3^k h`, so
  `O(log M_*)` guard bits absorb the amplification over the `log M_*` stages.
* The normal equations of the feedback solve. `normalEq_bounds`: if `‖D'Z̃‖ ≤ 5/8`, then
  `G = I - D'Z̃` has `(3/8)² I ⪯ G†G ⪯ (13/8)² I`, so its singular values lie in `[3/8, 13/8]`, and
  the condition number of `G†G` is at most `(13/3)² < 19` (`normalEq_cond_lt`).
-/

open Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Refined

namespace Numerics

/-! ### Decoder work -/

/-- The number of rows of the Hankel system at multiplicity bit `j`. -/
def decRank (s L j : ℕ) : ℕ := min s (L / 2 ^ j)

theorem sum_floor_lt {L : ℕ} (hL : 1 ≤ L) : ∑ j ∈ range (L + 1), L / 2 ^ j < 2 * L := by
  rw [← sum_eu_eq]
  exact sum_eu_lt hL

/-- **`O(L)` inversions**: `∑_{j ≤ L} t_j < 2L`. -/
theorem sum_decRank_lt (s : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    ∑ j ∈ range (L + 1), decRank s L j < 2 * L :=
  lt_of_le_of_lt (Finset.sum_le_sum fun _ _ => min_le_right _ _) (sum_floor_lt hL)

/-- **The eliminations**: `∑_{j ≤ L} t_j³ ≤ 2 s² L`. -/
theorem sum_decRank_cube_le (s L : ℕ) :
    ∑ j ∈ range (L + 1), decRank s L j ^ 3 ≤ 2 * s ^ 2 * L := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    simp [decRank]
  calc ∑ j ∈ range (L + 1), decRank s L j ^ 3 ≤ ∑ j ∈ range (L + 1), s ^ 2 * decRank s L j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h := min_le_left s (L / 2 ^ j)
        unfold decRank
        calc min s (L / 2 ^ j) ^ 3 = min s (L / 2 ^ j) ^ 2 * min s (L / 2 ^ j) := by ring
          _ ≤ s ^ 2 * min s (L / 2 ^ j) := by gcongr
    _ = s ^ 2 * ∑ j ∈ range (L + 1), decRank s L j := by rw [Finset.mul_sum]
    _ ≤ s ^ 2 * (2 * L) := Nat.mul_le_mul_left _ (sum_decRank_lt s hL).le
    _ = 2 * s ^ 2 * L := by ring

/-- **The subtractions of lower bits**: `∑_{j ≤ L} (j + 1)⌊L/2^j⌋ < 6L`. -/
theorem sum_subtract_lt {L : ℕ} (hL : 1 ≤ L) :
    ∑ j ∈ range (L + 1), (j + 1) * (L / 2 ^ j) < 6 * L := by
  calc ∑ j ∈ range (L + 1), (j + 1) * (L / 2 ^ j)
      ≤ ∑ j ∈ range (L + 1), (2 * j + 1) * (L / 2 ^ j) :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by omega)
    _ = ∑ u ∈ Icc 1 L, eu L u ^ 2 := (sum_eu_sq_eq L).symm
    _ < 6 * L := sum_eu_sq_lt hL

/-! ### The table of roots of unity -/

/-- **One-step recurrence of the table error.** If `‖ẑ - z‖ ≤ u` for a unit `z`, the table starts at
`1` and each product `w_{k+1}` is within `u` of `w_k ẑ`, then `‖w_k - z^k‖ ≤ 2((1+u)^k - 1)`. -/
theorem table_error {z zh : ℂ} (hz : ‖z‖ = 1) {u : ℝ} (hu : 0 ≤ u) (hzh : ‖zh - z‖ ≤ u)
    (w : ℕ → ℂ) (hw0 : w 0 = 1) (hw : ∀ k, ‖w (k + 1) - w k * zh‖ ≤ u) :
    ∀ k, ‖w k - z ^ k‖ ≤ 2 * ((1 + u) ^ k - 1) := by
  intro k
  induction k with
  | zero => simp [hw0]
  | succ k ih =>
    have hzhn : ‖zh‖ ≤ 1 + u := by
      calc ‖zh‖ = ‖(zh - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖zh - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ u + 1 := by rw [hz]; gcongr
        _ = 1 + u := by ring
    have hzk : ‖z ^ k‖ = 1 := by rw [norm_pow, hz, one_pow]
    have e : w (k + 1) - z ^ (k + 1) =
        (w (k + 1) - w k * zh) + (w k - z ^ k) * zh + z ^ k * (zh - z) := by ring
    rw [e]
    have hpow : 1 ≤ (1 + u) ^ k := one_le_pow₀ (by linarith)
    calc ‖(w (k + 1) - w k * zh) + (w k - z ^ k) * zh + z ^ k * (zh - z)‖
        ≤ ‖w (k + 1) - w k * zh‖ + ‖w k - z ^ k‖ * ‖zh‖ + ‖z ^ k‖ * ‖zh - z‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add le_rfl (norm_mul_le _ _))) (norm_mul_le _ _))
      _ ≤ u + 2 * ((1 + u) ^ k - 1) * (1 + u) + 1 * u := by
          rw [hzk]
          gcongr
          exact hw k
      _ = 2 * ((1 + u) ^ (k + 1) - 1) := by ring

/-- `(1 - ku)(1 + u)^k ≤ 1`. -/
theorem one_sub_mul_mul_pow_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : (1 - k * u) * (1 + u) ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 ≤ (1 + u) ^ k := by positivity
    calc (1 - ((k + 1 : ℕ) : ℝ) * u) * (1 + u) ^ (k + 1)
        = (1 - k * u) * (1 + u) ^ k - (k * u ^ 2 + u ^ 2) * (1 + u) ^ k := by
          push_cast; ring
      _ ≤ (1 - k * u) * (1 + u) ^ k := by
          have : 0 ≤ (k * u ^ 2 + u ^ 2) * (1 + u) ^ k := by positivity
          linarith
      _ ≤ 1 := ih

/-- **The table error is `O(ku)`**: `2((1+u)^k - 1) ≤ 4ku` when `ku ≤ 1/2`. -/
theorem table_error_le {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hku : k * u ≤ 1 / 2) :
    2 * ((1 + u) ^ k - 1) ≤ 4 * (k * u) := by
  have h1 := one_sub_mul_mul_pow_le hu k
  have hpos : 0 < 1 - k * u := by linarith
  have h2 : (1 + u) ^ k ≤ 1 / (1 - k * u) := by
    rw [le_div_iff₀ hpos]; linarith
  have h3 : 1 / (1 - k * u) ≤ 1 + 2 * (k * u) := by
    rw [div_le_iff₀ hpos]
    have hk0 : 0 ≤ k * u := by positivity
    nlinarith
  linarith

/-! ### The half-angle recursion -/

/-- The cosine of a half angle in `[0, π/4]` is at least `1/√2 > 7/10`. -/
theorem cos_half_ge {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) :
    7 / 10 ≤ Real.cos (θ / 2) := by
  have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (θ / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  rw [Real.cos_pi_div_four] at h1
  have h2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- **One rounded half-angle step.** Let `θ ∈ [0, π/2]` and let `ĉ`, `ŝ` approximate `cos θ`,
`sin θ` within `ε`. If `ĉ'` is within `h` of `√((1+ĉ)/2)` and `ŝ'` within `h` of `ŝ/(2ĉ')`, and
`ε + h ≤ 1/5`, then `ĉ'`, `ŝ'` approximate `cos(θ/2)`, `sin(θ/2)` within `ε + h` and `3ε + 3h`. -/
theorem halfStep {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) {c s c' s' ε h : ℝ}
    (hε : 0 ≤ ε) (hh : 0 ≤ h) (hεh : ε + h ≤ 1 / 5)
    (hc : |c - Real.cos θ| ≤ ε) (hs : |s - Real.sin θ| ≤ ε)
    (hc' : |c' - Real.sqrt ((1 + c) / 2)| ≤ h) (hs' : |s' - s / (2 * c')| ≤ h) :
    |c' - Real.cos (θ / 2)| ≤ ε + h ∧ |s' - Real.sin (θ / 2)| ≤ 3 * ε + 3 * h := by
  have hcosθ : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ⟩
  have hC : Real.cos (θ / 2) = Real.sqrt ((1 + Real.cos θ) / 2) :=
    Real.cos_half (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hC7 := cos_half_ge hθ0 hθ
  set C := Real.cos (θ / 2) with hCdef
  set S := Real.sin (θ / 2) with hSdef
  have hsin : Real.sin θ = 2 * S * C := by
    rw [hSdef, hCdef, ← Real.sin_two_mul]; ring_nf
  -- the cosine
  have hsq : |Real.sqrt ((1 + c) / 2) - C| ≤ ε := by
    rw [hC]
    have ha : 1 / 2 ≤ (1 + Real.cos θ) / 2 := by linarith
    have hc0 : 0 ≤ (1 + c) / 2 := by
      have := (abs_le.1 hc).1
      linarith
    have hsa : 7 / 10 ≤ Real.sqrt ((1 + Real.cos θ) / 2) := by rw [← hC]; exact hC7
    have hden : 0 < Real.sqrt ((1 + c) / 2) + Real.sqrt ((1 + Real.cos θ) / 2) := by
      have := Real.sqrt_nonneg ((1 + c) / 2)
      linarith
    have e : Real.sqrt ((1 + c) / 2) - Real.sqrt ((1 + Real.cos θ) / 2) =
        ((1 + c) / 2 - (1 + Real.cos θ) / 2) /
          (Real.sqrt ((1 + c) / 2) + Real.sqrt ((1 + Real.cos θ) / 2)) := by
      rw [eq_div_iff hden.ne']
      have h1 := Real.sq_sqrt hc0
      have h2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (1 + Real.cos θ) / 2)
      nlinarith
    rw [e, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have hnum : |(1 + c) / 2 - (1 + Real.cos θ) / 2| ≤ ε / 2 := by
      rw [show (1 + c) / 2 - (1 + Real.cos θ) / 2 = (c - Real.cos θ) / 2 by ring, abs_div,
        abs_two]
      linarith
    have := Real.sqrt_nonneg ((1 + c) / 2)
    nlinarith
  have hcC : |c' - C| ≤ ε + h := by
    calc |c' - C| = |(c' - Real.sqrt ((1 + c) / 2)) + (Real.sqrt ((1 + c) / 2) - C)| := by ring_nf
      _ ≤ |c' - Real.sqrt ((1 + c) / 2)| + |Real.sqrt ((1 + c) / 2) - C| := abs_add_le _ _
      _ ≤ h + ε := add_le_add hc' hsq
      _ = ε + h := by ring
  refine ⟨hcC, ?_⟩
  -- the sine
  have hc'lo : 1 / 2 ≤ c' := by
    have := (abs_le.1 hcC).1
    linarith
  have hS1 : |S| ≤ 1 := Real.abs_sin_le_one _
  have hC1 : C ≤ 1 := Real.cos_le_one _
  have hsθ1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one _
  have hdiv : |s / (2 * c') - S| ≤ 3 * ε + 2 * h := by
    have hpos : 0 < 2 * c' := by linarith
    have e : s / (2 * c') - S = ((s - Real.sin θ) + 2 * S * (C - c')) / (2 * c') := by
      rw [eq_div_iff hpos.ne', hsin]
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have h1 : |(s - Real.sin θ) + 2 * S * (C - c')| ≤ ε + 2 * (ε + h) := by
      calc |(s - Real.sin θ) + 2 * S * (C - c')| ≤ |s - Real.sin θ| + |2 * S * (C - c')| :=
            abs_add_le _ _
        _ = |s - Real.sin θ| + 2 * |S| * |c' - C| := by
            rw [abs_mul, abs_mul, abs_two, abs_sub_comm C c']
        _ ≤ ε + 2 * 1 * (ε + h) := by
            gcongr
        _ = ε + 2 * (ε + h) := by ring
    nlinarith
  calc |s' - S| = |(s' - s / (2 * c')) + (s / (2 * c') - S)| := by ring_nf
    _ ≤ |s' - s / (2 * c')| + |s / (2 * c') - S| := abs_add_le _ _
    _ ≤ h + (3 * ε + 2 * h) := add_le_add hs' hdiv
    _ = 3 * ε + 3 * h := by ring

/-- The invariant of the rounded half-angle recursion: errors at most `2(3^k - 1)h`. -/
theorem halfAngle_error_aux {h : ℝ} (hh : 0 ≤ h) (c s : ℕ → ℝ) (hc0 : c 0 = 0) (hs0 : s 0 = 1)
    (hc : ∀ k, |c (k + 1) - Real.sqrt ((1 + c k) / 2)| ≤ h)
    (hs : ∀ k, |s (k + 1) - s k / (2 * c (k + 1))| ≤ h) :
    ∀ k, 2 * 3 ^ k * h ≤ 1 / 5 →
      |c k - Real.cos (Real.pi / 2 ^ (k + 1))| ≤ 2 * (3 ^ k - 1) * h ∧
        |s k - Real.sin (Real.pi / 2 ^ (k + 1))| ≤ 2 * (3 ^ k - 1) * h := by
  intro k
  induction k with
  | zero =>
    intro _
    have h1 : Real.pi / 2 ^ (0 + 1) = Real.pi / 2 := by norm_num
    rw [h1, hc0, hs0, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  | succ k ih =>
    intro hk
    have h3 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    have hk' : 2 * 3 ^ k * h ≤ 1 / 5 := by
      have : 2 * 3 ^ k * h ≤ 2 * 3 ^ (k + 1) * h := by
        rw [pow_succ]; nlinarith
      linarith
    obtain ⟨ihc, ihs⟩ := ih hk'
    have hθ0 : 0 ≤ Real.pi / 2 ^ (k + 1) := by positivity
    have hθ : Real.pi / 2 ^ (k + 1) ≤ Real.pi / 2 := by
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hε0 : 0 ≤ 2 * (3 ^ k - 1) * h := by
      have : (0 : ℝ) ≤ 3 ^ k - 1 := by linarith
      positivity
    have hreg : 2 * (3 ^ k - 1) * h + h ≤ 1 / 5 := by nlinarith
    obtain ⟨hcc, hss⟩ := halfStep hθ0 hθ hε0 hh hreg ihc ihs (hc k) (hs k)
    have hhalf : Real.pi / 2 ^ (k + 1) / 2 = Real.pi / 2 ^ (k + 1 + 1) := by
      rw [div_div, ← pow_succ]
    rw [hhalf] at hcc hss
    constructor
    · calc |c (k + 1) - Real.cos (Real.pi / 2 ^ (k + 1 + 1))| ≤ 2 * (3 ^ k - 1) * h + h := hcc
        _ ≤ 2 * (3 ^ (k + 1) - 1) * h := by rw [pow_succ]; nlinarith
    · calc |s (k + 1) - Real.sin (Real.pi / 2 ^ (k + 1 + 1))|
          ≤ 3 * (2 * (3 ^ k - 1) * h) + 3 * h := hss
        _ ≤ 2 * (3 ^ (k + 1) - 1) * h := by rw [pow_succ]; nlinarith

/-- **The rounded half-angle recursion from `π/2`.** If every step rounds to error `h`, then after
`k` steps the cosine and sine of `π/2^{k+1}` are computed to error `2·3^k h`, as long as
`2·3^k h ≤ 1/5`. Hence `⌈k log₂ 3⌉ + O(1)` guard bits absorb the amplification over `k` stages. -/
theorem halfAngle_error {h : ℝ} (hh : 0 ≤ h) (c s : ℕ → ℝ) (hc0 : c 0 = 0) (hs0 : s 0 = 1)
    (hc : ∀ k, |c (k + 1) - Real.sqrt ((1 + c k) / 2)| ≤ h)
    (hs : ∀ k, |s (k + 1) - s k / (2 * c (k + 1))| ≤ h) (k : ℕ) (hk : 2 * 3 ^ k * h ≤ 1 / 5) :
    |c k - Real.cos (Real.pi / 2 ^ (k + 1))| ≤ 2 * 3 ^ k * h ∧
      |s k - Real.sin (Real.pi / 2 ^ (k + 1))| ≤ 2 * 3 ^ k * h := by
  obtain ⟨h1, h2⟩ := halfAngle_error_aux hh c s hc0 hs0 hc hs k hk
  have : 2 * (3 ^ k - 1) * h ≤ 2 * 3 ^ k * h := by nlinarith
  exact ⟨h1.trans this, h2.trans this⟩

/-! ### The normal equations of the feedback solve -/

section NormalEq

open Matrix

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **The singular values of `G = I - D'Z̃`.** If `‖D'Z̃‖ ≤ 5/8`, then
`(3/8)² I ⪯ G†G ⪯ (13/8)² I`. -/
theorem normalEq_bounds {M : Matrix σ σ ℂ} (hM : ‖M‖ ≤ 5 / 8) :
    ((3 / 8 : ℝ) ^ 2) • (1 : Matrix σ σ ℂ) ≤ (1 - M)ᴴ * (1 - M) ∧
      (1 - M)ᴴ * (1 - M) ≤ ((13 / 8 : ℝ) ^ 2) • (1 : Matrix σ σ ℂ) := by
  have hlt : ‖M‖ < 1 := by linarith
  have hG : ‖1 - M‖ ≤ 13 / 8 :=
    (norm_sub_le _ _).trans (by linarith [norm_one_le' (n := σ)])
  constructor
  · have hu : IsUnit (1 - M) := isUnit_one_sub_of_norm_lt_one hlt
    have hA : ((1 - M)ᴴ * (1 - M)).PosDef :=
      Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_iff_isUnit.2 hu)
    have hGi : ‖(1 - M)⁻¹‖ ≤ 8 / 3 := by
      refine (norm_inv_one_sub_le hlt).trans ?_
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hAi : ‖((1 - M)ᴴ * (1 - M))⁻¹‖ ≤ (8 / 3) ^ 2 := by
      rw [Matrix.mul_inv_rev, ← Matrix.conjTranspose_nonsing_inv]
      calc ‖(1 - M)⁻¹ * ((1 - M)⁻¹)ᴴ‖ ≤ ‖(1 - M)⁻¹‖ * ‖((1 - M)⁻¹)ᴴ‖ := norm_mul_le' _ _
        _ = ‖(1 - M)⁻¹‖ ^ 2 := by rw [norm_conjTranspose', sq]
        _ ≤ (8 / 3) ^ 2 := by gcongr
    have h := Exec.smul_one_le_of_norm_inv_le hA (by norm_num) hAi
    have e : ((8 / 3 : ℝ) ^ 2)⁻¹ = (3 / 8) ^ 2 := by norm_num
    rwa [e] at h
  · refine (conjTranspose_mul_self_le_norm_sq _).trans ?_
    have h2 : ‖1 - M‖ ^ 2 ≤ (13 / 8) ^ 2 := by gcongr
    exact smul_le_smul_of_nonneg_right h2 zero_le_one

/-- The condition number of the normal equations: `(13/8)² / (3/8)² = (13/3)² < 19`. -/
theorem normalEq_cond_lt : ((13 / 8 : ℝ) ^ 2) / (3 / 8) ^ 2 < 19 := by norm_num

end NormalEq

end Numerics

end Refined

end LinearQuerySynthesis
