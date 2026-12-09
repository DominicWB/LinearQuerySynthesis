/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The terminal stage (Appendix E.2, first paragraph)

The terminal block is `U/(2√d)`. For an integer `q ≥ π√d/2` the amplitude `sin(π/(4q+2))` is
positive and at most `1/(2√d)`, so a known attenuation `c = 2√d sin(π/(4q+2)) ∈ (0, 1]` makes the
amplitude exactly `sin(π/(4q+2))`, and `q` rounds of amplification (`oaa_exact_at`) give amplitude
one. For `d < 256` the choice `q = ⌈π√d/2⌉` is at most `26`.
-/

namespace LinearQuerySynthesis

theorem terminal_amplitude {d : ℕ} (hd : 1 ≤ d) {q : ℕ}
    (hq : Real.pi * Real.sqrt d / 2 ≤ q) :
    0 < Real.sin (Real.pi / (4 * q + 2)) ∧ Real.sin (Real.pi / (4 * q + 2)) ≤ 1 / (2 * Real.sqrt d) ∧
      0 < 2 * Real.sqrt d * Real.sin (Real.pi / (4 * q + 2)) ∧
      2 * Real.sqrt d * Real.sin (Real.pi / (4 * q + 2)) ≤ 1 := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < d))
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hden : (0 : ℝ) < 4 * q + 2 := by positivity
  have hx0 : 0 < Real.pi / (4 * q + 2) := div_pos Real.pi_pos hden
  have hxpi : Real.pi / (4 * q + 2) < Real.pi := by
    rw [div_lt_iff₀ hden]; nlinarith [Real.pi_pos]
  have hpos := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
  have hle : Real.pi / (4 * q + 2) ≤ 1 / (2 * Real.sqrt d) := by
    rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin : Real.sin (Real.pi / (4 * q + 2)) ≤ 1 / (2 * Real.sqrt d) :=
    (Real.sin_lt hx0).le.trans hle
  refine ⟨hpos, hsin, by positivity, ?_⟩
  rw [le_div_iff₀ (by positivity)] at hsin
  linarith

/-- For `d < 256`, `⌈π√d/2⌉ ≤ 26`: the number of terminal rounds is bounded by a constant. -/
theorem terminal_rounds_le {d : ℕ} (hd : d < 256) : ⌈Real.pi * Real.sqrt d / 2⌉₊ ≤ 26 := by
  have h16 : Real.sqrt d < 16 := by
    rw [show (16 : ℝ) = Real.sqrt 256 by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have hpi := Real.pi_lt_d2
  have : Real.pi * Real.sqrt d / 2 ≤ 26 := by
    nlinarith [Real.pi_pos, Real.sqrt_nonneg (d : ℝ)]
  exact Nat.ceil_le.2 (by exact_mod_cast this)

end LinearQuerySynthesis
