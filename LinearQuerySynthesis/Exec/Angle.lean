/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.Phase
import LinearQuerySynthesis.Exec.Records

/-!
# The phase residues of the records: an executable angle search

A record stores the phase of an amplitude as a residue `k` with phase `e^{2πik/B}`, `B = 2^b`.
For a nonzero Gaussian rational `z` the evaluator finds `k` without `π`, using scaled integer square roots (`Nat.sqrt` via `qsqrt` in `Exec/Phase.lean`):

* the quadrant: `z (-i)^q` has positive real part and nonnegative imaginary part (exact);
* `b - 2` bisection steps: at bit `j` the residual is multiplied by `ρ_j ≈ e^{-2πi 2^j/2^b}`
  (the conjugate of `rootQ`), and the bit is set when the product keeps a nonnegative imaginary
  part (`bisect`). The products are exact; only the roots are rounded.

`bisect_spec` tracks the argument of the residual: the decisions may err only within the
accumulated angle error `2 j π ε₀` of the roots (`ε₀ = 28·2^{-prec}`), so the floor residue
`angleFloor` satisfies `z = |z| e^{i(2πk/2^b + ψ)}` with `ψ ∈ [-E, 2π/2^b + E]`
(`angleFloor_spec`). Rounding the floor at resolution `2^{b+1}` upwards gives **`angleIdx_err`**:
`|e^{2πik/2^b} - z/|z|| ≤ π/2^b + 2(b-1)π·28·2^{-prec}` (under `7 ≤ prec`, `1 ≤ b`,
`(b - 1) π · 28 · 2^{-prec} ≤ π/8`, and `28 · 2^{-prec} ≤ 1/2`).
-/

open scoped Matrix ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

open Complex

section Quadrant

/-- Multiplication by `-i`. -/
def rotNegI (z : QC) : QC := ⟨z.im, -z.re⟩

theorem toC_rotNegI (z : QC) : QC.toC (rotNegI z) = QC.toC z * (-I) := by
  apply Complex.ext <;> simp [rotNegI, QC.toC]

/-- Multiplication by `(-i)^q`. -/
def rotQuad : ℕ → QC → QC
  | 0, z => z
  | q + 1, z => rotQuad q (rotNegI z)

theorem toC_rotQuad (q : ℕ) (z : QC) : QC.toC (rotQuad q z) = QC.toC z * (-I) ^ q := by
  induction q generalizing z with
  | zero => simp [rotQuad]
  | succ q ih => rw [rotQuad, ih, toC_rotNegI, pow_succ']; ring

/-- The quadrant of a nonzero Gaussian rational `z` (`z ≠ 0`): `z (-i)^q` lies in `{re > 0, im ≥ 0}`
(`rotQuad_quadrant`; at `z = 0`, `quadrant 0 = 3`). -/
def quadrant (z : QC) : ℕ :=
  if 0 < z.re ∧ 0 ≤ z.im then 0
  else if z.re ≤ 0 ∧ 0 < z.im then 1
  else if z.re < 0 ∧ z.im ≤ 0 then 2
  else 3

theorem quadrant_le (z : QC) : quadrant z ≤ 3 := by
  unfold quadrant; split_ifs <;> omega

theorem rotQuad_quadrant {z : QC} (hz : z ≠ 0) :
    0 < (rotQuad (quadrant z) z).re ∧ 0 ≤ (rotQuad (quadrant z) z).im := by
  have hz' : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h; push Not at h; exact hz (QC.ext h.1 h.2)
  unfold quadrant
  split_ifs with h0 h1 h2
  · exact h0
  · simp only [rotQuad, rotNegI]; constructor <;> linarith [h1.1, h1.2]
  · simp only [rotQuad, rotNegI]; constructor <;> linarith [h2.1, h2.2]
  · simp only [rotQuad, rotNegI, neg_neg]
    push Not at h0 h1 h2
    have hre : 0 ≤ z.re := by
      by_contra h; push Not at h
      have := h2 h; have := h1 h.le; linarith
    have him : z.im < 0 := by
      rcases hre.lt_or_eq with h | h
      · exact h0 h
      · rcases (h1 h.symm.le).lt_or_eq with h' | h'
        · exact h'
        · exact absurd (QC.ext (by simp [← h]) (by simp [h'])) hz
    exact ⟨by linarith, hre⟩

end Quadrant

section Bisect

/-- **The bisection** on the bits `j - 1, …, 0` of the residue at resolution `2^b`: at bit `j'`
the residual is multiplied by `ρ ≈ e^{-2πi/2^{b-j'}}`, and the bit is set (keeping the product)
when the product has nonnegative imaginary part. -/
def bisect (prec b : ℕ) : ℕ → QC → ℕ
  | 0, _ => 0
  | j + 1, w =>
    if 0 ≤ (w * star (rootQ prec (b - j))).im then
      2 ^ j + bisect prec b j (w * star (rootQ prec (b - j)))
    else bisect prec b j w

/-- **The floor residue** at resolution `2^b`: the quadrant, then `b - 2` bisection steps. -/
def angleFloor (prec b : ℕ) (z : QC) : ℕ :=
  quadrant z * 2 ^ (b - 2) + bisect prec b (b - 2) (rotQuad (quadrant z) z)

/-- **The phase residue** at resolution `2^b`: the floor at resolution `2^{b+1}`, halved upwards. -/
def angleIdx (prec b : ℕ) (z : QC) : ℕ := ((angleFloor prec (b + 1) z + 1) / 2) % 2 ^ b

end Bisect

section Analysis

/-- `|arg(1 + δ)| ≤ π |δ|` for `|δ| ≤ 1/2`. -/
theorem abs_arg_one_add_le {δ : ℂ} (hδ : ‖δ‖ ≤ 1 / 2) : |arg (1 + δ)| ≤ Real.pi * ‖δ‖ := by
  have hre : 0 ≤ (1 + δ).re := by
    have := Complex.abs_re_le_norm δ
    rw [Complex.add_re, Complex.one_re]
    linarith [abs_le.1 this]
  have hpi2 := abs_arg_le_pi_div_two_iff.2 hre
  have hn : 1 / 2 ≤ ‖1 + δ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-δ)
    rw [sub_neg_eq_add, norm_one, norm_neg] at this
    linarith
  have hsin : |Real.sin (arg (1 + δ))| ≤ 2 * ‖δ‖ := by
    rw [sin_arg, abs_div, abs_norm, div_le_iff₀ (by linarith)]
    have h1 : |(1 + δ).im| ≤ ‖δ‖ := by
      rw [Complex.add_im, Complex.one_im, zero_add]; exact Complex.abs_im_le_norm δ
    nlinarith [norm_nonneg δ]
  have hpi := Real.pi_pos
  have hj : 2 / Real.pi * |arg (1 + δ)| ≤ |Real.sin (arg (1 + δ))| := by
    rcases le_or_gt 0 (arg (1 + δ)) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by linarith [abs_le.1 hpi2]))]
      exact Real.mul_le_sin h (by linarith [abs_le.1 hpi2])
    · rw [abs_of_neg h, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h.le
        (by linarith [abs_le.1 hpi2])), ← Real.sin_neg]
      exact Real.mul_le_sin (by linarith) (by linarith [abs_le.1 hpi2])
  have := hj.trans hsin
  rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at this
  nlinarith

/-- The polar form fixes the argument. -/
theorem arg_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    arg ((r : ℂ) * exp ((θ : ℂ) * I)) = θ := by
  rw [Complex.exp_mul_I]
  exact arg_mul_cos_add_sin_mul_I hr hθ

theorem exp_add_mul_I (a b : ℝ) :
    exp (((a + b : ℝ) : ℂ) * I) = exp ((a : ℂ) * I) * exp ((b : ℂ) * I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem norm_exp_real_mul_I (a : ℝ) : ‖exp ((a : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I a

/-- The rotation by the conjugate root: `ρ = e^{-iα}(1 + δ)` with `|δ| ≤ 28·2^{-prec}`. -/
theorem rot_factor {prec K : ℕ} (hprec : 7 ≤ prec) :
    ∃ δ : ℂ, ‖δ‖ ≤ 28 * (1 / 2) ^ prec ∧
      QC.toC (star (rootQ prec K)) =
        exp ((((-(2 * Real.pi / 2 ^ K)) : ℝ) : ℂ) * I) * (1 + δ) := by
  set ζ := exp ((((2 * Real.pi / 2 ^ K)) : ℝ) * I) with hζ
  have hζ' : ζ = exp (2 * Real.pi * I / 2 ^ K) := by rw [hζ]; congr 1; push_cast; ring
  have hroot := rootQ_err hprec K
  rw [← hζ'] at hroot
  set ζbar := exp ((((-(2 * Real.pi / 2 ^ K)) : ℝ) : ℂ) * I) with hζbar
  have hζζ : ζbar * ζ = 1 := by
    rw [hζbar, hζ, ← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
  have hstar : star ζ = ζbar := by
    rw [hζ, hζbar, show star (exp ((((2 * Real.pi / 2 ^ K)) : ℝ) * I)) =
      (starRingEnd ℂ) (exp ((((2 * Real.pi / 2 ^ K)) : ℝ) * I)) from rfl, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hζs : ζ * star ζ = 1 := by rw [hstar, mul_comm, hζζ]
  refine ⟨ζ * QC.toC (star (rootQ prec K)) - 1, ?_, ?_⟩
  · have e : ζ * QC.toC (star (rootQ prec K)) - 1 =
        ζ * (QC.toC (star (rootQ prec K)) - star ζ) := by
      rw [mul_sub, hζs]
    rw [e, norm_mul, hζ, norm_exp_real_mul_I, one_mul, QC.toC_star, ← star_sub, norm_star]
    exact hroot
  · rw [add_sub_cancel, ← mul_assoc, hζζ, one_mul]

theorem two_pi_div_pow_pos (b : ℕ) : 0 < 2 * Real.pi / 2 ^ b := by
  have := Real.pi_pos; positivity

/-- **The bisection invariant** (`ε = π·28·2^{-prec}` per root): if the argument of the residual
`w` lies in `[-E, 2^j α₀ + E]` (`α₀ = 2π/2^b`), then
`w = |w| e^{i(2π·bisect/2^b + ψ)}` with `ψ ∈ [-(E + 2jε), α₀ + E + 2jε]`. -/
theorem bisect_spec {prec b : ℕ} (hprec : 7 ≤ prec) {ε : ℝ}
    (hε : ε = Real.pi * (28 * (1 / 2) ^ prec)) (hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2) :
    ∀ j, j + 2 ≤ b → ∀ (w : QC), QC.toC w ≠ 0 → ∀ E : ℝ, 0 ≤ E → E + j * ε ≤ Real.pi / 8 →
      -E ≤ arg (QC.toC w) → arg (QC.toC w) ≤ 2 ^ j * (2 * Real.pi / 2 ^ b) + E →
      ∃ ψ : ℝ, -(E + 2 * j * ε) ≤ ψ ∧ ψ ≤ 2 * Real.pi / 2 ^ b + E + 2 * j * ε ∧
        QC.toC w = ((‖QC.toC w‖ : ℝ) : ℂ) *
          exp (((2 * Real.pi * (bisect prec b j w : ℕ) / 2 ^ b + ψ : ℝ) : ℂ) * I) := by
  have hpi := Real.pi_pos
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  intro j
  induction j with
  | zero =>
    intro _ w hw E hE _ hlo hhi
    refine ⟨arg (QC.toC w), by simpa using hlo, by simpa using hhi, ?_⟩
    simp only [bisect, Nat.cast_zero, mul_zero, zero_div, zero_add]
    exact (norm_mul_exp_arg_mul_I _).symm
  | succ j ih =>
    intro hjb w hw E hE hEb hlo hhi
    set α₀ := 2 * Real.pi / 2 ^ b with hα₀
    have hα₀0 : 0 < α₀ := two_pi_div_pow_pos b
    have hjb' : (2 : ℝ) ^ (j + 1) * α₀ ≤ Real.pi / 2 := by
      have h3 : (2 : ℝ) ^ (j + 1) * 4 ≤ 2 ^ b := by
        rw [show (2 : ℝ) ^ (j + 1) * 4 = 2 ^ (j + 3) by ring]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hα₀, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    set α := 2 ^ j * α₀ with hα
    have hαK : 2 * Real.pi / 2 ^ (b - j) = α := by
      rw [hα, hα₀, show (2 : ℝ) ^ b = 2 ^ (b - j) * 2 ^ j by rw [← pow_add]; congr 1; omega]
      field_simp
    have hα0 : 0 < α := by positivity
    have hα2 : 2 * α = 2 ^ (j + 1) * α₀ := by rw [hα, pow_succ]; ring
    have hEε : E + ε ≤ Real.pi / 8 := by
      have : (0 : ℝ) ≤ j * ε := by positivity
      push_cast at hEb; nlinarith
    obtain ⟨δ, hδ, hρ⟩ := rot_factor (K := b - j) hprec
    rw [hαK] at hρ
    have hδ1 : ‖δ‖ ≤ 1 / 2 := hδ.trans hε1
    have hcε : |arg (1 + δ)| ≤ ε := by
      rw [hε]; exact (abs_arg_one_add_le hδ1).trans (by gcongr)
    have hn1 : 0 < ‖1 + δ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-δ)
      rw [sub_neg_eq_add, norm_one, norm_neg] at this
      linarith
    have hc' := abs_le.1 hcε
    set a := arg (QC.toC w) with ha
    set c := arg (1 + δ) with hcdef
    set θ := a - α + c with hθ
    set w' := w * star (rootQ prec (b - j)) with hw'
    have h1d : 1 + δ = ((‖1 + δ‖ : ℝ) : ℂ) * exp ((c : ℂ) * I) :=
      (norm_mul_exp_arg_mul_I _).symm
    have hρ' : QC.toC (star (rootQ prec (b - j))) =
        ((‖1 + δ‖ : ℝ) : ℂ) * exp ((((c - α : ℝ)) : ℂ) * I) := by
      rw [hρ]
      conv_lhs => rw [h1d]
      rw [show (((c - α : ℝ)) : ℂ) * I = (((-α : ℝ)) : ℂ) * I + (c : ℂ) * I by push_cast; ring,
        Complex.exp_add]
      ring
    have hwn : 0 < ‖QC.toC w‖ := norm_pos_iff.2 hw
    have hprod : QC.toC w' = (((‖QC.toC w‖ * ‖1 + δ‖ : ℝ)) : ℂ) * exp ((θ : ℂ) * I) := by
      rw [hw', QC.toC_mul, hρ']
      conv_lhs => rw [← norm_mul_exp_arg_mul_I (QC.toC w)]
      rw [← ha, show (θ : ℂ) * I = (a : ℂ) * I + (((c - α : ℝ)) : ℂ) * I by rw [hθ]; push_cast; ring,
        Complex.exp_add]
      push_cast; ring
    have hθrange : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
      constructor <;> nlinarith
    have hargθ : arg (QC.toC w') = θ := by
      rw [hprod]; exact arg_polar (by positivity) hθrange
    have hw'ne : QC.toC w' ≠ 0 := by
      rw [hprod]
      exact mul_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < ‖QC.toC w‖ * ‖1 + δ‖).ne')
        (Complex.exp_ne_zero _)
    by_cases him : 0 ≤ w'.im
    · -- the bit is set
      have him' : (0 : ℝ) ≤ (QC.toC w').im := by
        show (0 : ℝ) ≤ ((w'.im : ℚ) : ℝ); exact_mod_cast him
      have hθ0 : 0 ≤ θ := by rw [← hargθ]; exact arg_nonneg_iff.2 him'
      obtain ⟨ψ, hψ1, hψ2, hψ⟩ := ih (by omega) w' hw'ne (E + ε) (by linarith)
        (by push_cast at hEb ⊢; linarith) (by rw [hargθ]; linarith)
        (by rw [hargθ]; nlinarith)
      refine ⟨ψ - c, by push_cast; linarith, by push_cast; linarith, ?_⟩
      have hbis : bisect prec b (j + 1) w = 2 ^ j + bisect prec b j w' := by
        simp only [bisect, ← hw', him, ite_true]
      rw [hbis]
      have hR1 : (((‖1 + δ‖ : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hn1.ne'
      have hE1 : exp ((((c - α : ℝ)) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
      have hw_eq : QC.toC w = QC.toC w' /
          ((((‖1 + δ‖ : ℝ)) : ℂ) * exp ((((c - α : ℝ)) : ℂ) * I)) := by
        rw [hw', QC.toC_mul, hρ']; field_simp
      set X := 2 * Real.pi * (bisect prec b j w' : ℕ) / 2 ^ b + ψ with hX
      have hrepr : QC.toC w = (((‖QC.toC w'‖ / ‖1 + δ‖ : ℝ)) : ℂ) *
          exp (((X - (c - α) : ℝ) : ℂ) * I) := by
        rw [hw_eq]
        conv_lhs => rw [hψ]
        rw [show (((X - (c - α) : ℝ)) : ℂ) * I = (X : ℂ) * I - (((c - α : ℝ)) : ℂ) * I by
          push_cast; ring, Complex.exp_sub]
        push_cast
        field_simp
      have hR : ‖QC.toC w‖ = ‖QC.toC w'‖ / ‖1 + δ‖ := by
        rw [hrepr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg _) hn1.le), norm_exp_real_mul_I, mul_one]
      rw [hR]
      convert hrepr using 4
      rw [hX, hα, hα₀]; push_cast; ring
    · -- the bit is clear
      have him' : (QC.toC w').im < 0 := by
        push Not at him
        show ((w'.im : ℚ) : ℝ) < 0; exact_mod_cast him
      have hθ0 : θ < 0 := by rw [← hargθ]; exact arg_neg_iff.2 him'
      obtain ⟨ψ, hψ1, hψ2, hψ⟩ := ih (by omega) w hw (E + ε) (by linarith)
        (by push_cast at hEb ⊢; linarith) (by linarith) (by rw [← ha]; nlinarith)
      refine ⟨ψ, by push_cast; linarith, by push_cast; linarith, ?_⟩
      have hbis : bisect prec b (j + 1) w = bisect prec b j w := by
        simp only [bisect, ← hw', him, ite_false]
      rw [hbis]
      exact hψ

/-- **The floor residue**: for `z ≠ 0` and `b ≥ 2`, `z = |z| e^{i(2πk/2^b + ψ)}` with
`ψ ∈ [-E, 2π/2^b + E]`, `E = 2(b-2)π·28·2^{-prec}`. -/
theorem angleFloor_spec {prec b : ℕ} (hprec : 7 ≤ prec) (hb : 2 ≤ b) {z : QC} (hz : z ≠ 0)
    (hbε : (b - 2 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2) :
    ∃ ψ : ℝ, -(2 * (b - 2 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec))) ≤ ψ ∧
      ψ ≤ 2 * Real.pi / 2 ^ b + 2 * (b - 2 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ∧
      QC.toC z = ((‖QC.toC z‖ : ℝ) : ℂ) *
        exp (((2 * Real.pi * (angleFloor prec b z : ℕ) / 2 ^ b + ψ : ℝ) : ℂ) * I) := by
  have hpi := Real.pi_pos
  set q := quadrant z with hq
  set w := rotQuad q z with hw
  obtain ⟨hre, him⟩ := rotQuad_quadrant hz
  rw [← hq, ← hw] at hre him
  have hre' : (0 : ℝ) < (QC.toC w).re := by
    show (0 : ℝ) < ((w.re : ℚ) : ℝ); exact_mod_cast hre
  have him' : (0 : ℝ) ≤ (QC.toC w).im := by
    show (0 : ℝ) ≤ ((w.im : ℚ) : ℝ); exact_mod_cast him
  have hwC : QC.toC w ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hre'; exact lt_irrefl 0 hre'
  have hlo : -(0 : ℝ) ≤ arg (QC.toC w) := by
    rw [neg_zero]; exact arg_nonneg_iff.2 him'
  have hhi : arg (QC.toC w) ≤ 2 ^ (b - 2) * (2 * Real.pi / 2 ^ b) + 0 := by
    have h1 : (2 : ℝ) ^ (b - 2) * (2 * Real.pi / 2 ^ b) = Real.pi / 2 := by
      rw [show (2 : ℝ) ^ b = 2 ^ (b - 2) * 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega]
      field_simp
      ring
    rw [h1, add_zero]
    exact (arg_lt_pi_div_two_iff.2 (Or.inl hre')).le
  obtain ⟨ψ, hψ1, hψ2, hψ⟩ := bisect_spec hprec rfl hε1 (b - 2) (by omega) w hwC 0 le_rfl
    (by rw [zero_add]; exact hbε) hlo hhi
  refine ⟨ψ, by rw [zero_add] at hψ1; exact hψ1, by rw [add_zero] at hψ2; exact hψ2, ?_⟩
  have hIq : I ^ q = exp ((((q : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * I) := by
    rw [show (((q : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * I = (q : ℂ) * (Real.pi / 2 * I) by
      push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  have hzw : QC.toC z = QC.toC w * exp ((((q : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * I) := by
    rw [← hIq, hw, toC_rotQuad, mul_assoc, ← mul_pow,
      show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], one_pow, mul_one]
  have hnorm : ‖QC.toC z‖ = ‖QC.toC w‖ := by
    rw [hzw, norm_mul, norm_exp_real_mul_I, mul_one]
  rw [hnorm, hzw]
  conv_lhs => rw [hψ]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [angleFloor, ← hq, ← hw]
  push_cast
  have h4 : (2 : ℂ) ^ b = 4 * 2 ^ (b - 2) := by
    rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  rw [h4]
  field_simp
  ring

/-- **The phase residue is within `π/2^b` of the phase**: for `z ≠ 0`,
`|e^{2πik/2^b} - z/|z|| ≤ π/2^b + 2(b-1)π·28·2^{-prec}`. -/
theorem angleIdx_err {prec b : ℕ} (hprec : 7 ≤ prec) (hb : 1 ≤ b) {z : QC} (hz : z ≠ 0)
    (hbε : (b - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2) :
    ‖binPhase (2 ^ b) (angleIdx prec b z : ℕ) - QC.toC z / ((‖QC.toC z‖ : ℝ) : ℂ)‖ ≤
      Real.pi / 2 ^ b + 2 * (b - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) := by
  have hpi := Real.pi_pos
  set E := 2 * (b - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hb1 : b + 1 - 2 = b - 1 := by omega
  obtain ⟨ψ, hψ1, hψ2, hψ⟩ := angleFloor_spec (b := b + 1) hprec (by omega) hz
    (by rw [hb1]; exact hbε) hε1
  rw [hb1, ← hE] at hψ1 hψ2
  set k' := angleFloor prec (b + 1) z with hk'
  have hzn : (0 : ℝ) < ‖QC.toC z‖ := by
    refine norm_pos_iff.2 fun h => hz (QC.toC_injective ?_)
    rw [h, QC.toC_zero]
  have hzn' : (((‖QC.toC z‖ : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hzn.ne'
  have hpow : (2 : ℝ) ^ (b + 1) = 2 * 2 ^ b := by ring
  have hhalf : 2 * Real.pi / 2 ^ (b + 1) = Real.pi / 2 ^ b := by rw [hpow]; field_simp
  rw [hhalf] at hψ2
  have hunit : QC.toC z / ((‖QC.toC z‖ : ℝ) : ℂ) =
      exp (((2 * Real.pi * (k' : ℕ) / 2 ^ (b + 1) + ψ : ℝ) : ℂ) * I) := by
    rw [div_eq_iff hzn']
    conv_lhs => rw [hψ]
    ring
  have hB : (0 : ℝ) < 2 ^ b := by positivity
  have hpb : 0 < Real.pi / 2 ^ b := by positivity
  -- the rounded residue and the offset
  obtain ⟨K, hK⟩ : ∃ K, K = (k' + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨ψ', hψ'1, hψ'2, hrep⟩ : ∃ ψ' : ℝ, -(Real.pi / 2 ^ b + E) ≤ ψ' ∧
      ψ' ≤ Real.pi / 2 ^ b + E ∧
      2 * Real.pi * (k' : ℕ) / 2 ^ (b + 1) + ψ = 2 * Real.pi * (K : ℝ) / 2 ^ b + ψ' := by
    rcases Nat.even_or_odd k' with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨ψ, by linarith, by linarith, ?_⟩
      have hKm : K = m := by omega
      rw [hKm, hm, hpow]; push_cast; field_simp; ring
    · refine ⟨ψ - Real.pi / 2 ^ b, by linarith, by linarith, ?_⟩
      have hKm : K = m + 1 := by omega
      rw [hKm, hm, hpow]; push_cast; field_simp; ring
  have hmod : binPhase (2 ^ b) ((angleIdx prec b z : ℕ) : ℤ) =
      exp (((2 * Real.pi * (K : ℝ) / 2 ^ b : ℝ) : ℂ) * I) := by
    have h0 : ((angleIdx prec b z : ℕ) : ℤ) = ((K : ℕ) : ℤ) % ((2 ^ b : ℕ) : ℤ) := by
      simp only [angleIdx, ← hk', ← hK]; push_cast; rfl
    rw [h0, binPhase_emod (by positivity), binPhase]
    congr 1; push_cast; ring
  rw [hunit, hrep, hmod, exp_add_mul_I]
  have e : exp ((((2 * Real.pi * (K : ℝ) / 2 ^ b : ℝ)) : ℂ) * I) -
      exp ((((2 * Real.pi * (K : ℝ) / 2 ^ b : ℝ)) : ℂ) * I) * exp ((ψ' : ℂ) * I) =
      exp ((((2 * Real.pi * (K : ℝ) / 2 ^ b : ℝ)) : ℂ) * I) *
        (exp (((0 : ℝ) : ℂ) * I) - exp ((ψ' : ℂ) * I)) := by
    rw [mul_sub]; simp
  rw [e, norm_mul, norm_exp_real_mul_I, one_mul]
  refine (norm_exp_sub_exp_le 0 ψ').trans ?_
  rw [zero_sub, abs_neg, abs_le]
  constructor <;> linarith

end Analysis

end Exec

end LinearQuerySynthesis
