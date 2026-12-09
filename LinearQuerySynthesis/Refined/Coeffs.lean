/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.Gadgets

/-!
# Signed dyadic coefficients by integer square roots (Appendices H.4–H.5)

The records of the shorter-register circuit store a rotation by its cosine and sine as signed
dyadics `a/2^r`, `b/2^r` with `|a|, |b| ≤ 2^r` and errors at most `2^{-r}`. They are computed
without trigonometric functions:

* `sqrtRatio r p q = ⌊2^r √(p/q)⌋` by one integer division and one integer square root;
  `sqrtRatio_spec`: it is within `2^{-r}` below `2^r √(p/q)`, and at most `2^r` when `p ≤ q`.
* `phaseCoeffs r X Y`: for a nonzero dyadic amplitude `(X + iY)/2^m`, the real and imaginary parts
  divided by the modulus (`phaseCoeffs_spec`); a zero amplitude receives the fixed default `(2^r, 0)`.
* `flagCoeffs r ℓ`: for an occupied interval of length `ℓ ≥ 1` and `h = ⌈log ℓ⌉`, the cosine and
  sine `√(1 - 2^h/(4ℓ))` and `√(2^h/(4ℓ))` of the half flag angle `θ_ℓ = 2 arcsin √(2^h/(4ℓ))` of Lemma D.1 (Eq. (D.31)) (`flagCoeffs_spec`).
* **`flag_clean_error`**: with these coefficients one amplification round of the gadget
  `Gadget.coefV` approximates the flag rotation `cos(θ/2) I - i sin(θ/2) σ_y` to `8·2^{-r}` on clean
  input; `phase_clean_error` does the same for the phase `(X + iY)/|X + iY|` with `P = I`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace Coeffs

open Matrix

/-- `⌊2^r √(p/q)⌋`, by integer arithmetic. -/
def sqrtRatio (r p q : ℕ) : ℕ := Nat.sqrt (2 ^ (2 * r) * p / q)

theorem sqrtRatio_spec (r p q : ℕ) (hq : 0 < q) :
    (sqrtRatio r p q : ℝ) ≤ 2 ^ r * Real.sqrt (p / q) ∧
      2 ^ r * Real.sqrt (p / q) < sqrtRatio r p q + 1 := by
  set n := 2 ^ (2 * r) * p / q with hn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht : 2 ^ r * Real.sqrt (p / q) = Real.sqrt (2 ^ (2 * r) * p / q) := by
    rw [mul_div_assoc, Real.sqrt_mul (by positivity), show (2 : ℝ) ^ (2 * r) = (2 ^ r) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [ht]
  have hlo : (n : ℝ) ≤ 2 ^ (2 * r) * p / q := by
    rw [hn, le_div_iff₀ hq']
    have := Nat.div_mul_le_self (2 ^ (2 * r) * p) q
    exact_mod_cast this
  have hhi : (2 : ℝ) ^ (2 * r) * p / q < n + 1 := by
    rw [hn, div_lt_iff₀ hq']
    have := Nat.lt_div_mul_add (a := 2 ^ (2 * r) * p) hq
    have h2 : 2 ^ (2 * r) * p < (2 ^ (2 * r) * p / q + 1) * q := by nlinarith [this]
    exact_mod_cast h2
  have hs1 := Nat.sqrt_le' n
  have hs2 := Nat.lt_succ_sqrt' n
  unfold sqrtRatio
  rw [← hn]
  constructor
  · rw [show ((Nat.sqrt n : ℕ) : ℝ) = Real.sqrt ((Nat.sqrt n : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    calc ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ n := by exact_mod_cast hs1
      _ ≤ _ := hlo
  · rw [Real.sqrt_lt' (by positivity)]
    calc (2 : ℝ) ^ (2 * r) * p / q < n + 1 := hhi
      _ ≤ ((Nat.sqrt n : ℕ) + 1 : ℝ) ^ 2 := by
        have : n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := hs2
        exact_mod_cast this

theorem sqrtRatio_le (r p q : ℕ) (hpq : p ≤ q) : sqrtRatio r p q ≤ 2 ^ r := by
  unfold sqrtRatio
  calc Nat.sqrt (2 ^ (2 * r) * p / q) ≤ Nat.sqrt ((2 ^ r) ^ 2) := by
        apply Nat.sqrt_le_sqrt
        rw [← pow_mul, mul_comm r 2]
        rcases Nat.eq_zero_or_pos q with hq | hq
        · simp [hq]
        · apply Nat.div_le_of_le_mul
          calc 2 ^ (2 * r) * p ≤ 2 ^ (2 * r) * q := Nat.mul_le_mul_left _ hpq
            _ = q * 2 ^ (2 * r) := by ring
    _ = 2 ^ r := Nat.sqrt_eq' _

/-- The error of `sqrtRatio` as a dyadic with `r` fractional bits. -/
theorem abs_sqrtRatio_sub (r p q : ℕ) (hq : 0 < q) :
    |(sqrtRatio r p q : ℝ) / 2 ^ r - Real.sqrt (p / q)| ≤ 1 / 2 ^ r := by
  obtain ⟨h1, h2⟩ := sqrtRatio_spec r p q hq
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have e : (sqrtRatio r p q : ℝ) / 2 ^ r - Real.sqrt (p / q) =
      ((sqrtRatio r p q : ℝ) - 2 ^ r * Real.sqrt (p / q)) / 2 ^ r := by
    field_simp
  rw [e, abs_div, abs_of_pos h2r]
  gcongr
  rw [abs_le]
  constructor <;> linarith

/-! ### Phases of dyadic amplitudes -/

/-- The sign of an integer coefficient. -/
def sgnI (X : ℤ) : ℤ := if X < 0 then -1 else 1

theorem sgnI_mul_natAbs (X : ℤ) : (sgnI X : ℝ) * (X.natAbs : ℝ) = X := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  unfold sgnI
  split_ifs with h
  · have : (X : ℝ) < 0 := by exact_mod_cast h
    rw [abs_of_neg this]
    push_cast
    ring
  · have : (0 : ℝ) ≤ X := by exact_mod_cast not_lt.1 h
    rw [abs_of_nonneg this]
    push_cast
    ring

theorem natAbs_sgnI_mul (X : ℤ) (n : ℕ) : (sgnI X * n).natAbs = n := by
  unfold sgnI; split_ifs <;> simp

/-- The coefficients of the phase `(X + iY)/|X + iY|` of a nonzero dyadic amplitude; the fixed
default `(2^r, 0)` at zero. -/
def phaseCoeffs (r : ℕ) (X Y : ℤ) : ℤ × ℤ :=
  if X.natAbs ^ 2 + Y.natAbs ^ 2 = 0 then ((2 ^ r : ℕ), 0) else
    (sgnI X * sqrtRatio r (X.natAbs ^ 2) (X.natAbs ^ 2 + Y.natAbs ^ 2),
      sgnI Y * sqrtRatio r (Y.natAbs ^ 2) (X.natAbs ^ 2 + Y.natAbs ^ 2))

theorem natAbs_sq_cast (X : ℤ) : ((X.natAbs ^ 2 : ℕ) : ℝ) = (X : ℝ) ^ 2 := by
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- One coordinate of the phase: `⌊2^r |X|/√N⌋` with the sign of `X` is within `2^{-r}` of
`X/√N`. -/
theorem coord_spec (r : ℕ) (X : ℤ) (N : ℕ) (hN : 0 < N) (hXN : X.natAbs ^ 2 ≤ N) :
    |((sgnI X * sqrtRatio r (X.natAbs ^ 2) N : ℤ) : ℝ) / 2 ^ r - X / Real.sqrt N| ≤ 1 / 2 ^ r ∧
      (sgnI X * sqrtRatio r (X.natAbs ^ 2) N).natAbs ≤ 2 ^ r := by
  refine ⟨?_, by rw [natAbs_sgnI_mul]; exact sqrtRatio_le r _ _ hXN⟩
  have hsq : Real.sqrt ((X.natAbs ^ 2 : ℕ) / (N : ℝ)) = (X.natAbs : ℝ) / Real.sqrt N := by
    rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ N)]
    push_cast
    rw [Real.sqrt_sq (by positivity)]
  have hs := abs_sqrtRatio_sub r (X.natAbs ^ 2) N hN
  rw [hsq] at hs
  have hsg : |(sgnI X : ℝ)| = 1 := by unfold sgnI; split_ifs <;> simp
  have e : ((sgnI X * sqrtRatio r (X.natAbs ^ 2) N : ℤ) : ℝ) / 2 ^ r - X / Real.sqrt N =
      (sgnI X : ℝ) * ((sqrtRatio r (X.natAbs ^ 2) N : ℝ) / 2 ^ r - (X.natAbs : ℝ) / Real.sqrt N) := by
    rw [← sgnI_mul_natAbs X]
    push_cast
    ring
  rw [e, abs_mul, hsg, one_mul]
  exact hs

/-- **The phase coefficients of a nonzero dyadic amplitude** `X + iY`: within `2^{-r}` of
`X/|X + iY|` and `Y/|X + iY|`, with magnitudes at most `2^r`. -/
theorem phaseCoeffs_spec (r : ℕ) {X Y : ℤ} (hXY : X ≠ 0 ∨ Y ≠ 0) :
    |((phaseCoeffs r X Y).1 : ℝ) / 2 ^ r - X / Real.sqrt ((X : ℝ) ^ 2 + (Y : ℝ) ^ 2)| ≤ 1 / 2 ^ r ∧
    |((phaseCoeffs r X Y).2 : ℝ) / 2 ^ r - Y / Real.sqrt ((X : ℝ) ^ 2 + (Y : ℝ) ^ 2)| ≤ 1 / 2 ^ r ∧
    (phaseCoeffs r X Y).1.natAbs ≤ 2 ^ r ∧ (phaseCoeffs r X Y).2.natAbs ≤ 2 ^ r := by
  have hN : X.natAbs ^ 2 + Y.natAbs ^ 2 ≠ 0 := by
    rcases hXY with h | h
    · have : 0 < X.natAbs := Int.natAbs_pos.2 h
      positivity
    · have : 0 < Y.natAbs := Int.natAbs_pos.2 h
      positivity
  have hcast : (((X.natAbs ^ 2 + Y.natAbs ^ 2 : ℕ)) : ℝ) = (X : ℝ) ^ 2 + (Y : ℝ) ^ 2 := by
    rw [Nat.cast_add, natAbs_sq_cast, natAbs_sq_cast]
  unfold phaseCoeffs
  rw [ite_eq_right hN]
  obtain ⟨h1, h2⟩ := coord_spec r X (X.natAbs ^ 2 + Y.natAbs ^ 2) (Nat.pos_of_ne_zero hN)
    (Nat.le_add_right _ _)
  obtain ⟨h3, h4⟩ := coord_spec r Y (X.natAbs ^ 2 + Y.natAbs ^ 2) (Nat.pos_of_ne_zero hN)
    (Nat.le_add_left _ _)
  rw [hcast] at h1 h3
  exact ⟨h1, h3, h2, h4⟩

/-! ### The interval flag -/

/-- The cosine and sine coefficients of the half flag angle for an interval of length `ℓ`:
`√(1 - 2^h/(4ℓ))` and `√(2^h/(4ℓ))`, `h = ⌈log ℓ⌉`. -/
def flagCoeffs (r ℓ : ℕ) : ℤ × ℤ :=
  ((sqrtRatio r (4 * ℓ - 2 ^ Nat.clog 2 ℓ) (4 * ℓ) : ℕ), (sqrtRatio r (2 ^ Nat.clog 2 ℓ) (4 * ℓ) : ℕ))

theorem two_pow_clog_lt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 2 ^ Nat.clog 2 ℓ < 2 * ℓ := by
  rcases Nat.lt_or_ge 1 ℓ with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    rw [Nat.pred_eq_sub_one] at h1
    have h2 : 0 < Nat.clog 2 ℓ := Nat.clog_pos (by norm_num) h
    calc 2 ^ Nat.clog 2 ℓ = 2 * 2 ^ (Nat.clog 2 ℓ - 1) := by
          rw [← pow_succ']; congr 1; omega
      _ < 2 * ℓ := by omega
  · have : ℓ = 1 := by omega
    subst this
    simp

/-- The cosine of the half flag angle, `√(1 - 2^h/(4ℓ))`. -/
noncomputable def flagCos (ℓ : ℕ) : ℝ := Real.sqrt (((4 * ℓ - 2 ^ Nat.clog 2 ℓ : ℕ) : ℝ) / (4 * ℓ : ℕ))

/-- The sine of the half flag angle, `√(2^h/(4ℓ))`. -/
noncomputable def flagSin (ℓ : ℕ) : ℝ := Real.sqrt (((2 ^ Nat.clog 2 ℓ : ℕ) : ℝ) / (4 * ℓ : ℕ))

theorem flagCos_sq_add_flagSin_sq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : flagCos ℓ ^ 2 + flagSin ℓ ^ 2 = 1 := by
  have hlt := two_pow_clog_lt hℓ
  unfold flagCos flagSin
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div,
    Nat.cast_sub (by omega), sub_add_cancel, div_self (by positivity)]

/-- **The flag coefficients**: within `2^{-r}` of the cosine and sine of the half flag angle, with
magnitudes at most `2^r`. -/
theorem flagCoeffs_spec (r : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    |((flagCoeffs r ℓ).1 : ℝ) / 2 ^ r - flagCos ℓ| ≤ 1 / 2 ^ r ∧
    |((flagCoeffs r ℓ).2 : ℝ) / 2 ^ r - flagSin ℓ| ≤ 1 / 2 ^ r ∧
    (flagCoeffs r ℓ).1.natAbs ≤ 2 ^ r ∧ (flagCoeffs r ℓ).2.natAbs ≤ 2 ^ r := by
  have hlt := two_pow_clog_lt hℓ
  have h4 : 0 < 4 * ℓ := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := abs_sqrtRatio_sub r (4 * ℓ - 2 ^ Nat.clog 2 ℓ) (4 * ℓ) h4
    simpa [flagCoeffs, flagCos] using this
  · have := abs_sqrtRatio_sub r (2 ^ Nat.clog 2 ℓ) (4 * ℓ) h4
    simpa [flagCoeffs, flagSin] using this
  · simpa [flagCoeffs] using sqrtRatio_le r (4 * ℓ - 2 ^ Nat.clog 2 ℓ) (4 * ℓ) (Nat.sub_le _ _)
  · simpa [flagCoeffs] using sqrtRatio_le r (2 ^ Nat.clog 2 ℓ) (4 * ℓ) (by omega)

/-! ### The gadgets with these coefficients -/

section Gadgets

open Gadget

variable {T : Type*} [Fintype T] [DecidableEq T] {r : ℕ}

/-- **The interval flag rotation from its coefficients**: one amplification round of the
coefficient gadget with `flagCoeffs r ℓ` approximates `cos(θ_ℓ/2) I - i sin(θ_ℓ/2) P` to `8·2^{-r}`
on clean input (`P = σ_y` for the flag). -/
theorem flag_clean_error {Q : Matrix (Unif r) (Unif r) ℂ} (hQu : Q ∈ unitaryGroup (Unif r) ℂ)
    (hQ : ∀ u, star (Q u (u0 r)) * Q u (u0 r) = 1 / 2 ^ (r + 1)) {P : Matrix T T ℂ}
    (hP : P ∈ unitaryGroup T ℂ) (hPh : Pᴴ = P) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ‖oaaRound (coefV r Q (flagCoeffs r ℓ).1 (flagCoeffs r ℓ).2 P) (port r) (port r) * port r -
        port r * rotD (flagCos ℓ) (flagSin ℓ) P‖ ≤ 8 * (1 / 2 ^ r) := by
  obtain ⟨h1, h2, h3, h4⟩ := flagCoeffs_spec r hℓ
  exact coefRot_clean_error hQu hQ h3 h4 hP hPh (flagCos_sq_add_flagSin_sq hℓ) h1 h2

/-- **The phase of a nonzero dyadic amplitude from its coefficients**: with `P = I` and the sign of
the sine reversed, one amplification round applies `(X + iY)/|X + iY|` to `8·2^{-r}`. -/
theorem phase_clean_error {Q : Matrix (Unif r) (Unif r) ℂ} (hQu : Q ∈ unitaryGroup (Unif r) ℂ)
    (hQ : ∀ u, star (Q u (u0 r)) * Q u (u0 r) = 1 / 2 ^ (r + 1)) {X Y : ℤ} (hXY : X ≠ 0 ∨ Y ≠ 0) :
    ‖oaaRound (coefV r Q (phaseCoeffs r X Y).1 (-(phaseCoeffs r X Y).2) (1 : Matrix T T ℂ))
        (port r) (port r) * port r -
      port r * ((((X : ℂ) + Complex.I * Y) / (Real.sqrt ((X : ℝ) ^ 2 + (Y : ℝ) ^ 2) : ℂ)) •
        (1 : Matrix T T ℂ))‖ ≤ 8 * (1 / 2 ^ r) := by
  obtain ⟨h1, h2, h3, h4⟩ := phaseCoeffs_spec r hXY
  have hN : (0 : ℝ) < (X : ℝ) ^ 2 + (Y : ℝ) ^ 2 := by
    rcases hXY with h | h
    · have : (X : ℝ) ≠ 0 := by exact_mod_cast h
      positivity
    · have : (Y : ℝ) ≠ 0 := by exact_mod_cast h
      positivity
  set ρ := Real.sqrt ((X : ℝ) ^ 2 + (Y : ℝ) ^ 2) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 hN
  have hρ2 : ρ ^ 2 = (X : ℝ) ^ 2 + (Y : ℝ) ^ 2 := Real.sq_sqrt hN.le
  have hcs : (X / ρ) ^ 2 + (-(Y / ρ)) ^ 2 = 1 := by
    rw [neg_sq, div_pow, div_pow, ← add_div, ← hρ2]
    exact div_self (by positivity)
  have hD : rotD (X / ρ) (-(Y / ρ)) (1 : Matrix T T ℂ) =
      (((X : ℂ) + Complex.I * Y) / (ρ : ℂ)) • (1 : Matrix T T ℂ) := by
    unfold rotD
    rw [← sub_smul]
    congr 1
    push_cast
    have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    field_simp
    ring
  rw [← hD]
  refine coefRot_clean_error hQu hQ h3 (by rw [Int.natAbs_neg]; exact h4) (one_mem _)
    conjTranspose_one hcs h1 ?_
  rw [show ((-(phaseCoeffs r X Y).2 : ℤ) : ℝ) / 2 ^ r - -(Y / ρ) =
      -(((phaseCoeffs r X Y).2 : ℝ) / 2 ^ r - Y / ρ) by push_cast; ring, abs_neg]
  exact h2

end Gadgets
end Coeffs

end Refined

end LinearQuerySynthesis
