/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PrepF
import LinearQuerySynthesis.Exec.Phase
import LinearQuerySynthesis.Refined.Coeffs

/-!
# Coefficient records for the interval flag and the interval phase (Appendix H.2)

The records of the equal-register construction store the flag angle as a binary residue `m_d` (`gRec`, `flagRes`) and
the interval phase as a binary residue `k` of `e^{2πik/B}`. The coefficient rotation of Appendix
H.2 reads instead two signed dyadic coefficients `a/2^r`, `b/2^r` with `|a|, |b| ≤ 2^r`, within
`2^{-r}` of the cosine and sine of the rotation. This file fixes the new record word and the
integer computations that the classical generator performs for it.

**The flag coefficients** (`R_y(θ_d) = cos(θ_d/2) I - i sin(θ_d/2) σ_y`). With `h = h_d`,
`sin²(θ_d/2) = 2^h/(4d)`. The generator takes one quotient and one integer square root per
coefficient (`Coeffs.sqrtRatio r p q = ⌊2^r √(p/q)⌋`, the computation of `Coeffs.flagCoeffs`):
* `flagSN r d = ⌊2^r √(2^h/(4d))⌋`, `flagCN r d = ⌊2^r √((4d - 2^h)/(4d))⌋`; `flagSN_err`,
  `flagCN_err`: within `2^{-r}` after division by `2^r`, for every `d ≥ 1`.
* For the empty interval `d = 0` the coefficients are `(2^r, 0)`, the identity (the rotation is
  disabled there anyway: no offset is below `0`).

**The phase coefficients** (`e^{2πik/B} = c - i s` with `c = cos(2πk/B)`, `s = -sin(2πk/B)`,
`B = 2^β`). The generator uses the evaluator's own root of unity `rootQ` (half-angle recursion with
integer square roots) and rounded binary powering `qpow` at `r + 2β + 10` bits, rounds, and clamps
to `[-2^r, 2^r]`: `phCN r β k`, `phSN r β k`; `phCN_err`, `phSN_err`: within `2^{-r}` for every
`k < 2^β`.

**The record word** `cwC ρ = recCode ρ ++ coefFields`: the record code of `(l, d, k)` (unchanged),
then the gate fields: the width `h_d` in `Kh` bits (unchanged) and four signed fields of `r + 2`
bits (magnitude in `r + 1` bits, then the sign): the flag cosine and sine, the phase cosine and
sine. The binary flag residue `m_d` of the equal-register records is no longer stored.
* `sField`, `sDec`, `sDec_sField`; `coefW`, the decoders `hFW`, `aFW`, `bFW`, `cFW`, `sFW`, and
  their values at the record words (`hFW_cwC`, `aFW_cwC`, `bFW_cwC`, `cFW_cwC`, `sFW_cwC`).
* **`famCE`**: the `PrepFam` of the exact-angle interval unitaries on the coefficient record words
  (the ideal comparison family, whose record words are those of the new oracle).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace CoefR

open Matrix

/-! ### The flag coefficients -/

/-- **The sine numerator of the flag rotation**: `⌊2^r √(2^h/(4d))⌋` (`Coeffs.sqrtRatio`, one
quotient and one integer square root); `0` for `d = 0`. -/
def flagSN (r d : ℕ) : ℕ := if d = 0 then 0 else Coeffs.sqrtRatio r (2 ^ flagH d) (4 * d)

/-- **The cosine numerator of the flag rotation**: `⌊2^r √((4d - 2^h)/(4d))⌋`; `2^r` for `d = 0`. -/
def flagCN (r d : ℕ) : ℕ :=
  if d = 0 then 2 ^ r else Coeffs.sqrtRatio r (4 * d - 2 ^ flagH d) (4 * d)

theorem flagSN_le (r d : ℕ) : flagSN r d ≤ 2 ^ r := by
  unfold flagSN
  split_ifs with h
  · exact Nat.zero_le _
  · have hd : 1 ≤ d := by omega
    have := two_pow_flagH_lt hd
    exact Coeffs.sqrtRatio_le r _ _ (by omega)

theorem flagCN_le (r d : ℕ) : flagCN r d ≤ 2 ^ r := by
  unfold flagCN
  split_ifs
  · exact le_rfl
  · exact Coeffs.sqrtRatio_le r _ _ (Nat.sub_le _ _)

theorem flagSN_zero (r : ℕ) : flagSN r 0 = 0 := by simp [flagSN]

theorem flagCN_zero (r : ℕ) : flagCN r 0 = 2 ^ r := by simp [flagCN]

/-- **The flag sine coefficient** is within `2^{-r}` of `sin(θ_d/2)` for `d ≥ 1`. -/
theorem flagSN_err (r : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    |(flagSN r d : ℝ) / 2 ^ r - Real.sin (flagAngle d / 2)| ≤ 1 / 2 ^ r := by
  have hd0 : d ≠ 0 := by omega
  have h4 : 0 < 4 * d := by omega
  obtain ⟨hs, -⟩ := flag_rotation_amplitudes hd
  have h := Coeffs.abs_sqrtRatio_sub r (2 ^ flagH d) (4 * d) h4
  have e : Real.sin (flagAngle d / 2) = Real.sqrt (((2 ^ flagH d : ℕ) : ℝ) / ((4 * d : ℕ) : ℝ)) := by
    rw [hs, flagH_eq_clog]; push_cast; rfl
  rw [flagSN, ite_eq_right hd0, e]
  exact h

/-- **The flag cosine coefficient** is within `2^{-r}` of `cos(θ_d/2)` for `d ≥ 1`. -/
theorem flagCN_err (r : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    |(flagCN r d : ℝ) / 2 ^ r - Real.cos (flagAngle d / 2)| ≤ 1 / 2 ^ r := by
  have hd0 : d ≠ 0 := by omega
  have h4 : 0 < 4 * d := by omega
  have hlt := two_pow_flagH_lt hd
  obtain ⟨-, hc⟩ := flag_rotation_amplitudes hd
  have h := Coeffs.abs_sqrtRatio_sub r (4 * d - 2 ^ flagH d) (4 * d) h4
  have e : Real.cos (flagAngle d / 2) =
      Real.sqrt (((4 * d - 2 ^ flagH d : ℕ) : ℝ) / ((4 * d : ℕ) : ℝ)) := by
    rw [hc, ← flagH_eq_clog]
    congr 1
    have hdr : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
  rw [flagCN, ite_eq_right hd0, e]
  exact h

/-- The flag numerators are those of `Coeffs.flagCoeffs` for every occupied interval. -/
theorem flagCN_flagSN_eq (r : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (Coeffs.flagCoeffs r d).1 = (flagCN r d : ℤ) ∧ (Coeffs.flagCoeffs r d).2 = (flagSN r d : ℤ) := by
  have hd0 : d ≠ 0 := by omega
  simp only [Coeffs.flagCoeffs, flagCN, flagSN, ite_eq_right hd0, flagH_eq_clog, and_self]

/-- From a rounded numerator to a coefficient: `|m - 2^r x| ≤ 1` gives `|m/2^r - x| ≤ 2^{-r}`. -/
theorem coef_of_num {m x : ℝ} (r : ℕ) (h : |m - 2 ^ r * x| ≤ 1) : |m / 2 ^ r - x| ≤ 1 / 2 ^ r := by
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  have e : m / 2 ^ r - x = (m - 2 ^ r * x) / 2 ^ r := by field_simp
  rw [e, abs_div, abs_of_pos h2]
  exact div_le_div_of_nonneg_right h h2.le

/-! ### The phase coefficients -/

section Phase

open Exec

/-- The working precision of the phase coefficients. -/
def phPrec (r β : ℕ) : ℕ := r + 2 * β + 10

/-- The approximate phase `e^{2πik/2^β}`: the root of unity `rootQ` and rounded binary powering. -/
def phZ (r β k : ℕ) : QC := qpow (phPrec r β) (rootQ (phPrec r β) β) k

/-- Clamping to `[-N, N]`. -/
def clampZ (N : ℕ) (x : ℤ) : ℤ := max (-(N : ℤ)) (min x N)

/-- **The cosine numerator of the phase**: `2^r Re ζ̃` rounded and clamped. -/
def phCN (r β k : ℕ) : ℤ := clampZ (2 ^ r) (round ((2 ^ r : ℚ) * (phZ r β k).re))

/-- **The sine numerator of the phase** (`s = -sin`): `-2^r Im ζ̃` rounded and clamped. -/
def phSN (r β k : ℕ) : ℤ := clampZ (2 ^ r) (round (-(2 ^ r : ℚ) * (phZ r β k).im))

theorem clampZ_natAbs_le (N : ℕ) (x : ℤ) : (clampZ N x).natAbs ≤ N := by
  unfold clampZ; omega

theorem clampZ_err {N : ℕ} {x : ℤ} {y : ℝ} (hy : |y| ≤ N) : |(clampZ N x : ℝ) - y| ≤ |(x : ℝ) - y| := by
  rw [abs_le] at hy
  unfold clampZ
  rcases le_total x N with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total (-(N : ℤ)) x with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2]
      have : (x : ℝ) ≤ -(N : ℝ) := by exact_mod_cast h2
      push_cast
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_right h1]
    have hN : (-(N : ℤ)) ≤ (N : ℤ) := by omega
    rw [max_eq_right hN]
    have : (N : ℝ) ≤ x := by exact_mod_cast h1
    push_cast
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

theorem round_cast_err (x : ℚ) : |((round x : ℤ) : ℝ) - (x : ℝ)| ≤ 1 / 2 := by
  have h := abs_sub_round x
  rw [abs_sub_comm] at h
  have h' : ((|((round x : ℤ) : ℚ) - x| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h
  rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_intCast] at h'
  simpa using h'

/-- The exact root `ζ = e^{2πi/2^β}`. -/
noncomputable def zeta (β : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / 2 ^ β)

theorem norm_zeta (β : ℕ) : ‖zeta β‖ = 1 := by
  rw [zeta]
  have : 2 * Real.pi * Complex.I / 2 ^ β = ((2 * Real.pi / 2 ^ β : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem zeta_pow (β k : ℕ) : zeta β ^ k = binPhase (2 ^ β) (k : ℤ) := by
  rw [zeta, ← Complex.exp_nat_mul, binPhase]
  congr 1
  push_cast
  ring

theorem binPhase_re (B : ℕ) (k : ℤ) : (binPhase B k).re = Real.cos (2 * Real.pi * k / B) := by
  rw [binPhase]
  have : 2 * Real.pi * Complex.I * (k : ℂ) / B = ((2 * Real.pi * k / B : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

theorem binPhase_im (B : ℕ) (k : ℤ) : (binPhase B k).im = Real.sin (2 * Real.pi * k / B) := by
  rw [binPhase]
  have : 2 * Real.pi * Complex.I * (k : ℂ) / B = ((2 * Real.pi * k / B : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im]

/-- **The approximate phase** is within `2^{-r}/32` of `e^{2πik/2^β}` for `k < 2^β`. -/
theorem phZ_err (r β : ℕ) {k : ℕ} (hk : k < 2 ^ β) :
    ‖QC.toC (phZ r β k) - binPhase (2 ^ β) (k : ℤ)‖ ≤ 1 / 2 ^ r / 32 := by
  set b := phPrec r β with hb
  have hb10 : 10 ≤ b := by rw [hb, phPrec]; omega
  have hroot := rootQ_err (by omega : 7 ≤ b) β
  have hε₀ : 28 * (1 / 2 : ℝ) ^ b ≤ 1 / 16 := by
    have : (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb10
    have : (1 / 2 : ℝ) ^ 10 = 1 / 1024 := by norm_num
    nlinarith
  have hkey : (4 : ℝ) ^ β * (28 * (1 / 2) ^ b + 2 * (1 / 2) ^ b) = 30 / 2 ^ r / 1024 := by
    rw [hb, phPrec, _root_.one_div_pow]
    have e4 : (4 : ℝ) ^ β = 2 ^ (2 * β) := by rw [pow_mul]; norm_num
    have e5 : (2 : ℝ) ^ (r + 2 * β + 10) = 2 ^ r * 2 ^ (2 * β) * 1024 := by
      rw [pow_add, pow_add]; norm_num
    rw [e4, e5]
    field_simp
    ring
  have hm : (4 : ℝ) ^ β * (28 * (1 / 2) ^ b + 2 * (1 / 2) ^ b) ≤ 1 / 8 := by
    rw [hkey]
    have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h := qpow_err b (ζ := zeta β) (norm_zeta β) (hroot.trans_eq' (by rfl)) hε₀ β hm k hk
  rw [zeta_pow] at h
  refine h.trans ?_
  have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ β * (28 * (1 / 2) ^ b + 2 * (1 / 2) ^ b) := by positivity
  calc ((4 : ℝ) ^ β - 1) * (28 * (1 / 2) ^ b + 2 * (1 / 2) ^ b)
      ≤ (4 : ℝ) ^ β * (28 * (1 / 2) ^ b + 2 * (1 / 2) ^ b) := by
        have : (0 : ℝ) ≤ 28 * (1 / 2) ^ b + 2 * (1 / 2) ^ b := by positivity
        nlinarith
    _ = 30 / 2 ^ r / 1024 := hkey
    _ ≤ 1 / 2 ^ r / 32 := by
        rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < 2 ^ r by positivity]

/-- **The phase cosine coefficient** is within `2^{-r}` of `cos(2πk/2^β)`. -/
theorem phCN_err (r β : ℕ) {k : ℕ} (hk : k < 2 ^ β) :
    |(phCN r β k : ℝ) / 2 ^ r - Real.cos (2 * Real.pi * (k : ℤ) / (2 ^ β : ℕ))| ≤ 1 / 2 ^ r := by
  refine coef_of_num r ?_
  set c := Real.cos (2 * Real.pi * (k : ℤ) / (2 ^ β : ℕ)) with hc
  have hz := phZ_err r β hk
  have hre : |((phZ r β k).re : ℝ) - c| ≤ 1 / 2 ^ r / 32 := by
    have := Complex.abs_re_le_norm (QC.toC (phZ r β k) - binPhase (2 ^ β) (k : ℤ))
    rw [Complex.sub_re, QC.toC_re, binPhase_re] at this
    exact this.trans hz
  have hy : |(2 : ℝ) ^ r * c| ≤ ((2 ^ r : ℕ) : ℝ) := by
    push_cast
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ r)]
    have := Real.abs_cos_le_one (2 * Real.pi * (k : ℤ) / (2 ^ β : ℕ))
    nlinarith [show (0 : ℝ) < 2 ^ r by positivity]
  refine (clampZ_err hy).trans ?_
  have hr := round_cast_err ((2 ^ r : ℚ) * (phZ r β k).re)
  have e : ((round ((2 ^ r : ℚ) * (phZ r β k).re) : ℤ) : ℝ) - 2 ^ r * c =
      (((round ((2 ^ r : ℚ) * (phZ r β k).re) : ℤ) : ℝ) - (((2 ^ r : ℚ) * (phZ r β k).re : ℚ) : ℝ)) +
        2 ^ r * (((phZ r β k).re : ℝ) - c) := by push_cast; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ r)]
  have : (2 : ℝ) ^ r * |((phZ r β k).re : ℝ) - c| ≤ 1 / 32 := by
    calc (2 : ℝ) ^ r * |((phZ r β k).re : ℝ) - c| ≤ 2 ^ r * (1 / 2 ^ r / 32) := by gcongr
      _ = 1 / 32 := by field_simp
  linarith

/-- **The phase sine coefficient** (`s = -sin`) is within `2^{-r}` of `-sin(2πk/2^β)`. -/
theorem phSN_err (r β : ℕ) {k : ℕ} (hk : k < 2 ^ β) :
    |(phSN r β k : ℝ) / 2 ^ r - -Real.sin (2 * Real.pi * (k : ℤ) / (2 ^ β : ℕ))| ≤ 1 / 2 ^ r := by
  refine coef_of_num r ?_
  set s := -Real.sin (2 * Real.pi * (k : ℤ) / (2 ^ β : ℕ)) with hs
  have hz := phZ_err r β hk
  have him : |(-(phZ r β k).im : ℝ) - s| ≤ 1 / 2 ^ r / 32 := by
    have := Complex.abs_im_le_norm (QC.toC (phZ r β k) - binPhase (2 ^ β) (k : ℤ))
    rw [Complex.sub_im, QC.toC_im, binPhase_im] at this
    have e : (-(phZ r β k).im : ℝ) - s = -(((phZ r β k).im : ℝ) -
        Real.sin (2 * Real.pi * (k : ℤ) / (2 ^ β : ℕ))) := by rw [hs]; ring
    rw [e, abs_neg]
    exact this.trans hz
  have hy : |(2 : ℝ) ^ r * s| ≤ ((2 ^ r : ℕ) : ℝ) := by
    push_cast
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ r), hs, abs_neg]
    have := Real.abs_sin_le_one (2 * Real.pi * (k : ℤ) / (2 ^ β : ℕ))
    nlinarith [show (0 : ℝ) < 2 ^ r by positivity]
  refine (clampZ_err hy).trans ?_
  have hr := round_cast_err (-(2 ^ r : ℚ) * (phZ r β k).im)
  have e : ((round (-(2 ^ r : ℚ) * (phZ r β k).im) : ℤ) : ℝ) - 2 ^ r * s =
      (((round (-(2 ^ r : ℚ) * (phZ r β k).im) : ℤ) : ℝ) -
        ((-(2 ^ r : ℚ) * (phZ r β k).im : ℚ) : ℝ)) +
        2 ^ r * ((-(phZ r β k).im : ℝ) - s) := by push_cast; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ r)]
  have : (2 : ℝ) ^ r * |(-(phZ r β k).im : ℝ) - s| ≤ 1 / 32 := by
    calc (2 : ℝ) ^ r * |(-(phZ r β k).im : ℝ) - s| ≤ 2 ^ r * (1 / 2 ^ r / 32) := by gcongr
      _ = 1 / 32 := by field_simp
  linarith

theorem phCN_natAbs_le (r β k : ℕ) : (phCN r β k).natAbs ≤ 2 ^ r := clampZ_natAbs_le _ _

theorem phSN_natAbs_le (r β k : ℕ) : (phSN r β k).natAbs ≤ 2 ^ r := clampZ_natAbs_le _ _

end Phase

/-! ### Signed fields and the record word -/

section Fields

/-- The width of a signed field: `r + 1` magnitude bits and a sign bit. -/
abbrev SW (r : ℕ) := (r + 1) + 1

/-- **A signed field**: the bits of `|a|` (little-endian) and the sign `[a < 0]`. -/
def sField (r : ℕ) (a : ℤ) : Fin (SW r) → ZMod 2 :=
  Fin.append (natBits (r + 1) a.natAbs) (fun _ : Fin 1 => if a < 0 then 1 else 0)

/-- The value of a signed field. -/
def sDec (r : ℕ) (w : Fin (SW r) → ZMod 2) : ℤ :=
  (if splitR w 0 = 1 then -1 else 1) * (bitsNat (splitL w) : ℤ)

theorem sDec_sField (r : ℕ) {a : ℤ} (ha : a.natAbs < 2 ^ (r + 1)) : sDec r (sField r a) = a := by
  simp only [sDec, sField, splitL_append, splitR_append, bitsNat_natBits ha]
  by_cases h : a < 0
  · rw [ite_eq_left h, ite_eq_left rfl]; omega
  · rw [ite_eq_right h, ite_eq_right (by decide)]; omega

/-- The width of the four signed fields. -/
abbrev KF (r : ℕ) := SW r + (SW r + (SW r + SW r))

/-- The width of the gate fields: the interval width in `Kh` bits and the four signed fields. -/
abbrev KC (Kh r : ℕ) := Kh + KF r

/-- **The gate fields of a coefficient record**: the width `h`, the flag cosine and sine
numerators, the phase cosine and sine numerators. -/
def coefW (Kh r h : ℕ) (aF bF aP bP : ℤ) : Fin (KC Kh r) → ZMod 2 :=
  Fin.append (natBits Kh h)
    (Fin.append (sField r aF) (Fin.append (sField r bF) (Fin.append (sField r aP) (sField r bP))))

/-- The width field. -/
def hFW {Kh r : ℕ} (g : Fin (KC Kh r) → ZMod 2) : ℕ := bitsNat (splitL g)
/-- The flag cosine numerator. -/
def aFW {Kh r : ℕ} (g : Fin (KC Kh r) → ZMod 2) : ℤ := sDec r (splitL (splitR g))
/-- The flag sine numerator. -/
def bFW {Kh r : ℕ} (g : Fin (KC Kh r) → ZMod 2) : ℤ := sDec r (splitL (splitR (splitR g)))
/-- The phase cosine numerator. -/
def cFW {Kh r : ℕ} (g : Fin (KC Kh r) → ZMod 2) : ℤ :=
  sDec r (splitL (splitR (splitR (splitR g))))
/-- The phase sine numerator. -/
def sFW {Kh r : ℕ} (g : Fin (KC Kh r) → ZMod 2) : ℤ :=
  sDec r (splitR (splitR (splitR (splitR g))))

variable {Kh r h : ℕ} {aF bF aP bP : ℤ}

theorem hFW_coefW (hh : h < 2 ^ Kh) : hFW (coefW Kh r h aF bF aP bP) = h := by
  simp [hFW, coefW, bitsNat_natBits hh]

theorem aFW_coefW (ha : aF.natAbs < 2 ^ (r + 1)) : aFW (coefW Kh r h aF bF aP bP) = aF := by
  simp [aFW, coefW, sDec_sField r ha]

theorem bFW_coefW (hb : bF.natAbs < 2 ^ (r + 1)) : bFW (coefW Kh r h aF bF aP bP) = bF := by
  simp [bFW, coefW, sDec_sField r hb]

theorem cFW_coefW (ha : aP.natAbs < 2 ^ (r + 1)) : cFW (coefW Kh r h aF bF aP bP) = aP := by
  simp [cFW, coefW, sDec_sField r ha]

theorem sFW_coefW (hb : bP.natAbs < 2 ^ (r + 1)) : sFW (coefW Kh r h aF bF aP bP) = bP := by
  simp [sFW, coefW, sDec_sField r hb]

end Fields

section Record

variable (K₂ Q B Kh r β : ℕ) [NeZero B]

/-- **The gate fields of a record with length `d` and phase residue `k`**: `h_d`, the flag
coefficients and the phase coefficients. -/
def coefFields (d k : ℕ) : Fin (KC Kh r) → ZMod 2 :=
  coefW Kh r (flagH d) (flagCN r d) (flagSN r d) (phCN r β k) (phSN r β k)

/-- **The coefficient record word** of a record `ρ = (l, d, k)`: the record code, then the gate
fields. -/
def cwC (ρ : RecT Q B) : Fin (K₂ + KC Kh r) → ZMod 2 :=
  Fin.append (recCode K₂ Q B ρ) (coefFields Kh r β ρ.2.1 ρ.2.2)

theorem lt_two_pow_succ_of_le {m r : ℕ} (h : m ≤ 2 ^ r) : m < 2 ^ (r + 1) := by
  have := Nat.two_pow_pos r
  rw [pow_succ]; omega

variable {K₂ Q B Kh r β}

theorem hFW_cwC (hKh : flagH Q < 2 ^ Kh) (ρ : RecT Q B) :
    hFW (splitR (cwC K₂ Q B Kh r β ρ)) = flagH ρ.2.1 := by
  rw [cwC, splitR_append, coefFields, hFW_coefW]
  exact lt_of_le_of_lt (flagH_le_flagH (Nat.le_of_lt_succ ρ.2.1.2)) hKh
where
  flagH_le_flagH {a b : ℕ} (h : a ≤ b) : flagH a ≤ flagH b := by
    unfold flagH; exact Nat.size_le_size (by omega)

theorem aFW_cwC (ρ : RecT Q B) : aFW (splitR (cwC K₂ Q B Kh r β ρ)) = flagCN r ρ.2.1 := by
  rw [cwC, splitR_append, coefFields, aFW_coefW]
  simpa using lt_two_pow_succ_of_le (flagCN_le r ρ.2.1)

theorem bFW_cwC (ρ : RecT Q B) : bFW (splitR (cwC K₂ Q B Kh r β ρ)) = flagSN r ρ.2.1 := by
  rw [cwC, splitR_append, coefFields, bFW_coefW]
  simpa using lt_two_pow_succ_of_le (flagSN_le r ρ.2.1)

theorem cFW_cwC (ρ : RecT Q B) : cFW (splitR (cwC K₂ Q B Kh r β ρ)) = phCN r β ρ.2.2 := by
  rw [cwC, splitR_append, coefFields, cFW_coefW]
  exact lt_two_pow_succ_of_le (phCN_natAbs_le r β _)

theorem sFW_cwC (ρ : RecT Q B) : sFW (splitR (cwC K₂ Q B Kh r β ρ)) = phSN r β ρ.2.2 := by
  rw [cwC, splitR_append, coefFields, sFW_coefW]
  exact lt_two_pow_succ_of_le (phSN_natAbs_le r β _)

theorem recDec_cwC (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (ρ : RecT Q B) :
    recDec K₂ Q B (splitL (cwC K₂ Q B Kh r β ρ)) = ρ := by
  rw [cwC, splitL_append, recDec_recCode hrec]

end Record

/-! ### The exact-angle family on the coefficient record words -/

section FamCE

variable (q K₂ Kh r β B : ℕ) [NeZero B]

open Classical in
/-- The exact-angle interval unitary of the length decoded from the record part. -/
noncomputable def famCEU (w : Fin (K₂ + KC Kh r) → ZMod 2) :
    Matrix (Fin (2 ^ q) × Bool) (Fin (2 ^ q) × Bool) ℂ :=
  gateU q (flagH (dFld K₂ (2 ^ q) B (splitL w))) (dFld K₂ (2 ^ q) B (splitL w))
    (flagAngle (dFld K₂ (2 ^ q) B (splitL w)))

/-- **The `PrepFam` of the coefficient record words** (the ideal comparison family): the record
word is `cwC`, the fields are decoded from the record part, the uniform-offset gate is the
Hadamards on all offset bits, and the interval unitaries are those of the exact flag angle. Its
words are the words of the oracle with coefficient records. -/
noncomputable def famCE (hrec : (2 ^ q + 1) * (2 ^ q + 1) * B ≤ 2 ^ K₂) :
    PrepFam (K₂ + KC Kh r) (2 ^ q) B where
  cw := cwC K₂ (2 ^ q) B Kh r β
  lF w := lFld K₂ (2 ^ q) B (splitL w)
  kF w := kFld K₂ (2 ^ q) B (splitL w)
  lF_cw ρ := by rw [lFld, recDec_cwC hrec]
  kF_cw ρ := by rw [kFld, recDec_cwC hrec]
  had := hadF q
  fam := famCEU q K₂ Kh r B
  had_mem := hadF_mem q
  had_ket := hadF_ket q
  fam_mem w := gateU_mem _ _ _ _
  fam_col ρ hd hdQ := by
    have hdF : dFld K₂ (2 ^ q) B (splitL (cwC K₂ (2 ^ q) B Kh r β ρ)) = (ρ.2.1 : ℕ) := by
      rw [dFld, recDec_cwC hrec]
    simp only [famCEU, hdF]
    rw [gateU_clean hd hdQ, uStateF]

end FamCE

end CoefR

end Refined

end LinearQuerySynthesis
