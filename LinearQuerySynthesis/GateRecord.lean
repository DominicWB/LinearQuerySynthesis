/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PrepStd
import LinearQuerySynthesis.Exec.Angle
import Mathlib.Data.Nat.Size

/-!
# The complete record of the gate-level interval preparation (Lemma D.1)

The matrix-level circuit of Lemma D.1 (`prepCirc`, `stdPrep`) reads three fields of the record
`R_x` of a label: the left end `l_x`, the length `d_x` and the phase residue `k_x`; the
preparations `U_d` are fixed gates controlled by `d_x`. The elementary circuit of the manuscript
(proof of Lemma D.1, finite gate model) also reads two **gate fields** of the record, both
determined by the length:

* the interval width `h_d = ⌈log₂ d⌉` (`flagH`, the bit length of `d - 1`; `0` for an empty
  interval), which selects the Hadamards on the low `h_d` qubits of the offset, and
* the flag residue `m_d` (`flagRes`): `b` bits with `2π m_d/2^b` within `(π + 1/8) 2^{-b}` of the
  flag angle `θ_d = 2 arcsin √(2^{h_d}/(4d))` (`flagAngle`), which gives the success amplitude
  `1/2` before the amplification round (`flagRes_err`). The residue is computed as in the
  manuscript: the argument of `(2d - 2^h) + i √(2^h(4d - 2^h))` (modulus `2d`), with the imaginary
  part rounded down to `2b + 10` fractional bits by an integer square root, and the executable
  angle search `angleIdx` at precision `2b + 12`. The empty interval has `h = 0` and residue `0`.

**The complete record** (`gRec`) of a record word `w` of Lemma D.1 is `w` followed by the gate
fields of the length that `w` encodes. This fixes the relation between the two encodings:

* ignoring the gate fields recovers the record word (`splitL_gRec`), with the same conventions
  for `(l, d, k)` (`gRec_recCode`);
* the gate fields are functions of the length field (`splitR_gRec`, `hFldG_gateFields` under the width-fit
  hypothesis `Nat.clog 2 (d + 1) < 2 ^ Kh`, and `mFldG_gateFields`), and are zero for the zero word
  (`gRec_zero`), so a lookup that returns no record returns no gate fields either.

**Erasure of the complete record.** The complete words of the two lookups (`gWord` of the words
`wordR₁`, `wordR₂`) have identical record parts on the label whose interval contains the offset,
gate fields included (`gWord_record_eq`), so the second lookup clears the whole record register
(`gWord_erase`). The interval preparation with the complete record register (`stdPrepX`: the same
gates, decoding `(l, d, k)` from the first part of the record) maps the clean scratch to the
prepared state with **every** register clean, the gate fields included (`stdPrepX_cleanR`).
-/

open scoped Matrix

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix

/-! ### The interval width and the flag angle -/

section Flag

/-- **The interval width** `h_d`: the bit length of `d - 1`, which is `⌈log₂ d⌉` for `d ≥ 1`
(`flagH_eq_clog`); `0` for the empty interval. -/
def flagH (d : ℕ) : ℕ := Nat.size (d - 1)

@[simp] theorem flagH_zero : flagH 0 = 0 := by simp [flagH, Nat.size_zero]

theorem le_two_pow_flagH (d : ℕ) : d ≤ 2 ^ flagH d := by
  have := Nat.lt_size_self (d - 1)
  unfold flagH; omega

theorem two_pow_flagH_lt {d : ℕ} (hd : 1 ≤ d) : 2 ^ flagH d < 2 * d := by
  unfold flagH
  rcases Nat.eq_zero_or_pos (Nat.size (d - 1)) with h | h
  · rw [h]; omega
  · have h2 : 2 ^ (Nat.size (d - 1) - 1) ≤ d - 1 := Nat.lt_size.1 (by omega)
    have h3 : 2 ^ Nat.size (d - 1) = 2 * 2 ^ (Nat.size (d - 1) - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

/-- `h_d = ⌈log₂ d⌉`. -/
theorem flagH_eq_clog (d : ℕ) : flagH d = Nat.clog 2 d := by
  refine le_antisymm ?_ (Nat.clog_le_of_le_pow (le_two_pow_flagH d))
  unfold flagH
  rw [Nat.size_le]
  have := Nat.le_pow_clog (by norm_num : 1 < 2) d
  have := Nat.one_le_two_pow (n := Nat.clog 2 d)
  omega

theorem flagH_le {d k : ℕ} (h : d ≤ 2 ^ k) : flagH d ≤ k := by
  unfold flagH
  rw [Nat.size_le]
  have := Nat.one_le_two_pow (n := k)
  omega

/-- **The flag angle** `θ_d = 2 arcsin √(2^{h_d}/(4d))`. -/
noncomputable def flagAngle (d : ℕ) : ℝ :=
  2 * Real.arcsin (Real.sqrt ((2 : ℝ) ^ flagH d / (4 * d)))

theorem flag_ratio {d : ℕ} (hd : 1 ≤ d) :
    1 / 4 ≤ (2 : ℝ) ^ flagH d / (4 * d) ∧ (2 : ℝ) ^ flagH d / (4 * d) < 1 / 2 := by
  have h1 : (d : ℝ) ≤ 2 ^ flagH d := by exact_mod_cast le_two_pow_flagH d
  have h2 : (2 : ℝ) ^ flagH d < 2 * d := by exact_mod_cast two_pow_flagH_lt hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

/-- The flag rotation gives the amplitude `√(2^h/(4d))`: `sin(θ_d/2) = √(2^h/(4d))`. -/
theorem sin_half_flagAngle {d : ℕ} (hd : 1 ≤ d) :
    Real.sin (flagAngle d / 2) = Real.sqrt ((2 : ℝ) ^ flagH d / (4 * d)) := by
  obtain ⟨h1, h2⟩ := flag_ratio hd
  have e : flagAngle d / 2 = Real.arcsin (Real.sqrt ((2 : ℝ) ^ flagH d / (4 * d))) := by
    unfold flagAngle; ring
  rw [e]
  refine Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((2 : ℝ) ^ flagH d / (4 * d))]) ?_
  rw [Real.sqrt_le_one]; linarith

/-- **The range of the flag angle**: `θ_d ∈ [π/3, π/2)` for `d ≥ 1`. -/
theorem flagAngle_mem {d : ℕ} (hd : 1 ≤ d) :
    Real.pi / 3 ≤ flagAngle d ∧ flagAngle d < Real.pi / 2 := by
  obtain ⟨h1, h2⟩ := flag_ratio hd
  have hpi := Real.pi_pos
  set a := (2 : ℝ) ^ flagH d / (4 * d) with ha
  have hs1 : 1 / 2 ≤ Real.sqrt a := Real.le_sqrt_of_sq_le (by linarith)
  have hs2 : Real.sqrt a < Real.sqrt 2 / 2 := by
    rw [Real.sqrt_lt' (by positivity), div_pow, Real.sq_sqrt (by norm_num)]; linarith
  have hsa : Real.sqrt a ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have e6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith
  have e4 : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 := by
    rw [← Real.sin_pi_div_four, Real.arcsin_sin] <;> linarith
  have k1 : Real.pi / 6 ≤ Real.arcsin (Real.sqrt a) := by
    rw [← e6]; exact Real.arcsin_le_arcsin hs1
  have k2 : Real.arcsin (Real.sqrt a) < Real.pi / 4 := by
    rw [← e4]
    exact Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg a]) hs2
      (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2])
  unfold flagAngle
  rw [← ha]
  constructor <;> linarith

/-- **The flag angle is the argument of `(2d - 2^h) + i √(2^h(4d - 2^h))`**, a point of modulus
`2d`. -/
theorem flag_point {d : ℕ} (hd : 1 ≤ d) :
    (((2 * d - 2 ^ flagH d : ℝ)) : ℂ) +
        ((Real.sqrt (2 ^ flagH d * (4 * d - 2 ^ flagH d)) : ℝ) : ℂ) * Complex.I =
      (((2 * d : ℝ)) : ℂ) * Complex.exp (((flagAngle d : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨h1, h2⟩ := flag_ratio hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set H : ℝ := 2 ^ flagH d with hH
  set a : ℝ := H / (4 * d) with ha
  set α := Real.arcsin (Real.sqrt a) with hα
  have hsa : Real.sin α = Real.sqrt a := by
    rw [hα]; refine Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) ?_
    rw [Real.sqrt_le_one]; linarith
  have hca : Real.cos α = Real.sqrt (1 - a) := by
    rw [hα, Real.cos_arcsin, Real.sq_sqrt (by linarith)]
  have hθ : flagAngle d = 2 * α := rfl
  have hcos : Real.cos (flagAngle d) = 1 - 2 * a := by
    rw [hθ, Real.cos_two_mul, hca, Real.sq_sqrt (by linarith)]; ring
  have hsin : Real.sin (flagAngle d) = Real.sqrt (H * (4 * d - H)) / (2 * d) := by
    rw [hθ, Real.sin_two_mul, hsa, hca, mul_assoc, ← Real.sqrt_mul (by linarith)]
    have e : a * (1 - a) = H * (4 * d - H) / (4 * d) ^ 2 := by
      rw [ha]; field_simp
    rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
    ring
  have e1 : (2 * d : ℝ) * (1 - 2 * a) = 2 * d - H := by rw [ha]; field_simp; ring
  have e2 : (2 * d : ℝ) * (Real.sqrt (H * (4 * d - H)) / (2 * d)) = Real.sqrt (H * (4 * d - H)) := by
    field_simp
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin, mul_add,
    ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, e1, e2]

/-- **The flag rotation of the interval unitary**: the rotation by the flag angle,
`|0⟩ ↦ cos(θ_d/2)|0⟩ + sin(θ_d/2)|1⟩`, has exactly the flag amplitudes `√(1 - 2^h/(4d))` and
`√(2^h/(4d))`, `h = ⌈log₂ d⌉`, of the attenuated preparation `adOut` of `IntervalUnitary.lean`, for
which one amplification round gives `U_d|0⟩ = |u_d⟩|0⟩` (`intervalU_clean`). -/
theorem flag_rotation_amplitudes {d : ℕ} (hd : 1 ≤ d) :
    Real.sin (flagAngle d / 2) = Real.sqrt ((2 : ℝ) ^ Nat.clog 2 d / (4 * d)) ∧
      Real.cos (flagAngle d / 2) = Real.sqrt (1 - (2 : ℝ) ^ Nat.clog 2 d / (4 * d)) := by
  obtain ⟨h1, h2⟩ := flag_ratio hd
  have e : flagAngle d / 2 = Real.arcsin (Real.sqrt ((2 : ℝ) ^ flagH d / (4 * d))) := by
    unfold flagAngle; ring
  refine ⟨by rw [sin_half_flagAngle hd, flagH_eq_clog], ?_⟩
  rw [e, Real.cos_arcsin, Real.sq_sqrt (by linarith), flagH_eq_clog]

end Flag

/-! ### The flag residue -/

namespace Exec

theorem bisect_lt (prec b : ℕ) : ∀ (j : ℕ) (w : QC), bisect prec b j w < 2 ^ j
  | 0, _ => by simp [bisect]
  | j + 1, w => by
    unfold bisect
    have h1 := bisect_lt prec b j (w * star (rootQ prec (b - j)))
    have h2 := bisect_lt prec b j w
    split_ifs <;> rw [pow_succ] <;> omega

/-- The floor residue at resolution `2^b` lies below `2^b`. -/
theorem angleFloor_lt {prec b : ℕ} (hb : 2 ≤ b) (z : QC) : angleFloor prec b z < 2 ^ b := by
  unfold angleFloor
  have h1 := quadrant_le z
  have h2 := bisect_lt prec b (b - 2) (rotQuad (quadrant z) z)
  have h3 : 2 ^ (b - 2) * 4 = 2 ^ b := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hb]
  have h4 : quadrant z * 2 ^ (b - 2) ≤ 3 * 2 ^ (b - 2) := Nat.mul_le_mul_right _ h1
  linarith

end Exec

section FlagRes

open Exec

/-- The point `(2d - 2^h) + i ⌊2^s √(2^h(4d - 2^h))⌋/2^s` whose argument estimates the flag angle:
the imaginary part is rounded down to `s` fractional bits by an integer square root. -/
def flagZ (s d : ℕ) : QC :=
  ⟨((2 * d - 2 ^ flagH d : ℕ) : ℚ),
    ((Nat.sqrt (2 ^ flagH d * (4 * d - 2 ^ flagH d) * 4 ^ s) : ℕ) : ℚ) / 2 ^ s⟩

/-- **The flag residue** `m_d` in `b` bits: the angle search `angleIdx` at precision `2b + 12` on
`flagZ (2b + 10) d`; `0` for the empty interval. -/
def flagRes (b d : ℕ) : ℕ :=
  if d = 0 then 0 else angleIdx (2 * b + 12) b (flagZ (2 * b + 10) d)

theorem flagRes_lt (b d : ℕ) : flagRes b d < 2 ^ b := by
  unfold flagRes
  split_ifs
  · positivity
  · exact Nat.mod_lt _ (by positivity)

@[simp] theorem flagRes_zero (b : ℕ) : flagRes b 0 = 0 := by simp [flagRes]

theorem flag_aux_E {β u : ℝ} (hu : 4 ≤ u) (hβu : β ≤ u) :
    2 * β * (Real.pi * (28 * (1 / (4096 * u ^ 2)))) ≤ 1 / (16 * u) := by
  have hpi4 := Real.pi_le_four
  have hpi := Real.pi_pos
  have hu0 : 0 < u := by linarith
  have e : 2 * β * (Real.pi * (28 * (1 / (4096 * u ^ 2)))) = 56 * β * Real.pi / (4096 * u ^ 2) := by
    field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : β * Real.pi ≤ u * 4 := mul_le_mul hβu hpi4 hpi.le hu0.le
  have h2 : u * (β * Real.pi) ≤ u * (u * 4) := mul_le_mul_of_nonneg_left h1 hu0.le
  nlinarith

theorem flag_aux_bε {β u : ℝ} (hu : 4 ≤ u) (hβu : β ≤ u) :
    β * (Real.pi * (28 * (1 / (4096 * u ^ 2)))) ≤ Real.pi / 8 := by
  have hu0 : 0 < u := by linarith
  have h : β * (28 * (1 / (4096 * u ^ 2))) ≤ 1 / 8 := by
    rw [show β * (28 * (1 / (4096 * u ^ 2))) = 28 * β / (4096 * u ^ 2) by field_simp,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc β * (Real.pi * (28 * (1 / (4096 * u ^ 2))))
      = Real.pi * (β * (28 * (1 / (4096 * u ^ 2)))) := by ring
    _ ≤ Real.pi * (1 / 8) := mul_le_mul_of_nonneg_left h Real.pi_pos.le
    _ = Real.pi / 8 := by ring

theorem flag_aux_ε {u : ℝ} (hu : 4 ≤ u) : 28 * (1 / (4096 * u ^ 2)) ≤ 1 / 2 := by
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

theorem flag_aux_φ {u : ℝ} (hu : 4 ≤ u) : 4 * (1 / (2 * (1024 * u ^ 2))) ≤ 1 / (16 * u) := by
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

open Complex in
/-- **The accuracy of the stored flag angle** (proof of Lemma D.1, finite gate model): for a
nonempty interval and `b ≥ 2`, the binary turn `2π m_d/2^b` is within `(π + 1/8) 2^{-b}` of the
flag angle `θ_d = 2 arcsin √(2^{h_d}/(4d))`. The square root contributes at most `π 2^{-2b-11}`,
the angle search at most `2^{-b}/16` beyond the rounding `π/2^b`, and the argument does not wrap
because `θ_d ∈ [π/3, π/2)`. -/
theorem flagRes_err {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) :
    |2 * Real.pi * (flagRes b d : ℝ) / 2 ^ b - flagAngle d| ≤ (Real.pi + 1 / 8) / 2 ^ b := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hd0 : d ≠ 0 := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ flagH d := ⟨_, rfl⟩
  have hH1 : d ≤ H := hH ▸ le_two_pow_flagH d
  have hH2 : H < 2 * d := hH ▸ two_pow_flagH_lt hd
  have hHR : (H : ℝ) = 2 ^ flagH d := by rw [hH]; push_cast; ring
  have hH1R : (d : ℝ) ≤ H := by exact_mod_cast hH1
  have hH2R : (H : ℝ) < 2 * d := by exact_mod_cast hH2
  set s := 2 * b + 10 with hs
  set prec := 2 * b + 12 with hprec
  set u : ℝ := 2 ^ b with hu
  have hu4 : 4 ≤ u := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb
    rw [hu]; linarith
  have hbu : (b : ℝ) - 1 ≤ u := by
    have : (b : ℝ) < 2 ^ b := by exact_mod_cast Nat.lt_two_pow_self
    rw [hu]; linarith
  have h2s : (2 : ℝ) ^ s = 1024 * u ^ 2 := by
    rw [hs, hu, show 2 * b + 10 = b * 2 + 10 by ring, pow_add, pow_mul]; norm_num; ring
  have hhp : (1 / 2 : ℝ) ^ prec = 1 / (4096 * u ^ 2) := by
    rw [hprec, hu, _root_.one_div_pow, show 2 * b + 12 = b * 2 + 12 by ring, pow_add, pow_mul]
    norm_num; ring
  -- the integer square root
  set m : ℕ := H * (4 * d - H) * 4 ^ s with hm
  set Yn : ℕ := Nat.sqrt m with hYn
  set Y : ℝ := Real.sqrt ((H : ℝ) * (4 * d - H)) with hY
  have hX0 : (0 : ℝ) ≤ (H : ℝ) * (4 * d - H) := mul_nonneg (by positivity) (by linarith)
  have hm' : (m : ℝ) = (H : ℝ) * (4 * d - H) * (2 ^ s) ^ 2 := by
    have h4 : (4 : ℝ) ^ s = (2 ^ s) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hm]; push_cast [Nat.cast_sub (show H ≤ 4 * d by omega)]; rw [h4]
  have hsq : Real.sqrt (m : ℝ) = Y * 2 ^ s := by
    rw [hm', Real.sqrt_mul hX0, Real.sqrt_sq (by positivity)]
  have hY1 : (Yn : ℝ) ≤ Y * 2 ^ s := by
    rw [← hsq]; exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' m)
  have hY2 : Y * 2 ^ s < Yn + 1 := by
    rw [← hsq, Real.sqrt_lt' (by positivity)]
    have := Nat.lt_succ_sqrt' m
    exact_mod_cast this
  set ε₁ : ℝ := Y - (Yn : ℝ) / 2 ^ s with hε₁
  have hε₁0 : 0 ≤ ε₁ := by
    rw [hε₁, sub_nonneg, div_le_iff₀ (by positivity)]; exact hY1
  have hε₁1 : ε₁ ≤ 1 / 2 ^ s := by
    rw [hε₁, sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]; linarith
  -- the computed point and the ideal point
  set z := flagZ s d with hz
  have hzre : z.re = ((2 * d - H : ℕ) : ℚ) := by rw [hz, flagZ, hH]
  have hzim : z.im = ((Yn : ℕ) : ℚ) / 2 ^ s := by rw [hz, flagZ, hYn, hm, hH]
  have hzC : QC.toC z = (((2 * d - H : ℝ)) : ℂ) + ((((Yn : ℝ) / 2 ^ s : ℝ)) : ℂ) * I := by
    apply Complex.ext
    · rw [show (QC.toC z).re = ((z.re : ℚ) : ℝ) from rfl, hzre]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      push_cast [Nat.cast_sub (show H ≤ 2 * d by omega)]
      ring
    · rw [show (QC.toC z).im = ((z.im : ℚ) : ℝ) from rfl, hzim]
      simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero]
      push_cast
      ring
  set θ := flagAngle d with hθ
  set Z : ℂ := (((2 * d - H : ℝ)) : ℂ) + ((Y : ℝ) : ℂ) * I with hZ
  have hZe : Z = (((2 * d : ℝ)) : ℂ) * exp (((θ : ℝ) : ℂ) * I) := by
    have := flag_point hd
    rw [← hHR] at this
    exact this
  have hZn : ‖Z‖ = 2 * d := by
    rw [hZe, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hZ0 : Z ≠ 0 := by
    intro h; rw [h, norm_zero] at hZn; linarith
  set δ : ℂ := -(((ε₁ : ℝ)) : ℂ) * I / Z with hδ
  have hzZ : QC.toC z = Z * (1 + δ) := by
    rw [hzC, mul_add, mul_one, hδ, mul_div_cancel₀ _ hZ0, hZ, hε₁]
    push_cast; ring
  have hδn : ‖δ‖ ≤ 1 / (2 * 2 ^ s) := by
    have hn : ‖δ‖ = ε₁ / (2 * d) := by
      rw [hδ, norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hε₁0, Complex.norm_I, mul_one, hZn]
    rw [hn, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ε₁ * 2 ^ s ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hε₁1
    calc ε₁ * (2 * 2 ^ s) = 2 * (ε₁ * 2 ^ s) := by ring
      _ ≤ 2 * 1 := by linarith
      _ ≤ 1 * (2 * d) := by linarith
  have hδh : ‖δ‖ ≤ 1 / 2 := hδn.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    linarith)
  set φ := arg (1 + δ) with hφ
  have hφb : |φ| ≤ Real.pi * ‖δ‖ := abs_arg_one_add_le hδh
  have h1δ : (1 + δ) ≠ 0 := by
    intro h
    have : ‖δ‖ = 1 := by rw [show δ = -1 by linear_combination h]; simp
    linarith
  have h1δn : 0 < ‖1 + δ‖ := norm_pos_iff.2 h1δ
  have hzpolar : QC.toC z = (((2 * d * ‖1 + δ‖ : ℝ)) : ℂ) * exp ((((θ + φ) : ℝ) : ℂ) * I) := by
    rw [hzZ, hZe]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (1 + δ)]
    rw [← hφ]
    push_cast
    rw [show ((θ : ℂ) + (φ : ℂ)) * I = (θ : ℂ) * I + (φ : ℂ) * I by ring, Complex.exp_add]
    ring
  have hzn : ‖QC.toC z‖ = 2 * d * ‖1 + δ‖ := by
    rw [hzpolar, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz0 : z ≠ 0 := by
    intro h
    have : ‖QC.toC z‖ = 0 := by rw [h, QC.toC_zero, norm_zero]
    rw [hzn] at this
    have : (0 : ℝ) < 2 * d * ‖1 + δ‖ := by positivity
    linarith
  -- the angle search
  set E : ℝ := 2 * ((b + 1 - 2 : ℕ) : ℝ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) with hE
  have hb1 : ((b + 1 - 2 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [show b + 1 - 2 = b - 1 by omega, Nat.cast_sub (by omega : 1 ≤ b)]; simp
  have hβ0 : (0 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hE16 : E ≤ 1 / (16 * u) := by
    rw [hE, hb1, hhp]; exact flag_aux_E hu4 hbu
  obtain ⟨ψ, hψ1, hψ2, hψ⟩ := angleFloor_spec (prec := prec) (b := b + 1) (z := z) (by omega)
    (by omega) hz0 (by rw [hb1, hhp]; exact flag_aux_bε hu4 hbu)
    (by rw [hhp]; exact flag_aux_ε hu4)
  rw [← hE] at hψ1 hψ2
  set k' := angleFloor prec (b + 1) z with hk'
  have hk'lt : k' < 2 ^ (b + 1) := angleFloor_lt (by omega) z
  have hpow : (2 : ℝ) ^ (b + 1) = 2 * u := by rw [hu, pow_succ]; ring
  have hhalf : 2 * Real.pi / 2 ^ (b + 1) = Real.pi / u := by rw [hpow]; field_simp
  rw [hhalf] at hψ2
  obtain ⟨K, hK⟩ : ∃ K, K = (k' + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨ψ', hψ'1, hψ'2, hrep⟩ : ∃ ψ' : ℝ, -(Real.pi / u + E) ≤ ψ' ∧ ψ' ≤ Real.pi / u + E ∧
      2 * Real.pi * (k' : ℕ) / 2 ^ (b + 1) + ψ = 2 * Real.pi * (K : ℝ) / u + ψ' := by
    have hE0 : 0 ≤ E := by rw [hE]; positivity
    have hpu : 0 < Real.pi / u := by positivity
    rcases Nat.even_or_odd k' with ⟨m', hm'⟩ | ⟨m', hm'⟩
    · refine ⟨ψ, by linarith, by linarith, ?_⟩
      have hKm : K = m' := by omega
      rw [hKm, hm', hpow]; push_cast; field_simp; ring
    · refine ⟨ψ - Real.pi / u, by linarith, by linarith, ?_⟩
      have hKm : K = m' + 1 := by omega
      rw [hKm, hm', hpow]; push_cast; field_simp; ring
  have hKle : K ≤ 2 ^ b := by
    have : k' + 1 ≤ 2 ^ (b + 1) := hk'lt
    rw [pow_succ] at this; omega
  have hKleR : (K : ℝ) ≤ u := by rw [hu]; exact_mod_cast hKle
  -- equal phases
  have hexp : exp ((((θ + φ) : ℝ) : ℂ) * I) =
      exp (((2 * Real.pi * (K : ℝ) / u + ψ' : ℝ) : ℂ) * I) := by
    have h := hψ
    rw [hzn, hzpolar, hrep] at h
    have hc : (((2 * d * ‖1 + δ‖ : ℝ)) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 2 * d * ‖1 + δ‖ := by positivity
      exact_mod_cast this.ne'
    exact mul_left_cancel₀ hc h
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hj' : θ + φ = 2 * Real.pi * (K : ℝ) / u + ψ' + j * (2 * Real.pi) := by
    have := congrArg Complex.im hj
    simpa using this
  -- the sizes of the corrections
  have hφs : |φ| ≤ 1 / (16 * u) := by
    refine hφb.trans ?_
    calc Real.pi * ‖δ‖ ≤ 4 * (1 / (2 * (1024 * u ^ 2))) := by
          rw [← h2s]; exact mul_le_mul hpi4 hδn (norm_nonneg _) (by norm_num)
      _ ≤ 1 / (16 * u) := flag_aux_φ hu4
  have hθm := flagAngle_mem hd
  rw [← hθ] at hθm
  have hpu4 : Real.pi / u ≤ Real.pi / 4 := div_le_div_of_nonneg_left hpi.le (by norm_num) hu4
  have hu16 : 1 / (16 * u) ≤ 1 / 64 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hφa := abs_le.1 hφs
  have hK0 : (0 : ℝ) ≤ 2 * Real.pi * (K : ℝ) / u := by positivity
  have hu0 : 0 < u := by linarith
  have hK2 : 2 * Real.pi * (K : ℝ) / u ≤ 2 * Real.pi := by
    rw [div_le_iff₀ hu0]
    exact mul_le_mul_of_nonneg_left hKleR (by positivity)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hj0 : j = 0 := by
    have hlo : (-1 : ℝ) < j := by
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_right h h2pi.le
      linarith
    have hhi : (j : ℝ) < 1 := by
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_right h h2pi.le
      linarith
    have h1 : (-1 : ℤ) < j := by exact_mod_cast hlo
    have h2 : j < (1 : ℤ) := by exact_mod_cast hhi
    omega
  rw [hj0, Int.cast_zero, zero_mul, add_zero] at hj'
  have hKlt : K < 2 ^ b := by
    have h1 : 2 * Real.pi * (K : ℝ) / u < 2 * Real.pi := by linarith
    rw [div_lt_iff₀ hu0] at h1
    have h2 : (K : ℝ) < u := lt_of_mul_lt_mul_left h1 h2pi.le
    rw [hu] at h2; exact_mod_cast h2
  have hres : flagRes b d = K := by
    simp only [flagRes, hd0, ↓reduceIte]
    rw [angleIdx, ← hs, ← hprec, ← hz, ← hk', ← hK]
    exact Nat.mod_eq_of_lt hKlt
  rw [hres]
  have e : 2 * Real.pi * (K : ℝ) / u - θ = φ - ψ' := by linarith
  rw [e, abs_le]
  have hsum : Real.pi / u + E + 1 / (16 * u) ≤ (Real.pi + 1 / 8) / u := by
    have : E + 1 / (16 * u) ≤ 1 / (8 * u) := by
      have h8 : 1 / (16 * u) + 1 / (16 * u) = 1 / (8 * u) := by field_simp; ring
      linarith
    have h9 : (Real.pi + 1 / 8) / u = Real.pi / u + 1 / (8 * u) := by field_simp
    linarith
  constructor <;> linarith

end FlagRes

/-! ### The complete record and its erasure -/

section Complete

variable {T : Type*} {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {K₁ K₂ Q B Kh b : ℕ}
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem natBits_zero_word (K : ℕ) : natBits K 0 = 0 := by
  funext i
  apply ZMod.val_injective
  rw [natBits_apply]
  simp

/-- **The gate fields** of a record of length `d`: `h_d` in `Kh` bits, then the flag residue in
`b` bits. -/
def gateFields (Kh b d : ℕ) : Fin (Kh + b) → ZMod 2 :=
  Fin.append (natBits Kh (flagH d)) (natBits b (flagRes b d))

@[simp] theorem gateFields_zero (Kh b : ℕ) : gateFields Kh b 0 = 0 := by
  simp [gateFields, natBits_zero_word, append_zero_zero]

/-- The interval width as read by the gates from the gate fields. -/
def hFldG {Kh b : ℕ} (g : Fin (Kh + b) → ZMod 2) : ℕ := bitsNat (splitL g)

/-- The flag residue as read by the gates from the gate fields. -/
def mFldG {Kh b : ℕ} (g : Fin (Kh + b) → ZMod 2) : ℕ := bitsNat (splitR g)

theorem hFldG_gateFields {d : ℕ} (h : flagH d < 2 ^ Kh) :
    hFldG (gateFields Kh b d) = flagH d := by
  rw [hFldG, gateFields, splitL_append, bitsNat_natBits h]

theorem mFldG_gateFields (d : ℕ) : mFldG (gateFields Kh b d) = flagRes b d := by
  rw [mFldG, gateFields, splitR_append, bitsNat_natBits (flagRes_lt b d)]

/-- **The length field of a record word**, read from the index that the word encodes:
`⌊v/B⌋ mod (Q + 1)` for the value `v` of the word (the index of `(l, d, k)` is
`k + B d + (Q + 1) B l`). This is computable, and it is the length of the record for every code
word (`dNum_recCode`). -/
def dNum (K₂ Q B : ℕ) (w : Fin K₂ → ZMod 2) : ℕ := bitsNat w / B % (Q + 1)

theorem index_recT (ρ : RecT Q B) :
    ((Enum.equiv ρ : Fin (Enum.card (RecT Q B))) : ℕ) =
      (ρ.2.2 : ℕ) + B * ((ρ.2.1 : ℕ) + (Q + 1) * (ρ.1 : ℕ)) := by
  obtain ⟨l, d, k⟩ := ρ
  rw [Enum.equiv_prod_val, Enum.equiv_prod_val]
  simp only [Enum.card_prod, Enum.card_fin]
  show (k : ℕ) + B * (d : ℕ) + (Q + 1) * B * (l : ℕ) = _
  ring

@[simp] theorem dNum_zero : dNum K₂ Q B 0 = 0 := by
  have : bitsNat (0 : Fin K₂ → ZMod 2) = 0 := by
    rw [← natBits_zero_word K₂, bitsNat_natBits (Nat.two_pow_pos K₂)]
  simp [dNum, this]

/-- **The complete record word**: the record word of Lemma D.1 followed by the gate fields of the
length that it encodes. -/
def gRec (K₂ Q B Kh b : ℕ) (w : Fin K₂ → ZMod 2) : Fin (K₂ + (Kh + b)) → ZMod 2 :=
  Fin.append w (gateFields Kh b (dNum K₂ Q B w))

/-- Ignoring the gate fields recovers the record word. -/
@[simp] theorem splitL_gRec (w : Fin K₂ → ZMod 2) : splitL (gRec K₂ Q B Kh b w) = w :=
  splitL_append _ _

theorem splitR_gRec (w : Fin K₂ → ZMod 2) :
    splitR (gRec K₂ Q B Kh b w) = gateFields Kh b (dNum K₂ Q B w) := splitR_append _ _

/-- The zero record word (a lookup that returns no record) has zero gate fields. -/
@[simp] theorem gRec_zero : gRec K₂ Q B Kh b 0 = 0 := by
  rw [gRec, dNum_zero, gateFields_zero, append_zero_zero]

variable [NeZero B]

theorem dNum_recCode (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (ρ : RecT Q B) :
    dNum K₂ Q B (recCode K₂ Q B ρ) = (ρ.2.1 : ℕ) := by
  have hlt : ((Enum.equiv ρ : Fin (Enum.card (RecT Q B))) : ℕ) < 2 ^ K₂ := by
    have h1 := (Enum.equiv ρ).2
    have h2 : Enum.card (RecT Q B) = (Q + 1) * (Q + 1) * B := by
      simp only [Enum.card_prod, Enum.card_fin]; ring
    omega
  have hB : 0 < B := NeZero.pos B
  rw [dNum, recCode, enumCode, bitsNat_natBits hlt, index_recT, Nat.add_mul_div_left _ _ hB,
    Nat.div_eq_of_lt ρ.2.2.2, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ρ.2.1.2]

/-- The complete record of a record `(l, d, k)`: its code, then the gate fields of `d`. -/
theorem gRec_recCode (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (ρ : RecT Q B) :
    gRec K₂ Q B Kh b (recCode K₂ Q B ρ) =
      Fin.append (recCode K₂ Q B ρ) (gateFields Kh b (ρ.2.1 : ℕ)) := by
  rw [gRec, dNum_recCode hrec]

/-- The length read by the gate fields is the length decoded by the gates of Lemma D.1, for every
code word. -/
theorem dNum_eq_dFld (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (ρ : RecT Q B) :
    dNum K₂ Q B (recCode K₂ Q B ρ) = dFld K₂ Q B (recCode K₂ Q B ρ) := by
  rw [dNum_recCode hrec, dFld, recDec_recCode hrec]

theorem recCode_zero : recCode K₂ Q B ((0, 0, 0) : RecT Q B) = 0 := by
  have h : ((Enum.equiv ((0, 0, 0) : RecT Q B) : Fin (Enum.card (RecT Q B))) : ℕ) = 0 := by
    rw [index_recT]; simp
  rw [recCode, enumCode, h, natBits_zero_word]

omit [Fintype X] [DecidableEq X] in
/-- **The gate fields read by the elementary circuit**: the complete record of a label `x` with
length `d_x ≤ Q` carries `h_{d_x}` and the flag residue of `d_x`. -/
theorem gRec_fields [Enum X] (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂) (r : Recs X) (x : X)
    (hdQ : r.len x ≤ Q) (hKh : flagH Q < 2 ^ Kh) :
    hFldG (splitR (gRec K₂ Q B Kh b (recCode K₂ Q B (recOfR Q B r x)))) = flagH (r.len x) ∧
      mFldG (splitR (gRec K₂ Q B Kh b (recCode K₂ Q B (recOfR Q B r x)))) =
        flagRes b (r.len x) := by
  have hd : ((recOfR Q B r x).2.1 : ℕ) = r.len x := by
    simp only [recOfR, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hdQ)
  rw [gRec_recCode hrec, splitR_append, hd]
  refine ⟨hFldG_gateFields (lt_of_le_of_lt ?_ hKh), mFldG_gateFields _⟩
  rw [flagH_eq_clog, flagH_eq_clog]
  exact Nat.clog_mono_right 2 hdQ

/-- **The complete word of a lookup**: the label part unchanged, the record part completed. -/
def gWord (K₁ K₂ Q B Kh b : ℕ) (w : Fin (K₁ + K₂) → ZMod 2) :
    Fin (K₁ + (K₂ + (Kh + b))) → ZMod 2 :=
  Fin.append (splitL w) (gRec K₂ Q B Kh b (splitR w))

omit [NeZero B] in
theorem gWord_append (a : Fin K₁ → ZMod 2) (w : Fin K₂ → ZMod 2) :
    gWord K₁ K₂ Q B Kh b (Fin.append a w) = Fin.append a (gRec K₂ Q B Kh b w) := by
  rw [gWord, splitL_append, splitR_append]

omit [NeZero B] in
theorem gWord_zero : gWord K₁ K₂ Q B Kh b (0 : Fin (K₁ + K₂) → ZMod 2) = 0 := by
  rw [gWord, splitL_zero, splitR_zero, gRec_zero, append_zero_zero]

omit [Fintype Tg] [DecidableEq Tg] in
/-- **The two lookups return the same complete record**: at an offset `t` of the interval of the
label `x`, the record part of the first complete word and that of the second complete word at the
label word of `x` coincide, gate fields included. -/
theorem gWord_record_eq [Enum X] {r : Recs X} (hd : ∑ x, r.len x = Q)
    (code : Tg → Fin K₁ → ZMod 2) (lg : X → Tg) {dec : (Fin K₁ → ZMod 2) → X}
    (hdec : ∀ x, dec (code (lg x)) = x) (t : Fin Q) :
    splitR (gWord K₁ K₂ Q B Kh b (wordR₁ K₁ K₂ Q B code r lg t)) =
      splitR (gWord K₁ K₂ Q B Kh b
        (wordR₂ K₁ K₂ Q B dec r (code (lg (ivLabel Enum.equiv r.len hd t))))) := by
  rw [wordR₁, dite_eq_left hd, wordR₂, hdec, gWord_append, gWord_append, splitR_append,
    splitR_append]

omit [Fintype Tg] [DecidableEq Tg] in
/-- **The second lookup erases the complete record**: the record parts of the two complete words
add (bitwise XOR) to zero. -/
theorem gWord_erase [Enum X] {r : Recs X} (hd : ∑ x, r.len x = Q)
    (code : Tg → Fin K₁ → ZMod 2) (lg : X → Tg) {dec : (Fin K₁ → ZMod 2) → X}
    (hdec : ∀ x, dec (code (lg x)) = x) (t : Fin Q) :
    splitR (gWord K₁ K₂ Q B Kh b (wordR₁ K₁ K₂ Q B code r lg t)) +
      splitR (gWord K₁ K₂ Q B Kh b
        (wordR₂ K₁ K₂ Q B dec r (code (lg (ivLabel Enum.equiv r.len hd t))))) = 0 := by
  rw [gWord_record_eq hd code lg hdec t, word_add_self]

variable [NeZero Q]

/-- **Lemma D.1 with the complete record register**: the gates of `stdPrep`, decoding
`(l, d, k)` from the first `K₂` bits of a record register of `K₂ + Kx` bits. -/
noncomputable def stdPrepX (K₁ K₂ Kx Q B : ℕ) [NeZero Q] [NeZero B] (code : Tg → Fin K₁ → ZMod 2)
    (t₁ t₂ : T) : WCirc T (K₁ + (K₂ + Kx)) (PReg Tg K₁ (K₂ + Kx) Q) :=
  prepCirc B (uFam Q) (fun w => lFld K₂ Q B (splitL w)) (fun w => dFld K₂ Q B (splitL w))
    (fun w => kFld K₂ Q B (splitL w)) code t₁ t₂

theorem stdPrepX_queries {Kx : ℕ} (code : Tg → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (stdPrepX K₁ K₂ Kx Q B code t₁ t₂).queries = 2 := prepCirc_queries _ _ _ _ _ _ _ _

theorem stdPrepX_isUnitary {Kx : ℕ} (code : Tg → Fin K₁ → ZMod 2) (t₁ t₂ : T) :
    (stdPrepX K₁ K₂ Kx Q B code t₁ t₂).IsUnitary := prepCirc_isUnitary _ uFam_mem _ _ _ _ _ _

/-- **The preparation with the complete records**: with the complete words of valid records `r`
at the two lookups, the circuit maps the clean scratch to `∑_x e^{2πi k_x/B} √(d_x/Q) |lg x⟩`
with **every** register clean: the label, the padding, the offset and the whole record register,
the gate fields included. -/
theorem stdPrepX_cleanR [Enum X] (code : Tg → Fin K₁ → ZMod 2) (hinj : Function.Injective code)
    {tg₀ : Tg} (hc₀ : code tg₀ = 0) (t₁ t₂ : T) {r : Recs X} (hr : r.Valid Q B)
    {lg : X → Tg} (hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂)
    {dec : (Fin K₁ → ZMod 2) → X} (hdec : ∀ x, dec (code (lg x)) = x)
    (G : T → PReg Tg K₁ (K₂ + (Kh + b)) Q → Fin (K₁ + (K₂ + (Kh + b))) → ZMod 2)
    (h₁ : ∀ t : Fin Q, G t₁ ((tg₀, (0, (0, 0))), t) =
      gWord K₁ K₂ Q B Kh b (wordR₁ K₁ K₂ Q B code r lg t))
    (h₂ : ∀ x, G t₂ ((tg₀, (code (lg x), (0, 0))), 0) =
      gWord K₁ K₂ Q B Kh b (wordR₂ K₁ K₂ Q B dec r (code (lg x)))) :
    (stdPrepX K₁ K₂ (Kh + b) Q B code t₁ t₂).evalW G * ket (pClean tg₀) =
      ∑ x, recAmp Q B r x • ket (pClean (lg x)) := by
  have hd := hr.1
  have h := prepCirc_clean (T := T) (lF := fun w => lFld K₂ Q B (splitL w))
    (dF := fun w => dFld K₂ Q B (splitL w)) (kF := fun w => kFld K₂ Q B (splitL w))
    Enum.equiv B uFam_mem uFam_col code hinj hc₀ t₁ t₂ lg
    r.len hd (fun x => (r.ph x : ℤ))
    (fun x => gRec K₂ Q B Kh b (recCode K₂ Q B (recOfR Q B r x))) ?_ ?_ ?_ G ?_ ?_
  · rw [stdPrepX, h]; rfl
  · intro x
    simp only [splitL_gRec]
    rw [lFld, recDec_recCode hrec]
    simp only [recOfR, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (ivLeft_le _ _ hd _))
  · intro x
    simp only [splitL_gRec]
    rw [dFld, recDec_recCode hrec]
    simp only [recOfR, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (d_le_sum' _ hd x))
  · intro x
    simp only [splitL_gRec]
    rw [kFld, recDec_recCode hrec]
    simp only [recOfR, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (hr.2 x)]
  · intro t
    rw [h₁, wordR₁, dite_eq_left hd, gWord_append]
  · intro x
    rw [h₂, wordR₂, hdec, gWord_append]

end Complete

end LinearQuerySynthesis
