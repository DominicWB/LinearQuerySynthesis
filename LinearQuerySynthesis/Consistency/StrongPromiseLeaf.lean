import LinearQuerySynthesis.Consistency.PromiseQTreeW
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/-! # Input promise: the promise leaves without two implied hypotheses -/

/-! ## Section definitions (`qTree_good_tl_strong`, `qTree_good_tl_of_strong`, `qTreeB_good_tl_strong`, `qTreeB_good_tl_of_strong`) -/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192

namespace LinearQuerySynthesis

namespace Exec

open Matrix

variable {L : ℕ}

/-- `qTree_good_tl` without `hε1 : 28 · 2^(-prec) ≤ 1/2`, which `hprec : 7 ≤ prec` implies, and without `hεZ : εZ ≤ 1/2`, which `hcol3 0` implies when `J ≥ 1` and which is not needed when `J = 0`. -/
theorem qTree_good_tl_strong {Q prec bB bR bZ K P Dτ : ℕ}
    [NeZero Q]
    {d₀ : ℕ}
    (hd0 : 1 ≤ d₀)
    {s : ℕ → ℕ}
    {J : ℕ}
    (hstep : ∀ i < J, 256 ≤ dimR d₀ s (i + 1) ∧ s (i + 1) = dimR d₀ s (i + 1) / 128)
    (hprec : 7 ≤ prec)
    (hbB : 1 ≤ bB)
    (hbε : (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    {εZ : ℝ}
    (hZt : ∀ i < J, ∀ z : Grid (2 ^ K) L,
      ‖cm (phaseQ (s := s (i + 1)) bZ K P z).get - gridPhase P z‖ ≤ εZ)
    {tl : ℕ → ℝ}
    {τ₀ η ν : ℝ}
    (hτ0 : 0 ≤ τ₀)
    (htc : ∀ i ≤ J, tl i ≤ τ₀)
    (hτ1 : τ₀ ≤ 1 / 16)
    (hLτ : (L : ℝ) * τ₀ < 1)
    (htl : ∀ i < J, 16 * tl (i + 1) + (1 / 2 : ℝ) ^ (Dτ + 5 * (i + 1)) ≤ tl i)
    (hcol : ∀ i < J, Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card ((Fin (L + 1) × Fin (dimR d₀ s i)) ⊕ Unit) / Q) +
      (2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR)) ≤ η / 8)
    (hcol3 : ∀ i < J, 2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 3)
    (hterm : Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card (Fin d₀ ⊕ Unit) / Q) + τ₀ / 2 ≤ ν) :
    ∀ i ≤ J, ∀ U ∈ unitaryGroup (Fin (dimR d₀ s i)) ℂ,
      ∀ Uq : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) QC, ‖cm Uq - U‖ ≤ tl i →
        Good (M := 2 ^ K) (L := L) P Q (2 ^ bB) η ν d₀ s i U
          (qTree Q prec bB bR bZ K P Dτ d₀ hd0 s i Uq) := by
  have hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2 := by have h7 : (1 / 2 : ℝ) ^ prec ≤ (1 / 2) ^ 7 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hprec; norm_num at h7 ⊢; linarith
  rcases Nat.eq_zero_or_pos J with hJ0 | hJ
  · subst hJ0
    exact qTree_good_tl (εZ := 0) hd0 hstep hprec hbB hbε hε1 (fun i hi => absurd hi (Nat.not_lt_zero i)) (by norm_num) hτ0 htc hτ1 hLτ htl
      (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun i hi => absurd hi (Nat.not_lt_zero i)) hterm
  · have hεZ : εZ ≤ 1 / 2 := by
      have h3 := hcol3 0 hJ
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      have hA : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith
      have hX : (0 : ℝ) ≤ (1 + s (0 + 1) + dimR d₀ s 0) * (1 / 2 : ℝ) ^ bR := by positivity
      by_contra hc
      have hc' : 1 / 2 < εZ := lt_of_not_ge hc
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ((L : ℝ) + 1))) hτ0,
        mul_nonneg (sq_nonneg ((L : ℝ) + 1)) hX,
        mul_nonneg (sub_nonneg.mpr hA) (le_of_lt (lt_trans (by norm_num) hc'))]
    exact qTree_good_tl hd0 hstep hprec hbB hbε hε1 hZt hεZ hτ0 htc hτ1 hLτ htl hcol hcol3 hterm

theorem qTree_good_tl_of_strong {Q prec bB bR bZ K P Dτ : ℕ}
    [NeZero Q]
    {d₀ : ℕ}
    (hd0 : 1 ≤ d₀)
    {s : ℕ → ℕ}
    {J : ℕ}
    (hstep : ∀ i < J, 256 ≤ dimR d₀ s (i + 1) ∧ s (i + 1) = dimR d₀ s (i + 1) / 128)
    (hprec : 7 ≤ prec)
    (hbB : 1 ≤ bB)
    (hbε : (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (_hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2)
    {εZ : ℝ}
    (hZt : ∀ i < J, ∀ z : Grid (2 ^ K) L,
      ‖cm (phaseQ (s := s (i + 1)) bZ K P z).get - gridPhase P z‖ ≤ εZ)
    (_hεZ : εZ ≤ 1 / 2)
    {tl : ℕ → ℝ}
    {τ₀ η ν : ℝ}
    (hτ0 : 0 ≤ τ₀)
    (htc : ∀ i ≤ J, tl i ≤ τ₀)
    (hτ1 : τ₀ ≤ 1 / 16)
    (hLτ : (L : ℝ) * τ₀ < 1)
    (htl : ∀ i < J, 16 * tl (i + 1) + (1 / 2 : ℝ) ^ (Dτ + 5 * (i + 1)) ≤ tl i)
    (hcol : ∀ i < J, Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card ((Fin (L + 1) × Fin (dimR d₀ s i)) ⊕ Unit) / Q) +
      (2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR)) ≤ η / 8)
    (hcol3 : ∀ i < J, 2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 3)
    (hterm : Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card (Fin d₀ ⊕ Unit) / Q) + τ₀ / 2 ≤ ν) :
    ∀ i ≤ J, ∀ U ∈ unitaryGroup (Fin (dimR d₀ s i)) ℂ,
      ∀ Uq : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) QC, ‖cm Uq - U‖ ≤ tl i →
        Good (M := 2 ^ K) (L := L) P Q (2 ^ bB) η ν d₀ s i U
          (qTree Q prec bB bR bZ K P Dτ d₀ hd0 s i Uq) :=
  qTree_good_tl_strong hd0 hstep hprec hbB hbε hZt hτ0 htc hτ1 hLτ htl hcol hcol3 hterm

example : @qTree_good_tl_of_strong = @qTree_good_tl := rfl

end Exec

namespace Refined

namespace Bin

open Matrix Exec

section Good

variable {L nR : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

/-- `qTreeB_good_tl` without `hε1 : 28 · 2^(-prec) ≤ 1/2`, which `hprec : 7 ≤ prec` implies, and without `hεZ : εZ ≤ 1/2`, which `hcol3 0` implies when `J ≥ 1` and which is not needed when `J = 0`. -/
theorem qTreeB_good_tl_strong (sel : RowSelector)
    (Kf : (s : ℕ) → Code 𝔽 s nR)
    {Q prec bB bR bZ Dτ : ℕ}
    [NeZero Q]
    {d₀ : ℕ}
    (hd0 : 1 ≤ d₀)
    {s : ℕ → ℕ}
    {J : ℕ}
    (hstep : ∀ i < J, 256 ≤ dimR d₀ s (i + 1) ∧ s (i + 1) = dimR d₀ s (i + 1) / 128)
    (hprec : 7 ≤ prec)
    (hbB : 1 ≤ bB)
    (hbε : (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    {εZ : ℝ}
    (hZt : ∀ i < J, ∀ z : BGrid L nR,
      ‖cm (phaseQB bZ (Kf (s (i + 1))) z).get -
        Refined.binPhase (Kf (s (i + 1))).coord (Kf (s (i + 1))).α z‖ ≤ εZ)
    {tl : ℕ → ℝ}
    {τ₀ η ν : ℝ}
    (hτ0 : 0 ≤ τ₀)
    (htc : ∀ i ≤ J, tl i ≤ τ₀)
    (hτ1 : τ₀ ≤ 1 / 16)
    (hLτ : (L : ℝ) * τ₀ < 1)
    (htl : ∀ i < J, 16 * tl (i + 1) + (1 / 2 : ℝ) ^ (Dτ + 5 * (i + 1)) ≤ tl i)
    (hcol : ∀ i < J, Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card ((Fin (L + 1) × Fin (dimR d₀ s i)) ⊕ Unit) / Q) +
      (2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR)) ≤ η / 8)
    (hcol3 : ∀ i < J, 2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 3)
    (hterm : Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card (Fin d₀ ⊕ Unit) / Q) + τ₀ / 2 ≤ ν) :
    ∀ i ≤ J, ∀ U ∈ unitaryGroup (Fin (dimR d₀ s i)) ℂ,
      ∀ Uq : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) QC, ‖cm Uq - U‖ ≤ tl i →
        Good (L := L) (nR := nR) Q (2 ^ bB) η ν Kf d₀ s i U
          (qTreeB sel Q prec bB bR bZ Dτ Kf d₀ hd0 s i Uq) := by
  have hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2 := by have h7 : (1 / 2 : ℝ) ^ prec ≤ (1 / 2) ^ 7 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hprec; norm_num at h7 ⊢; linarith
  rcases Nat.eq_zero_or_pos J with hJ0 | hJ
  · subst hJ0
    exact qTreeB_good_tl (εZ := 0) sel Kf hd0 hstep hprec hbB hbε hε1 (fun i hi => absurd hi (Nat.not_lt_zero i)) (by norm_num) hτ0 htc hτ1 hLτ htl
      (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun i hi => absurd hi (Nat.not_lt_zero i)) hterm
  · have hεZ : εZ ≤ 1 / 2 := by
      have h3 := hcol3 0 hJ
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      have hA : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith
      have hX : (0 : ℝ) ≤ (1 + s (0 + 1) + dimR d₀ s 0) * (1 / 2 : ℝ) ^ bR := by positivity
      by_contra hc
      have hc' : 1 / 2 < εZ := lt_of_not_ge hc
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ((L : ℝ) + 1))) hτ0,
        mul_nonneg (sq_nonneg ((L : ℝ) + 1)) hX,
        mul_nonneg (sub_nonneg.mpr hA) (le_of_lt (lt_trans (by norm_num) hc'))]
    exact qTreeB_good_tl sel Kf hd0 hstep hprec hbB hbε hε1 hZt hεZ hτ0 htc hτ1 hLτ htl hcol hcol3 hterm

theorem qTreeB_good_tl_of_strong (sel : RowSelector)
    (Kf : (s : ℕ) → Code 𝔽 s nR)
    {Q prec bB bR bZ Dτ : ℕ}
    [NeZero Q]
    {d₀ : ℕ}
    (hd0 : 1 ≤ d₀)
    {s : ℕ → ℕ}
    {J : ℕ}
    (hstep : ∀ i < J, 256 ≤ dimR d₀ s (i + 1) ∧ s (i + 1) = dimR d₀ s (i + 1) / 128)
    (hprec : 7 ≤ prec)
    (hbB : 1 ≤ bB)
    (hbε : (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (_hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2)
    {εZ : ℝ}
    (hZt : ∀ i < J, ∀ z : BGrid L nR,
      ‖cm (phaseQB bZ (Kf (s (i + 1))) z).get -
        Refined.binPhase (Kf (s (i + 1))).coord (Kf (s (i + 1))).α z‖ ≤ εZ)
    (_hεZ : εZ ≤ 1 / 2)
    {tl : ℕ → ℝ}
    {τ₀ η ν : ℝ}
    (hτ0 : 0 ≤ τ₀)
    (htc : ∀ i ≤ J, tl i ≤ τ₀)
    (hτ1 : τ₀ ≤ 1 / 16)
    (hLτ : (L : ℝ) * τ₀ < 1)
    (htl : ∀ i < J, 16 * tl (i + 1) + (1 / 2 : ℝ) ^ (Dτ + 5 * (i + 1)) ≤ tl i)
    (hcol : ∀ i < J, Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card ((Fin (L + 1) × Fin (dimR d₀ s i)) ⊕ Unit) / Q) +
      (2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR)) ≤ η / 8)
    (hcol3 : ∀ i < J, 2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 3)
    (hterm : Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card (Fin d₀ ⊕ Unit) / Q) + τ₀ / 2 ≤ ν) :
    ∀ i ≤ J, ∀ U ∈ unitaryGroup (Fin (dimR d₀ s i)) ℂ,
      ∀ Uq : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) QC, ‖cm Uq - U‖ ≤ tl i →
        Good (L := L) (nR := nR) Q (2 ^ bB) η ν Kf d₀ s i U
          (qTreeB sel Q prec bB bR bZ Dτ Kf d₀ hd0 s i Uq) :=
  qTreeB_good_tl_strong sel Kf hd0 hstep hprec hbB hbε hZt hτ0 htc hτ1 hLτ htl hcol hcol3 hterm

example : @qTreeB_good_tl_of_strong = @qTreeB_good_tl := rfl

end Good

end Bin

end Refined

end LinearQuerySynthesis
