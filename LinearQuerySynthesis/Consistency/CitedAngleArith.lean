import LinearQuerySynthesis.FbCirc.IsqrtCirc
import LinearQuerySynthesis.PaperRoute.S5.FlagRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Theorem F.1: error bounds for the flag-angle arithmetic
-/

/-!
## Arithmetic overview

The angles of `FlagRotProof.FlagAngleArith` are computed with the package's own let-program
blocks, with no division and no arcsine series:

* the modulus `|a|` by the integer square root block `SqC.Sq` (`SqC.SIn.sqrt_val`: the block
  returns `Nat.sqrt N`), on `N = (X² + Y²) 4^t`;
* each angle as the argument of a point with nonnegative coordinates, by the angle search block
  `AngC.Ang` (`AngC.AIn.floor_val`: the block returns `Exec.angleFloor`): the acute angle is
  `arg(max(|X|,|Y|) + i min(|X|,|Y|))`, the clipped angle is `arg(c + i s)` with
  `s = min(⌊2^t |X + iY|⌋, 3·2^(Q-2))` and `c = ⌊√(4^Q - s²)⌋`, `Q = P + t`.

Main bounds proved here:

* **`sqrt_step`**: the square-root step. `Nat.sqrt((X² + Y²) 4^t) / 2^(P+t)` is within
  `2^{-(P+t)}` of the modulus of the encoded value `(X + iY)/2^P`;
* **`angleFloor_arg`**: the angle step (the crux). For a point with positive real and nonnegative
  imaginary part, `2π · angleFloor / 2^B` is within `2π/2^B + E` of its argument, in radians, with
  `E = 2(B-2)π·28·2^{-prec}` (from `Exec.angleFloor_spec`; the content is that no multiple of `2π`
  is lost);
* **`abs_arcsin_sub_le`**: `arcsin` is `5/3`-Lipschitz on `[0, 4/5]`, which transfers the error of
  the square roots to the clipped angle.
-/

namespace LinearQuerySynthesis

namespace Sec6

namespace FlagAngleProof

open Exec

/-- **The square-root step.** For integer components `X, Y` (the two's complement integers of a
value word with `P` fractional bits) and `t` extra bits, the integer square root of
`(X² + Y²) 4^t` divided by `2^(P+t)` is within `2^{-(P+t)}` of `|X + iY| / 2^P`. -/
theorem sqrt_step (X Y : ℤ) (P t : ℕ) :
    |(Nat.sqrt ((X.natAbs ^ 2 + Y.natAbs ^ 2) * 4 ^ t) : ℝ) / 2 ^ (P + t) -
      ‖(⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ)‖| ≤ 1 / 2 ^ (P + t) := by
  set N := (X.natAbs ^ 2 + Y.natAbs ^ 2) * 4 ^ t with hN
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have ht : (0 : ℝ) < 2 ^ t := by positivity
  have hS : (0 : ℝ) ≤ (X : ℝ) ^ 2 + (Y : ℝ) ^ 2 := by positivity
  have hNr : (N : ℝ) = ((X : ℝ) ^ 2 + (Y : ℝ) ^ 2) * (2 ^ t) ^ 2 := by
    rw [hN]
    push_cast
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, sq_abs, sq_abs,
      show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 t, pow_mul]
  have hsqN : Real.sqrt N = Real.sqrt ((X : ℝ) ^ 2 + (Y : ℝ) ^ 2) * 2 ^ t := by
    rw [hNr, Real.sqrt_mul hS, Real.sqrt_sq ht.le]
  have hnorm : ‖(⟨(X : ℝ) / 2 ^ P, (Y : ℝ) / 2 ^ P⟩ : ℂ)‖ =
      Real.sqrt ((X : ℝ) ^ 2 + (Y : ℝ) ^ 2) / 2 ^ P := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    show Real.sqrt (((X : ℝ) / 2 ^ P) ^ 2 + ((Y : ℝ) / 2 ^ P) ^ 2) = _
    rw [show ((X : ℝ) / 2 ^ P) ^ 2 + ((Y : ℝ) / 2 ^ P) ^ 2 =
        ((X : ℝ) ^ 2 + (Y : ℝ) ^ 2) / (2 ^ P) ^ 2 by field_simp,
      Real.sqrt_div hS, Real.sqrt_sq hp.le]
  have h1 : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have h2 : Real.sqrt N < Nat.sqrt N + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have e : (Nat.sqrt N : ℝ) / 2 ^ (P + t) - Real.sqrt ((X : ℝ) ^ 2 + (Y : ℝ) ^ 2) / 2 ^ P =
      ((Nat.sqrt N : ℝ) - Real.sqrt N) / 2 ^ (P + t) := by
    rw [hsqN, pow_add]; field_simp
  rw [hnorm, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (P + t)),
    div_le_div_iff_of_pos_right (by positivity), abs_le]
  constructor <;> linarith

theorem bisect_lt' (prec B : ℕ) : ∀ (r : ℕ) (w : QC), bisect prec B r w < 2 ^ r
  | 0, _ => by simp [bisect]
  | r + 1, w => by
    rw [bisect]; have := bisect_lt' prec B r; rw [pow_succ]
    split_ifs
    · have := this (w * star (rootQ prec (B - r))); omega
    · have := this w; omega

/-- **The angle step.** For a Gaussian rational `z` with positive real and nonnegative imaginary
part, the floor residue of the package's angle search, read in radians, is within one step
`2π/2^B` plus the accumulated root error of `arg z`. -/
theorem angleFloor_arg {prec B : ℕ} (hprec : 7 ≤ prec) (hB : 2 ≤ B) {z : QC}
    (hre : 0 < z.re) (him : 0 ≤ z.im)
    (hbε : (B - 2 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2) :
    |2 * Real.pi * (angleFloor prec B z : ℕ) / 2 ^ B - Complex.arg (QC.toC z)| ≤
      2 * Real.pi / 2 ^ B + 2 * (B - 2 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) := by
  have hpi := Real.pi_pos
  have hz : z ≠ 0 := by
    intro h
    rw [h] at hre
    exact lt_irrefl _ hre
  obtain ⟨ψ, h1, h2, h3⟩ := angleFloor_spec hprec hB hz hbε hε1
  have hq : quadrant z = 0 := by
    unfold quadrant
    rw [ite_eq_left ⟨hre, him⟩]
  have hk : angleFloor prec B z + 1 ≤ 2 ^ (B - 2) := by
    unfold angleFloor
    rw [hq, zero_mul, zero_add]
    exact bisect_lt' prec B (B - 2) _
  have hkr : ((angleFloor prec B z : ℕ) : ℝ) + 1 ≤ 2 ^ (B - 2) := by exact_mod_cast hk
  have h2B : (2 : ℝ) ^ B = 4 * 2 ^ (B - 2) := by
    have e : B = (B - 2) + 2 := by omega
    conv_lhs => rw [e, pow_add]
    ring
  have hpB : (0 : ℝ) < 2 ^ (B - 2) := by positivity
  set k : ℝ := ((angleFloor prec B z : ℕ) : ℝ) with hkdef
  have hk0 : 0 ≤ k := by positivity
  set a : ℝ := 2 * Real.pi * k / 2 ^ B with hadef
  have ha0 : 0 ≤ a := by positivity
  have hstep : a + 2 * Real.pi / 2 ^ B ≤ Real.pi / 2 := by
    rw [hadef, h2B, ← add_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hnorm : 0 < ‖QC.toC z‖ := by
    refine norm_pos_iff.2 fun h => hz (QC.toC_injective ?_)
    rw [h, QC.toC_zero]
  have harg : Complex.arg (QC.toC z) = a + ψ := by
    conv_lhs => rw [h3]
    exact arg_polar hnorm ⟨by linarith, by linarith⟩
  have hsp : 0 ≤ 2 * Real.pi / 2 ^ B := by positivity
  rw [harg, abs_le]
  constructor <;> linarith

/-- `arcsin` is `5/3`-Lipschitz on `[0, 4/5]`. -/
theorem abs_arcsin_sub_le {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 4 / 5) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 4 / 5) : |Real.arcsin u - Real.arcsin v| ≤ 5 / 3 * |u - v| := by
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) (4 / 5), DifferentiableAt ℝ Real.arcsin x := fun x hx =>
    Real.differentiableAt_arcsin.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hb : ∀ x ∈ Set.Icc (0 : ℝ) (4 / 5), ‖deriv Real.arcsin x‖ ≤ 5 / 3 := by
    intro x hx
    rw [Real.deriv_arcsin]
    show ‖1 / Real.sqrt (1 - x ^ 2)‖ ≤ 5 / 3
    have h35 : (3 / 5 : ℝ) ≤ Real.sqrt (1 - x ^ 2) := by
      rw [Real.le_sqrt' (by norm_num)]
      nlinarith [hx.1, hx.2]
    have hpos : (0 : ℝ) < Real.sqrt (1 - x ^ 2) := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ hpos]
    linarith
  have h := (convex_Icc (0 : ℝ) (4 / 5)).norm_image_sub_le_of_norm_deriv_le hd hb
    (x := v) (y := u) ⟨hv0, hv1⟩ ⟨hu0, hu1⟩
  simpa [Real.norm_eq_abs] using h

end FlagAngleProof

end Sec6

end LinearQuerySynthesis
