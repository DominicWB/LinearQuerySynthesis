/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.StageProg

set_option autoImplicit false

open scoped Matrix

/-!
# One step of the one-pass scan in integer numerators

For a stored inverse `R` with numerators at scale `2^b` and a row `r` with numerators at scale
`2^c`, the quantities of one step of the scan of Lemma H.1 (`Exec.opStep`) have integer
numerators: `R r†` and `r R` at scale `2^{b+c}` (`v_eq`, `p_eq`), `l` and `q` at scales
`2^{b+2c}` and `2^{2b+2c}` (`opL_eq`, `opQ_eq`), and the acceptance test is the sign of an
integer (`opW_le_iff`). **`opStep_num`**: the next stored inverse has the numerators
`nRe`, `nIm` at scale `2^b`, each a numerator of `R` plus a floor quotient by the positive integer
`D = 16·2^{b+2c} + σ̂ l` with `σ̂ = 16σ = 1 - 16 acc` (`σ` of Lemma H.1).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace SelC

open Exec Exec.OnePass

section Step

variable (s b c : ℕ)

/-- `R` has the numerators `Rr`, `Ri` at scale `2^b`. -/
def RNum (R : Matrix (Fin s) (Fin s) QC) (Rr Ri : ℕ → ℕ → ℤ) : Prop :=
  ∀ a j : Fin s, R a j = ⟨(Rr a j : ℚ) / 2 ^ b, (Ri a j : ℚ) / 2 ^ b⟩

/-- The row `r` has the numerators `Yr`, `Yi` at scale `2^c`. -/
def YNum (r : Matrix Unit (Fin s) QC) (Yr Yi : ℕ → ℤ) : Prop :=
  ∀ j : Fin s, r () j = ⟨(Yr j : ℚ) / 2 ^ c, (Yi j : ℚ) / 2 ^ c⟩

variable (Rr Ri : ℕ → ℕ → ℤ) (Yr Yi : ℕ → ℤ)

/-- The numerators of `R r†`. -/
def vrN (a : ℕ) : ℤ := ∑ j ∈ Finset.range s, (Rr a j * Yr j + Ri a j * Yi j)
def viN (a : ℕ) : ℤ := ∑ j ∈ Finset.range s, (Ri a j * Yr j - Rr a j * Yi j)

/-- The numerators of `r R`. -/
def prN (a : ℕ) : ℤ := ∑ j ∈ Finset.range s, (Yr j * Rr j a - Yi j * Ri j a)
def piN (a : ℕ) : ℤ := ∑ j ∈ Finset.range s, (Yr j * Ri j a + Yi j * Rr j a)

/-- The numerator of `l = r R r†` at scale `2^{b+2c}`. -/
def lN : ℤ := ∑ a ∈ Finset.range s, (prN s Rr Ri Yr Yi a * Yr a + piN s Rr Ri Yr Yi a * Yi a)

/-- The numerator of `q = (r R)(R r†)` at scale `2^{2b+2c}`. -/
def qN : ℤ := ∑ a ∈ Finset.range s,
  (prN s Rr Ri Yr Yi a * vrN s Rr Ri Yr Yi a - piN s Rr Ri Yr Yi a * viN s Rr Ri Yr Yi a)

/-- The acceptance quantity: `w ≤ 1/2` iff it is nonnegative. -/
def xaN : ℤ := 2 ^ (2 * b + 2 * c + 7) - 2 ^ (b + 8) * lN s Rr Ri Yr Yi - qN s Rr Ri Yr Yi

/-- The numerator of the denominator `1 + σ l` at scale `16·2^{b+2c}`: `16·2^{b+2c} + σ̂ l` with `σ̂ = 16σ = 1 - 16 acc`. -/
def dN (acc : ℤ) : ℤ := 16 * 2 ^ (b + 2 * c) + (1 - 16 * acc) * lN s Rr Ri Yr Yi

/-- The real part of `v_lo v̄_hi` at scale `2^{2(b+c)}`. -/
def pN (lo hi : ℕ) : ℤ :=
  vrN s Rr Ri Yr Yi lo * vrN s Rr Ri Yr Yi hi + viN s Rr Ri Yr Yi lo * viN s Rr Ri Yr Yi hi

/-- The imaginary part of `v_lo v̄_hi` at scale `2^{2(b+c)}`. -/
def qiN (lo hi : ℕ) : ℤ :=
  viN s Rr Ri Yr Yi lo * vrN s Rr Ri Yr Yi hi - vrN s Rr Ri Yr Yi lo * viN s Rr Ri Yr Yi hi

/-- **The next stored inverse, real parts.** -/
def nRe (acc : ℤ) (a j : ℕ) : ℤ :=
  if a < j then Rr a j + (-(1 - 16 * acc) * pN s Rr Ri Yr Yi a j) / dN s b c Rr Ri Yr Yi acc
  else if j < a then Rr j a + (-(1 - 16 * acc) * pN s Rr Ri Yr Yi j a) / dN s b c Rr Ri Yr Yi acc
  else Rr a a + (-(1 - 16 * acc) * pN s Rr Ri Yr Yi a a) / dN s b c Rr Ri Yr Yi acc - 2 * s

/-- **The next stored inverse, imaginary parts.** -/
def nIm (acc : ℤ) (a j : ℕ) : ℤ :=
  if a < j then Ri a j + (-(1 - 16 * acc) * qiN s Rr Ri Yr Yi a j) / dN s b c Rr Ri Yr Yi acc
  else if j < a then
    -(Ri j a + (-(1 - 16 * acc) * qiN s Rr Ri Yr Yi j a) / dN s b c Rr Ri Yr Yi acc)
  else 0

end Step

section Ident

variable {s b c : ℕ} {Rr Ri : ℕ → ℕ → ℤ} {Yr Yi : ℕ → ℤ} {R : Matrix (Fin s) (Fin s) QC}
  {r : Matrix Unit (Fin s) QC}

theorem v_eq (hR : RNum s b R Rr Ri) (hY : YNum s c r Yr Yi) (a : Fin s) :
    (R * rᴴ) a () = ⟨(vrN s Rr Ri Yr Yi a : ℚ) / 2 ^ (b + c),
      (viN s Rr Ri Yr Yi a : ℚ) / 2 ^ (b + c)⟩ := by
  apply QC.ext
  · rw [Matrix.mul_apply, ChildC.re_sum, vrN, ← Fin.sum_univ_eq_sum_range]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, hR, hY]
    simp only [QC.mul_re, QC.star_re, QC.star_im]
    rw [pow_add]; field_simp; ring
  · rw [Matrix.mul_apply, ChildC.im_sum, viN, ← Fin.sum_univ_eq_sum_range]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, hR, hY]
    simp only [QC.mul_im, QC.star_re, QC.star_im]
    rw [pow_add]; field_simp; ring

theorem p_eq (hR : RNum s b R Rr Ri) (hY : YNum s c r Yr Yi) (a : Fin s) :
    (r * R) () a = ⟨(prN s Rr Ri Yr Yi a : ℚ) / 2 ^ (b + c),
      (piN s Rr Ri Yr Yi a : ℚ) / 2 ^ (b + c)⟩ := by
  apply QC.ext
  · rw [Matrix.mul_apply, ChildC.re_sum, prN, ← Fin.sum_univ_eq_sum_range]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hR, hY]
    simp only [QC.mul_re]
    rw [pow_add]; field_simp
  · rw [Matrix.mul_apply, ChildC.im_sum, piN, ← Fin.sum_univ_eq_sum_range]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hR, hY]
    simp only [QC.mul_im]
    rw [pow_add]; field_simp

theorem opL_eq (hR : RNum s b R Rr Ri) (hY : YNum s c r Yr Yi) :
    opL R r = (lN s Rr Ri Yr Yi : ℚ) / 2 ^ (b + 2 * c) := by
  rw [opL, Matrix.mul_apply, ChildC.re_sum, lN, ← Fin.sum_univ_eq_sum_range]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_apply, p_eq hR hY, hY]
  simp only [QC.mul_re, QC.star_re, QC.star_im]
  rw [show b + 2 * c = (b + c) + c by ring, pow_add]; field_simp; ring

theorem opQ_eq (hR : RNum s b R Rr Ri) (hY : YNum s c r Yr Yi) :
    opQ R r = (qN s Rr Ri Yr Yi : ℚ) / 2 ^ (2 * b + 2 * c) := by
  rw [opQ, Matrix.mul_apply, ChildC.re_sum, qN, ← Fin.sum_univ_eq_sum_range]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [p_eq hR hY, v_eq hR hY]
  simp only [QC.mul_re]
  rw [show 2 * b + 2 * c = (b + c) + (b + c) by ring, pow_add]; field_simp; ring

theorem opW_eq (hR : RNum s b R Rr Ri) (hY : YNum s c r Yr Yi) :
    opW R r = 1 / 2 - (xaN s b c Rr Ri Yr Yi : ℚ) / (256 * (2 ^ (b + 2 * c) * 2 ^ b)) := by
  rw [opW, opL_eq hR hY, opQ_eq hR hY, xaN]
  have e2 : (2 : ℚ) ^ (2 * b + 2 * c) = 2 ^ (b + 2 * c) * 2 ^ b := by
    rw [← pow_add]; congr 1; ring
  have e1 : (2 : ℚ) ^ (2 * b + 2 * c + 7) = 2 ^ (b + 2 * c) * 2 ^ b * 128 := by
    rw [pow_add, e2]; norm_num
  have e3 : (2 : ℚ) ^ (b + 8) = 2 ^ b * 256 := by rw [pow_add]; norm_num
  push_cast
  rw [e1, e2, e3]
  field_simp
  ring

/-- **The acceptance test is the sign of an integer.** -/
theorem opW_le_iff (hR : RNum s b R Rr Ri) (hY : YNum s c r Yr Yi) :
    opW R r ≤ 1 / 2 ↔ 0 ≤ xaN s b c Rr Ri Yr Yi := by
  have hpos : (0 : ℚ) < 256 * (2 ^ (b + 2 * c) * 2 ^ b) := by positivity
  rw [opW_eq hR hY, sub_le_self_iff, le_div_iff₀ hpos, zero_mul]
  exact_mod_cast Iff.rfl

theorem floor_div_int (n d : ℤ) (hd : 0 < d) : ⌊(n : ℚ) / d⌋ = n / d := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have := Rat.floor_intCast_div_natCast n m
  simpa using this

theorem vv_apply (M : Matrix (Fin s) Unit QC) (lo hi : Fin s) :
    (M * Mᴴ) lo hi = M lo () * star (M hi ()) := by
  rw [Matrix.mul_apply, Fintype.sum_unique]
  rfl

/-- The sign of the step: `opSg w = σ̂/16` with `σ̂ = 1 - 16 acc`. -/
theorem opSg_eq (hR : RNum s b R Rr Ri) (hY : YNum s c r Yr Yi) {acc : ℤ}
    (hacc : acc = if 0 ≤ xaN s b c Rr Ri Yr Yi then 1 else 0) :
    opSg (opW R r) = ((1 - 16 * acc : ℤ) : ℚ) / 16 := by
  rw [opSg]
  split_ifs with h
  · rw [hacc, ite_eq_left ((opW_le_iff hR hY).1 h)]; norm_num
  · rw [hacc, ite_eq_right (fun h' => h ((opW_le_iff hR hY).2 h'))]; norm_num

theorem opT_eq (hR : RNum s b R Rr Ri) (hY : YNum s c r Yr Yi) {acc : ℤ}
    (hacc : acc = if 0 ≤ xaN s b c Rr Ri Yr Yi then 1 else 0)
    (hD : 0 < dN s b c Rr Ri Yr Yi acc) :
    opT R r = ((1 - 16 * acc : ℤ) : ℚ) * 2 ^ (b + 2 * c) / (dN s b c Rr Ri Yr Yi acc : ℚ) := by
  have hD' : (dN s b c Rr Ri Yr Yi acc : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hA : (0 : ℚ) < 2 ^ (b + 2 * c) := by positivity
  have h1 : 1 + ((1 - 16 * acc : ℤ) : ℚ) / 16 * ((lN s Rr Ri Yr Yi : ℚ) / 2 ^ (b + 2 * c)) =
      (dN s b c Rr Ri Yr Yi acc : ℚ) / (16 * 2 ^ (b + 2 * c)) := by
    rw [dN]; push_cast; field_simp
  rw [opT, opSg_eq hR hY hacc, opL_eq hR hY, h1]
  field_simp

/-- **The real part of the Sherman–Morrison update** at scale `2^b`. -/
theorem opPre_re (hR : RNum s b R Rr Ri) (hY : YNum s c r Yr Yi) {acc : ℤ}
    (hacc : acc = if 0 ≤ xaN s b c Rr Ri Yr Yi then 1 else 0)
    (hD : 0 < dN s b c Rr Ri Yr Yi acc) (lo hi : Fin s) :
    (opPre R r lo hi).re * 2 ^ b = (Rr lo hi : ℚ) +
      ((-(1 - 16 * acc) * pN s Rr Ri Yr Yi lo hi : ℤ) : ℚ) / (dN s b c Rr Ri Yr Yi acc : ℚ) := by
  have hD' : (dN s b c Rr Ri Yr Yi acc : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [opPre, Matrix.sub_apply, QC.sub_re, Matrix.smul_apply, smul_eq_mul, vv_apply, QC.mul_re,
    v_eq hR hY, v_eq hR hY, hR, opT_eq hR hY hacc hD]
  simp only [QC.ofQ, QC.mul_re, QC.mul_im, QC.star_re, QC.star_im, pN]
  push_cast
  rw [show (2 : ℚ) ^ (b + 2 * c) = 2 ^ b * 2 ^ c * 2 ^ c by ring,
    show (2 : ℚ) ^ (b + c) = 2 ^ b * 2 ^ c by ring]
  field_simp
  ring

/-- **The imaginary part of the Sherman–Morrison update** at scale `2^b`. -/
theorem opPre_im (hR : RNum s b R Rr Ri) (hY : YNum s c r Yr Yi) {acc : ℤ}
    (hacc : acc = if 0 ≤ xaN s b c Rr Ri Yr Yi then 1 else 0)
    (hD : 0 < dN s b c Rr Ri Yr Yi acc) (lo hi : Fin s) :
    (opPre R r lo hi).im * 2 ^ b = (Ri lo hi : ℚ) +
      ((-(1 - 16 * acc) * qiN s Rr Ri Yr Yi lo hi : ℤ) : ℚ) / (dN s b c Rr Ri Yr Yi acc : ℚ) := by
  have hD' : (dN s b c Rr Ri Yr Yi acc : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [opPre, Matrix.sub_apply, QC.sub_im, Matrix.smul_apply, smul_eq_mul, vv_apply, QC.mul_im,
    v_eq hR hY, v_eq hR hY, hR, opT_eq hR hY hacc hD]
  simp only [QC.ofQ, QC.mul_re, QC.mul_im, QC.star_re, QC.star_im, qiN]
  push_cast
  rw [show (2 : ℚ) ^ (b + 2 * c) = 2 ^ b * 2 ^ c * 2 ^ c by ring,
    show (2 : ℚ) ^ (b + c) = 2 ^ b * 2 ^ c by ring]
  field_simp
  ring

theorem floor_step {x : ℚ} {n N d : ℤ} (hd : 0 < d) (h : x * 2 ^ b = (n : ℚ) + (N : ℚ) / d) :
    ⌊x * 2 ^ b⌋ = n + N / d := by
  rw [h, Int.floor_intCast_add, floor_div_int N d hd]

theorem rndQ_num {x : ℚ} {n : ℤ} (h : ⌊x * 2 ^ b⌋ = n) : rndQ b x = (n : ℚ) / 2 ^ b := by
  rw [rndQ, h]

/-- **The next stored inverse in numerators**: under the acceptance bit `acc` of the step and a
positive denominator, the stored inverse after the step has the numerators `nRe`, `nIm`. -/
theorem opStep_num {ρ : Type*} {X : Matrix ρ (Fin s) QC} {st : OPState ρ s} {i : ρ}
    (hR : RNum s b st.R Rr Ri) (hY : YNum s c (qrow X i) Yr Yi) {acc : ℤ}
    (hacc : acc = if 0 ≤ xaN s b c Rr Ri Yr Yi then 1 else 0)
    (hD : 0 < dN s b c Rr Ri Yr Yi acc) :
    RNum s b (opStep b X st i).R (nRe s b c Rr Ri Yr Yi acc) (nIm s b c Rr Ri Yr Yi acc) := by
  intro a j
  have hre := fun lo hi => floor_step hD (opPre_re hR hY hacc hD lo hi)
  have him := fun lo hi => floor_step hD (opPre_im hR hY hacc hD lo hi)
  simp only [opStep, QArr.get_ofMat_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    hround, Matrix.of_apply]
  rcases lt_trichotomy (a : ℕ) (j : ℕ) with h | h | h
  · have hf : a < j := h
    rw [ite_eq_left hf, Matrix.one_apply_ne (Fin.ne_of_lt hf), nRe, nIm, ite_eq_left h,
      ite_eq_left h]
    apply QC.ext
    · simp only [QC.ofQ, mul_zero, sub_zero, rndC]
      exact rndQ_num (hre a j)
    · simp only [QC.ofQ, mul_zero, sub_zero, rndC]
      exact rndQ_num (him a j)
  · have hf : a = j := Fin.ext h
    subst hf
    rw [ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a), Matrix.one_apply_eq, nRe, nIm,
      ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _),
      ite_eq_right (lt_irrefl _)]
    apply QC.ext
    · simp only [QC.sub_re, QC.ofQ, mul_one]
      rw [rndQ_num (hre a a), opShift, div_pow, one_pow]
      push_cast
      field_simp
    · simp only [QC.sub_im, QC.ofQ, mul_one, sub_zero]
      push_cast
      simp
  · have hf : j < a := h
    rw [ite_eq_right (not_lt.2 hf.le), ite_eq_left hf, Matrix.one_apply_ne (Fin.ne_of_gt hf), nRe,
      nIm, ite_eq_right (not_lt.2 h.le), ite_eq_left h, ite_eq_right (not_lt.2 h.le),
      ite_eq_left h]
    apply QC.ext
    · simp only [QC.ofQ, mul_zero, sub_zero, rndC, QC.star_re]
      exact rndQ_num (hre j a)
    · simp only [QC.ofQ, mul_zero, sub_zero, rndC, QC.star_im]
      rw [rndQ_num (him j a)]
      push_cast
      ring

end Ident

end SelC

end Refined

end LinearQuerySynthesis
