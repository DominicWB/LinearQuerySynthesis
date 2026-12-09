import LinearQuerySynthesis.RandomSubcubic.DyadicM10b
import LinearQuerySynthesis.RandomSubcubic.FeedbackM10b

/-!
# A total fast-multiplier value semantics for the feedback kernel

The common denominator of a rectangular Gaussian-rational array is computed
by least common multiple. If its inputs already lie on a specified dyadic
grid then this LCM divides that grid's denominator; it cannot grow with the
number of entries just because the same denominator is repeated.

This file is an exact-value bridge. It does not assert a bit-cost bound for
general rational arrays or charge repeated evaluation of matrix functions.
-/

namespace LinearQuerySynthesis.RandomSubcubic.ExactQArr
open Exec Bilinear DyadicM10b

/-- One common denominator for real and imaginary parts of every entry. -/
def common {a b : ℕ} (A : QArr a b) : ℕ :=
  Finset.univ.lcm fun ij : Fin a × Fin b =>
    (A.get ij.1 ij.2).re.den.lcm (A.get ij.1 ij.2).im.den

theorem common_ne {a b : ℕ} (A : QArr a b) : common A ≠ 0 :=
  Finset.lcm_ne_zero_iff.mpr fun i _ =>
    Nat.lcm_ne_zero (A.get i.1 i.2).re.den_nz (A.get i.1 i.2).im.den_nz

theorem den_dvd_common {a b : ℕ} (A : QArr a b) (i : Fin a) (j : Fin b) :
    (A.get i j).re.den ∣ common A ∧ (A.get i j).im.den ∣ common A := by
  let f := fun ij : Fin a × Fin b => (A.get ij.1 ij.2).re.den.lcm (A.get ij.1 ij.2).im.den
  have hd : f (i,j) ∣ common A := Finset.dvd_lcm (f := f) (Finset.mem_univ (i,j))
  exact ⟨Nat.dvd_trans (Nat.dvd_lcm_left _ _) hd, Nat.dvd_trans (Nat.dvd_lcm_right _ _) hd⟩

/-- In particular take D=2^b when all inputs are b-bit dyadics. -/
theorem common_dvd {a b : ℕ} (A : QArr a b) (D : ℕ)
    (h : ∀ i j, (A.get i j).re.den ∣ D ∧ (A.get i j).im.den ∣ D) :
    common A ∣ D :=
  Finset.lcm_dvd fun i _ => Nat.lcm_dvd (h i.1 i.2).1 (h i.1 i.2).2

private theorem scale_integral (D : ℕ) (x : ℚ) (h : x.den ∣ D) :
    ∃ z : ℤ, (D : ℚ) * x = z := by
  obtain ⟨m,rfl⟩ := h
  refine ⟨(m:ℤ)*x.num, ?_⟩
  have he := Rat.num_div_den x
  have hn : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hnum : x * (x.den : ℚ) = x.num := (eq_div_iff hn).mp he.symm
  push_cast
  rw [← hnum]
  ring

/-- Scalar multiplication followed by materialisation in the baseline array API. -/
def scale {a b : ℕ} (d : ℚ) (A : QArr a b) : QArr a b :=
  QArr.ofMat (QC.ofQ d • A.get)

private theorem scale_grid {a b : ℕ} (A : QArr a b) :
    rndM 0 (scale (common A) A).get = (scale (common A) A).get := by
  simp only [scale, QArr.get_ofMat]
  funext i j
  have hr := scale_integral (common A) (A.get i j).re (den_dvd_common A i j).1
  have hi := scale_integral (common A) (A.get i j).im (den_dvd_common A i j).2
  obtain ⟨zr,er⟩ := hr
  obtain ⟨zi,ei⟩ := hi
  change rndC 0 (QC.ofQ _ * _) = (QC.ofQ _ * _)
  rw [QC.ofQ_mul]
  simp [rndC, rndQ, er, ei]

private theorem ofQ_mul (x y : ℚ) : QC.ofQ (x*y) = QC.ofQ x * QC.ofQ y := by
  rw [QC.ofQ_mul]
  simp [QC.ofQ]

/-- Unconditional rectangular product. The padded height is the least one
covering all three dimensions. -/
def product {k r a b c : ℕ} (q : Scheme k r) (hk : 1 < k) (A : QArr a b) (B : QArr b c) : QArr a c :=
  let L := max a (max b c)
  let h := Nat.clog k L
  have H : L ≤ k^h := Nat.le_pow_clog hk L
  have ha := (Nat.le_max_left a (max b c)).trans H
  have hc := ((Nat.le_max_right b c).trans (Nat.le_max_right a (max b c))).trans H
  scale (((common A : ℚ) * (common B : ℚ))⁻¹)
    (arrayProduct q h ha hc 0 0 (scale (common A) A) (scale (common B) B))

/-- Same stored output as materialising the exact matrix product, so this also
supplies literal array equality (not only equality at valid indices). -/
theorem product_eq {k r a b c : ℕ} (q : Scheme k r) (hq : BaseIdentity q) (hk : 1 < k)
    (A : QArr a b) (B : QArr b c) :
    product q hk A B = QArr.ofMat (A.get * B.get) := by
  let L := max a (max b c)
  have H : L ≤ k^(Nat.clog k L) := Nat.le_pow_clog hk L
  have hb := ((Nat.le_max_left b c).trans (Nat.le_max_right a (max b c))).trans H
  unfold product
  dsimp only
  unfold scale
  apply congrArg QArr.ofMat
  change QC.ofQ _ • (arrayProduct q (Nat.clog k L)
    ((Nat.le_max_left a (max b c)).trans H)
    (((Nat.le_max_right b c).trans (Nat.le_max_right a (max b c))).trans H)
    0 0 (scale (common A) A) (scale (common B) B)).get = _
  rw [arrayProduct_get_exact q hq _ _ hb _ 0 0 _ _ (scale_grid A) (scale_grid B)]
  unfold scale
  rw [QArr.get_ofMat, QArr.get_ofMat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  have ha0 : (common A : ℚ) ≠ 0 := by exact_mod_cast common_ne A
  have hb0 : (common B : ℚ) ≠ 0 := by exact_mod_cast common_ne B
  have hs : QC.ofQ (((common A : ℚ)*(common B : ℚ))⁻¹) * QC.ofQ (common A) * QC.ofQ (common B) = 1 := by
    rw [← ofQ_mul, ← ofQ_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero ha0 hb0)]
    rfl
  rw [hs, one_smul]

/-- The manuscript's exact Horner kernel, replacing the multiplication field
at every call by the rectangular rank-formula computation. -/
def fastKernel {k r : ℕ} (q : Scheme k r) (hk : 1 < k) : Feedback.Kernel QArr :=
  {FeedbackM10b.qExact with mul := fun A B => product q hk A B}

/-- Exact simulation on *all* arrays, so also for all the intermediate
arrays in the feedback loop. No assumption on precision is required for
this value-level equality. -/
theorem kernel_eq {k r : ℕ} (q : Scheme k r) (hq : BaseIdentity q) (hk : 1 < k) :
    fastKernel q hk = FeedbackM10b.qExact := by
  have e : (@product k r · · · q hk) = (@FeedbackM10b.qExact.mul) := by
    funext a b c A B
    exact product_eq q hq hk A B
  exact congrArg (fun (m : (a b c : ℕ) → QArr a b → QArr b c → QArr a c) =>
    {FeedbackM10b.qExact with mul := fun {a b c} A B => m a b c A B}) e

/-- Equality of the full returned array and multiplication-call count. -/
theorem feedback_eq {k r s d : ℕ} (q : Scheme k r) (hq : BaseIdentity q) (hk : 1 < k)
    (A : QArr d d) (B : QArr d s) (C : QArr s d) (D Z : QArr s s) (n : ℕ) :
    Feedback.run (fastKernel q hk) A B C D Z n =
      Feedback.run FeedbackM10b.qExact A B C D Z n := by
  rw [kernel_eq q hq hk]

end LinearQuerySynthesis.RandomSubcubic.ExactQArr
