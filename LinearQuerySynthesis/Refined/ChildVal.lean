/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ChildProg

/-!
# The values of the feedback program are the evaluator's numerators

For a stored matrix `V` whose entries are the numerators `vr`, `vi` over `2^e` (rows and columns
`i` and `k + j`) and phases `Z̃` with numerators `zr`, `zi` over `2^q`:

* `pRe_eq`, `cRe_eq`: the rounded block `M̂` and `Ĉ` of `CholE.feedbackC` have the numerators of
  blocks `P` and `C`; `gF_gRe`, `gF_gIm` etc.: the normal equations are those of block `G`;
* `xC_eq`: the solution read by `CholE.solveC` is the back substitution of the Cholesky program on
  these normal equations;
* **`feedbackC_num`**: the child matrix `CholE.feedbackC b f V Z̃` has the numerators `fRv`, `fIv`
  of block `F` over `2^b`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace ChildC

open SLC XC CholC CholE Exec Matrix

/-- The real part as an additive map. -/
def reHom : QC →+ ℚ where
  toFun := QC.re
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The imaginary part as an additive map. -/
def imHom : QC →+ ℚ where
  toFun := QC.im
  map_zero' := rfl
  map_add' _ _ := rfl

theorem re_sum {ι : Type*} (S : Finset ι) (g : ι → QC) : (∑ l ∈ S, g l).re = ∑ l ∈ S, (g l).re :=
  map_sum reHom g S

theorem im_sum {ι : Type*} (S : Finset ι) (g : ι → QC) : (∑ l ∈ S, g l).im = ∑ l ∈ S, (g l).im :=
  map_sum imHom g S

/-- `⌊(n / 2^a) 2^c⌋ = n 2^c / 2^a`. -/
theorem floor_scale (n : ℤ) (a c : ℕ) : ⌊(n : ℚ) / 2 ^ a * 2 ^ c⌋ = n * 2 ^ c / 2 ^ a := by
  have h : (n : ℚ) / 2 ^ a * 2 ^ c = ((n * 2 ^ c : ℤ) : ℚ) / ((2 ^ a : ℕ) : ℚ) := by
    push_cast; ring
  rw [h, Rat.floor_intCast_div_natCast]
  push_cast; rfl

section Num

variable {k s e q : ℕ} {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {Zt : QArr s s}
  {vr vi zr zi : ℕ → ℕ → ℤ}

/-- The position of a row or column of the stored matrix. -/
def ix : Fin k ⊕ Fin s → ℕ := Sum.elim (fun i => (i : ℕ)) (fun j => k + (j : ℕ))

/-- The stored matrix is given by its numerators at scale `2^e`. -/
def VNum (e : ℕ) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (vr vi : ℕ → ℕ → ℤ) : Prop :=
  ∀ x y, V x y = ⟨(vr (ix x) (ix y) : ℚ) / 2 ^ e, (vi (ix x) (ix y) : ℚ) / 2 ^ e⟩

/-- The phases are given by their numerators at scale `2^q`. -/
def ZNum (q : ℕ) (Zt : QArr s s) (zr zi : ℕ → ℕ → ℤ) : Prop :=
  ∀ l m : Fin s, Zt.get l m = ⟨(zr l m : ℚ) / 2 ^ q, (zi l m : ℚ) / 2 ^ q⟩

theorem M_re (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) (i j : Fin s) :
    ((V.toBlocks₂₂ * Zt.get) i j).re = (mRv k s vr vi zr zi i j : ℚ) / 2 ^ (e + q) := by
  rw [Matrix.mul_apply, re_sum, mRv, ← Fin.sum_univ_eq_sum_range]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.toBlocks₂₂, Matrix.of_apply, hV, hZ]
  simp only [QC.mul_re, ix, Sum.elim_inr]
  rw [pow_add]; field_simp

theorem M_im (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) (i j : Fin s) :
    ((V.toBlocks₂₂ * Zt.get) i j).im = (mIv k s vr vi zr zi i j : ℚ) / 2 ^ (e + q) := by
  rw [Matrix.mul_apply, im_sum, mIv, ← Fin.sum_univ_eq_sum_range]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.toBlocks₂₂, Matrix.of_apply, hV, hZ]
  simp only [QC.mul_im, ix, Sum.elim_inr]
  rw [pow_add]; field_simp

theorem BZ_re (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) (i : Fin k) (l : Fin s) :
    ((V.toBlocks₁₂ * Zt.get) i l).re = (zRv k s vr vi zr zi i l : ℚ) / 2 ^ (e + q) := by
  rw [Matrix.mul_apply, re_sum, zRv, ← Fin.sum_univ_eq_sum_range]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.toBlocks₁₂, Matrix.of_apply, hV, hZ]
  simp only [QC.mul_re, ix, Sum.elim_inr, Sum.elim_inl]
  rw [pow_add]; field_simp

theorem BZ_im (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) (i : Fin k) (l : Fin s) :
    ((V.toBlocks₁₂ * Zt.get) i l).im = (zIv k s vr vi zr zi i l : ℚ) / 2 ^ (e + q) := by
  rw [Matrix.mul_apply, im_sum, zIv, ← Fin.sum_univ_eq_sum_range]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.toBlocks₁₂, Matrix.of_apply, hV, hZ]
  simp only [QC.mul_im, ix, Sum.elim_inr, Sum.elim_inl]
  rw [pow_add]; field_simp

variable (f : ℕ)

theorem pRe_eq (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) (i j : Fin s) :
    pRe f (V.toBlocks₂₂ * Zt.get) i j = pRv k s e q f vr vi zr zi i j := by
  rw [pRe, pRv, M_re hV hZ, floor_scale]
  by_cases h : i = j
  · subst h; simp
  · have h' : (i : ℕ) ≠ j := fun h'' => h (Fin.ext h'')
    simp [h, h']

theorem pIm_eq (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) (i j : Fin s) :
    pIm f (V.toBlocks₂₂ * Zt.get) i j = pIv k s e q f vr vi zr zi i j := by
  rw [pIm, pIv, M_im hV hZ, floor_scale, zero_sub]

theorem cRe_eq (hV : VNum (k := k) e V vr vi) (i : Fin s) (c : Fin k) :
    cRe f V.toBlocks₂₁ i c = cRv k e f vr i c := by
  rw [cRe, cRv, Matrix.toBlocks₂₁, Matrix.of_apply, hV]
  simp only [ix, Sum.elim_inr, Sum.elim_inl]
  exact floor_scale _ _ _

theorem cIm_eq (hV : VNum (k := k) e V vr vi) (i : Fin s) (c : Fin k) :
    cIm f V.toBlocks₂₁ i c = cIv k e f vi i c := by
  rw [cIm, cIv, Matrix.toBlocks₂₁, Matrix.of_apply, hV]
  simp only [ix, Sum.elim_inr, Sum.elim_inl]
  exact floor_scale _ _ _

theorem gF_gRe (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) :
    gF s (gRe f (V.toBlocks₂₂ * Zt.get)) = gF s (gRv k s e q f vr vi zr zi) := by
  funext i j
  simp only [gF, gRe, gRv, dite_eq_left (And.intro i.2 j.2), Fin.eta]
  rw [← Fin.sum_univ_eq_sum_range (fun m => pRv k s e q f vr vi zr zi m i *
    pRv k s e q f vr vi zr zi m j + pIv k s e q f vr vi zr zi m i * pIv k s e q f vr vi zr zi m j)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pRe_eq f hV hZ, pRe_eq f hV hZ, pIm_eq f hV hZ, pIm_eq f hV hZ]

theorem gF_gIm (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) :
    gF s (gIm f (V.toBlocks₂₂ * Zt.get)) = gF s (gIv k s e q f vr vi zr zi) := by
  funext i j
  simp only [gF, gIm, gIv, dite_eq_left (And.intro i.2 j.2), Fin.eta]
  rw [← Fin.sum_univ_eq_sum_range (fun m => pRv k s e q f vr vi zr zi m i *
    pIv k s e q f vr vi zr zi m j - pIv k s e q f vr vi zr zi m i * pRv k s e q f vr vi zr zi m j)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pRe_eq f hV hZ, pRe_eq f hV hZ, pIm_eq f hV hZ, pIm_eq f hV hZ]

theorem bF_bRe (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) :
    bF s k (bRe f (V.toBlocks₂₂ * Zt.get) V.toBlocks₂₁) = bF s k (bRv k s e q f vr vi zr zi) := by
  funext i c
  simp only [bF, bRe, bRv, dite_eq_left (And.intro i.2 c.2), Fin.eta]
  rw [← Fin.sum_univ_eq_sum_range (fun m => pRv k s e q f vr vi zr zi m i * cRv k e f vr m c +
    pIv k s e q f vr vi zr zi m i * cIv k e f vi m c)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pRe_eq f hV hZ, pIm_eq f hV hZ, cRe_eq f hV, cIm_eq f hV]

theorem bF_bIm (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) :
    bF s k (bIm f (V.toBlocks₂₂ * Zt.get) V.toBlocks₂₁) = bF s k (bIv k s e q f vr vi zr zi) := by
  funext i c
  simp only [bF, bIm, bIv, dite_eq_left (And.intro i.2 c.2), Fin.eta]
  rw [← Fin.sum_univ_eq_sum_range (fun m => pRv k s e q f vr vi zr zi m i * cIv k e f vi m c -
    pIv k s e q f vr vi zr zi m i * cRv k e f vr m c)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pRe_eq f hV hZ, pIm_eq f hV hZ, cRe_eq f hV, cIm_eq f hV]

/-- **The solve of the evaluator is the back substitution of the Cholesky program** on the
normal equations of block `G`. -/
theorem xC_eq (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) :
    xC f V Zt = XF f (gF s (gRv k s e q f vr vi zr zi)) (gF s (gIv k s e q f vr vi zr zi))
      (bF s k (bRv k s e q f vr vi zr zi)) (bF s k (bIv k s e q f vr vi zr zi)) := by
  show XF f (gF s (gRe f (V.toBlocks₂₂ * Zt.get))) (gF s (gIm f (V.toBlocks₂₂ * Zt.get)))
    (bF s k (bRe f (V.toBlocks₂₂ * Zt.get) V.toBlocks₂₁))
    (bF s k (bIm f (V.toBlocks₂₂ * Zt.get) V.toBlocks₂₁)) = _
  rw [gF_gRe f hV hZ, gF_gIm f hV hZ, bF_bRe f hV hZ, bF_bIm f hV hZ]

theorem solveC_re (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) (l : Fin s) (c : Fin k) :
    (solveC f V Zt l c).re = (xRe k s e q f vr vi zr zi l c : ℚ) / 2 ^ f := by
  simp only [solveC, xRe, Xre, dite_eq_left (And.intro l.2 c.2), Fin.eta]
  rw [xC_eq f hV hZ]

theorem solveC_im (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) (l : Fin s) (c : Fin k) :
    (solveC f V Zt l c).im = (xIm k s e q f vr vi zr zi l c : ℚ) / 2 ^ f := by
  simp only [solveC, xIm, Xim, dite_eq_left (And.intro l.2 c.2), Fin.eta]
  rw [xC_eq f hV hZ]

/-- **The child matrix has the numerators of block `F`** at scale `2^b`. -/
theorem feedbackC_num (b : ℕ) (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) (i c : Fin k) :
    ((feedbackC b f V Zt).get i c).re = (fRv k s e q f b vr vi zr zi i c : ℚ) / 2 ^ b ∧
      ((feedbackC b f V Zt).get i c).im = (fIv k s e q f b vr vi zr zi i c : ℚ) / 2 ^ b := by
  have hre : (V.toBlocks₁₁ + (V.toBlocks₁₂ * Zt.get) * solveC f V Zt) i c =
      ⟨((vr i c * 2 ^ (q + f) + ∑ l ∈ Finset.range s,
          (zRv k s vr vi zr zi i l * xRe k s e q f vr vi zr zi l c -
            zIv k s vr vi zr zi i l * xIm k s e q f vr vi zr zi l c) : ℤ) : ℚ) / 2 ^ (e + q + f),
        ((vi i c * 2 ^ (q + f) + ∑ l ∈ Finset.range s,
          (zRv k s vr vi zr zi i l * xIm k s e q f vr vi zr zi l c +
            zIv k s vr vi zr zi i l * xRe k s e q f vr vi zr zi l c) : ℤ) : ℚ) / 2 ^ (e + q + f)⟩ := by
    apply QC.ext
    · rw [Matrix.add_apply, QC.add_re, Matrix.mul_apply, re_sum, Matrix.toBlocks₁₁, Matrix.of_apply,
        hV]
      simp only [ix, Sum.elim_inl, QC.mul_re]
      rw [← Fin.sum_univ_eq_sum_range (fun l => zRv k s vr vi zr zi i l * xRe k s e q f vr vi zr zi l c -
        zIv k s vr vi zr zi i l * xIm k s e q f vr vi zr zi l c)]
      simp only [BZ_re hV hZ, BZ_im hV hZ, solveC_re f hV hZ, solveC_im f hV hZ]
      push_cast
      rw [add_div, Finset.sum_div]
      congr 1
      · field_simp; ring
      · refine Finset.sum_congr rfl fun l _ => ?_
        field_simp; ring
    · rw [Matrix.add_apply, QC.add_im, Matrix.mul_apply, im_sum, Matrix.toBlocks₁₁, Matrix.of_apply,
        hV]
      simp only [ix, Sum.elim_inl, QC.mul_im]
      rw [← Fin.sum_univ_eq_sum_range (fun l => zRv k s vr vi zr zi i l * xIm k s e q f vr vi zr zi l c +
        zIv k s vr vi zr zi i l * xRe k s e q f vr vi zr zi l c)]
      simp only [BZ_re hV hZ, BZ_im hV hZ, solveC_re f hV hZ, solveC_im f hV hZ]
      push_cast
      rw [add_div, Finset.sum_div]
      congr 1
      · field_simp; ring
      · refine Finset.sum_congr rfl fun l _ => ?_
        field_simp; ring
  simp only [feedbackC, QArr.get_ofMat, rndM, rndC, rndQ, hre]
  constructor
  · rw [floor_scale, fRv]
  · rw [floor_scale, fIv]

end Num

end ChildC

end Refined

end LinearQuerySynthesis
