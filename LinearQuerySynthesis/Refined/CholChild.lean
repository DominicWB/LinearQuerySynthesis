/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.CholBits
import LinearQuerySynthesis.Exec.FeedbackStep

/-!
# The feedback solve by Cholesky decomposition (Appendix H.5)

The child matrix of a reduction step is `F = A' + B' Z̃ Ω` with `(I - D'Z̃) Ω = C'`. The evaluator
solves for `Ω` as in Appendix H.5. It rounds `M = D'Z̃` and `C'` down to the mesh `2^{-f}`, forms the
normal equations `G = (I - M̂)†(I - M̂)` and `B = (I - M̂)† Ĉ` exactly at scale `4^{-f}`, and solves
`G X = B` for all columns together by the fixed-point Cholesky factorisation and the two
substitutions of `Refined.CholC` (truncating quotients `rqF`, floor square roots `rsF`).

* `n2_mulVec_le`, `n2_col_le`, `norm_le_cols`: Euclidean column norms and the operator norm.
* `pRe`, `pIm`, `cRe`, `cIm`, `gRe`, `gIm`, `bRe`, `bIm`: the integer numerators;
  `ofNum_g`, `ofNum_b`: they are the normal equations of the rounded system.
* `xC`, `solveC`, `cm_solveC`: the solution, read from the integer parts of `XF`;
  `feedbackC`: the rounded child matrix.
* **`feedbackC_err`**: `‖F̃ - F_{W'}(Z)‖ ≤ 20‖Z̃ - Z‖ + 2000(k+s)²·2^{-f} + 2k·2^{-b}` whenever
  `(k+s)·2^{-f} ≤ 2^{-16}`.
* `cholBits`, `stepC_params`: precision parameters giving the step accuracy `2^{-t}`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace CholE

open Matrix Exec Chol CholC

section Vec

variable {m n : ℕ}
/-- The Euclidean norm of `P v` is at most `‖P‖` times that of `v`. -/
theorem n2_mulVec_le (P : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    n2 (P *ᵥ v) ≤ ‖P‖ * n2 v := by
  have h := Matrix.l2_opNorm_mulVec P (WithLp.toLp 2 v)
  have e1 : ‖(EuclideanSpace.equiv (Fin m) ℂ).symm (P *ᵥ (WithLp.toLp 2 v))‖ = n2 (P *ᵥ v) := by
    rw [EuclideanSpace.norm_eq]; rfl
  have e2 : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ = n2 v := by
    rw [EuclideanSpace.norm_eq]; rfl
  rw [e1, e2] at h
  exact h

/-- A column of a matrix has Euclidean norm at most the operator norm. -/
theorem n2_col_le (Q : Matrix (Fin m) (Fin n) ℂ) (c : Fin n) :
    n2 (fun i => Q i c) ≤ ‖Q‖ := by
  have h := n2_mulVec_le Q (Pi.single c 1)
  have e : Q *ᵥ (Pi.single c 1) = fun i => Q i c := by
    funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have e2 : n2 (Pi.single c (1 : ℂ)) = 1 := by
    unfold n2
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [e, e2, mul_one] at h
  exact h

/-- The columns of a product: `‖(PQ)_c‖ ≤ ‖P‖ ‖Q_c‖`. -/
theorem n2_col_mul_le (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin m) (Fin n) ℂ) (c : Fin n) :
    n2 (fun i => (P * Q) i c) ≤ ‖P‖ * n2 (fun i => Q i c) := by
  have e : (fun i => (P * Q) i c) = P *ᵥ (fun i => Q i c) := by
    funext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e]; exact n2_mulVec_le P _

/-- The operator norm is at most the root of the sum of the squared column norms. -/
theorem norm_le_cols (X : Matrix (Fin m) (Fin n) ℂ) {h : ℝ} (hh : 0 ≤ h)
    (hc : ∀ c, n2 (fun i => X i c) ≤ h) : ‖X‖ ≤ Real.sqrt n * h := by
  refine (norm_le_frobenius X).trans ?_
  have hs : ∑ i, ∑ c, ‖X i c‖ ^ 2 ≤ n * h ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ c, ∑ i, ‖X i c‖ ^ 2 ≤ ∑ _c : Fin n, h ^ 2 := by
          refine Finset.sum_le_sum fun c _ => ?_
          have := hc c
          unfold n2 at this
          have h0 : 0 ≤ ∑ i, ‖X i c‖ ^ 2 := by positivity
          calc ∑ i, ‖X i c‖ ^ 2 = Real.sqrt (∑ i, ‖X i c‖ ^ 2) ^ 2 := (Real.sq_sqrt h0).symm
            _ ≤ h ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
      _ = n * h ^ 2 := by simp
  calc Real.sqrt (∑ i, ∑ c, ‖X i c‖ ^ 2) ≤ Real.sqrt (n * h ^ 2) := Real.sqrt_le_sqrt hs
    _ = Real.sqrt n * h := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hh]

end Vec

section Num

variable {k s : ℕ}

/-- The numerators of `2^f (I - M̂)`, real parts, where `M̂` rounds `M` down to the mesh `2^{-f}`. -/
def pRe (f : ℕ) (M : Matrix (Fin s) (Fin s) QC) (i j : Fin s) : ℤ :=
  (if i = j then 2 ^ f else 0) - ⌊(M i j).re * 2 ^ f⌋

/-- The numerators of `2^f (I - M̂)`, imaginary parts. -/
def pIm (f : ℕ) (M : Matrix (Fin s) (Fin s) QC) (i j : Fin s) : ℤ := -⌊(M i j).im * 2 ^ f⌋

/-- The numerators of `2^f Ĉ`, real parts. -/
def cRe (f : ℕ) (C : Matrix (Fin s) (Fin k) QC) (i : Fin s) (c : Fin k) : ℤ := ⌊(C i c).re * 2 ^ f⌋

/-- The numerators of `2^f Ĉ`, imaginary parts. -/
def cIm (f : ℕ) (C : Matrix (Fin s) (Fin k) QC) (i : Fin s) (c : Fin k) : ℤ := ⌊(C i c).im * 2 ^ f⌋

/-- The numerators at scale `4^f` of `G = (I - M̂)†(I - M̂)`, real parts. -/
def gRe (f : ℕ) (M : Matrix (Fin s) (Fin s) QC) (i j : ℕ) : ℤ :=
  if h : i < s ∧ j < s then
    ∑ m : Fin s, (pRe f M m ⟨i, h.1⟩ * pRe f M m ⟨j, h.2⟩ + pIm f M m ⟨i, h.1⟩ * pIm f M m ⟨j, h.2⟩)
  else 0

/-- The numerators at scale `4^f` of `G`, imaginary parts. -/
def gIm (f : ℕ) (M : Matrix (Fin s) (Fin s) QC) (i j : ℕ) : ℤ :=
  if h : i < s ∧ j < s then
    ∑ m : Fin s, (pRe f M m ⟨i, h.1⟩ * pIm f M m ⟨j, h.2⟩ - pIm f M m ⟨i, h.1⟩ * pRe f M m ⟨j, h.2⟩)
  else 0

/-- The numerators at scale `4^f` of `B = (I - M̂)† Ĉ`, real parts. -/
def bRe (f : ℕ) (M : Matrix (Fin s) (Fin s) QC) (C : Matrix (Fin s) (Fin k) QC) (i c : ℕ) : ℤ :=
  if h : i < s ∧ c < k then
    ∑ m : Fin s, (pRe f M m ⟨i, h.1⟩ * cRe f C m ⟨c, h.2⟩ + pIm f M m ⟨i, h.1⟩ * cIm f C m ⟨c, h.2⟩)
  else 0

/-- The numerators at scale `4^f` of `B`, imaginary parts. -/
def bIm (f : ℕ) (M : Matrix (Fin s) (Fin s) QC) (C : Matrix (Fin s) (Fin k) QC) (i c : ℕ) : ℤ :=
  if h : i < s ∧ c < k then
    ∑ m : Fin s, (pRe f M m ⟨i, h.1⟩ * cIm f C m ⟨c, h.2⟩ - pIm f M m ⟨i, h.1⟩ * cRe f C m ⟨c, h.2⟩)
  else 0

/-- The entries of `I - M̂` are the numerators `pRe`, `pIm` over `2^f`. -/
theorem one_sub_rnd_apply (f : ℕ) (M : Matrix (Fin s) (Fin s) QC) (m i : Fin s) :
    ((1 : Matrix (Fin s) (Fin s) ℂ) - cm (rndM f M)) m i =
      ⟨(pRe f M m i : ℝ) / 2 ^ f, (pIm f M m i : ℝ) / 2 ^ f⟩ := by
  apply Complex.ext
  · simp only [Matrix.sub_apply, Matrix.one_apply, cm_apply, rndM, rndC, rndQ, Complex.sub_re,
      QC.toC_re, pRe]
    split_ifs
    · simp only [Complex.one_re]; push_cast; field_simp
    · simp only [Complex.zero_re]; push_cast; ring
  · simp only [Matrix.sub_apply, Matrix.one_apply, cm_apply, rndM, rndC, rndQ, Complex.sub_im,
      QC.toC_im, pIm]
    split_ifs <;> simp only [Complex.one_im, Complex.zero_im] <;> push_cast <;> field_simp <;> ring

/-- The entries of `Ĉ` are the numerators `cRe`, `cIm` over `2^f`. -/
theorem rnd_apply (f : ℕ) (C : Matrix (Fin s) (Fin k) QC) (m : Fin s) (c : Fin k) :
    cm (rndM f C) m c = ⟨(cRe f C m c : ℝ) / 2 ^ f, (cIm f C m c : ℝ) / 2 ^ f⟩ := by
  apply Complex.ext
  · simp only [cm_apply, rndM, rndC, rndQ, QC.toC_re, cRe]; push_cast; rfl
  · simp only [cm_apply, rndM, rndC, rndQ, QC.toC_im, cIm]; push_cast; rfl

/-- **The integer numerators of `G`**: `G = (I - M̂)†(I - M̂)` exactly, at scale `4^{-f}`. -/
theorem ofNum_g (f : ℕ) (M : Matrix (Fin s) (Fin s) QC) :
    ofNum f (gF s (gRe f M)) (gF s (gIm f M)) =
      ((1 : Matrix (Fin s) (Fin s) ℂ) - cm (rndM f M))ᴴ * (1 - cm (rndM f M)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, one_sub_rnd_apply]
  have h4 : (4 : ℝ) ^ f = 2 ^ f * 2 ^ f := by rw [← mul_pow]; norm_num
  apply Complex.ext
  · simp only [ofNum, gF, gRe, dite_eq_left (And.intro i.2 j.2), Fin.eta, Complex.re_sum]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [h4]; field_simp; ring
  · simp only [ofNum, gF, gIm, dite_eq_left (And.intro i.2 j.2), Fin.eta, Complex.im_sum]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [h4]; field_simp; ring

/-- **The integer numerators of `B`**: `B = (I - M̂)† Ĉ` exactly, at scale `4^{-f}`. -/
theorem ofNum_b (f : ℕ) (M : Matrix (Fin s) (Fin s) QC) (C : Matrix (Fin s) (Fin k) QC) :
    ofNum f (bF s k (bRe f M C)) (bF s k (bIm f M C)) =
      ((1 : Matrix (Fin s) (Fin s) ℂ) - cm (rndM f M))ᴴ * cm (rndM f C) := by
  ext i c
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, one_sub_rnd_apply, rnd_apply]
  have h4 : (4 : ℝ) ^ f = 2 ^ f * 2 ^ f := by rw [← mul_pow]; norm_num
  apply Complex.ext
  · simp only [ofNum, bF, bRe, dite_eq_left (And.intro i.2 c.2), Fin.eta, Complex.re_sum]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [h4]; field_simp; ring
  · simp only [ofNum, bF, bIm, dite_eq_left (And.intro i.2 c.2), Fin.eta, Complex.im_sum]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [h4]; field_simp; ring

end Num

section Child

variable {k s : ℕ}

/-- The fixed-point solution of the normal equations of the rounded feedback system of the stored
matrix `W` at the rounded phases `Z̃`, as a complex matrix (the back substitution `XF`). -/
noncomputable abbrev xC (f : ℕ) (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (Zt : QArr s s) :
    Matrix (Fin s) (Fin k) ℂ :=
  XF f (gF s (gRe f (W.toBlocks₂₂ * Zt.get))) (gF s (gIm f (W.toBlocks₂₂ * Zt.get)))
    (bF s k (bRe f (W.toBlocks₂₂ * Zt.get) W.toBlocks₂₁))
    (bF s k (bIm f (W.toBlocks₂₂ * Zt.get) W.toBlocks₂₁))

/-- **The Cholesky solve of the feedback system** (Appendix H.5), as Gaussian rationals on the mesh
`2^{-f}`: the integer parts of `xC` divided by `2^f`. -/
noncomputable def solveC (f : ℕ) (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (Zt : QArr s s) :
    Matrix (Fin s) (Fin k) QC :=
  fun i c => ⟨(dre f (xC f W Zt i c) : ℚ) / 2 ^ f, (dim f (xC f W Zt i c) : ℚ) / 2 ^ f⟩

/-- The Gaussian rationals of `solveC` are the entries of `xC`, which lie on the mesh. -/
theorem cm_solveC (f : ℕ) (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (Zt : QArr s s) :
    cm (solveC f W Zt) = xC f W Zt := by
  ext i c
  have h : xC f W Zt i c =
      ⟨(dre f (xC f W Zt i c) : ℝ) / 2 ^ f, (dim f (xC f W Zt i c) : ℝ) / 2 ^ f⟩ :=
    (XF_isDy f _ _ _ _ i c).eq
  rw [h]
  apply Complex.ext
  · simp only [cm_apply, solveC, QC.toC_re]; push_cast; rfl
  · simp only [cm_apply, solveC, QC.toC_im]; push_cast; rfl

/-- **The rounded child matrix with the Cholesky solve**: `F̃ = rnd_b(A' + B' Z̃ X)`. -/
noncomputable def feedbackC (b f : ℕ) (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (Zt : QArr s s) : QArr k k :=
  QArr.ofMat (rndM b (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * solveC f W Zt))

end Child

section Err

variable {k s : ℕ}

/-- The rounding error of the fixed-point operations, `h = 2·2^{-f}`. -/
theorem hF_eq (f : ℕ) : hF f = 2 * (1 / 2 : ℝ) ^ f := by
  rw [hF, _root_.one_div_pow]; ring

/-- `√n ≤ n` for `n ≥ 1`. -/
theorem sqrt_nat_le_self {n : ℕ} (hn : 1 ≤ n) : Real.sqrt n ≤ n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = n := Real.sqrt_sq (by linarith)

/-- The column error of the Cholesky solve of the rounded normal equations, for `s ≥ 1` and
`s·2^{-f} ≤ 2^{-16}`: at most `1650 s·2^{-f}`. -/
theorem col_err_le {Mh : Matrix (Fin s) (Fin s) ℂ} (hMn : ‖Mh‖ ≤ 5 / 8)
    {Ch : Matrix (Fin s) (Fin k) ℂ} (hCh : ‖Ch‖ ≤ 9 / 8) (f : ℕ) (hs : 1 ≤ s)
    (hsu : (s : ℝ) * (1 / 2) ^ f ≤ 1 / 65536) (Om : Matrix (Fin s) (Fin k) ℂ)
    (hnormal : (1 - Mh)ᴴ * (1 - Mh) * Om = (1 - Mh)ᴴ * Ch) (c : Fin k) :
    n2 (fun i => bwd (rqF f) (fac (rqF f) (rsF f) ((1 - Mh)ᴴ * (1 - Mh)))
        (fwd (rqF f) (fac (rqF f) (rsF f) ((1 - Mh)ᴴ * (1 - Mh))) ((1 - Mh)ᴴ * Ch)) i c - Om i c) ≤
      1650 * s * (1 / 2) ^ f := by
  set u : ℝ := (1 / 2) ^ f with hu
  have hu0 : 0 ≤ u := by positivity
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hu1 : u ≤ 1 / 65536 := by nlinarith
  set h := hF f with hhdef
  have hh : h = 2 * u := hF_eq f
  have hh0 : 0 ≤ h := by rw [hh]; positivity
  have hh1 : h ≤ 1 / 4 := by rw [hh]; linarith
  have hsmall : (s : ℝ) * (h * (2 * (13 / 8) + h)) ≤ (3 / 8) ^ 2 / 2 := by
    rw [hh]; nlinarith
  have hcol := chol_normalEq_solve hMn (hF_nonneg f) (hrqF f) (hrsF f) hsmall ((1 - Mh)ᴴ * Ch) Om
    hnormal c
  rw [← hhdef] at hcol
  refine hcol.trans ?_
  -- the right-hand side
  have hB : n2 (fun i => ((1 - Mh)ᴴ * Ch : Matrix (Fin s) (Fin k) ℂ) i c) ≤ 13 / 8 * (9 / 8) := by
    refine (n2_col_mul_le _ _ c).trans ?_
    have h1 : ‖(1 - Mh)ᴴ‖ ≤ 13 / 8 := by
      rw [norm_conjTranspose']
      refine (norm_sub_le _ _).trans ?_
      have := norm_one_le' (n := Fin s); linarith
    exact mul_le_mul h1 ((n2_col_le Ch c).trans hCh) (n2_nonneg _) (by norm_num)
  have hsq : Real.sqrt s ≤ s := sqrt_nat_le_self hs
  have hsq0 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
  have hroot : Real.sqrt (s * ((13 / 8) ^ 2 + h * (2 * (13 / 8) + h))) ≤ 2 * Real.sqrt s := by
    have hq : (13 / 8 : ℝ) ^ 2 + h * (2 * (13 / 8) + h) ≤ 4 := by nlinarith
    calc Real.sqrt (s * ((13 / 8) ^ 2 + h * (2 * (13 / 8) + h))) ≤ Real.sqrt (s * 4) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * Real.sqrt s := by
          rw [Real.sqrt_mul (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]; ring
  have hT1 : Real.sqrt s * (h * (13 / 8 + h)) *
      (1 + Real.sqrt (s * ((13 / 8) ^ 2 + h * (2 * (13 / 8) + h)))) ≤ 12 * s * u := by
    have e1 : h * (13 / 8 + h) ≤ 4 * u := by rw [hh]; nlinarith
    have e2 : 0 ≤ h * (13 / 8 + h) := by positivity
    calc Real.sqrt s * (h * (13 / 8 + h)) *
          (1 + Real.sqrt (s * ((13 / 8) ^ 2 + h * (2 * (13 / 8) + h))))
        ≤ Real.sqrt s * (4 * u) * (1 + 2 * Real.sqrt s) := by gcongr
      _ = 4 * u * (Real.sqrt s + 2 * (Real.sqrt s * Real.sqrt s)) := by ring
      _ = 4 * u * (Real.sqrt s + 2 * s) := by rw [Real.mul_self_sqrt (by linarith)]
      _ ≤ 4 * u * (s + 2 * s) := by gcongr
      _ = 12 * s * u := by ring
  have hT2 : (s : ℝ) * (h * (2 * (13 / 8) + h)) / (3 / 8) ^ 2 *
      n2 (fun i => ((1 - Mh)ᴴ * Ch : Matrix (Fin s) (Fin k) ℂ) i c) ≤ 104 * s * u := by
    have e1 : h * (2 * (13 / 8) + h) ≤ 8 * u := by rw [hh]; nlinarith
    have e2 : 0 ≤ h * (2 * (13 / 8) + h) := by positivity
    have e3 := n2_nonneg (fun i => ((1 - Mh)ᴴ * Ch : Matrix (Fin s) (Fin k) ℂ) i c)
    calc (s : ℝ) * (h * (2 * (13 / 8) + h)) / (3 / 8) ^ 2 *
          n2 (fun i => ((1 - Mh)ᴴ * Ch : Matrix (Fin s) (Fin k) ℂ) i c)
        ≤ s * (8 * u) / (3 / 8) ^ 2 * (13 / 8 * (9 / 8)) := by gcongr
      _ = 104 * s * u := by ring
  have hT1' : 0 ≤ Real.sqrt s * (h * (13 / 8 + h)) *
      (1 + Real.sqrt (s * ((13 / 8) ^ 2 + h * (2 * (13 / 8) + h)))) := by positivity
  calc 2 / (3 / 8) ^ 2 * (Real.sqrt s * (h * (13 / 8 + h)) *
          (1 + Real.sqrt (s * ((13 / 8) ^ 2 + h * (2 * (13 / 8) + h)))) +
        s * (h * (2 * (13 / 8) + h)) / (3 / 8) ^ 2 *
          n2 (fun i => ((1 - Mh)ᴴ * Ch : Matrix (Fin s) (Fin k) ℂ) i c))
      ≤ 2 / (3 / 8) ^ 2 * (12 * s * u + 104 * s * u) := by gcongr
    _ ≤ 1650 * s * u := by nlinarith

/-- **The Cholesky feedback update is accurate** (Appendix H.5). With `‖Z‖ ≤ 1`, outer blocks of the
stored matrix of norm at most `17/16`, `‖D'‖ ≤ 9/16`, `‖Z̃ - Z‖ ≤ 1/16` and `(k + s)·2^{-f} ≤ 2^{-16}`,
the computed update is within `20‖Z̃ - Z‖ + 2000(k+s)²·2^{-f} + 2k·2^{-b}` of `F_{W'}(Z)`. -/
theorem feedbackC_err {W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    {Zt : QArr s s} {Z : Matrix (Fin s) (Fin s) ℂ} (hZ : ‖Z‖ ≤ 1)
    (hB : ‖blkB (cm W)‖ ≤ 17 / 16) (hC : ‖blkC (cm W)‖ ≤ 17 / 16) (hD : ‖blkD (cm W)‖ ≤ 9 / 16)
    (hZt : ‖cm Zt.get - Z‖ ≤ 1 / 16) (b f : ℕ)
    (hf : ((k : ℝ) + s) * (1 / 2) ^ f ≤ 1 / 65536) :
    ‖cm (feedbackC b f W Zt).get - feedback (cm W) Z‖ ≤
      20 * ‖cm Zt.get - Z‖ + 2000 * ((k : ℝ) + s) ^ 2 * (1 / 2) ^ f + (k + k) * (1 / 2) ^ b := by
  set A := blkA (cm W)
  set Bc := blkB (cm W)
  set Cc := blkC (cm W)
  set Dc := blkD (cm W)
  set Zc := cm Zt.get
  set u : ℝ := (1 / 2) ^ f with hu
  have hu0 : 0 ≤ u := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hn2 : (k : ℝ) + s ≤ ((k : ℝ) + s) ^ 2 := by
    have : k + s ≤ (k + s) ^ 2 := Nat.le_self_pow two_ne_zero _
    exact_mod_cast this
  have hZc : ‖Zc‖ ≤ 17 / 16 := by have := norm_sub_norm_le Zc Z; linarith
  -- the block `M = D'Z̃` and its rounding
  have hMc : cm (W.toBlocks₂₂ * Zt.get) = Dc * Zc := by rw [cm_mul]; rfl
  have hM : ‖Dc * Zc‖ ≤ 153 / 256 :=
    (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg Dc, norm_nonneg Zc])
  have hM1 : ‖Dc * Zc‖ < 1 := by linarith
  set Mh := cm (rndM f (W.toBlocks₂₂ * Zt.get)) with hMhdef
  have hMr : ‖Mh - Dc * Zc‖ ≤ (s + s) * u := by
    have := rndM_err f (W.toBlocks₂₂ * Zt.get)
    simp only [Fintype.card_fin] at this
    rw [hMc] at this; exact this
  have hsu : (s : ℝ) * u ≤ 1 / 65536 := by nlinarith
  have hMn : ‖Mh‖ ≤ 5 / 8 := by
    have := norm_sub_norm_le Mh (Dc * Zc); nlinarith
  have hMn1 : ‖Mh‖ < 1 := by linarith
  -- the rounded `C'`
  have hCc : cm W.toBlocks₂₁ = Cc := rfl
  set Ch := cm (rndM f W.toBlocks₂₁) with hChdef
  have hCr : ‖Ch - Cc‖ ≤ (s + k) * u := by
    have := rndM_err f W.toBlocks₂₁
    simp only [Fintype.card_fin] at this
    rw [hCc] at this; exact this
  have hCh : ‖Ch‖ ≤ 9 / 8 := by
    have := norm_sub_norm_le Ch Cc; nlinarith
  -- the exact solution of the rounded system
  set Rh := (1 - Mh)⁻¹ with hRh
  set Om := Rh * Ch with hOm
  have hnormal : (1 - Mh)ᴴ * (1 - Mh) * Om = (1 - Mh)ᴴ * Ch := by
    rw [hOm, hRh, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Mh), one_sub_mul_inv hMn1,
      Matrix.one_mul]
  -- the computed solution
  have hX : cm (solveC f W Zt) = bwd (rqF f) (fac (rqF f) (rsF f) ((1 - Mh)ᴴ * (1 - Mh)))
      (fwd (rqF f) (fac (rqF f) (rsF f) ((1 - Mh)ᴴ * (1 - Mh))) ((1 - Mh)ᴴ * Ch)) := by
    rw [cm_solveC]
    show bwd (rqF f) (fac (rqF f) (rsF f) (ofNum f _ _))
      (fwd (rqF f) (fac (rqF f) (rsF f) (ofNum f _ _)) (ofNum f _ _)) = _
    rw [ofNum_g, ofNum_b]
  set X := cm (solveC f W Zt) with hXdef
  -- the solve error
  have hXO : ‖X - Om‖ ≤ 1650 * ((k : ℝ) + s) ^ 2 * u := by
    rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      have : X - Om = 0 := by ext i; exact i.elim0
      rw [this, norm_zero]; positivity
    · have hcol : ∀ c, n2 (fun i => (X - Om) i c) ≤ 1650 * s * u := fun c => by
        simp only [Matrix.sub_apply]
        rw [hX]
        exact col_err_le hMn hCh f hs hsu Om hnormal c
      refine (norm_le_cols _ (by positivity) hcol).trans ?_
      have hk : Real.sqrt k ≤ k + s := by
        have hks1 : (1 : ℝ) ≤ k + s := by
          have : (1 : ℝ) ≤ s := by exact_mod_cast hs
          linarith
        calc Real.sqrt k ≤ Real.sqrt ((k : ℝ) + s) := Real.sqrt_le_sqrt (by linarith)
          _ ≤ Real.sqrt (((k : ℝ) + s) ^ 2) := Real.sqrt_le_sqrt hn2
          _ = k + s := Real.sqrt_sq (by linarith)
      have h1 : Real.sqrt k * (s : ℝ) ≤ ((k : ℝ) + s) ^ 2 := by
        rw [sq]; exact mul_le_mul hk (by linarith) hs0 (by linarith)
      have h2 : Real.sqrt k * (1650 * s * u) = 1650 * (Real.sqrt k * s) * u := by ring
      rw [h2]
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1650)
      nlinarith
  -- the rounding of the system
  set R := (1 - Dc * Zc)⁻¹ with hR
  have hRn : ‖R‖ ≤ 8 / 3 := by
    refine (norm_inv_one_sub_le hM1).trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hRhn : ‖Rh‖ ≤ 8 / 3 := by
    refine (norm_inv_one_sub_le hMn1).trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hres : Rh - R = Rh * (Mh - Dc * Zc) * R := by
    have e : Mh - Dc * Zc = (1 - Dc * Zc) - (1 - Mh) := by abel
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Rh (1 - Dc * Zc) R,
      one_sub_mul_inv hM1, Matrix.mul_one, inv_mul_one_sub hMn1, Matrix.one_mul]
  have hOR : ‖Om - R * Cc‖ ≤ 18 * ((k : ℝ) + s) ^ 2 * u := by
    have e : Om - R * Cc = Rh * (Ch - Cc) + (Rh - R) * Cc := by
      rw [hOm, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e, hres]
    have t1 : ‖Rh * (Ch - Cc)‖ ≤ 8 / 3 * ((s + k) * u) :=
      (norm_mul_le' _ _).trans (mul_le_mul hRhn hCr (norm_nonneg _) (by norm_num))
    have t2 : ‖Rh * (Mh - Dc * Zc) * R * Cc‖ ≤ 8 / 3 * ((s + s) * u) * (8 / 3) * (17 / 16) := by
      refine (norm_mul_le' _ _).trans ?_
      refine mul_le_mul ?_ hC (norm_nonneg _) (by positivity)
      refine (norm_mul_le' _ _).trans ?_
      refine mul_le_mul ?_ hRn (norm_nonneg _) (by positivity)
      exact (norm_mul_le' _ _).trans (mul_le_mul hRhn hMr (norm_nonneg _) (by norm_num))
    refine (norm_add_le _ _).trans ?_
    have hku : ((k : ℝ) + s) * u ≤ ((k : ℝ) + s) ^ 2 * u := mul_le_mul_of_nonneg_right hn2 hu0
    nlinarith
  -- assemble
  have hBZ : ‖Bc * Zc‖ ≤ (17 / 16) ^ 2 := by
    refine (norm_mul_le' _ _).trans ?_
    rw [sq]; exact mul_le_mul hB hZc (norm_nonneg _) (by norm_num)
  have hfin : (feedbackC b f W Zt).get =
      rndM b (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * solveC f W Zt) := by
    simp only [feedbackC, QArr.get_ofMat]
  rw [hfin]
  have hr := rndM_err b (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * solveC f W Zt)
  simp only [Fintype.card_fin] at hr
  have hval : cm (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * solveC f W Zt) = A + Bc * Zc * X := by
    rw [cm_add, cm_mul, cm_mul]; rfl
  have hmid : ‖(A + Bc * Zc * X) - (A + Bc * Zc * (R * Cc))‖ ≤
      (17 / 16) ^ 2 * (1668 * ((k : ℝ) + s) ^ 2 * u) := by
    rw [add_sub_add_left_eq_sub, ← Matrix.mul_sub]
    refine (norm_mul_le' _ _).trans (mul_le_mul hBZ ?_ (norm_nonneg _) (by positivity))
    have e : X - R * Cc = (X - Om) + (Om - R * Cc) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hfb : feedback (cm W) Z = A + Bc * Z * (1 - Dc * Z)⁻¹ * Cc := rfl
  have hph : ‖(A + Bc * Zc * (R * Cc)) - feedback (cm W) Z‖ ≤ 20 * ‖Zc - Z‖ := by
    rw [hfb, add_sub_add_left_eq_sub, ← Matrix.mul_assoc]
    exact phase_rounding_bound hZ hB hC hD hZt
  have hsq : (0 : ℝ) ≤ ((k : ℝ) + s) ^ 2 * u := by positivity
  calc ‖cm (rndM b (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * solveC f W Zt)) - feedback (cm W) Z‖
      ≤ ‖cm (rndM b (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * solveC f W Zt)) -
            cm (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * solveC f W Zt)‖ +
          (‖(A + Bc * Zc * X) - (A + Bc * Zc * (R * Cc))‖ +
            ‖(A + Bc * Zc * (R * Cc)) - feedback (cm W) Z‖) := by
        rw [hval]
        have h1 := norm_add_le (cm (rndM b (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * solveC f W Zt)) -
          (A + Bc * Zc * X)) ((A + Bc * Zc * X) - feedback (cm W) Z)
        have h2 := norm_add_le ((A + Bc * Zc * X) - (A + Bc * Zc * (R * Cc)))
          ((A + Bc * Zc * (R * Cc)) - feedback (cm W) Z)
        rw [sub_add_sub_cancel] at h1 h2
        linarith
    _ ≤ (k + k) * (1 / 2) ^ b + ((17 / 16) ^ 2 * (1668 * ((k : ℝ) + s) ^ 2 * u) + 20 * ‖Zc - Z‖) := by
        gcongr
    _ ≤ 20 * ‖Zc - Z‖ + 2000 * ((k : ℝ) + s) ^ 2 * u + (k + k) * (1 / 2) ^ b := by nlinarith

end Err

section Params

/-- The fraction bits of the Cholesky solve for the step accuracy `2^{-t}`. -/
def cholBits (k s t : ℕ) : ℕ := t + 16 + 2 * Nat.clog 2 (k + s)

/-- **The precision parameters of one reduction step with the Cholesky solve**: the phases of
`phaseBits`, the solve at `cholBits` and the final rounding at `stepBits` give total error at most
`2^{-t}` (besides the matrix error `16e`). -/
theorem stepC_params (k s K t : ℕ) :
    9 ≤ phaseBits s K t ∧
    (4 : ℝ) ^ K * (30 * (1 / 2) ^ phaseBits s K t) ≤ 1 / 8 ∧
    ((k : ℝ) + s) * (1 / 2) ^ cholBits k s t ≤ 1 / 65536 ∧
    20 * (s * ((4 : ℝ) ^ K * (30 * (1 / 2) ^ phaseBits s K t))) +
      2000 * ((k : ℝ) + s) ^ 2 * (1 / 2) ^ cholBits k s t +
      (k + k) * (1 / 2) ^ stepBits k s t ≤ (1 / 2) ^ t ∧
    s * ((4 : ℝ) ^ K * (30 * (1 / 2) ^ phaseBits s K t)) ≤ 1 / 16 := by
  obtain ⟨hpb9, hph1, -, hph16⟩ := step_params k s K t
  set cs := Nat.clog 2 s
  set cd := Nat.clog 2 (k + s)
  have hs : (s : ℝ) ≤ 2 ^ cs := by exact_mod_cast Nat.le_pow_clog (by norm_num) s
  have hd : ((k + s : ℕ) : ℝ) ≤ 2 ^ cd := by exact_mod_cast Nat.le_pow_clog (by norm_num) (k + s)
  have hks : (k : ℝ) + s ≤ 2 ^ cd := by push_cast at hd; exact hd
  have hks0 : (0 : ℝ) ≤ k + s := by positivity
  have hpb : phaseBits s K t = t + 2 * K + 11 + cs := rfl
  have hsb : stepBits k s t = t + 5 + cd := rfl
  have hcb : cholBits k s t = t + 16 + 2 * cd := rfl
  have h2t : (0 : ℝ) < (1 / 2) ^ t := by positivity
  -- the phase term
  have hph : (s : ℝ) * ((4 : ℝ) ^ K * (30 * (1 / 2) ^ phaseBits s K t)) ≤ (1 / 2) ^ t / 64 := by
    rw [hpb]
    have e : (2 ^ cs : ℝ) * (4 ^ K * (30 * (1 / 2) ^ (t + 2 * K + 11 + cs))) =
        30 / 2048 * (1 / 2) ^ t := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow,
        show (4 : ℝ) ^ K = (2 ^ K) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      field_simp
      ring
    calc (s : ℝ) * ((4 : ℝ) ^ K * (30 * (1 / 2) ^ (t + 2 * K + 11 + cs)))
        ≤ 2 ^ cs * (4 ^ K * (30 * (1 / 2) ^ (t + 2 * K + 11 + cs))) := by gcongr
      _ = 30 / 2048 * (1 / 2) ^ t := e
      _ ≤ (1 / 2) ^ t / 64 := by nlinarith
  -- the Cholesky terms
  have hc1 : ((k : ℝ) + s) * (1 / 2) ^ cholBits k s t ≤ (1 / 2) ^ t / 65536 := by
    rw [hcb]
    have e : (2 ^ cd : ℝ) * (1 / 2) ^ (t + 16 + 2 * cd) = (1 / 2) ^ t / 65536 * (1 / 2) ^ cd := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow, inv_pow]
      field_simp
      ring
    have h1 : (1 / 2 : ℝ) ^ cd ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc ((k : ℝ) + s) * (1 / 2) ^ (t + 16 + 2 * cd) ≤ 2 ^ cd * (1 / 2) ^ (t + 16 + 2 * cd) := by
          gcongr
      _ = (1 / 2) ^ t / 65536 * (1 / 2) ^ cd := e
      _ ≤ (1 / 2) ^ t / 65536 := by nlinarith
  have hc2 : ((k : ℝ) + s) ^ 2 * (1 / 2) ^ cholBits k s t ≤ (1 / 2) ^ t / 65536 := by
    rw [hcb]
    have e : ((2 : ℝ) ^ cd) ^ 2 * (1 / 2) ^ (t + 16 + 2 * cd) = (1 / 2) ^ t / 65536 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow]
      field_simp
      ring
    calc ((k : ℝ) + s) ^ 2 * (1 / 2) ^ (t + 16 + 2 * cd)
        ≤ ((2 : ℝ) ^ cd) ^ 2 * (1 / 2) ^ (t + 16 + 2 * cd) := by gcongr
      _ = (1 / 2) ^ t / 65536 := e
  -- the final rounding
  have hro : ((k : ℝ) + s) * (1 / 2) ^ stepBits k s t ≤ (1 / 2) ^ t / 32 := by
    rw [hsb]
    have e : (2 ^ cd : ℝ) * (1 / 2) ^ (t + 5 + cd) = (1 / 2) ^ t / 32 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow]
      field_simp
      ring
    calc ((k : ℝ) + s) * (1 / 2) ^ (t + 5 + cd) ≤ 2 ^ cd * (1 / 2) ^ (t + 5 + cd) := by gcongr
      _ = _ := e
  have hro' : ((k : ℝ) + k) * (1 / 2) ^ stepBits k s t ≤ 2 * ((1 / 2) ^ t / 32) := by
    have : ((k : ℝ) + k) ≤ 2 * ((k : ℝ) + s) := by
      have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      linarith
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ stepBits k s t := by positivity
    nlinarith
  have ht1 : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨hpb9, hph1, by linarith, by nlinarith, hph16⟩

end Params

end CholE

end Refined

end LinearQuerySynthesis
