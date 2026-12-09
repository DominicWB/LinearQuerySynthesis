/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ChildVal

/-!
# The Boolean circuit of one feedback update

* `Norms`: the hypotheses of `CholE.feedbackC_err` on the stored matrix and the phases, with
  `s ≥ 1`; under them the rounded block has `‖M̂‖ ≤ 5/8` and `‖Ĉ‖ ≤ 9/8` (`norm_Mh`, `norm_Ch`),
  the normal equations satisfy the conditioning hypotheses `CholC.Cond` with `a = (3/8)²`,
  `A = (13/8)²`, `β = 2` (`child_cond`), the constant of the word condition is at most `512 s²`
  (`Kb_le`), and the solution entries are at most `2^f·43s + 1` (`xRe_le`).
* Bounds on every value of the program (`*_bound`) and the ranges of its entries.
* **`child_circuit`**: the straight-line circuit of the program on the input numerators: well
  formed, at most `2 + 32w²·size` gates, and holding the numerators of
  `CholE.feedbackC b f V Z̃` at scale `2^b` whenever `(k+s+1)⁴·2^{e+q+2f+b+16} < 2^{w-1}`.
* `childProg_size`: the program has at most `400(k+s+1)³` instructions, so
  **`child_circuit_gates`**: at most `2 + 12800 w²(k+s+1)³` gates, the `O(d³b²)` count of the
  dense arithmetic of one stage in Appendix H.5 for `w = O(b)`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace ChildC

open SLC XC CholC CholE Exec Matrix Chol

section Cond

variable {k s e q : ℕ} {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {Zt : QArr s s} {f : ℕ}

/-- The full matrix and rounded phases have operator norm at most `17 / 16`, and the
lower-right block has operator norm at most `9 / 16`. The size and rounding bounds are
`1 ≤ s` and `(k + s) · 2⁻ᶠ ≤ 2⁻¹⁶`. -/
structure Norms (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (Zt : QArr s s) (f : ℕ) : Prop where
  hV : ‖cm V‖ ≤ 17 / 16
  hD : ‖blkD (cm V)‖ ≤ 9 / 16
  hZ : ‖cm Zt.get‖ ≤ 17 / 16
  hs : 1 ≤ s
  hf : ((k : ℝ) + s) * (1 / 2) ^ f ≤ 1 / 65536

theorem Norms.su (N : Norms V Zt f) : (s : ℝ) * (1 / 2) ^ f ≤ 1 / 65536 := by
  have := N.hf
  have h0 : (0 : ℝ) ≤ k * (1 / 2) ^ f := by positivity
  nlinarith

theorem Norms.u_le (N : Norms V Zt f) : (1 / 2 : ℝ) ^ f ≤ 1 / 65536 := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast N.hs
  have := N.su
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ f := by positivity
  nlinarith

theorem norm_Mh (N : Norms V Zt f) : ‖cm (rndM f (V.toBlocks₂₂ * Zt.get))‖ ≤ 5 / 8 := by
  have hMc : cm (V.toBlocks₂₂ * Zt.get) = blkD (cm V) * cm Zt.get := by rw [cm_mul]; rfl
  have hM : ‖blkD (cm V) * cm Zt.get‖ ≤ 153 / 256 :=
    (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg (blkD (cm V)), norm_nonneg (cm Zt.get),
      N.hD, N.hZ])
  have hr := rndM_err f (V.toBlocks₂₂ * Zt.get)
  simp only [Fintype.card_fin] at hr
  rw [hMc] at hr
  have := norm_sub_norm_le (cm (rndM f (V.toBlocks₂₂ * Zt.get))) (blkD (cm V) * cm Zt.get)
  have := N.su
  nlinarith

theorem norm_Ch (N : Norms V Zt f) : ‖cm (rndM f V.toBlocks₂₁)‖ ≤ 9 / 8 := by
  have hC : ‖LinearQuerySynthesis.blkC (cm V)‖ ≤ 17 / 16 := (norm_toBlocks₂₁_le _).trans N.hV
  have hr := rndM_err f V.toBlocks₂₁
  simp only [Fintype.card_fin] at hr
  have e : cm V.toBlocks₂₁ = LinearQuerySynthesis.blkC (cm V) := rfl
  rw [e] at hr
  have := norm_sub_norm_le (cm (rndM f V.toBlocks₂₁)) (LinearQuerySynthesis.blkC (cm V))
  have := N.hf
  nlinarith

/-- An entry of a matrix is at most its operator norm. -/
theorem entry_le_norm {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (c : Fin n) :
    ‖Q i c‖ ≤ ‖Q‖ :=
  (norm_le_n2 (fun i => Q i c) i).trans (n2_col_le Q c)

variable {vr vi zr zi : ℕ → ℕ → ℤ}

theorem ofNum_gv (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) :
    ofNum f (gF s (gRv k s e q f vr vi zr zi)) (gF s (gIv k s e q f vr vi zr zi)) =
      ((1 : Matrix (Fin s) (Fin s) ℂ) - cm (rndM f (V.toBlocks₂₂ * Zt.get)))ᴴ *
        (1 - cm (rndM f (V.toBlocks₂₂ * Zt.get))) := by
  rw [← gF_gRe f hV hZ, ← gF_gIm f hV hZ, ofNum_g]

theorem ofNum_bv (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) :
    ofNum f (bF s k (bRv k s e q f vr vi zr zi)) (bF s k (bIv k s e q f vr vi zr zi)) =
      ((1 : Matrix (Fin s) (Fin s) ℂ) - cm (rndM f (V.toBlocks₂₂ * Zt.get)))ᴴ *
        cm (rndM f V.toBlocks₂₁) := by
  rw [← bF_bRe f hV hZ, ← bF_bIm f hV hZ, ofNum_b]

/-- **The normal equations are well conditioned.** -/
theorem child_cond (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi) :
    Cond s k f (gRv k s e q f vr vi zr zi) (gIv k s e q f vr vi zr zi)
      (bRv k s e q f vr vi zr zi) (bIv k s e q f vr vi zr zi) ((3 / 8) ^ 2) ((13 / 8) ^ 2) 2 := by
  obtain ⟨hG, hpos, hA⟩ := normalEq_hyps (norm_Mh N)
  have hu := N.su
  have hhF : hF f = 2 * (1 / 2 : ℝ) ^ f := hF_eq f
  refine ⟨?_, by norm_num, ?_, ?_, by norm_num, by norm_num, fun i c => ?_, ?_⟩
  · rw [ofNum_gv hV hZ]; exact hG
  · rw [ofNum_gv hV hZ]; exact hpos
  · rw [ofNum_gv hV hZ]; exact hA
  · rw [ofNum_bv hV hZ]
    refine (entry_le_norm _ i c).trans ((norm_mul_le' _ _).trans ?_)
    have h1 : ‖((1 : Matrix (Fin s) (Fin s) ℂ) - cm (rndM f (V.toBlocks₂₂ * Zt.get)))ᴴ‖ ≤ 13 / 8 := by
      rw [norm_conjTranspose']
      refine (norm_sub_le _ _).trans ?_
      have := norm_one_le' (n := Fin s); have := norm_Mh N; linarith
    have h2 := norm_Ch N
    nlinarith [norm_nonneg (((1 : Matrix (Fin s) (Fin s) ℂ) -
      cm (rndM f (V.toBlocks₂₂ * Zt.get)))ᴴ), norm_nonneg (cm (rndM f V.toBlocks₂₁))]
  · show (s : ℝ) * etaF f ((13 / 8) ^ 2) ≤ (3 / 8) ^ 2 / 2
    rw [etaF, sqrt_thirteen_eighths_sq, hhF]
    have := N.u_le
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ f := by positivity
    have h1 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    nlinarith

end Cond

section Kb

variable {k s e q : ℕ} {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {Zt : QArr s s} {f : ℕ}

/-- The pieces of the constants for the normal equations of a feedback update. -/
theorem pieces_le (N : Norms V Zt f) :
    etaF f ((13 / 8) ^ 2) ≤ 1 / 2 ∧ eta1F f ((13 / 8) ^ 2) ≤ 1 / 2 ∧
    ellF f ((13 / 8) ^ 2) ≤ 2 ∧
    Real.sqrt (s * ((13 / 8) ^ 2 + etaF f ((13 / 8) ^ 2))) ≤ 2 * Real.sqrt s ∧
    eta1F f ((13 / 8) ^ 2) * (1 + Real.sqrt (s * ((13 / 8) ^ 2 + etaF f ((13 / 8) ^ 2)))) ≤ 1 / 2 := by
  have hu := N.u_le
  have hsu := N.su
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast N.hs
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ f := by positivity
  have hh : hF f = 2 * (1 / 2 : ℝ) ^ f := hF_eq f
  have he : etaF f ((13 / 8) ^ 2) ≤ 8 * (1 / 2 : ℝ) ^ f := by
    rw [etaF, sqrt_thirteen_eighths_sq, hh]; nlinarith
  have he0 : 0 ≤ etaF f ((13 / 8) ^ 2) := etaF_nonneg f _
  have he1 : eta1F f ((13 / 8) ^ 2) ≤ 4 * (1 / 2 : ℝ) ^ f := by
    rw [eta1F, sqrt_thirteen_eighths_sq, hh]; nlinarith
  have hsq : Real.sqrt s ≤ s := sqrt_nat_le_self N.hs
  have hsq0 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
  have hA4 : (13 / 8 : ℝ) ^ 2 + etaF f ((13 / 8) ^ 2) ≤ 4 := by nlinarith
  have hroot : Real.sqrt (s * ((13 / 8) ^ 2 + etaF f ((13 / 8) ^ 2))) ≤ 2 * Real.sqrt s := by
    calc Real.sqrt (s * ((13 / 8) ^ 2 + etaF f ((13 / 8) ^ 2))) ≤ Real.sqrt (s * 4) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * Real.sqrt s := by
          rw [Real.sqrt_mul (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]; ring
  refine ⟨by linarith, by linarith, ?_, hroot, ?_⟩
  · rw [ellF]
    calc Real.sqrt ((13 / 8) ^ 2 + etaF f ((13 / 8) ^ 2)) ≤ Real.sqrt (2 ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  · have he10 := eta1F_nonneg f ((13 / 8) ^ 2)
    calc eta1F f ((13 / 8) ^ 2) * (1 + Real.sqrt (s * ((13 / 8) ^ 2 + etaF f ((13 / 8) ^ 2))))
        ≤ 4 * (1 / 2 : ℝ) ^ f * (1 + 2 * s) := by
          refine mul_le_mul he1 (by linarith) (by positivity) (by positivity)
      _ ≤ 1 / 2 := by nlinarith

theorem xiF_le (N : Norms V Zt f) :
    xiF s f ((3 / 8) ^ 2) ((13 / 8) ^ 2) 2 ≤ 43 * Real.sqrt s := by
  obtain ⟨-, -, -, -, h5⟩ := pieces_le N
  have hsq0 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
  rw [xiF]
  have : Real.sqrt s * (2 + eta1F f ((13 / 8) ^ 2) *
      (1 + Real.sqrt (s * ((13 / 8) ^ 2 + etaF f ((13 / 8) ^ 2))))) ≤ Real.sqrt s * (5 / 2) := by
    gcongr; linarith
  calc 2 / (3 / 8) ^ 2 * (Real.sqrt s * (2 + eta1F f ((13 / 8) ^ 2) *
        (1 + Real.sqrt (s * ((13 / 8) ^ 2 + etaF f ((13 / 8) ^ 2))))))
      ≤ 2 / (3 / 8) ^ 2 * (Real.sqrt s * (5 / 2)) := by gcongr
    _ ≤ 43 * Real.sqrt s := by nlinarith

/-- **The constant of the word condition is at most `512 s²`.** -/
theorem Kb_le (N : Norms V Zt f) : Kb s f ((3 / 8) ^ 2) ((13 / 8) ^ 2) 2 ≤ 512 * (s : ℝ) ^ 2 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := pieces_le N
  have hxi := xiF_le N
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast N.hs
  have hsq : Real.sqrt s ≤ s := sqrt_nat_le_self N.hs
  have hsq0 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
  have he0 := etaF_nonneg f ((13 / 8) ^ 2)
  have he10 := eta1F_nonneg f ((13 / 8) ^ 2)
  have hl0 := ellF_nonneg f ((13 / 8) ^ 2)
  have hxi0 : 0 ≤ xiF s f ((3 / 8) ^ 2) ((13 / 8) ^ 2) 2 := by
    rw [xiF]; have := eta1F_nonneg f ((13 / 8) ^ 2); positivity
  have hups : upsF s f ((3 / 8) ^ 2) ((13 / 8) ^ 2) 2 ≤ 1 + 86 * s := by
    rw [upsF]
    have : Real.sqrt (s * ((13 / 8) ^ 2 + etaF f ((13 / 8) ^ 2))) *
        xiF s f ((3 / 8) ^ 2) ((13 / 8) ^ 2) 2 ≤ 2 * Real.sqrt s * (43 * Real.sqrt s) :=
      mul_le_mul h4 hxi hxi0 (by positivity)
    have e : 2 * Real.sqrt s * (43 * Real.sqrt s) = 86 * s := by
      have := Real.mul_self_sqrt (Nat.cast_nonneg s : (0 : ℝ) ≤ s); nlinarith
    linarith
  have hups0 : 0 ≤ upsF s f ((3 / 8) ^ 2) ((13 / 8) ^ 2) 2 := by
    rw [upsF]; have := Real.sqrt_nonneg (s * ((13 / 8) ^ 2 + etaF f ((13 / 8) ^ 2))); positivity
  rw [Kb]
  have t1 : (s : ℝ) * ellF f ((13 / 8) ^ 2) * upsF s f ((3 / 8) ^ 2) ((13 / 8) ^ 2) 2 ≤
      s * 2 * (1 + 86 * s) := by gcongr
  have t2 : (s : ℝ) * ellF f ((13 / 8) ^ 2) * xiF s f ((3 / 8) ^ 2) ((13 / 8) ^ 2) 2 ≤
      s * 2 * (43 * s) := by gcongr; linarith
  have t3 : (s : ℝ) * ((13 / 8) ^ 2 + etaF f ((13 / 8) ^ 2)) ≤ s * 4 := by gcongr; nlinarith
  nlinarith

end Kb

/-! ### Bounds on the values -/

section Bounds

variable {k s e q : ℕ} {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {Zt : QArr s s} {f : ℕ}
  {vr vi zr zi : ℕ → ℕ → ℤ}

/-- An index of the stored matrix for a position below `k + s`. -/
def toIx (x : ℕ) (hx : x < k + s) : Fin k ⊕ Fin s :=
  if h : x < k then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x - k, by omega⟩

theorem ix_toIx (x : ℕ) (hx : x < k + s) : ix (toIx x hx) = x := by
  unfold toIx ix
  split_ifs with h
  · rfl
  · simp only [Sum.elim_inr]; omega

theorem num_abs_le {n : ℤ} {z : QC} {a : ℕ} (hz : z.re = (n : ℚ) / 2 ^ a ∨ z.im = (n : ℚ) / 2 ^ a)
    (hn : ‖QC.toC z‖ ≤ 17 / 16) : |n| ≤ 2 ^ (a + 1) := by
  have hpos : (0 : ℝ) < 2 ^ a := by positivity
  have h1 : |(n : ℝ)| / 2 ^ a ≤ 17 / 16 := by
    rcases hz with h | h
    · have e : ((z.re : ℚ) : ℝ) = (n : ℝ) / 2 ^ a := by rw [h]; push_cast; rfl
      have := Complex.abs_re_le_norm (QC.toC z)
      rw [QC.toC_re, e, abs_div, abs_of_pos hpos] at this
      linarith
    · have e : ((z.im : ℚ) : ℝ) = (n : ℝ) / 2 ^ a := by rw [h]; push_cast; rfl
      have := Complex.abs_im_le_norm (QC.toC z)
      rw [QC.toC_im, e, abs_div, abs_of_pos hpos] at this
      linarith
  have h2 : |(n : ℝ)| ≤ 17 / 16 * 2 ^ a := by rwa [div_le_iff₀ hpos] at h1
  have h3 : |(n : ℝ)| ≤ 2 ^ (a + 1) := by rw [pow_succ]; nlinarith
  exact_mod_cast h3

theorem vr_le (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) {x y : ℕ} (hx : x < k + s)
    (hy : y < k + s) : |vr x y| ≤ 2 ^ (e + 1) ∧ |vi x y| ≤ 2 ^ (e + 1) := by
  have hn : ‖QC.toC (V (toIx x hx) (toIx y hy))‖ ≤ 17 / 16 :=
    (norm_apply_le_norm (cm V) _ _).trans N.hV
  have h := hV (toIx x hx) (toIx y hy)
  rw [ix_toIx, ix_toIx] at h
  exact ⟨num_abs_le (Or.inl (by rw [h])) hn, num_abs_le (Or.inr (by rw [h])) hn⟩

theorem zr_le (N : Norms V Zt f) (hZ : ZNum q Zt zr zi) {l m : ℕ} (hl : l < s) (hm : m < s) :
    |zr l m| ≤ 2 ^ (q + 1) ∧ |zi l m| ≤ 2 ^ (q + 1) := by
  have hn : ‖QC.toC (Zt.get ⟨l, hl⟩ ⟨m, hm⟩)‖ ≤ 17 / 16 :=
    (norm_apply_le_norm (cm Zt.get) _ _).trans N.hZ
  have h := hZ ⟨l, hl⟩ ⟨m, hm⟩
  exact ⟨num_abs_le (Or.inl (by rw [h])) hn, num_abs_le (Or.inr (by rw [h])) hn⟩

/-- `|⌊x⌋| ≤ |x| + 1`. -/
theorem abs_floor_le (x : ℝ) : |((⌊x⌋ : ℤ) : ℝ)| ≤ |x| + 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  rw [abs_le]
  constructor
  · have := neg_abs_le x; linarith
  · have := le_abs_self x; linarith

theorem xF_le (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi)
    (l : Fin s) (c : Fin k) :
    ‖XF f (gF s (gRv k s e q f vr vi zr zi)) (gF s (gIv k s e q f vr vi zr zi))
      (bF s k (bRv k s e q f vr vi zr zi)) (bF s k (bIv k s e q f vr vi zr zi)) l c‖ ≤ 43 * s := by
  have C := child_cond N hV hZ
  have hsm : (s : ℝ) * (hF f * (2 * Real.sqrt ((13 / 8) ^ 2) + hF f)) ≤ (3 / 8) ^ 2 / 2 := C.hsmall
  have h := solve_bound C.hG C.ha C.hpos C.hA (hF_nonneg f) (hrqF f) (hrsF f) hsm _ C.hB c
  have h2 : n2 (fun i => XF f (gF s (gRv k s e q f vr vi zr zi)) (gF s (gIv k s e q f vr vi zr zi))
      (bF s k (bRv k s e q f vr vi zr zi)) (bF s k (bIv k s e q f vr vi zr zi)) i c) ≤
      xiF s f ((3 / 8) ^ 2) ((13 / 8) ^ 2) 2 := h
  have hsq : Real.sqrt s ≤ s := sqrt_nat_le_self N.hs
  refine (norm_le_n2 _ l).trans (h2.trans ((xiF_le N).trans ?_))
  linarith

/-- **The integer parts of the solution are at most `2^{f+6} s`.** -/
theorem xRe_le (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi)
    (l c : ℕ) : |xRe k s e q f vr vi zr zi l c| ≤ 2 ^ (f + 6) * s ∧
      |xIm k s e q f vr vi zr zi l c| ≤ 2 ^ (f + 6) * s := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast N.hs
  have hp : (0 : ℝ) < 2 ^ f := by positivity
  by_cases h : l < s ∧ c < k
  · have hX := xF_le N hV hZ ⟨l, h.1⟩ ⟨c, h.2⟩
    set z := XF f (gF s (gRv k s e q f vr vi zr zi)) (gF s (gIv k s e q f vr vi zr zi))
      (bF s k (bRv k s e q f vr vi zr zi)) (bF s k (bIv k s e q f vr vi zr zi)) ⟨l, h.1⟩ ⟨c, h.2⟩
    have key : ∀ t : ℝ, |t| ≤ ‖z‖ → |((⌊(2 : ℝ) ^ f * t⌋ : ℤ) : ℝ)| ≤ 2 ^ (f + 6) * s := by
      intro t ht
      refine (abs_floor_le _).trans ?_
      rw [abs_mul, abs_of_pos hp, pow_add]
      have : (2 : ℝ) ^ f * |t| ≤ 2 ^ f * (43 * s) := by gcongr; linarith
      have h1 : (1 : ℝ) ≤ 2 ^ f := one_le_pow₀ (by norm_num)
      nlinarith
    constructor
    · simp only [xRe, Xre, dite_eq_left h, dre]
      have := key z.re (Complex.abs_re_le_norm z)
      exact_mod_cast this
    · simp only [xIm, Xim, dite_eq_left h, dim]
      have := key z.im (Complex.abs_im_le_norm z)
      exact_mod_cast this
  · simp only [xRe, Xre, xIm, Xim, dite_eq_right h, abs_zero]
    constructor <;> positivity

end Bounds

/-! ### The ranges of the entries -/

section Helpers

theorem inR {W : ℕ} {x B : ℤ} (h : |x| ≤ B) (hB : B < 2 ^ (W - 1)) : InRange W x :=
  CholC.inRange_of_abs (lt_of_le_of_lt h hB)

theorem abs_ediv_pow_le {a M : ℤ} {c : ℕ} (h : |a| ≤ M * 2 ^ c) : |a / 2 ^ c| ≤ M := by
  have hd : (0 : ℤ) < 2 ^ c := by positivity
  have h1 := abs_le.1 h
  rw [abs_le]
  constructor
  · have : (-M * 2 ^ c) / 2 ^ c ≤ a / 2 ^ c := Int.ediv_le_ediv hd (by linarith)
    rwa [Int.mul_ediv_cancel _ hd.ne'] at this
  · have : a / 2 ^ c ≤ (M * 2 ^ c) / 2 ^ c := Int.ediv_le_ediv hd h1.2
    rwa [Int.mul_ediv_cancel _ hd.ne'] at this

/-- The two shapes `x y - z t` and `x y + z t` of the terms of the sums. -/
theorem allIn_pm {W : ℕ} {v : ℕ → ℤ} {a1 b1 a2 b2 : ℕ} {X Y B : ℤ}
    (h1 : |v a1| ≤ X) (h2 : |v b1| ≤ Y) (h3 : |v a2| ≤ X) (h4 : |v b2| ≤ Y)
    (hX : X ≤ B) (hY : Y ≤ B) (hXY : 2 * (X * Y) ≤ B) (hB : B < 2 ^ (W - 1)) :
    ((WExp.sub (.mul (.var a1) (.var b1)) (.mul (.var a2) (.var b2))).AllIn W v ∧
      |(WExp.sub (.mul (.var a1) (.var b1)) (.mul (.var a2) (.var b2))).eval v| ≤ 2 * (X * Y)) ∧
    ((WExp.add (.mul (.var a1) (.var b1)) (.mul (.var a2) (.var b2))).AllIn W v ∧
      |(WExp.add (.mul (.var a1) (.var b1)) (.mul (.var a2) (.var b2))).eval v| ≤ 2 * (X * Y)) := by
  have hX0 : 0 ≤ X := (abs_nonneg _).trans h1
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans h2
  have p1 : |v a1 * v b1| ≤ X * Y := by rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hX0
  have p2 : |v a2 * v b2| ≤ X * Y := by rw [abs_mul]; exact mul_le_mul h3 h4 (abs_nonneg _) hX0
  have hXY0 : 0 ≤ X * Y := mul_nonneg hX0 hY0
  have hXYB : X * Y ≤ B := by linarith
  have s1 : |v a1 * v b1 - v a2 * v b2| ≤ 2 * (X * Y) := (abs_sub _ _).trans (by linarith)
  have s2 : |v a1 * v b1 + v a2 * v b2| ≤ 2 * (X * Y) := (abs_add_le _ _).trans (by linarith)
  simp only [WExp.AllIn, WExp.eval]
  exact ⟨⟨⟨⟨inR h1 (hX.trans_lt hB), inR h2 (hY.trans_lt hB), inR p1 (hXYB.trans_lt hB)⟩,
    ⟨inR h3 (hX.trans_lt hB), inR h4 (hY.trans_lt hB), inR p2 (hXYB.trans_lt hB)⟩,
    inR s1 (hXY.trans_lt hB)⟩, s1⟩,
    ⟨⟨⟨inR h1 (hX.trans_lt hB), inR h2 (hY.trans_lt hB), inR p1 (hXYB.trans_lt hB)⟩,
    ⟨inR h3 (hX.trans_lt hB), inR h4 (hY.trans_lt hB), inR p2 (hXYB.trans_lt hB)⟩,
    inR s2 (hXY.trans_lt hB)⟩, s2⟩⟩

/-- A sum of bounded terms. -/
theorem allIn_sumB {W : ℕ} {v : ℕ → ℤ} {t : ℕ → WExp} {n : ℕ} {T B : ℤ} (hT : 0 ≤ T)
    (ht : ∀ l < n, (t l).AllIn W v ∧ |(t l).eval v| ≤ T) (hnT : n * T ≤ B)
    (hB : B < 2 ^ (W - 1)) :
    (sumE t n).AllIn W v ∧ |(sumE t n).eval v| ≤ n * T := by
  have hps : ∀ m ≤ n, |∑ l ∈ Finset.range m, (t l).eval v| ≤ m * T := by
    intro m hm
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l ∈ Finset.range m, |(t l).eval v| ≤ ∑ _l ∈ Finset.range m, T :=
          Finset.sum_le_sum fun l hl => (ht l (by simp at hl; omega)).2
      _ = m * T := by simp
  refine ⟨allIn_sumE n (fun l hl => (ht l hl).1) (fun m hm => inR ((hps m hm).trans ?_) hB), ?_⟩
  · calc (m : ℤ) * T ≤ n * T := by gcongr
      _ ≤ B := hnT
  · rw [eval_sumE]; exact hps n le_rfl

end Helpers

section Ranges

variable {k s e q f b w : ℕ} {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {Zt : QArr s s}
  {vr vi zr zi : ℕ → ℕ → ℤ}

/-- **The bound on every value of the program** besides the Cholesky solve. -/
def Bd (k s e q f b : ℕ) : ℤ := ((k + s + 1 : ℕ) : ℤ) ^ 4 * 2 ^ (e + q + 2 * f + b + 16)

theorem bd_le {a c : ℕ} (ha : a ≤ 4) (hc : c ≤ e + q + 2 * f + b + 16) :
    ((k + s + 1 : ℕ) : ℤ) ^ a * 2 ^ c ≤ Bd k s e q f b := by
  have h1 : (1 : ℤ) ≤ ((k + s + 1 : ℕ) : ℤ) := by push_cast; omega
  unfold Bd
  exact mul_le_mul (pow_le_pow_right₀ h1 ha) (pow_le_pow_right₀ (by norm_num) hc)
    (by positivity) (by positivity)

theorem s_le_S : (s : ℤ) ≤ ((k + s + 1 : ℕ) : ℤ) := by push_cast; omega
theorem s1_le_S : (s : ℤ) + 1 ≤ ((k + s + 1 : ℕ) : ℤ) := by push_cast; omega

end Ranges

section BlockRanges

variable {k s e q f b w : ℕ} {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {Zt : QArr s s}
  {vr vi zr zi : ℕ → ℕ → ℤ}

theorem bdS {a c : ℕ} {x : ℤ} (hx : x ≤ (s : ℤ) ^ a * 2 ^ c) (ha : a ≤ 4)
    (hc : c ≤ e + q + 2 * f + b + 16) : x ≤ Bd k s e q f b := by
  refine hx.trans (le_trans ?_ (bd_le (k := k) ha hc))
  gcongr
  omega

theorem bdS1 {a c : ℕ} {x : ℤ} (hx : x ≤ ((s : ℤ) + 1) ^ a * 2 ^ c) (ha : a ≤ 4)
    (hc : c ≤ e + q + 2 * f + b + 16) : x ≤ Bd k s e q f b := by
  refine hx.trans (le_trans ?_ (bd_le (k := k) ha hc))
  have h0 : (0 : ℤ) ≤ (s : ℤ) + 1 := by positivity
  gcongr
  exact s1_le_S

theorem cv_in_vr (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) {x y : ℕ} (hx : x < k + s)
    (hy : y < k + s) : |cv k s e q f b w vr vi zr zi (vrI k s x y)| ≤ 2 ^ (e + 1) ∧
      |cv k s e q f b w vr vi zr zi (viI k s x y)| ≤ 2 ^ (e + 1) := by
  rw [cv_vr hx hy, cv_vi hx hy]; exact vr_le N hV hx hy

theorem cv_in_zr (N : Norms V Zt f) (hZ : ZNum q Zt zr zi) {l m : ℕ} (hl : l < s) (hm : m < s) :
    |cv k s e q f b w vr vi zr zi (zrI k s l m)| ≤ 2 ^ (q + 1) ∧
      |cv k s e q f b w vr vi zr zi (ziI k s l m)| ≤ 2 ^ (q + 1) := by
  rw [cv_zr hl hm, cv_zi hl hm]; exact zr_le N hZ hl hm

theorem two_pow_mul_eq (e q : ℕ) : 2 * ((2 : ℤ) ^ (e + 1) * 2 ^ (q + 1)) = 2 ^ (e + q + 3) := by
  rw [show e + q + 3 = (e + 1) + (q + 1) + 1 by omega, pow_succ, pow_add]; ring

variable (hB : Bd k s e q f b < 2 ^ (w - 1))
include hB

theorem mE_allIn (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi)
    {i j : ℕ} (hi : i < s) (hj : j < s) :
    ((mReE k s i j).AllIn w (cv k s e q f b w vr vi zr zi) ∧
      |(mReE k s i j).eval (cv k s e q f b w vr vi zr zi)| ≤ s * 2 ^ (e + q + 3)) ∧
    ((mImE k s i j).AllIn w (cv k s e q f b w vr vi zr zi) ∧
      |(mImE k s i j).eval (cv k s e q f b w vr vi zr zi)| ≤ s * 2 ^ (e + q + 3)) := by
  have hX : (2 : ℤ) ^ (e + 1) ≤ Bd k s e q f b :=
    bdS (a := 0) (c := e + 1) (by simp) (by norm_num) (by omega)
  have hY : (2 : ℤ) ^ (q + 1) ≤ Bd k s e q f b :=
    bdS (a := 0) (c := q + 1) (by simp) (by norm_num) (by omega)
  have hXY : 2 * ((2 : ℤ) ^ (e + 1) * 2 ^ (q + 1)) ≤ Bd k s e q f b := by
    rw [two_pow_mul_eq]; exact bdS (a := 0) (c := e + q + 3) (by simp) (by norm_num) (by omega)
  have hsT : (s : ℤ) * (2 * ((2 : ℤ) ^ (e + 1) * 2 ^ (q + 1))) ≤ Bd k s e q f b := by
    rw [two_pow_mul_eq]; exact bdS (a := 1) (c := e + q + 3) (by simp) (by norm_num) (by omega)
  have hT : (0 : ℤ) ≤ 2 * ((2 : ℤ) ^ (e + 1) * 2 ^ (q + 1)) := by positivity
  constructor
  · have := allIn_sumB (W := w) (v := cv k s e q f b w vr vi zr zi) (n := s) hT (fun l hl =>
      (allIn_pm (cv_in_vr N hV (x := k + i) (y := k + l) (by omega) (by omega)).1
        (cv_in_zr N hZ hl hj).1 (cv_in_vr N hV (x := k + i) (y := k + l) (by omega) (by omega)).2
        (cv_in_zr N hZ hl hj).2 hX hY hXY hB).1) hsT hB
    rw [← two_pow_mul_eq]; exact this
  · have := allIn_sumB (W := w) (v := cv k s e q f b w vr vi zr zi) (n := s) hT (fun l hl =>
      (allIn_pm (cv_in_vr N hV (x := k + i) (y := k + l) (by omega) (by omega)).1
        (cv_in_zr N hZ hl hj).2 (cv_in_vr N hV (x := k + i) (y := k + l) (by omega) (by omega)).2
        (cv_in_zr N hZ hl hj).1 hX hY hXY hB).2) hsT hB
    rw [← two_pow_mul_eq]; exact this

end BlockRanges

section BlockRanges2

variable {k s e q f b w : ℕ} {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {Zt : QArr s s}
  {vr vi zr zi : ℕ → ℕ → ℤ}
variable (hB : Bd k s e q f b < 2 ^ (w - 1))
include hB

theorem pE_allIn (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi)
    {i j : ℕ} (hi : i < s) (hj : j < s) :
    ((pReE k s e q f i j).AllIn w (cv k s e q f b w vr vi zr zi) ∧
      |(pReE k s e q f i j).eval (cv k s e q f b w vr vi zr zi)| ≤ (s + 1) * 2 ^ (f + 3)) ∧
    ((pImE k s e q f i j).AllIn w (cv k s e q f b w vr vi zr zi) ∧
      |(pImE k s e q f i j).eval (cv k s e q f b w vr vi zr zi)| ≤ (s + 1) * 2 ^ (f + 3)) := by
  obtain ⟨⟨hM1, hM1b⟩, ⟨hM2, hM2b⟩⟩ := mE_allIn hB N hV hZ hi hj
  have hf : (2 : ℤ) ^ f ≤ Bd k s e q f b := bdS (a := 0) (c := f) (by simp) (by norm_num) (by omega)
  have hpf : (0 : ℤ) < 2 ^ f := by positivity
  have key : ∀ x : ℤ, |x| ≤ s * 2 ^ (e + q + 3) →
      |x * 2 ^ f| ≤ s * 2 ^ (e + q + f + 3) ∧ |x * 2 ^ f / 2 ^ (e + q)| ≤ s * 2 ^ (f + 3) := by
    intro x hx
    have h1 : |x * 2 ^ f| ≤ s * 2 ^ (e + q + f + 3) := by
      rw [abs_mul, abs_of_pos hpf, show e + q + f + 3 = (e + q + 3) + f by omega, pow_add,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hx hpf.le
    refine ⟨h1, abs_ediv_pow_le ?_⟩
    rw [show e + q + f + 3 = (f + 3) + (e + q) by omega, pow_add, ← mul_assoc] at h1
    exact h1
  have hb1 : (s : ℤ) * 2 ^ (e + q + f + 3) ≤ Bd k s e q f b :=
    bdS (a := 1) (c := e + q + f + 3) (by simp) (by norm_num) (by omega)
  have hb2 : (s : ℤ) * 2 ^ (f + 3) ≤ Bd k s e q f b :=
    bdS (a := 1) (c := f + 3) (by simp) (by norm_num) (by omega)
  have hb3 : ((s : ℤ) + 1) * 2 ^ (f + 3) ≤ Bd k s e q f b :=
    bdS1 (a := 1) (c := f + 3) (by simp) (by norm_num) (by omega)
  have hsum : ∀ x y : ℤ, |x| ≤ 2 ^ f → |y| ≤ s * 2 ^ (f + 3) → |x - y| ≤ (s + 1) * 2 ^ (f + 3) := by
    intro x y hx hy
    have : (2 : ℤ) ^ f ≤ 2 ^ (f + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc |x - y| ≤ |x| + |y| := abs_sub _ _
      _ ≤ 2 ^ f + s * 2 ^ (f + 3) := add_le_add hx hy
      _ ≤ (s + 1) * 2 ^ (f + 3) := by nlinarith
  have hδ : |(if i = j then (2 : ℤ) ^ f else 0)| ≤ 2 ^ f := by
    split_ifs
    · rw [abs_of_pos hpf]
    · simp only [abs_zero]; positivity
  obtain ⟨k1, k2⟩ := key _ hM1b
  obtain ⟨k3, k4⟩ := key _ hM2b
  have hz : |(0 : ℤ)| ≤ 2 ^ f := by simp only [abs_zero]; positivity
  have hfabs : |(2 : ℤ) ^ f| ≤ Bd k s e q f b := by rw [abs_of_pos hpf]; exact hf
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [pReE, WExp.AllIn, WExp.eval]
    exact ⟨inR (hδ.trans hf) hB, ⟨⟨hM1, inR hfabs hB, inR (k1.trans hb1) hB⟩, inR (k2.trans hb2) hB⟩,
      inR ((hsum _ _ hδ k2).trans hb3) hB⟩
  · simp only [pReE, WExp.eval]; exact hsum _ _ hδ k2
  · simp only [pImE, WExp.AllIn, WExp.eval]
    exact ⟨inR (hz.trans hf) hB, ⟨⟨hM2, inR hfabs hB, inR (k3.trans hb1) hB⟩, inR (k4.trans hb2) hB⟩,
      inR ((hsum _ _ hz k4).trans hb3) hB⟩
  · simp only [pImE, WExp.eval]; exact hsum _ _ hz k4

theorem cE_allIn (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) {i c : ℕ} (hi : i < s)
    (hc : c < k) :
    ((cReE k s e f i c).AllIn w (cv k s e q f b w vr vi zr zi) ∧
      |(cReE k s e f i c).eval (cv k s e q f b w vr vi zr zi)| ≤ 2 ^ (f + 1)) ∧
    ((cImE k s e f i c).AllIn w (cv k s e q f b w vr vi zr zi) ∧
      |(cImE k s e f i c).eval (cv k s e q f b w vr vi zr zi)| ≤ 2 ^ (f + 1)) := by
  obtain ⟨h1, h2⟩ := cv_in_vr (b := b) (w := w) (zr := zr) (zi := zi) (q := q) N hV
    (x := k + i) (y := c) (by omega) (by omega)
  have hpf : (0 : ℤ) < 2 ^ f := by positivity
  have he : (2 : ℤ) ^ (e + 1) ≤ Bd k s e q f b :=
    bdS (a := 0) (c := e + 1) (by simp) (by norm_num) (by omega)
  have hf : |(2 : ℤ) ^ f| ≤ Bd k s e q f b := by
    rw [abs_of_pos hpf]; exact bdS (a := 0) (c := f) (by simp) (by norm_num) (by omega)
  have hef : (2 : ℤ) ^ (e + f + 1) ≤ Bd k s e q f b :=
    bdS (a := 0) (c := e + f + 1) (by simp) (by norm_num) (by omega)
  have hf1 : (2 : ℤ) ^ (f + 1) ≤ Bd k s e q f b :=
    bdS (a := 0) (c := f + 1) (by simp) (by norm_num) (by omega)
  have key : ∀ x : ℤ, |x| ≤ 2 ^ (e + 1) → |x * 2 ^ f| ≤ 2 ^ (e + f + 1) ∧
      |x * 2 ^ f / 2 ^ e| ≤ 2 ^ (f + 1) := by
    intro x hx
    have h1 : |x * 2 ^ f| ≤ 2 ^ (e + f + 1) := by
      rw [abs_mul, abs_of_pos hpf, show e + f + 1 = (e + 1) + f by omega, pow_add]
      exact mul_le_mul_of_nonneg_right hx hpf.le
    refine ⟨h1, abs_ediv_pow_le ?_⟩
    rw [show e + f + 1 = (f + 1) + e by omega, pow_add] at h1
    exact h1
  obtain ⟨k1, k2⟩ := key _ h1
  obtain ⟨k3, k4⟩ := key _ h2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [cReE, WExp.AllIn, WExp.eval]
    exact ⟨⟨inR (h1.trans he) hB, inR hf hB, inR (k1.trans hef) hB⟩, inR (k2.trans hf1) hB⟩
  · simp only [cReE, WExp.eval]; exact k2
  · simp only [cImE, WExp.AllIn, WExp.eval]
    exact ⟨⟨inR (h2.trans he) hB, inR hf hB, inR (k3.trans hef) hB⟩, inR (k4.trans hf1) hB⟩
  · simp only [cImE, WExp.eval]; exact k4

end BlockRanges2

section BlockRanges3

variable {k s e q f b w : ℕ} {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {Zt : QArr s s}
  {vr vi zr zi : ℕ → ℕ → ℤ}
variable (hB : Bd k s e q f b < 2 ^ (w - 1))
include hB

theorem cv_p_le (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi)
    {m i : ℕ} (hm : m < s) (hi : i < s) :
    |cv k s e q f b w vr vi zr zi (pRI k s m i)| ≤ (s + 1) * 2 ^ (f + 3) ∧
      |cv k s e q f b w vr vi zr zi (pII k s m i)| ≤ (s + 1) * 2 ^ (f + 3) := by
  rw [cv_pR hm hi, cv_pI hm hi, ← eval_pReE (b := b) (w := w) hm hi,
    ← eval_pImE (b := b) (w := w) hm hi]
  exact ⟨(pE_allIn hB N hV hZ hm hi).1.2, (pE_allIn hB N hV hZ hm hi).2.2⟩

theorem cv_c_le (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) {m c : ℕ} (hm : m < s)
    (hc : c < k) :
    |cv k s e q f b w vr vi zr zi (cRI k s m c)| ≤ (s + 1) * 2 ^ (f + 3) ∧
      |cv k s e q f b w vr vi zr zi (cII k s m c)| ≤ (s + 1) * 2 ^ (f + 3) := by
  have h4 : (2 : ℤ) ^ (f + 1) ≤ (s + 1) * 2 ^ (f + 3) := by
    have : (2 : ℤ) ^ (f + 1) ≤ 2 ^ (f + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h0 : (0 : ℤ) ≤ 2 ^ (f + 3) := by positivity
    have h1 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
    nlinarith
  rw [cv_cR hm hc, cv_cI hm hc]
  have e1 : cRv k e f vr m c = (cReE k s e f m c).eval (cv k s e q f b w vr vi zr zi) := by
    simp only [cReE, WExp.eval, cRv]; rw [cv_vr (by omega) (by omega)]
  have e2 : cIv k e f vi m c = (cImE k s e f m c).eval (cv k s e q f b w vr vi zr zi) := by
    simp only [cImE, WExp.eval, cIv]; rw [cv_vi (by omega) (by omega)]
  rw [e1, e2]
  exact ⟨(cE_allIn hB N hV hm hc).1.2.trans h4, (cE_allIn hB N hV hm hc).2.2.trans h4⟩

theorem gE_allIn (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi)
    {p : ℕ} (hp : p < nIn s k) : (gEnt k s p).AllIn w (cv k s e q f b w vr vi zr zi) := by
  have hs : 0 < s := N.hs
  set X : ℤ := ((s : ℤ) + 1) * 2 ^ (f + 3) with hXdef
  have hX0 : (0 : ℤ) ≤ X := by positivity
  have hXB : X ≤ Bd k s e q f b := bdS1 (a := 1) (c := f + 3) (by simp [hXdef]) (by norm_num)
    (by omega)
  have e2 : 2 * (X * X) = ((s : ℤ) + 1) ^ 2 * 2 ^ (2 * f + 7) := by
    rw [hXdef, show 2 * f + 7 = (f + 3) + (f + 3) + 1 by omega, pow_succ, pow_add]; ring
  have hXX : 2 * (X * X) ≤ Bd k s e q f b := by
    rw [e2]; exact bdS1 (a := 2) (c := 2 * f + 7) le_rfl (by norm_num) (by omega)
  have hsT : (s : ℤ) * (2 * (X * X)) ≤ Bd k s e q f b := by
    rw [e2]
    refine bdS1 (a := 3) (c := 2 * f + 7) ?_ (by norm_num) (by omega)
    have h0 : (0 : ℤ) ≤ ((s : ℤ) + 1) ^ 2 * 2 ^ (2 * f + 7) := by positivity
    calc (s : ℤ) * (((s : ℤ) + 1) ^ 2 * 2 ^ (2 * f + 7)) ≤
        ((s : ℤ) + 1) * (((s : ℤ) + 1) ^ 2 * 2 ^ (2 * f + 7)) := by gcongr; linarith
      _ = ((s : ℤ) + 1) ^ 3 * 2 ^ (2 * f + 7) := by ring
  have hT : (0 : ℤ) ≤ 2 * (X * X) := by positivity
  unfold gEnt
  split_ifs with h2 h3 h4
  · have hi : p / s < s := Nat.div_lt_of_lt_mul h2
    have hj : p % s < s := Nat.mod_lt _ hs
    exact (allIn_sumB (n := s) hT (fun m hm => (allIn_pm (cv_p_le hB N hV hZ hm hi).1
      (cv_p_le hB N hV hZ hm hj).1 (cv_p_le hB N hV hZ hm hi).2 (cv_p_le hB N hV hZ hm hj).2
      hXB hXB hXX hB).2) hsT hB).1
  · have hi : (p - s * s) / s < s := Nat.div_lt_of_lt_mul (by omega)
    have hj : (p - s * s) % s < s := Nat.mod_lt _ hs
    exact (allIn_sumB (n := s) hT (fun m hm => (allIn_pm (cv_p_le hB N hV hZ hm hi).1
      (cv_p_le hB N hV hZ hm hj).2 (cv_p_le hB N hV hZ hm hi).2 (cv_p_le hB N hV hZ hm hj).1
      hXB hXB hXX hB).1) hsT hB).1
  · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at h3 h4; omega)
    have hi : (p - 2 * (s * s)) / k < s :=
      Nat.div_lt_of_lt_mul (by have := Nat.mul_comm k s; omega)
    have hj : (p - 2 * (s * s)) % k < k := Nat.mod_lt _ hk
    exact (allIn_sumB (n := s) hT (fun m hm => (allIn_pm (cv_p_le hB N hV hZ hm hi).1
      (cv_c_le hB N hV hm hj).1 (cv_p_le hB N hV hZ hm hi).2 (cv_c_le hB N hV hm hj).2
      hXB hXB hXX hB).2) hsT hB).1
  · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp [nIn] at hp h4; omega)
    have hi : (p - 2 * (s * s) - s * k) / k < s :=
      Nat.div_lt_of_lt_mul (by have := Nat.mul_comm k s; unfold nIn at hp; omega)
    have hj : (p - 2 * (s * s) - s * k) % k < k := Nat.mod_lt _ hk
    exact (allIn_sumB (n := s) hT (fun m hm => (allIn_pm (cv_p_le hB N hV hZ hm hi).1
      (cv_c_le hB N hV hm hj).2 (cv_p_le hB N hV hZ hm hi).2 (cv_c_le hB N hV hm hj).1
      hXB hXB hXX hB).1) hsT hB).1

theorem zE_allIn (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi)
    {i l : ℕ} (hi : i < k) (hl : l < s) :
    ((bzRE k s i l).AllIn w (cv k s e q f b w vr vi zr zi) ∧
      |(bzRE k s i l).eval (cv k s e q f b w vr vi zr zi)| ≤ s * 2 ^ (e + q + 3)) ∧
    ((bzIE k s i l).AllIn w (cv k s e q f b w vr vi zr zi) ∧
      |(bzIE k s i l).eval (cv k s e q f b w vr vi zr zi)| ≤ s * 2 ^ (e + q + 3)) := by
  have hX : (2 : ℤ) ^ (e + 1) ≤ Bd k s e q f b :=
    bdS (a := 0) (c := e + 1) (by simp) (by norm_num) (by omega)
  have hY : (2 : ℤ) ^ (q + 1) ≤ Bd k s e q f b :=
    bdS (a := 0) (c := q + 1) (by simp) (by norm_num) (by omega)
  have hXY : 2 * ((2 : ℤ) ^ (e + 1) * 2 ^ (q + 1)) ≤ Bd k s e q f b := by
    rw [two_pow_mul_eq]; exact bdS (a := 0) (c := e + q + 3) (by simp) (by norm_num) (by omega)
  have hsT : (s : ℤ) * (2 * ((2 : ℤ) ^ (e + 1) * 2 ^ (q + 1))) ≤ Bd k s e q f b := by
    rw [two_pow_mul_eq]; exact bdS (a := 1) (c := e + q + 3) (by simp) (by norm_num) (by omega)
  have hT : (0 : ℤ) ≤ 2 * ((2 : ℤ) ^ (e + 1) * 2 ^ (q + 1)) := by positivity
  constructor
  · have := allIn_sumB (W := w) (v := cv k s e q f b w vr vi zr zi) (n := s) hT (fun m hm =>
      (allIn_pm (cv_in_vr N hV (x := i) (y := k + m) (by omega) (by omega)).1
        (cv_in_zr N hZ hm hl).1 (cv_in_vr N hV (x := i) (y := k + m) (by omega) (by omega)).2
        (cv_in_zr N hZ hm hl).2 hX hY hXY hB).1) hsT hB
    rw [← two_pow_mul_eq]; exact this
  · have := allIn_sumB (W := w) (v := cv k s e q f b w vr vi zr zi) (n := s) hT (fun m hm =>
      (allIn_pm (cv_in_vr N hV (x := i) (y := k + m) (by omega) (by omega)).1
        (cv_in_zr N hZ hm hl).2 (cv_in_vr N hV (x := i) (y := k + m) (by omega) (by omega)).2
        (cv_in_zr N hZ hm hl).1 hX hY hXY hB).2) hsT hB
    rw [← two_pow_mul_eq]; exact this

end BlockRanges3

section BlockRanges4

variable {k s e q f b w : ℕ} {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {Zt : QArr s s}
  {vr vi zr zi : ℕ → ℕ → ℤ}
variable (hB : Bd k s e q f b < 2 ^ (w - 1))
include hB

set_option maxHeartbeats 1000000 in
theorem fE_allIn (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi)
    (G : CholC.Good s k f w (gRv k s e q f vr vi zr zi) (gIv k s e q f vr vi zr zi)
      (bRv k s e q f vr vi zr zi) (bIv k s e q f vr vi zr zi)) {i c : ℕ} (hi : i < k) (hc : c < k) :
    (fReE k s e q f b i c).AllIn w (cv k s e q f b w vr vi zr zi) ∧
      (fImE k s e q f b i c).AllIn w (cv k s e q f b w vr vi zr zi) := by
  have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast N.hs
  set X : ℤ := (s : ℤ) * 2 ^ (e + q + 3) with hXdef
  set Y : ℤ := 2 ^ (f + 6) * (s : ℤ) with hYdef
  have hzl : ∀ l < s, |cv k s e q f b w vr vi zr zi (zRI k s i l)| ≤ X ∧
      |cv k s e q f b w vr vi zr zi (zII k s i l)| ≤ X := fun l hl => by
    rw [cv_zR hi hl, cv_zI hi hl, ← eval_bzRE (e := e) (q := q) (f := f) (b := b) (w := w) hi hl,
      ← eval_bzIE (e := e) (q := q) (f := f) (b := b) (w := w) hi hl]
    exact ⟨(zE_allIn hB N hV hZ hi hl).1.2, (zE_allIn hB N hV hZ hi hl).2.2⟩
  have hxl : ∀ l < s, |cv k s e q f b w vr vi zr zi (xRP k s l c)| ≤ Y ∧
      |cv k s e q f b w vr vi zr zi (xIP k s l c)| ≤ Y := fun l hl => by
    rw [cv_xR G hl hc, cv_xI G hl hc]; exact xRe_le N hV hZ l c
  have eXY : 2 * (X * Y) = (s : ℤ) ^ 2 * 2 ^ (e + q + f + 10) := by
    rw [hXdef, hYdef, show e + q + f + 10 = (e + q + 3) + (f + 6) + 1 by omega, pow_succ, pow_add]
    ring
  have hXB : X ≤ Bd k s e q f b := bdS (a := 1) (c := e + q + 3) (by simp [hXdef]) (by norm_num)
    (by omega)
  have hYB : Y ≤ Bd k s e q f b := bdS (a := 1) (c := f + 6) (by rw [hYdef]; simp [mul_comm])
    (by norm_num) (by omega)
  have hXYB : 2 * (X * Y) ≤ Bd k s e q f b := by
    rw [eXY]; exact bdS (a := 2) (c := e + q + f + 10) le_rfl (by norm_num) (by omega)
  have hsT : (s : ℤ) * (2 * (X * Y)) ≤ Bd k s e q f b := by
    rw [eXY]
    exact bdS (a := 3) (c := e + q + f + 10) (le_of_eq (by ring)) (by norm_num) (by omega)
  have hT : (0 : ℤ) ≤ 2 * (X * Y) := by rw [eXY]; positivity
  have hpb : (0 : ℤ) < 2 ^ b := by positivity
  have hpqf : (0 : ℤ) < 2 ^ (q + f) := by positivity
  have hqf : |(2 : ℤ) ^ (q + f)| ≤ Bd k s e q f b := by
    rw [abs_of_pos hpqf]; exact bdS (a := 0) (c := q + f) (by simp) (by norm_num) (by omega)
  have hb : |(2 : ℤ) ^ b| ≤ Bd k s e q f b := by
    rw [abs_of_pos hpb]; exact bdS (a := 0) (c := b) (by simp) (by norm_num) (by omega)
  have he1 : (2 : ℤ) ^ (e + 1) ≤ Bd k s e q f b :=
    bdS (a := 0) (c := e + 1) (by simp) (by norm_num) (by omega)
  -- the outer nodes
  have outer : ∀ (x S : ℤ), |x| ≤ 2 ^ (e + 1) → |S| ≤ s * (2 * (X * Y)) →
      |x * 2 ^ (q + f)| ≤ Bd k s e q f b ∧ |x * 2 ^ (q + f) + S| ≤ Bd k s e q f b ∧
      |(x * 2 ^ (q + f) + S) * 2 ^ b| ≤ Bd k s e q f b ∧
      |(x * 2 ^ (q + f) + S) * 2 ^ b / 2 ^ (e + q + f)| ≤ Bd k s e q f b := by
    intro x S hx hS
    have h1 : |x * 2 ^ (q + f)| ≤ 2 ^ (e + q + f + 1) := by
      have e1 : (2 : ℤ) ^ (e + q + f + 1) = 2 ^ (e + 1) * 2 ^ (q + f) := by
        rw [← pow_add]; congr 1; omega
      rw [abs_mul, abs_of_pos hpqf, e1]
      exact mul_le_mul_of_nonneg_right hx hpqf.le
    have hS' : |S| ≤ (s : ℤ) ^ 3 * 2 ^ (e + q + f + 10) := by
      rw [eXY] at hS
      calc |S| ≤ (s : ℤ) * ((s : ℤ) ^ 2 * 2 ^ (e + q + f + 10)) := hS
        _ = (s : ℤ) ^ 3 * 2 ^ (e + q + f + 10) := by ring
    have h2 : |x * 2 ^ (q + f) + S| ≤ ((s : ℤ) + 1) ^ 3 * 2 ^ (e + q + f + 11) := by
      have a1 : (2 : ℤ) ^ (e + q + f + 1) ≤ 2 ^ (e + q + f + 10) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have a2 : (2 : ℤ) ^ (e + q + f + 11) = 2 * 2 ^ (e + q + f + 10) := by
        rw [show e + q + f + 11 = (e + q + f + 10) + 1 by omega, pow_succ]; ring
      have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
      have a3 : (s : ℤ) ^ 3 + 1 ≤ ((s : ℤ) + 1) ^ 3 := by
        have : ((s : ℤ) + 1) ^ 3 = (s : ℤ) ^ 3 + 3 * (s : ℤ) ^ 2 + 3 * s + 1 := by ring
        rw [this]; have : (0 : ℤ) ≤ 3 * (s : ℤ) ^ 2 + 3 * s := by positivity
        linarith
      have a4 : (0 : ℤ) ≤ 2 ^ (e + q + f + 10) := by positivity
      calc |x * 2 ^ (q + f) + S| ≤ |x * 2 ^ (q + f)| + |S| := abs_add_le _ _
        _ ≤ 2 ^ (e + q + f + 10) + (s : ℤ) ^ 3 * 2 ^ (e + q + f + 10) := add_le_add (h1.trans a1) hS'
        _ = ((s : ℤ) ^ 3 + 1) * 2 ^ (e + q + f + 10) := by ring
        _ ≤ ((s : ℤ) + 1) ^ 3 * 2 ^ (e + q + f + 10) := mul_le_mul_of_nonneg_right a3 a4
        _ ≤ ((s : ℤ) + 1) ^ 3 * 2 ^ (e + q + f + 11) := by
            rw [a2]
            have : (0 : ℤ) ≤ ((s : ℤ) + 1) ^ 3 * 2 ^ (e + q + f + 10) := by positivity
            linarith
    have h3 : |(x * 2 ^ (q + f) + S) * 2 ^ b| ≤ ((s : ℤ) + 1) ^ 3 * 2 ^ (e + q + f + b + 11) := by
      have e3 : (2 : ℤ) ^ (e + q + f + b + 11) = 2 ^ (e + q + f + 11) * 2 ^ b := by
        rw [← pow_add]; congr 1; omega
      rw [abs_mul, abs_of_pos hpb, e3, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 hpb.le
    have h3B : ((s : ℤ) + 1) ^ 3 * 2 ^ (e + q + f + b + 11) ≤ Bd k s e q f b :=
      bdS1 (a := 3) (c := e + q + f + b + 11) le_rfl (by norm_num) (by omega)
    refine ⟨h1.trans (bdS (a := 0) (c := e + q + f + 1) (by simp) (by norm_num) (by omega)),
      h2.trans (bdS1 (a := 3) (c := e + q + f + 11) le_rfl (by norm_num) (by omega)),
      h3.trans h3B, ((Int.abs_ediv_le_abs _ _).trans h3).trans h3B⟩
  obtain ⟨hv1, hv2⟩ := cv_in_vr (b := b) (w := w) (zr := zr) (zi := zi) (q := q) N hV
    (x := i) (y := c) (by omega) (by omega)
  constructor
  · obtain ⟨hSa, hSb⟩ := allIn_sumB (W := w) (v := cv k s e q f b w vr vi zr zi) (n := s) hT
      (fun l hl => (allIn_pm (hzl l hl).1 (hxl l hl).1 (hzl l hl).2 (hxl l hl).2 hXB hYB hXYB
        hB).1) hsT hB
    obtain ⟨o1, o2, o3, o4⟩ := outer _ _ hv1 hSb
    simp only [fReE, WExp.AllIn, WExp.eval] at hSa o1 o2 o3 o4 ⊢
    exact ⟨⟨⟨⟨inR (hv1.trans he1) hB, inR hqf hB, inR o1 hB⟩, hSa, inR o2 hB⟩, inR hb hB,
      inR o3 hB⟩, inR o4 hB⟩
  · obtain ⟨hSa, hSb⟩ := allIn_sumB (W := w) (v := cv k s e q f b w vr vi zr zi) (n := s) hT
      (fun l hl => (allIn_pm (hzl l hl).1 (hxl l hl).2 (hzl l hl).2 (hxl l hl).1 hXB hYB hXYB
        hB).2) hsT hB
    obtain ⟨o1, o2, o3, o4⟩ := outer _ _ hv2 hSb
    simp only [fImE, WExp.AllIn, WExp.eval] at hSa o1 o2 o3 o4 ⊢
    exact ⟨⟨⟨⟨inR (hv2.trans he1) hB, inR hqf hB, inR o1 hB⟩, hSa, inR o2 hB⟩, inR hb hB,
      inR o3 hB⟩, inR o4 hB⟩

end BlockRanges4

/-! ### The circuit -/

section Circuit

variable {k s e q f b w : ℕ} {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {Zt : QArr s s}
  {vr vi zr zi : ℕ → ℕ → ℤ}

theorem cv_fR {i c : ℕ} (hi : i < k) (hc : c < k) :
    cv k s e q f b w vr vi zr zi (fRI k s i c) = fRv k s e q f b vr vi zr zi i c := by
  have h1 := lt_block hi hc
  have h0a := nI_le_oC (k := k) (s := s)
  have h0b := oC_le_oG (k := k) (s := s)
  have h0c := oG_le_oZ (k := k) (s := s)
  have h0d := oZ_le_oF (k := k) (s := s)
  rw [cv, ite_eq_right (by unfold fRI; omega), ite_eq_right (by unfold fRI; omega),
    ite_eq_right (by unfold fRI; omega), ite_eq_right (by unfold fRI; omega),
    ite_eq_right (by unfold fRI; omega), fRI, Nat.add_sub_cancel_left, ite_eq_left h1,
    (div_mod_block hc).1, (div_mod_block hc).2]

theorem cv_fI {i c : ℕ} (hi : i < k) (hc : c < k) :
    cv k s e q f b w vr vi zr zi (fII k s i c) = fIv k s e q f b vr vi zr zi i c := by
  have h1 := lt_block hi hc
  have h0a := nI_le_oC (k := k) (s := s)
  have h0b := oC_le_oG (k := k) (s := s)
  have h0c := oG_le_oZ (k := k) (s := s)
  have h0d := oZ_le_oF (k := k) (s := s)
  rw [cv, ite_eq_right (by unfold fII; omega), ite_eq_right (by unfold fII; omega),
    ite_eq_right (by unfold fII; omega), ite_eq_right (by unfold fII; omega),
    ite_eq_right (by unfold fII; omega), fII,
    show oF k s + k * k + (i * k + c) - oF k s = k * k + (i * k + c) by omega,
    ite_eq_right (by omega), show k * k + (i * k + c) - k * k = i * k + c by omega,
    (div_mod_block hc).1, (div_mod_block hc).2]

theorem xBlock_allIn
    (G : CholC.Good s k f w (gRv k s e q f vr vi zr zi) (gIv k s e q f vr vi zr zi)
      (bRv k s e q f vr vi zr zi) (bIv k s e q f vr vi zr zi))
    (R : Ranges s k f w (gRv k s e q f vr vi zr zi) (gIv k s e q f vr vi zr zi)
      (bRv k s e q f vr vi zr zi) (bIv k s e q f vr vi zr zi))
    (xn : ∀ j < s, 0 ≤ xNv s f (gRv k s e q f vr vi zr zi) (gIv k s e q f vr vi zr zi) j) :
    ∀ y ∈ blkX k s f w, y.AllIn w (cv k s e q f b w vr vi zr zi) ∧
      y.Pre (cv k s e q f b w vr vi zr zi) := by
  intro y hy
  rw [blkX, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨h1, h2⟩ := prog_allIn_pre G R xn p hp
  have hok := prog_ok (d := s) (k := k) (f := f) (W := w) p hp
  have hp' : p < nEnt s k := by rwa [prog_length] at hp
  have hagree : ∀ u < nIn s k + p, Fv s k f w (gRv k s e q f vr vi zr zi)
      (gIv k s e q f vr vi zr zi) (bRv k s e q f vr vi zr zi) (bIv k s e q f vr vi zr zi) u =
      cv k s e q f b w vr vi zr zi (u + oG k s) := by
    intro u hu; rw [Nat.add_comm u, cv_G (by omega)]
  exact ⟨XE.allIn_shift (XE.allIn_congr hok hagree h1), XE.pre_shift (XE.pre_congr hok hagree h2)⟩

/-- The circuit of one feedback update. -/
def childCirc (k s e q f b w : ℕ) : List Gt :=
  xwcirc w (nI k s) (xletsProg (nI k s) (childProg k s e q f b w))

/-- The output word of variable `u`. -/
def childOut (k s e q f b w u : ℕ) : List ℕ :=
  xwout w (nI k s) (xletsProg (nI k s) (childProg k s e q f b w))
    (xletsReg (nI k s) (childProg k s e q f b w) u)

theorem inpC_in (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi)
    (hB : Bd k s e q f b < 2 ^ (w - 1)) {u : ℕ} (hu : u < nI k s) :
    InRange w (inpC k s vr vi zr zi u) := by
  have hs : 0 < s := N.hs
  have he : (2 : ℤ) ^ (e + 1) ≤ Bd k s e q f b :=
    bdS (a := 0) (c := e + 1) (by simp) (by norm_num) (by omega)
  have hq : (2 : ℤ) ^ (q + 1) ≤ Bd k s e q f b :=
    bdS (a := 0) (c := q + 1) (by simp) (by norm_num) (by omega)
  have hks : 0 < k + s := by omega
  unfold inpC
  split_ifs with h1 h2 h3
  · exact inR ((vr_le N hV (Nat.div_lt_of_lt_mul h1) (Nat.mod_lt _ hks)).1.trans he) hB
  · exact inR ((vr_le N hV (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt _ hks)).2.trans he) hB
  · exact inR ((zr_le N hZ (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt _ hs)).1.trans hq) hB
  · exact inR ((zr_le N hZ (Nat.div_lt_of_lt_mul (by unfold nI at hu; omega))
      (Nat.mod_lt _ hs)).2.trans hq) hB

theorem w_three (hB : Bd k s e q f b < 2 ^ (w - 1)) : 3 ≤ w := by
  have hBd16 : (2 : ℤ) ^ 16 ≤ Bd k s e q f b :=
    bdS (a := 0) (c := 16) (by simp) (by norm_num) (by omega)
  by_contra hcon
  have : (2 : ℤ) ^ (w - 1) ≤ 2 ^ 16 := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- **The values of the feedback program are a fixed point within range**: under the hypotheses of
`child_circuit`, the intended values are a fixed point, and every entry lies in the range of
`w`-bit two's complement and meets its precondition. -/
theorem child_fix_ranges (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi)
    (hB : Bd k s e q f b < 2 ^ (w - 1)) :
    XIsFix (childProg k s e q f b w) (cv k s e q f b w vr vi zr zi) (nI k s) ∧
      ∀ y ∈ childProg k s e q f b w, y.AllIn w (cv k s e q f b w vr vi zr zi) ∧
        y.Pre (cv k s e q f b w vr vi zr zi) := by
  have C := child_cond N hV hZ
  have hBd16 : (2 : ℤ) ^ 16 ≤ Bd k s e q f b :=
    bdS (a := 0) (c := 16) (by simp) (by norm_num) (by omega)
  have hw3 : 3 ≤ w := by
    by_contra hcon
    have : (2 : ℤ) ^ (w - 1) ≤ 2 ^ 16 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hWK : (4 : ℝ) ^ f * Kb s f ((3 / 8) ^ 2) ((13 / 8) ^ 2) 2 < 2 ^ (w - 1) := by
    have h1 := Kb_le N
    have h2 : ((s : ℤ) ^ 2 * 2 ^ (2 * f + 9) : ℤ) ≤ Bd k s e q f b :=
      bdS (a := 2) (c := 2 * f + 9) le_rfl (by norm_num) (by omega)
    have h3 : (((s : ℤ) ^ 2 * 2 ^ (2 * f + 9) : ℤ) : ℝ) < 2 ^ (w - 1) := by
      have := lt_of_le_of_lt h2 hB
      exact_mod_cast this
    have h4 : (((s : ℤ) ^ 2 * 2 ^ (2 * f + 9) : ℤ) : ℝ) = (4 : ℝ) ^ f * (512 * (s : ℝ) ^ 2) := by
      push_cast
      rw [show 2 * f + 9 = 2 * f + 9 by rfl, pow_add, pow_mul]; norm_num; ring
    have h5 : (0 : ℝ) < 4 ^ f := by positivity
    calc (4 : ℝ) ^ f * Kb s f ((3 / 8) ^ 2) ((13 / 8) ^ 2) 2 ≤ 4 ^ f * (512 * (s : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 h5.le
      _ < 2 ^ (w - 1) := by rw [← h4]; exact h3
  obtain ⟨R, piv, xn⟩ := ranges_of_cond C hw3 hWK
  have G := Good.ofRanges R piv
  have hfix := childProg_fix (e := e) (q := q) (b := b) G
  have hall : ∀ y ∈ childProg k s e q f b w, y.AllIn w (cv k s e q f b w vr vi zr zi) ∧
      y.Pre (cv k s e q f b w vr vi zr zi) := by
    intro y hy
    simp only [childProg, List.mem_append] at hy
    rcases hy with hy | hy | hy | hy | hy | hy
    · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
      refine ⟨?_, trivial⟩
      have hp := p.2
      have hs : 0 < s := N.hs
      show WExp.AllIn _ _ _
      split_ifs with h
      · exact (pE_allIn hB N hV hZ (Nat.div_lt_of_lt_mul h) (Nat.mod_lt _ hs)).1.1
      · exact (pE_allIn hB N hV hZ (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt _ hs)).2.1
    · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
      refine ⟨?_, trivial⟩
      have hp := p.2
      have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
      show WExp.AllIn _ _ _
      split_ifs with h
      · exact (cE_allIn hB N hV (Nat.div_lt_of_lt_mul (h.trans_eq (Nat.mul_comm s k)))
          (Nat.mod_lt _ hk)).1.1
      · exact (cE_allIn hB N hV (Nat.div_lt_of_lt_mul (by have := Nat.mul_comm k s; omega))
          (Nat.mod_lt _ hk)).2.1
    · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
      exact ⟨gE_allIn hB N hV hZ p.2, trivial⟩
    · exact xBlock_allIn G R xn y hy
    · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
      refine ⟨?_, trivial⟩
      have hp := p.2
      have hs : 0 < s := N.hs
      show WExp.AllIn _ _ _
      split_ifs with h
      · exact (zE_allIn hB N hV hZ (Nat.div_lt_of_lt_mul (h.trans_eq (Nat.mul_comm k s)))
          (Nat.mod_lt _ hs)).1.1
      · exact (zE_allIn hB N hV hZ (Nat.div_lt_of_lt_mul (by have := Nat.mul_comm k s; omega))
          (Nat.mod_lt _ hs)).2.1
    · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
      refine ⟨?_, trivial⟩
      have hp := p.2
      have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
      show WExp.AllIn _ _ _
      split_ifs with h
      · exact (fE_allIn hB N hV hZ G (Nat.div_lt_of_lt_mul h) (Nat.mod_lt _ hk)).1
      · exact (fE_allIn hB N hV hZ G (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt _ hk)).2
  exact ⟨hfix, hall⟩

/-- **The Boolean circuit of one feedback update.** For a stored matrix `V` and phases `Z̃` given by
their numerators (scales `2^e`, `2^q`), under the hypotheses of `CholE.feedbackC_err` with `s ≥ 1`,
and for a word length `w` with `(k+s+1)⁴ 2^{e+q+2f+b+16} < 2^{w-1}`, the circuit `childCirc` is well
formed, has at most `2 + 32w²·size` gates, and its output words hold the numerators of the child
matrix `CholE.feedbackC b f V Z̃` at scale `2^b`, on the input numerators. -/
theorem child_circuit (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi) (hZ : ZNum q Zt zr zi)
    (hB : Bd k s e q f b < 2 ^ (w - 1)) :
    WF (nI k s * w) (childCirc k s e q f b w) ∧
      (childCirc k s e q f b w).length ≤ 2 + 32 * w ^ 2 * xletsSize (childProg k s e q f b w) ∧
      ∀ i c : Fin k,
        Holds (run (inBits w (nI k s) (inpC k s vr vi zr zi)) (nI k s * w) (childCirc k s e q f b w))
          (childOut k s e q f b w (fRI k s i c)) w (fRv k s e q f b vr vi zr zi i c) ∧
        Holds (run (inBits w (nI k s) (inpC k s vr vi zr zi)) (nI k s * w) (childCirc k s e q f b w))
          (childOut k s e q f b w (fII k s i c)) w (fIv k s e q f b vr vi zr zi i c) ∧
        ((feedbackC b f V Zt).get i c).re = (fRv k s e q f b vr vi zr zi i c : ℚ) / 2 ^ b ∧
        ((feedbackC b f V Zt).get i c).im = (fIv k s e q f b vr vi zr zi i c : ℚ) / 2 ^ b := by
  obtain ⟨hfix, hall⟩ := child_fix_ranges N hV hZ hB
  have hx : ∀ u < nI k s, inpC k s vr vi zr zi u = cv k s e q f b w vr vi zr zi u := fun u hu => by
    rw [cv, ite_eq_left hu]
  have hin : ∀ u < nI k s, InRange w (cv k s e q f b w vr vi zr zi u) := fun u hu => by
    rw [← hx u hu]; exact inpC_in N hV hZ hB hu
  have hw3 := w_three hB
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix (by omega) (childProg_ok e q f b w) hx hin hfix hall
  refine ⟨c1, c3, fun i c => ⟨?_, ?_, (feedbackC_num f b hV hZ i c).1,
    (feedbackC_num f b hV hZ i c).2⟩⟩
  · have h1 := lt_block i.2 c.2
    have hlt : fRI k s i c < nI k s + (childProg k s e q f b w).length := by
      rw [childProg_length]; unfold fRI; have := le_trans nI_le_oC (le_trans oC_le_oG
        (le_trans oG_le_oZ (oZ_le_oF (k := k) (s := s)))); omega
    have := c2 _ hlt
    rwa [cv_fR i.2 c.2] at this
  · have h1 := lt_block i.2 c.2
    have hlt : fII k s i c < nI k s + (childProg k s e q f b w).length := by
      rw [childProg_length]; unfold fII; have := le_trans nI_le_oC (le_trans oC_le_oG
        (le_trans oG_le_oZ (oZ_le_oF (k := k) (s := s)))); omega
    have := c2 _ hlt
    rwa [cv_fI i.2 c.2] at this

end Circuit

/-! ### The size of the program -/

section Size

variable {k s e q f b w : ℕ}

theorem size_term_sub (a b c d : ℕ) :
    (WExp.sub (.mul (.var a) (.var b)) (.mul (.var c) (.var d))).size = 3 := rfl
theorem size_term_add (a b c d : ℕ) :
    (WExp.add (.mul (.var a) (.var b)) (.mul (.var c) (.var d))).size = 3 := rfl

theorem size_sumE_three {t : ℕ → WExp} (n : ℕ) (h : ∀ l, (t l).size = 3) :
    (sumE t n).size = 4 * n + 1 := by
  rw [size_sumE]
  simp only [h, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem size_pReE (i j : ℕ) : (pReE k s e q f i j).size = 4 * s + 6 := by
  simp only [pReE, mReE, WExp.size, size_sumE_three s (fun l => size_term_sub _ _ _ _)]; ring
theorem size_pImE (i j : ℕ) : (pImE k s e q f i j).size = 4 * s + 6 := by
  simp only [pImE, mImE, WExp.size, size_sumE_three s (fun l => size_term_add _ _ _ _)]; ring
theorem size_gEnt (p : ℕ) : (gEnt k s p).size = 4 * s + 1 := by
  unfold gEnt
  split_ifs
  · exact size_sumE_three s fun l => size_term_add _ _ _ _
  · exact size_sumE_three s fun l => size_term_sub _ _ _ _
  · exact size_sumE_three s fun l => size_term_add _ _ _ _
  · exact size_sumE_three s fun l => size_term_sub _ _ _ _
theorem size_fReE (i c : ℕ) : (fReE k s e q f b i c).size = 4 * s + 7 := by
  simp only [fReE, WExp.size, size_sumE_three s (fun l => size_term_sub _ _ _ _)]; ring
theorem size_fImE (i c : ℕ) : (fImE k s e q f b i c).size = 4 * s + 7 := by
  simp only [fImE, WExp.size, size_sumE_three s (fun l => size_term_add _ _ _ _)]; ring

/-- **The program has `O((k+s)³)` instructions**: at most `400(k + s + 1)³`. -/
theorem childProg_size : xletsSize (childProg k s e q f b w) ≤ 400 * (k + s + 1) ^ 3 := by
  have hP : xletsSize (blkP k s e q f) = 2 * (s * s) * (4 * s + 6) := by
    rw [blkP, xletsSize_ofFn]
    have : ∀ p : Fin (2 * (s * s)), (XE.e (if (p : ℕ) < s * s then pReE k s e q f (p / s) (p % s)
        else pImE k s e q f ((p - s * s) / s) ((p - s * s) % s))).size = 4 * s + 6 := fun p => by
      show WExp.size _ = _
      split_ifs
      · exact size_pReE _ _
      · exact size_pImE _ _
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hC : xletsSize (blkC k s e f) = 2 * (s * k) * 3 := by
    rw [blkC, xletsSize_ofFn]
    have : ∀ p : Fin (2 * (s * k)), (XE.e (if (p : ℕ) < s * k then cReE k s e f (p / k) (p % k)
        else cImE k s e f ((p - s * k) / k) ((p - s * k) % k))).size = 3 := fun p => by
      show WExp.size _ = _
      split_ifs <;> rfl
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hG : xletsSize (blkG k s) = nIn s k * (4 * s + 1) := by
    rw [blkG, xletsSize_ofFn]
    simp only [XE.size, size_gEnt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hX : xletsSize (blkX k s f w) ≤ (4 * s + 5) * nEnt s k := by
    rw [blkX, xletsSize_map_shift]; exact prog_size_le
  have hZ : xletsSize (blkZ k s) = 2 * (k * s) * (4 * s + 1) := by
    rw [blkZ, xletsSize_ofFn]
    have : ∀ p : Fin (2 * (k * s)), (XE.e (if (p : ℕ) < k * s then bzRE k s (p / s) (p % s)
        else bzIE k s ((p - k * s) / s) ((p - k * s) % s))).size = 4 * s + 1 := fun p => by
      show WExp.size _ = _
      split_ifs
      · exact size_sumE_three s fun l => size_term_sub _ _ _ _
      · exact size_sumE_three s fun l => size_term_add _ _ _ _
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hF : xletsSize (blkF k s e q f b) = 2 * (k * k) * (4 * s + 7) := by
    rw [blkF, xletsSize_ofFn]
    have : ∀ p : Fin (2 * (k * k)), (XE.e (if (p : ℕ) < k * k then fReE k s e q f b (p / k) (p % k)
        else fImE k s e q f b ((p - k * k) / k) ((p - k * k) % k))).size = 4 * s + 7 := fun p => by
      show WExp.size _ = _
      split_ifs
      · exact size_fReE _ _
      · exact size_fImE _ _
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [childProg, xletsSize_append, xletsSize_append, xletsSize_append, xletsSize_append,
    xletsSize_append, hP, hC, hG, hZ, hF]
  unfold nIn nEnt bc at *
  set S := k + s + 1 with hS
  have hs : s ≤ S := by omega
  have hk : k ≤ S := by omega
  have h1 : 2 * (s * s) * (4 * s + 6) ≤ 12 * S ^ 3 := by
    calc 2 * (s * s) * (4 * s + 6) ≤ 2 * (S * S) * (6 * S) := by gcongr; omega
      _ = 12 * S ^ 3 := by ring
  have h2 : 2 * (s * k) * 3 ≤ 6 * S ^ 3 := by
    calc 2 * (s * k) * 3 ≤ 2 * (S * S) * 3 * S := by
          have : 1 ≤ S := by omega
          calc 2 * (s * k) * 3 ≤ 2 * (S * S) * 3 := by gcongr
            _ ≤ 2 * (S * S) * 3 * S := Nat.le_mul_of_pos_right _ (by omega)
      _ = 6 * S ^ 3 := by ring
  have h3 : (2 * (s * s) + 2 * (s * k)) * (4 * s + 1) ≤ 20 * S ^ 3 := by
    calc (2 * (s * s) + 2 * (s * k)) * (4 * s + 1) ≤ (2 * (S * S) + 2 * (S * S)) * (5 * S) := by
          gcongr; omega
      _ = 20 * S ^ 3 := by ring
  have h4 : (4 * s + 5) * (s * (2 + 10 * s) + 20 * (s * k)) ≤ 288 * S ^ 3 := by
    calc (4 * s + 5) * (s * (2 + 10 * s) + 20 * (s * k)) ≤
        (9 * S) * (S * (12 * S) + 20 * (S * S)) := by gcongr <;> omega
      _ = 288 * S ^ 3 := by ring
  have h5 : 2 * (k * s) * (4 * s + 1) ≤ 10 * S ^ 3 := by
    calc 2 * (k * s) * (4 * s + 1) ≤ 2 * (S * S) * (5 * S) := by gcongr; omega
      _ = 10 * S ^ 3 := by ring
  have h6 : 2 * (k * k) * (4 * s + 7) ≤ 14 * S ^ 3 := by
    calc 2 * (k * k) * (4 * s + 7) ≤ 2 * (S * S) * (7 * S) := by gcongr; omega
      _ = 14 * S ^ 3 := by ring
  omega

end Size

/-- **The Boolean circuit of one feedback update, with its gate count**: the statement of
`child_circuit` with at most `2 + 12800 w² (k + s + 1)³` gates. -/
theorem child_circuit_gates {k s e q f b w : ℕ} {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    {Zt : QArr s s} {vr vi zr zi : ℕ → ℕ → ℤ} (N : Norms V Zt f) (hV : VNum (k := k) e V vr vi)
    (hZ : ZNum q Zt zr zi) (hB : Bd k s e q f b < 2 ^ (w - 1)) :
    WF (nI k s * w) (childCirc k s e q f b w) ∧
      (childCirc k s e q f b w).length ≤ 2 + 12800 * w ^ 2 * (k + s + 1) ^ 3 ∧
      ∀ i c : Fin k,
        Holds (run (inBits w (nI k s) (inpC k s vr vi zr zi)) (nI k s * w) (childCirc k s e q f b w))
          (childOut k s e q f b w (fRI k s i c)) w (fRv k s e q f b vr vi zr zi i c) ∧
        Holds (run (inBits w (nI k s) (inpC k s vr vi zr zi)) (nI k s * w) (childCirc k s e q f b w))
          (childOut k s e q f b w (fII k s i c)) w (fIv k s e q f b vr vi zr zi i c) ∧
        ((feedbackC b f V Zt).get i c).re = (fRv k s e q f b vr vi zr zi i c : ℚ) / 2 ^ b ∧
        ((feedbackC b f V Zt).get i c).im = (fIv k s e q f b vr vi zr zi i c : ℚ) / 2 ^ b := by
  obtain ⟨c1, c2, c3⟩ := child_circuit N hV hZ hB
  refine ⟨c1, c2.trans ?_, c3⟩
  have := childProg_size (k := k) (s := s) (e := e) (q := q) (f := f) (b := b) (w := w)
  have h : 32 * w ^ 2 * xletsSize (childProg k s e q f b w) ≤ 32 * w ^ 2 * (400 * (k + s + 1) ^ 3) :=
    Nat.mul_le_mul_left _ this
  calc 2 + 32 * w ^ 2 * xletsSize (childProg k s e q f b w) ≤
      2 + 32 * w ^ 2 * (400 * (k + s + 1) ^ 3) := by omega
    _ = 2 + 12800 * w ^ 2 * (k + s + 1) ^ 3 := by ring

end ChildC

end Refined

end LinearQuerySynthesis
