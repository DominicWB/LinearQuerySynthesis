/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.CholCirc

/-!
# The size, the ranges and the circuit of the fixed-point Cholesky solve

* `prog_size_le`: the program has total size at most `(4d + 5)·nEnt`.
* The numerators as range sums of the integer parts (`xNv_eq`, `nRv_eq`, …).
* `Ranges`: every input, every integer part of the factor and of the solutions, and every sum of
  absolute products of a dot product lie below `2^{W-1}`. With positive pivots and nonnegative
  pivot arguments (`Good.ofRanges`) the fixed point of `prog_fix` exists.
-/

open scoped Matrix ComplexConjugate

namespace LinearQuerySynthesis

namespace Refined

namespace CholC

open SLC XC

/-! ### Size -/

theorem dotE_size {term : ℕ → WExp} (h : ∀ m, (term m).size = 3) :
    ∀ n, (dotE term n).size = 1 + 4 * n
  | 0 => rfl
  | n + 1 => by simp only [dotE, WExp.size, dotE_size h n, h n]; ring

theorem sdivE_size (W n p t r : ℕ) : (sdivE W n p t r).size ≤ 5 := by
  match r with
  | 0 => simp [sdivE, XE.size, WExp.size]
  | 1 => simp [sdivE, XE.size, WExp.size, sgnE]
  | 2 => simp [sdivE, XE.size]
  | r + 3 => simp [sdivE, XE.size, WExp.size, sgnE]

section Size

variable {d k f W : ℕ}

theorem row_size {i j s : ℕ} (hj : j < d) : (rowE d k W i j s).size ≤ 4 * d + 5 := by
  unfold rowE
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0]
    split_ifs
    · simp only [XE.size, WExp.size]; rw [dotE_size (fun m => by simp [pp, WExp.size])]; omega
    · simp [XE.size, WExp.size]
  · rw [ite_eq_right hs0]
    by_cases hs1 : s = 1
    · rw [ite_eq_left hs1]
      split_ifs
      · simp only [XE.size, WExp.size]; rw [dotE_size (fun m => by simp [pp, WExp.size])]; omega
      · simp [XE.size, WExp.size]
    · rw [ite_eq_right hs1]
      split_ifs
      · have := sdivE_size W (cI d k i j 0) (pI d k j) (cI d k i j 2) (s - 2); omega
      · have := sdivE_size W (cI d k i j 1) (pI d k j) (cI d k i j 6) (s - 6); omega

theorem chol_size {j q : ℕ} (hj : j < d) : (cholE d k W j q).size ≤ 4 * d + 5 := by
  unfold cholE
  split_ifs
  · simp only [xNE, XE.size, WExp.size]; rw [dotE_size (fun m => by simp [pp, WExp.size])]; omega
  · simp [XE.size]
  · exact row_size hj

theorem fwd_size {i c s : ℕ} (hi : i < d) : (fwdE d k W i c s).size ≤ 4 * d + 5 := by
  unfold fwdE
  split_ifs
  · simp only [XE.size, WExp.size]; rw [dotE_size (fun m => by simp [pp, WExp.size])]; omega
  · simp only [XE.size, WExp.size]; rw [dotE_size (fun m => by simp [pp, WExp.size])]; omega
  · have := sdivE_size W (yI d k i c 0) (pI d k i) (yI d k i c 2) (s - 2); omega
  · have := sdivE_size W (yI d k i c 1) (pI d k i) (yI d k i c 6) (s - 6); omega

theorem bwd_size {i c s : ℕ} : (bwdE d k f W i c s).size ≤ 4 * d + 5 := by
  unfold bwdE
  split_ifs
  · simp only [XE.size, WExp.size]; rw [dotE_size (fun m => by simp [pp, WExp.size])]; omega
  · simp only [XE.size, WExp.size]; rw [dotE_size (fun m => by simp [pp, WExp.size])]; omega
  · have := sdivE_size W (zI d k i c 0) (pI d k i) (zI d k i c 2) (s - 2); omega
  · have := sdivE_size W (zI d k i c 1) (pI d k i) (zI d k i c 6) (s - 6); omega

theorem entry_size {p : ℕ} (_hp : p < nEnt d k) : (entryAt d k f W p).size ≤ 4 * d + 5 := by
  unfold entryAt
  split_ifs with h1 h2
  · exact chol_size (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h1))
  · have hq : p - d * bc d < 10 * (d * k) := by omega
    have hq10 : (p - d * bc d) / 10 < k * d :=
      lt_of_lt_of_eq (Nat.div_lt_of_lt_mul hq) (mul_comm d k)
    exact fwd_size (Nat.div_lt_of_lt_mul hq10)
  · exact bwd_size

/-- **The size of the program**: at most `(4d + 5)` instructions per entry. -/
theorem prog_size_le : xletsSize (prog d k f W) ≤ (4 * d + 5) * nEnt d k := by
  rw [xletsSize, prog, List.map_ofFn, List.sum_ofFn]
  calc ∑ p : Fin (nEnt d k), (XE.size ∘ fun p : Fin (nEnt d k) => entryAt d k f W p) p
      ≤ ∑ _p : Fin (nEnt d k), (4 * d + 5) :=
        Finset.sum_le_sum fun p _ => entry_size p.2
    _ = (4 * d + 5) * nEnt d k := by simp [mul_comm]

end Size

/-! ### The numerators as range sums -/

section Eqs

variable {d k f W : ℕ} {gr gi br bi : ℕ → ℕ → ℤ}

theorem Lre_fin {i j : ℕ} (hi : i < d) (hj : j < d) :
    Lre d f gr gi i j = dre f (LF f (gF d gr) (gF d gi) ⟨i, hi⟩ ⟨j, hj⟩) := by
  rw [Lre, dite_eq_left ⟨hi, hj⟩]

theorem Lim_fin {i j : ℕ} (hi : i < d) (hj : j < d) :
    Lim d f gr gi i j = dim f (LF f (gF d gr) (gF d gi) ⟨i, hi⟩ ⟨j, hj⟩) := by
  rw [Lim, dite_eq_left ⟨hi, hj⟩]

theorem Yre_fin {i c : ℕ} (hi : i < d) (hc : c < k) :
    Yre d k f gr gi br bi i c =
      dre f (YF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩) := by
  rw [Yre, dite_eq_left ⟨hi, hc⟩]

theorem Yim_fin {i c : ℕ} (hi : i < d) (hc : c < k) :
    Yim d k f gr gi br bi i c =
      dim f (YF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩) := by
  rw [Yim, dite_eq_left ⟨hi, hc⟩]

theorem Xre_fin {i c : ℕ} (hi : i < d) (hc : c < k) :
    Xre d k f gr gi br bi i c =
      dre f (XF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩) := by
  rw [Xre, dite_eq_left ⟨hi, hc⟩]

theorem Xim_fin {i c : ℕ} (hi : i < d) (hc : c < k) :
    Xim d k f gr gi br bi i c =
      dim f (XF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩) := by
  rw [Xim, dite_eq_left ⟨hi, hc⟩]

theorem xNv_eq {j : ℕ} (hj : j < d) :
    xNv d f gr gi j = gr j j - ∑ m ∈ Finset.range j,
      (Lre d f gr gi j m * Lre d f gr gi j m + Lim d f gr gi j m * Lim d f gr gi j m) := by
  rw [xNv, dite_eq_left hj, xN]
  congr 1
  apply sum_fin_lt
  intro m hm
  rw [Lre_fin hj (by omega), Lim_fin hj (by omega)]; ring

theorem nRv_eq {i j : ℕ} (hji : j < i) (hi : i < d) :
    nRv d f gr gi i j = gr i j - ∑ m ∈ Finset.range j,
      (Lre d f gr gi i m * Lre d f gr gi j m + Lim d f gr gi i m * Lim d f gr gi j m) := by
  have hj : j < d := lt_trans hji hi
  rw [nRv, dite_eq_left ⟨hi, hj⟩, ite_eq_left hji, nRe]
  congr 1
  apply sum_fin_lt
  intro m hm
  rw [Lre_fin hi (show m < d by simp at hm; omega), Lre_fin hj (show m < d by simp at hm; omega),
    Lim_fin hi (show m < d by simp at hm; omega), Lim_fin hj (show m < d by simp at hm; omega)]

theorem nIv_eq {i j : ℕ} (hji : j < i) (hi : i < d) :
    nIv d f gr gi i j = gi i j - ∑ m ∈ Finset.range j,
      (Lim d f gr gi i m * Lre d f gr gi j m - Lre d f gr gi i m * Lim d f gr gi j m) := by
  have hj : j < d := lt_trans hji hi
  rw [nIv, dite_eq_left ⟨hi, hj⟩, ite_eq_left hji, nIm]
  congr 1
  apply sum_fin_lt
  intro m hm
  rw [Lre_fin hi (show m < d by simp at hm; omega), Lre_fin hj (show m < d by simp at hm; omega),
    Lim_fin hi (show m < d by simp at hm; omega), Lim_fin hj (show m < d by simp at hm; omega)]

theorem yRv_eq {i c : ℕ} (hi : i < d) (hc : c < k) :
    yRv d k f gr gi br bi i c = br i c - ∑ m ∈ Finset.range i,
      (Lre d f gr gi i m * Yre d k f gr gi br bi m c -
        Lim d f gr gi i m * Yim d k f gr gi br bi m c) := by
  rw [yRv, dite_eq_left ⟨hi, hc⟩, yRe]
  congr 1
  apply sum_fin_lt
  intro m hm
  rw [Lre_fin hi (show m < d by omega), Lim_fin hi (show m < d by omega),
    Yre_fin (show m < d by omega) hc, Yim_fin (show m < d by omega) hc]

theorem yIv_eq {i c : ℕ} (hi : i < d) (hc : c < k) :
    yIv d k f gr gi br bi i c = bi i c - ∑ m ∈ Finset.range i,
      (Lre d f gr gi i m * Yim d k f gr gi br bi m c +
        Lim d f gr gi i m * Yre d k f gr gi br bi m c) := by
  rw [yIv, dite_eq_left ⟨hi, hc⟩, yIm]
  congr 1
  apply sum_fin_lt
  intro m hm
  rw [Lre_fin hi (show m < d by omega), Lim_fin hi (show m < d by omega),
    Yre_fin (show m < d by omega) hc, Yim_fin (show m < d by omega) hc]

theorem xRv_eq {i c : ℕ} (hi : i < d) (hc : c < k) :
    xRv d k f gr gi br bi i c = 2 ^ f * Yre d k f gr gi br bi i c -
      ∑ n ∈ Finset.range (d - 1 - i),
        (Lre d f gr gi (i + 1 + n) i * Xre d k f gr gi br bi (i + 1 + n) c +
          Lim d f gr gi (i + 1 + n) i * Xim d k f gr gi br bi (i + 1 + n) c) := by
  rw [xRv, dite_eq_left ⟨hi, hc⟩, xRe, Yre_fin hi hc]
  congr 1
  refine sum_fin_gt ⟨i, hi⟩ _ (fun m => Lre d f gr gi m i * Xre d k f gr gi br bi m c +
    Lim d f gr gi m i * Xim d k f gr gi br bi m c) ?_
  intro m _ h2
  rw [Lre_fin h2 hi, Lim_fin h2 hi, Xre_fin h2 hc, Xim_fin h2 hc]

theorem xIv_eq {i c : ℕ} (hi : i < d) (hc : c < k) :
    xIv d k f gr gi br bi i c = 2 ^ f * Yim d k f gr gi br bi i c -
      ∑ n ∈ Finset.range (d - 1 - i),
        (Lre d f gr gi (i + 1 + n) i * Xim d k f gr gi br bi (i + 1 + n) c -
          Lim d f gr gi (i + 1 + n) i * Xre d k f gr gi br bi (i + 1 + n) c) := by
  rw [xIv, dite_eq_left ⟨hi, hc⟩, xIm, Yim_fin hi hc]
  congr 1
  refine sum_fin_gt ⟨i, hi⟩ _ (fun m => Lre d f gr gi m i * Xim d k f gr gi br bi m c -
    Lim d f gr gi m i * Xre d k f gr gi br bi m c) ?_
  intro m _ h2
  rw [Lre_fin h2 hi, Lim_fin h2 hi, Xre_fin h2 hc, Xim_fin h2 hc]

end Eqs

/-! ### Ranges -/

/-- **The word ranges** of the fixed-point solve: the inputs, the integer parts of the factor and of
the two solutions, and for every dot product the absolute value of its first term plus the sum of
the absolute values of its products lie below `2^{W-1}`. -/
structure Ranges (d k f W : ℕ) (gr gi br bi : ℕ → ℕ → ℤ) : Prop where
  hW : 3 ≤ W
  hf : (2 : ℤ) ^ f < 2 ^ (W - 1)
  rin : ∀ u < nIn d k, |inp d k gr gi br bi u| < 2 ^ (W - 1)
  rL : ∀ i j, |Lre d f gr gi i j| < 2 ^ (W - 1) ∧ |Lim d f gr gi i j| < 2 ^ (W - 1)
  rY : ∀ i c, |Yre d k f gr gi br bi i c| < 2 ^ (W - 1) ∧ |Yim d k f gr gi br bi i c| < 2 ^ (W - 1)
  rX : ∀ i c, |Xre d k f gr gi br bi i c| < 2 ^ (W - 1) ∧ |Xim d k f gr gi br bi i c| < 2 ^ (W - 1)
  sx : ∀ j < d, |gr j j| + ∑ m ∈ Finset.range j,
    (|Lre d f gr gi j m * Lre d f gr gi j m| + |Lim d f gr gi j m * Lim d f gr gi j m|) <
      2 ^ (W - 1)
  sr : ∀ i j, j < i → i < d → |gr i j| + ∑ m ∈ Finset.range j,
    (|Lre d f gr gi i m * Lre d f gr gi j m| + |Lim d f gr gi i m * Lim d f gr gi j m|) <
      2 ^ (W - 1)
  si : ∀ i j, j < i → i < d → |gi i j| + ∑ m ∈ Finset.range j,
    (|Lim d f gr gi i m * Lre d f gr gi j m| + |Lre d f gr gi i m * Lim d f gr gi j m|) <
      2 ^ (W - 1)
  syr : ∀ i c, i < d → c < k → |br i c| + ∑ m ∈ Finset.range i,
    (|Lre d f gr gi i m * Yre d k f gr gi br bi m c| +
      |Lim d f gr gi i m * Yim d k f gr gi br bi m c|) < 2 ^ (W - 1)
  syi : ∀ i c, i < d → c < k → |bi i c| + ∑ m ∈ Finset.range i,
    (|Lre d f gr gi i m * Yim d k f gr gi br bi m c| +
      |Lim d f gr gi i m * Yre d k f gr gi br bi m c|) < 2 ^ (W - 1)
  sxr : ∀ i c, i < d → c < k → |Yre d k f gr gi br bi i c * 2 ^ f| +
    ∑ n ∈ Finset.range (d - 1 - i),
      (|Lre d f gr gi (i + 1 + n) i * Xre d k f gr gi br bi (i + 1 + n) c| +
        |Lim d f gr gi (i + 1 + n) i * Xim d k f gr gi br bi (i + 1 + n) c|) < 2 ^ (W - 1)
  sxi : ∀ i c, i < d → c < k → |Yim d k f gr gi br bi i c * 2 ^ f| +
    ∑ n ∈ Finset.range (d - 1 - i),
      (|Lre d f gr gi (i + 1 + n) i * Xim d k f gr gi br bi (i + 1 + n) c| +
        |Lim d f gr gi (i + 1 + n) i * Xre d k f gr gi br bi (i + 1 + n) c|) < 2 ^ (W - 1)

theorem abs_sub_sum_add_le (g : ℤ) (s : Finset ℕ) (a b : ℕ → ℤ) :
    |g - ∑ m ∈ s, (a m + b m)| ≤ |g| + ∑ m ∈ s, (|a m| + |b m|) :=
  (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => abs_add_le _ _)))

theorem abs_sub_sum_sub_le (g : ℤ) (s : Finset ℕ) (a b : ℕ → ℤ) :
    |g - ∑ m ∈ s, (a m - b m)| ≤ |g| + ∑ m ∈ s, (|a m| + |b m|) :=
  (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => abs_sub _ _)))

section Good

variable {d k f W : ℕ} {gr gi br bi : ℕ → ℕ → ℤ}

theorem nRv_zero {i j : ℕ} (h : ¬ (j < i ∧ i < d)) : nRv d f gr gi i j = 0 := by
  unfold nRv
  split_ifs with h1 h2
  · exact absurd ⟨h2, h1.1⟩ h
  · rfl
  · rfl

theorem nIv_zero {i j : ℕ} (h : ¬ (j < i ∧ i < d)) : nIv d f gr gi i j = 0 := by
  unfold nIv
  split_ifs with h1 h2
  · exact absurd ⟨h2, h1.1⟩ h
  · rfl
  · rfl

/-- **The fixed point exists** when the ranges hold and the pivots are positive. -/
theorem Good.ofRanges (R : Ranges d k f W gr gi br bi) (piv : ∀ j < d, 1 ≤ pv d f gr gi j) :
    Good d k f W gr gi br bi where
  piv := piv
  nR := fun i j => by
    by_cases h : j < i ∧ i < d
    · rw [nRv_eq h.1 h.2]
      exact lt_of_le_of_lt (abs_sub_sum_add_le _ _ _ _) (R.sr i j h.1 h.2)
    · rw [nRv_zero h]; simp
  nI := fun i j => by
    by_cases h : j < i ∧ i < d
    · rw [nIv_eq h.1 h.2]
      exact lt_of_le_of_lt (abs_sub_sum_sub_le _ _ _ _) (R.si i j h.1 h.2)
    · rw [nIv_zero h]; simp
  yR := fun i c => by
    by_cases h : i < d ∧ c < k
    · rw [yRv_eq h.1 h.2]
      exact lt_of_le_of_lt (abs_sub_sum_sub_le _ _ _ _) (R.syr i c h.1 h.2)
    · rw [yRv, dite_eq_right h]; simp
  yI := fun i c => by
    by_cases h : i < d ∧ c < k
    · rw [yIv_eq h.1 h.2]
      exact lt_of_le_of_lt (abs_sub_sum_add_le _ _ _ _) (R.syi i c h.1 h.2)
    · rw [yIv, dite_eq_right h]; simp
  xR := fun i c => by
    by_cases h : i < d ∧ c < k
    · rw [xRv_eq h.1 h.2, mul_comm]
      exact lt_of_le_of_lt (abs_sub_sum_add_le _ _ _ _) (R.sxr i c h.1 h.2)
    · rw [xRv, dite_eq_right h]; simp
  xI := fun i c => by
    by_cases h : i < d ∧ c < k
    · rw [xIv_eq h.1 h.2, mul_comm]
      exact lt_of_le_of_lt (abs_sub_sum_sub_le _ _ _ _) (R.sxi i c h.1 h.2)
    · rw [xIv, dite_eq_right h]; simp

end Good

end CholC

end Refined

end LinearQuerySynthesis
