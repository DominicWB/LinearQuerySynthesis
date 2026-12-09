/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.Numerics
import Mathlib.Algebra.Order.Chebyshev

/-!
# The rounded Cholesky factorisation (Appendix H.5)

The feedback solve of the cubic compiler factors the normal-equation matrix `G = 𝒢†𝒢` by a
Cholesky decomposition in fixed point. Here the factorisation is analysed for **any** rounding: a
rounding `rq` of complex quotients and a rounding `rs` of square roots, each within `h` of the
exact value. Column `j` of the lower-triangular factor is

* the pivot `L_jj = rs(x_j)`, `x_j = G_jj - ∑_{m<j} |L_jm|²`;
* `L_ij = rq((G_ij - ∑_{m<j} L_im conj(L_jm)) / L_jj)` below the diagonal, `0` above it.

* `facK`, `fac`: the factor after `k` columns and the whole factor; `fac_diag`, `fac_below`,
  `fac_above`: the column equations.
* `resid_below`, `resid_diag`: the residual `E = L L† - G` of an off-diagonal factor equation is
  the pivot times the quotient error, and on the diagonal it is `L_jj² - x_j`.
* `exists_kernel_vec`: for a lower-triangular factor with nonzero pivots before `j` there is `w`
  with `w_j = 1`, `w_m = 0` for `m > j` and `L_{:,<j}† w = 0`.
* **`chol_spec`**: if `G` is Hermitian with `a‖v‖² ≤ v†Gv`, its diagonal is at most `A`, and
  `d·h(2√A + h) ≤ a/2`, then every `x_j ≥ a/2`, every pivot lies in `[√(a/2) - h, √A + h]` (so it is
  positive), and every entry of `L L† - G` has modulus at most `h(2√A + h)`.

The induction is the manuscript's: the computed partial factor is the exact partial factor of
`G + E'`, where `E'` is the residual on the completed rows and columns extended by zero; this
perturbation has modulus `O(dh)`, so `G + E'` keeps the lower bound `a/2`, and the next pivot is
its quadratic form at a vector annihilated by the completed columns.

The solve for all right-hand sides together:

* `fwd`, `bwd`: the rounded forward substitution `Y_ic = rq((B_ic - ∑_{m<i} L_im Y_mc)/L_ii)` and
  back substitution `X_ic = rq((Y_ic - ∑_{m>i} conj(L_mi) X_mc)/L_ii)`, column by column of `B`.
* **`solve_spec`**: under the hypotheses of `chol_spec`, both substitutions have entrywise
  residuals at most `h(√A + h)`, and `G X - B = (L Y - B) + L(L† X - Y) - (L L† - G) X`.
* **`solve_forward`**: if `G Ω = B`, every column satisfies
  `‖X_c - Ω_c‖ ≤ (2/a)(√d·h(√A + h)(1 + √(d(A + η))) + (dη/a)‖B_c‖)`, `η = h(2√A + h)`: the
  operator error is a fixed polynomial in `d` times `h`.
* `normalEq_hyps`, **`chol_normalEq`**, **`chol_normalEq_solve`**: for the feedback normal
  equations `G = (I - M)†(I - M)` with `‖M‖ ≤ 5/8` the hypotheses hold with `a = (3/8)²` and
  `A = (13/8)²`, so the pivots are bounded below and the solve has the forward error above.

These are statements about the arithmetic for any roundings within `h`; the Boolean circuit that
performs it, and its gate count, are not part of this file.
-/

open scoped Matrix ComplexConjugate

namespace LinearQuerySynthesis

namespace Refined

namespace Chol

open Matrix

variable {d : ℕ}

section Defs

variable (rq : ℂ → ℂ) (rs : ℝ → ℝ) (G : Matrix (Fin d) (Fin d) ℂ)

/-- The argument of the square root of pivot `j`: `G_jj - ∑_{m<j} |L_jm|²`. -/
noncomputable def xs (Lm : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) : ℝ :=
  (G j j).re - ∑ m : Fin d, if m < j then ‖Lm j m‖ ^ 2 else 0

/-- The numerator of an off-diagonal entry: `G_ij - ∑_{m<j} L_im conj(L_jm)`. -/
noncomputable def num (Lm : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) : ℂ :=
  G i j - ∑ m : Fin d, if m < j then Lm i m * star (Lm j m) else 0

/-- Fill column `k` from the columns before it. -/
noncomputable def upd (Lm : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j =>
    if (j : ℕ) = k then
      if i = j then ((rs (xs G Lm j) : ℝ) : ℂ)
      else if j < i then rq (num G Lm i j / ((rs (xs G Lm j) : ℝ) : ℂ))
      else 0
    else Lm i j

/-- The factor after the first `k` columns. -/
noncomputable def facK : ℕ → Matrix (Fin d) (Fin d) ℂ
  | 0 => 0
  | k + 1 => upd rq rs G (facK k) k

/-- **The rounded Cholesky factor.** -/
noncomputable def fac : Matrix (Fin d) (Fin d) ℂ := facK rq rs G d

end Defs

section Equations

variable {rq : ℂ → ℂ} {rs : ℝ → ℝ} {G : Matrix (Fin d) (Fin d) ℂ}

theorem facK_of_le (k : ℕ) (i j : Fin d) (hj : k ≤ (j : ℕ)) : facK rq rs G k i j = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [facK, upd]
    rw [ite_eq_right (by omega)]
    exact ih (by omega)

theorem facK_stable (k : ℕ) (i j : Fin d) (hj : (j : ℕ) < k) :
    ∀ k', k ≤ k' → facK rq rs G k' i j = facK rq rs G k i j := by
  intro k' hk'
  induction k', hk' using Nat.le_induction with
  | base => rfl
  | succ k' hk ih =>
    simp only [facK, upd]
    rw [ite_eq_right (by omega)]
    exact ih

theorem facK_eq_fac (k : ℕ) (hk : k ≤ d) (i j : Fin d) (hj : (j : ℕ) < k) :
    facK rq rs G k i j = fac rq rs G i j :=
  (facK_stable k i j hj d hk).symm

theorem xs_congr {Lm Lm' : Matrix (Fin d) (Fin d) ℂ} (j : Fin d)
    (h : ∀ i m : Fin d, m < j → Lm i m = Lm' i m) : xs G Lm j = xs G Lm' j := by
  unfold xs
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · rw [h j m hm]
  · rfl

theorem num_congr {Lm Lm' : Matrix (Fin d) (Fin d) ℂ} (i j : Fin d)
    (h : ∀ i m : Fin d, m < j → Lm i m = Lm' i m) : num G Lm i j = num G Lm' i j := by
  unfold num
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · rw [h i m hm, h j m hm]
  · rfl

/-- The factor at column `j` is computed from the final factor's earlier columns. -/
theorem fac_col (i j : Fin d) :
    fac rq rs G i j =
      if i = j then ((rs (xs G (fac rq rs G) j) : ℝ) : ℂ)
      else if j < i then rq (num G (fac rq rs G) i j / ((rs (xs G (fac rq rs G) j) : ℝ) : ℂ))
      else 0 := by
  have hj1 : (j : ℕ) + 1 ≤ d := j.2
  rw [← facK_eq_fac ((j : ℕ) + 1) hj1 i j (by omega)]
  have hsame : ∀ i' m : Fin d, m < j → facK rq rs G (j : ℕ) i' m = fac rq rs G i' m :=
    fun i' m hm => facK_eq_fac (j : ℕ) (by omega) i' m hm
  simp only [facK, upd, ↓reduceIte]
  rw [xs_congr j hsame, num_congr i j hsame]

theorem fac_diag (j : Fin d) : fac rq rs G j j = ((rs (xs G (fac rq rs G) j) : ℝ) : ℂ) := by
  rw [fac_col, ite_eq_left rfl]

theorem fac_below {i j : Fin d} (hij : j < i) :
    fac rq rs G i j = rq (num G (fac rq rs G) i j / ((rs (xs G (fac rq rs G) j) : ℝ) : ℂ)) := by
  rw [fac_col, ite_eq_right (ne_of_gt hij), ite_eq_left hij]

theorem fac_above {i j : Fin d} (hij : i < j) : fac rq rs G i j = 0 := by
  rw [fac_col, ite_eq_right (ne_of_lt hij), ite_eq_right (not_lt.2 hij.le)]

end Equations

section Residual

variable {rq : ℂ → ℂ} {rs : ℝ → ℝ} {G : Matrix (Fin d) (Fin d) ℂ}

/-- The product `L L†` at `(i, j)` splits into the earlier columns and the column `j`, for a
lower-triangular factor. -/
theorem mul_conj_split (L : Matrix (Fin d) (Fin d) ℂ) (hL : ∀ i m : Fin d, i < m → L i m = 0)
    (i j : Fin d) :
    (L * Lᴴ) i j = (∑ m : Fin d, if m < j then L i m * star (L j m) else 0) +
      L i j * star (L j j) := by
  rw [Matrix.mul_apply]
  have e : ∀ m : Fin d, L i m * Lᴴ m j =
      (if m < j then L i m * star (L j m) else 0) +
        (if m = j then L i j * star (L j j) else 0) := by
    intro m
    rw [conjTranspose_apply]
    rcases lt_trichotomy m j with h | h | h
    · rw [ite_eq_left h, ite_eq_right (ne_of_lt h), add_zero]
    · subst h; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add]
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (ne_of_gt h), hL j m h, star_zero,
        mul_zero, add_zero]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem fac_lower (i m : Fin d) (h : i < m) : fac rq rs G i m = 0 := fac_above h

/-- **The residual below the diagonal** is the pivot times the quotient error. -/
theorem resid_below {i j : Fin d} (_hij : j < i)
    (hp : ((rs (xs G (fac rq rs G) j) : ℝ) : ℂ) ≠ 0) :
    (fac rq rs G * (fac rq rs G)ᴴ) i j - G i j =
      (fac rq rs G i j - num G (fac rq rs G) i j / ((rs (xs G (fac rq rs G) j) : ℝ) : ℂ)) *
        ((rs (xs G (fac rq rs G) j) : ℝ) : ℂ) := by
  have hs : star (((rs (xs G (fac rq rs G) j)) : ℝ) : ℂ) = ((rs (xs G (fac rq rs G) j) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [mul_conj_split _ (fun i m h => fac_lower i m h), fac_diag (G := G) j, hs, sub_mul,
    div_mul_cancel₀ _ hp, num]
  ring

/-- **The residual on the diagonal** is `L_jj² - x_j`, for Hermitian `G`. -/
theorem resid_diag (hG : Gᴴ = G) (j : Fin d) :
    (fac rq rs G * (fac rq rs G)ᴴ) j j - G j j =
      (((rs (xs G (fac rq rs G) j)) ^ 2 - xs G (fac rq rs G) j : ℝ) : ℂ) := by
  have hGjj : G j j = ((G j j).re : ℂ) := by
    have h1 : star (G j j) = G j j := by
      have := congrFun (congrFun hG j) j
      rwa [conjTranspose_apply] at this
    exact (Complex.conj_eq_iff_re.1 (by rwa [Complex.star_def] at h1)).symm
  have hs : star (((rs (xs G (fac rq rs G) j)) : ℝ) : ℂ) = ((rs (xs G (fac rq rs G) j) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [mul_conj_split _ (fun i m h => fac_lower i m h), fac_diag (G := G) j, hs]
  have hsum : (∑ m : Fin d, if m < j then fac rq rs G j m * star (fac rq rs G j m) else 0) =
      ((∑ m : Fin d, if m < j then ‖fac rq rs G j m‖ ^ 2 else 0 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · rfl
  rw [hsum, hGjj, xs]
  push_cast
  ring

/-- The residual `L L† - G` is Hermitian. -/
theorem resid_herm (hG : Gᴴ = G) (i k : Fin d) :
    (fac rq rs G * (fac rq rs G)ᴴ - G) i k = star ((fac rq rs G * (fac rq rs G)ᴴ - G) k i) := by
  have h : (fac rq rs G * (fac rq rs G)ᴴ - G)ᴴ = fac rq rs G * (fac rq rs G)ᴴ - G := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hG]
  conv_lhs => rw [← h]
  rw [conjTranspose_apply]

theorem xs_le (j : Fin d) : xs G (fac rq rs G) j ≤ (G j j).re := by
  unfold xs
  have : 0 ≤ ∑ m : Fin d, if m < j then ‖fac rq rs G j m‖ ^ 2 else 0 :=
    Finset.sum_nonneg fun m _ => by split_ifs <;> positivity
  linarith

end Residual

section Kernel

/-- **A vector annihilated by the completed columns**: for a lower-triangular `L` whose pivots
before `j` are nonzero, some `w` has `w_j = 1`, vanishes after `j`, and is orthogonal to the
columns of `L` before `j`. -/
theorem exists_kernel_vec (L : Matrix (Fin d) (Fin d) ℂ) (hL : ∀ i m : Fin d, i < m → L i m = 0)
    (j : Fin d) (hp : ∀ m : Fin d, m < j → L m m ≠ 0) :
    ∃ w : Fin d → ℂ, w j = 1 ∧ (∀ m, j < m → w m = 0) ∧
      ∀ m : Fin d, m < j → ∑ i, star (L i m) * w i = 0 := by
  have key : ∀ k : ℕ, k ≤ (j : ℕ) → ∃ w : Fin d → ℂ, w j = 1 ∧ (∀ m, j < m → w m = 0) ∧
      ∀ m : Fin d, (j : ℕ) - k ≤ (m : ℕ) → m < j → ∑ i, star (L i m) * w i = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun i => if i = j then 1 else 0, by simp, fun m hm => ?_, fun m hm hmj => ?_⟩
      · simp [ne_of_gt hm]
      · exfalso; have : (m : ℕ) < j := hmj; omega
    | succ k ih =>
      intro hk
      obtain ⟨w, hwj, hw0, hwm⟩ := ih (by omega)
      set m₀ : Fin d := ⟨(j : ℕ) - k - 1, by omega⟩ with hm₀
      have hm₀j : m₀ < j := by
        show (m₀ : ℕ) < j; simp only [hm₀]; omega
      set c : ℂ := -(∑ i, star (L i m₀) * w i) / star (L m₀ m₀) with hc
      have hstar : star (L m₀ m₀) ≠ 0 := by
        rw [star_ne_zero]; exact hp m₀ hm₀j
      refine ⟨fun i => w i + if i = m₀ then c else 0, ?_, fun m hm => ?_, fun m hm hmj => ?_⟩
      · simp only [ne_of_gt hm₀j, ite_false, add_zero, hwj]
      · have : m ≠ m₀ := fun h => by rw [h] at hm; exact absurd (hm.trans hm₀j) (lt_irrefl _)
        simp only [this, ite_false, add_zero, hw0 m hm]
      · have e : ∑ i, star (L i m) * (w i + if i = m₀ then c else 0) =
            ∑ i, star (L i m) * w i + star (L m₀ m) * c := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
        rw [e]
        rcases eq_or_ne m m₀ with h | h
        · subst h
          rw [hc]
          field_simp
          ring
        · have hlt : m₀ < m := by
            have h1 : (m : ℕ) ≠ (m₀ : ℕ) := fun h' => h (Fin.ext h')
            show (m₀ : ℕ) < m
            simp only [hm₀] at h1 ⊢
            omega
          rw [hwm m (by
            have h1 : (m : ℕ) ≠ (m₀ : ℕ) := fun h' => h (Fin.ext h')
            simp only [hm₀] at h1
            omega) hmj, hL m₀ m hlt, star_zero, zero_mul, add_zero]
  obtain ⟨w, h1, h2, h3⟩ := key j le_rfl
  exact ⟨w, h1, h2, fun m hm => h3 m (by omega) hm⟩

end Kernel

section Quad

theorem quad_add (v : Fin d → ℂ) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    ∑ i, ∑ k, star (v i) * (X + Y) i k * v k =
      (∑ i, ∑ k, star (v i) * X i k * v k) + ∑ i, ∑ k, star (v i) * Y i k * v k := by
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem norm_quad_le (v : Fin d → ℂ) (Y : Matrix (Fin d) (Fin d) ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hY : ∀ i k, ‖Y i k‖ ≤ η) :
    ‖∑ i, ∑ k, star (v i) * Y i k * v k‖ ≤ η * d * ∑ i, ‖v i‖ ^ 2 := by
  calc ‖∑ i, ∑ k, star (v i) * Y i k * v k‖
      ≤ ∑ i, ∑ k, ‖v i‖ * η * ‖v k‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul, norm_mul, norm_star]
        gcongr
        exact hY i k
    _ = η * (∑ i, ‖v i‖) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ η * (d * ∑ i, ‖v i‖ ^ 2) := by
        gcongr
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d => ‖v i‖)
        simpa using this
    _ = η * d * ∑ i, ‖v i‖ ^ 2 := by ring

end Quad

section Main

variable {rq : ℂ → ℂ} {rs : ℝ → ℝ} {G : Matrix (Fin d) (Fin d) ℂ} {a A h : ℝ}

/-- **The rounded Cholesky factorisation**. Let `G` be Hermitian with `a‖v‖² ≤ v†Gv` (`a > 0`) and
diagonal at most `A`, and let the roundings be within `h` of the quotients and the square roots,
with `d·h(2√A + h) ≤ a/2`. Then every `x_j = G_jj - ∑_{m<j} |L_jm|²` lies in `[a/2, A]`, every
pivot lies in `[√(a/2) - h, √A + h]` and is positive, and every entry of `L L† - G` has modulus at
most `h(2√A + h)`. -/
theorem chol_spec (hG : Gᴴ = G) (ha : 0 < a)
    (hpos : ∀ v : Fin d → ℂ, a * ∑ i, ‖v i‖ ^ 2 ≤ (∑ i, ∑ k, star (v i) * G i k * v k).re)
    (hA : ∀ i, (G i i).re ≤ A) (hh : 0 ≤ h) (hrq : ∀ z, ‖rq z - z‖ ≤ h)
    (hrs : ∀ x, 0 ≤ x → |rs x - Real.sqrt x| ≤ h)
    (hsmall : (d : ℝ) * (h * (2 * Real.sqrt A + h)) ≤ a / 2) :
    (∀ j : Fin d, a / 2 ≤ xs G (fac rq rs G) j ∧ xs G (fac rq rs G) j ≤ A ∧
      Real.sqrt (a / 2) - h ≤ rs (xs G (fac rq rs G) j) ∧
      rs (xs G (fac rq rs G) j) ≤ Real.sqrt A + h ∧ 0 < rs (xs G (fac rq rs G) j)) ∧
    ∀ i k : Fin d, ‖(fac rq rs G * (fac rq rs G)ᴴ - G) i k‖ ≤ h * (2 * Real.sqrt A + h) := by
  set L := fac rq rs G with hLdef
  set η := h * (2 * Real.sqrt A + h) with hηdef
  have hlow : ∀ i m : Fin d, i < m → L i m = 0 := fun i m h => fac_lower i m h
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨fun j => j.elim0, fun i => i.elim0⟩
  -- `a ≤ A`
  have hAa : a ≤ A := by
    have i₀ : Fin d := ⟨0, hd⟩
    have h1 := hpos (fun i => if i = i₀ then 1 else 0)
    have e1 : ∑ i : Fin d, ‖(if i = i₀ then (1 : ℂ) else 0)‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₀] <;> simp_all
    have e2 : (∑ i : Fin d, ∑ k : Fin d, star (if i = i₀ then (1 : ℂ) else 0) * G i k *
        (if k = i₀ then (1 : ℂ) else 0)) = G i₀ i₀ := by
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀] <;> simp_all
    rw [e1, e2, mul_one] at h1
    exact h1.trans (hA i₀)
  have hsA : Real.sqrt a ≤ Real.sqrt A := Real.sqrt_le_sqrt hAa
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hη0 : 0 ≤ η := by positivity
  have hηa : η ≤ a / 2 := le_trans (le_mul_of_one_le_left hη0 hd1) hsmall
  have hh4 : h ≤ Real.sqrt a / 4 := by
    have h1 : 2 * h * Real.sqrt a ≤ a / 2 := by
      have : 2 * h * Real.sqrt a ≤ η := by
        rw [hηdef]; nlinarith [sq_nonneg h]
      linarith
    have h2 : a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha.le).symm
    nlinarith
  have hsa2 : Real.sqrt a / 4 < Real.sqrt (a / 2) := by
    rw [Real.sqrt_div ha.le, lt_div_iff₀ (by positivity)]
    have : Real.sqrt 2 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  -- the facts about one column whose `x_j` is at least `a/2`
  have hcol : ∀ j : Fin d, a / 2 ≤ xs G L j →
      (xs G L j ≤ A ∧ Real.sqrt (a / 2) - h ≤ rs (xs G L j) ∧ rs (xs G L j) ≤ Real.sqrt A + h ∧
        0 < rs (xs G L j)) ∧ ∀ i, j ≤ i → ‖(L * Lᴴ - G) i j‖ ≤ η := by
    intro j hx
    have hx0 : 0 ≤ xs G L j := le_trans (by positivity) hx
    have hxA : xs G L j ≤ A := (xs_le j).trans (hA j)
    have hr := hrs _ hx0
    have hsq1 : Real.sqrt (a / 2) ≤ Real.sqrt (xs G L j) := Real.sqrt_le_sqrt hx
    have hsq2 : Real.sqrt (xs G L j) ≤ Real.sqrt A := Real.sqrt_le_sqrt hxA
    rw [abs_le] at hr
    have hp0 : 0 < rs (xs G L j) := by linarith
    refine ⟨⟨hxA, by linarith, by linarith, hp0⟩, fun i hji => ?_⟩
    rcases eq_or_lt_of_le hji with h' | h'
    · subst h'
      rw [Matrix.sub_apply, resid_diag hG, Complex.norm_real, Real.norm_eq_abs]
      have e : rs (xs G L j) ^ 2 - xs G L j =
          (rs (xs G L j) - Real.sqrt (xs G L j)) * (rs (xs G L j) + Real.sqrt (xs G L j)) := by
        have hy := Real.sq_sqrt hx0
        linear_combination hy
      rw [e, abs_mul]
      have h1 : |rs (xs G L j) - Real.sqrt (xs G L j)| ≤ h := abs_le.2 hr
      have h2 : |rs (xs G L j) + Real.sqrt (xs G L j)| ≤ 2 * Real.sqrt A + h := by
        rw [abs_of_nonneg (by positivity)]; linarith
      calc |rs (xs G L j) - Real.sqrt (xs G L j)| * |rs (xs G L j) + Real.sqrt (xs G L j)|
          ≤ h * (2 * Real.sqrt A + h) := mul_le_mul h1 h2 (abs_nonneg _) hh
        _ = η := rfl
    · have hpC : ((rs (xs G L j) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
      rw [Matrix.sub_apply, resid_below h' hpC, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hp0, fac_below h']
      have hq := hrq (num G (fac rq rs G) i j / ((rs (xs G (fac rq rs G) j) : ℝ) : ℂ))
      calc ‖rq (num G (fac rq rs G) i j / ((rs (xs G (fac rq rs G) j) : ℝ) : ℂ)) -
            num G (fac rq rs G) i j / ((rs (xs G (fac rq rs G) j) : ℝ) : ℂ)‖ * rs (xs G L j)
          ≤ h * (Real.sqrt A + h) := mul_le_mul hq (by linarith) hp0.le hh
        _ ≤ η := by rw [hηdef]; nlinarith [Real.sqrt_nonneg A]
  -- every residual entry next to a good column is small
  have hent : ∀ j : Fin d, (∀ m : Fin d, m < j → a / 2 ≤ xs G L m) →
      ∀ i k : Fin d, (i < j ∨ k < j) → ‖(L * Lᴴ - G) i k‖ ≤ η := by
    intro j hgood i k hik
    rcases le_total k i with hki | hik'
    · have hk : k < j := by
        rcases hik with h' | h'
        · exact lt_of_le_of_lt hki h'
        · exact h'
      exact (hcol k (hgood k hk)).2 i hki
    · have hi : i < j := by
        rcases hik with h' | h'
        · exact h'
        · exact lt_of_le_of_lt hik' h'
      rw [resid_herm hG, norm_star]
      exact (hcol i (hgood i hi)).2 k hik'
  -- the induction over the columns
  have hmain : ∀ n : ℕ, ∀ j : Fin d, (j : ℕ) < n → a / 2 ≤ xs G L j := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      rcases Nat.lt_or_ge (j : ℕ) n with hjn | hjn
      · exact ih j hjn
      have hgood : ∀ m : Fin d, m < j → a / 2 ≤ xs G L m := fun m hm => ih m (by
        have : (m : ℕ) < j := hm; omega)
      -- the perturbed matrix `M = G + E'`
      set E' : Matrix (Fin d) (Fin d) ℂ := fun i k => if i < j ∨ k < j then (L * Lᴴ - G) i k else 0
        with hE'
      have hE'b : ∀ i k, ‖E' i k‖ ≤ η := by
        intro i k
        simp only [hE']
        split_ifs with hc
        · exact hent j hgood i k hc
        · simpa using hη0
      have hM : ∀ v : Fin d → ℂ, a / 2 * ∑ i, ‖v i‖ ^ 2 ≤
          (∑ i, ∑ k, star (v i) * (G + E') i k * v k).re := by
        intro v
        rw [quad_add, Complex.add_re]
        have h1 := hpos v
        have h2 := norm_quad_le v E' hη0 hE'b
        have h3 : -(η * d * ∑ i, ‖v i‖ ^ 2) ≤ (∑ i, ∑ k, star (v i) * E' i k * v k).re :=
          le_trans (neg_le_neg h2) (by
            have := Complex.abs_re_le_norm (∑ i, ∑ k, star (v i) * E' i k * v k)
            rw [abs_le] at this
            linarith [this.1])
        have h5 : η * d * ∑ i, ‖v i‖ ^ 2 ≤ a / 2 * ∑ i, ‖v i‖ ^ 2 := by
          have : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
          have h6 : η * d ≤ a / 2 := by rw [mul_comm]; exact hsmall
          nlinarith
        nlinarith
      -- a vector annihilated by the completed columns
      obtain ⟨w, hwj, hw0, hwk⟩ := exists_kernel_vec L hlow j
        (fun m hm => by
          rw [hLdef, fac_diag]
          exact_mod_cast ((hcol m (hgood m hm)).1.2.2.2).ne')
      -- the quadratic form of `M` at `w` is `x_j`
      set N : Matrix (Fin d) (Fin d) ℂ := fun i k =>
        ∑ m : Fin d, if m < j then L i m * star (L k m) else 0 with hN
      have hGjj : G j j = ((G j j).re : ℂ) := by
        have h1 : star (G j j) = G j j := by
          have := congrFun (congrFun hG j) j
          rwa [conjTranspose_apply] at this
        exact (Complex.conj_eq_iff_re.1 (by rwa [Complex.star_def] at h1)).symm
      have hterm : ∀ i k, star (w i) * (G + E') i k * w k =
          star (w i) * N i k * w k + (if i = j ∧ k = j then ((xs G L j : ℝ) : ℂ) else 0) := by
        intro i k
        by_cases hi : j < i
        · simp [hw0 i hi, ne_of_gt hi]
        by_cases hk : j < k
        · simp [hw0 k hk, ne_of_gt hk]
        rw [not_lt] at hi hk
        by_cases hc : i < j ∨ k < j
        · have e1 : (G + E') i k = (L * Lᴴ) i k := by
            rw [Matrix.add_apply, hE']
            dsimp only
            rw [ite_eq_left hc, Matrix.sub_apply]
            ring
          have e2 : (L * Lᴴ) i k = N i k := by
            rw [Matrix.mul_apply, hN]
            dsimp only
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [conjTranspose_apply]
            by_cases hm : m < j
            · rw [ite_eq_left hm]
            · rw [ite_eq_right hm]
              rw [not_lt] at hm
              rcases hc with hc | hc
              · rw [hlow i m (lt_of_lt_of_le hc hm), zero_mul]
              · rw [hlow k m (lt_of_lt_of_le hc hm), star_zero, mul_zero]
          have hne : ¬(i = j ∧ k = j) := by
            rintro ⟨rfl, rfl⟩
            rcases hc with hc | hc <;> exact lt_irrefl _ hc
          rw [e1, e2, ite_eq_right hne, add_zero]
        · rw [not_or, not_lt, not_lt] at hc
          have hij : i = j := le_antisymm hi hc.1
          have hkj : k = j := le_antisymm hk hc.2
          rw [hij, hkj, hwj, ite_eq_left ⟨rfl, rfl⟩, star_one, one_mul, mul_one, one_mul, mul_one]
          have e1 : (G + E') j j = G j j := by
            rw [Matrix.add_apply, hE']
            dsimp only
            rw [ite_eq_right (by simp), add_zero]
          have hs : ∀ m : Fin d, (if m < j then L j m * star (L j m) else 0) =
              ((if m < j then ‖L j m‖ ^ 2 else 0 : ℝ) : ℂ) := by
            intro m
            split_ifs
            · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            · simp
          rw [e1, hN]
          dsimp only
          rw [Finset.sum_congr rfl fun m _ => hs m, xs, hGjj, Complex.ofReal_re]
          push_cast
          ring
      have hrow : ∀ i, ∑ k, star (w i) * N i k * w k = 0 := by
        intro i
        have e : ∀ k, star (w i) * N i k * w k = ∑ m : Fin d,
            if m < j then star (w i) * L i m * (star (L k m) * w k) else 0 := by
          intro k
          simp only [hN, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> ring
        simp only [e]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : m < j
        · simp only [hm, ite_true]
          rw [← Finset.mul_sum, hwk m hm, mul_zero]
        · simp only [hm, ite_false, Finset.sum_const_zero]
      have hquad : (∑ i, ∑ k, star (w i) * (G + E') i k * w k) = ((xs G L j : ℝ) : ℂ) := by
        simp only [hterm, Finset.sum_add_distrib, hrow, zero_add]
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [hk]
          · simp
        · intro i _ hi; simp [hi]
        · simp
      have hw1 : 1 ≤ ∑ i, ‖w i‖ ^ 2 := by
        have := Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity)
          (Finset.mem_univ j)
        simpa [hwj] using this
      have h1 := hM w
      rw [hquad, Complex.ofReal_re] at h1
      nlinarith
  have hall : ∀ j : Fin d, a / 2 ≤ xs G L j := fun j => hmain d j j.2
  refine ⟨fun j => ⟨hall j, (hcol j (hall j)).1⟩, fun i k => ?_⟩
  rcases le_total k i with hki | hik
  · exact (hcol k (hall k)).2 i hki
  · rw [resid_herm hG, norm_star]
    exact (hcol i (hall i)).2 k hik

end Main

section Solve

variable {k : ℕ} (rq : ℂ → ℂ) (L : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin k) ℂ)

/-- Forward substitution for all right-hand sides, row `n` filled at step `n + 1`:
`Y_ic = rq((B_ic - ∑_{m<i} L_im Y_mc) / L_ii)`. -/
noncomputable def fwdK : ℕ → Matrix (Fin d) (Fin k) ℂ
  | 0 => 0
  | n + 1 => fun i c =>
    if (i : ℕ) = n then
      rq ((B i c - ∑ m : Fin d, if m < i then L i m * fwdK n m c else 0) / L i i)
    else fwdK n i c

/-- **Forward substitution** `L Y ≈ B`. -/
noncomputable def fwd : Matrix (Fin d) (Fin k) ℂ := fwdK rq L B d

/-- Back substitution for all right-hand sides, row `d - 1 - n` filled at step `n + 1`:
`X_ic = rq((Y_ic - ∑_{m>i} conj(L_mi) X_mc) / L_ii)`. -/
noncomputable def bwdK (Y : Matrix (Fin d) (Fin k) ℂ) : ℕ → Matrix (Fin d) (Fin k) ℂ
  | 0 => 0
  | n + 1 => fun i c =>
    if (i : ℕ) + n + 1 = d then
      rq ((Y i c - ∑ m : Fin d, if i < m then star (L m i) * bwdK Y n m c else 0) / star (L i i))
    else bwdK Y n i c

/-- **Back substitution** `L† X ≈ Y`. -/
noncomputable def bwd (Y : Matrix (Fin d) (Fin k) ℂ) : Matrix (Fin d) (Fin k) ℂ := bwdK rq L Y d

variable {rq L B}

theorem fwdK_stable (n : ℕ) (i : Fin d) (c : Fin k) (hi : (i : ℕ) < n) :
    ∀ n', n ≤ n' → fwdK rq L B n' i c = fwdK rq L B n i c := by
  intro n' hn'
  induction n', hn' using Nat.le_induction with
  | base => rfl
  | succ n' hn ih =>
    simp only [fwdK]
    rw [ite_eq_right (by omega)]
    exact ih

theorem fwd_row (i : Fin d) (c : Fin k) :
    fwd rq L B i c = rq ((B i c - ∑ m : Fin d, if m < i then L i m * fwd rq L B m c else 0) / L i i) := by
  have hst : ∀ m : Fin d, m < i → fwdK rq L B (i : ℕ) m c = fwd rq L B m c := fun m hm =>
    (fwdK_stable (i : ℕ) m c hm d i.2.le).symm
  have h1 : fwd rq L B i c = fwdK rq L B ((i : ℕ) + 1) i c :=
    fwdK_stable ((i : ℕ) + 1) i c (by omega) d i.2
  rw [h1]
  simp only [fwdK, ↓reduceIte]
  congr 3
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · rw [hst m hm]
  · rfl

theorem bwdK_stable (Y : Matrix (Fin d) (Fin k) ℂ) (n : ℕ) (i : Fin d) (c : Fin k)
    (hi : d < (i : ℕ) + n + 1) :
    ∀ n', n ≤ n' → bwdK rq L Y n' i c = bwdK rq L Y n i c := by
  intro n' hn'
  induction n', hn' using Nat.le_induction with
  | base => rfl
  | succ n' hn ih =>
    simp only [bwdK]
    rw [ite_eq_right (by omega)]
    exact ih

theorem bwd_row (Y : Matrix (Fin d) (Fin k) ℂ) (i : Fin d) (c : Fin k) :
    bwd rq L Y i c = rq ((Y i c - ∑ m : Fin d, if i < m then star (L m i) * bwd rq L Y m c else 0) /
      star (L i i)) := by
  have hn : d - (i : ℕ) - 1 + 1 ≤ d := by omega
  have hst : ∀ m : Fin d, i < m → bwdK rq L Y (d - (i : ℕ) - 1) m c = bwd rq L Y m c := by
    intro m hm
    have : d < (m : ℕ) + (d - (i : ℕ) - 1) + 1 := by
      have : (i : ℕ) < m := hm; omega
    exact (bwdK_stable Y (d - (i : ℕ) - 1) m c this d (by omega)).symm
  have h1 : bwd rq L Y i c = bwdK rq L Y (d - (i : ℕ) - 1 + 1) i c :=
    bwdK_stable Y (d - (i : ℕ) - 1 + 1) i c (by omega) d hn
  rw [h1]
  simp only [bwdK]
  rw [ite_eq_left (by omega)]
  congr 3
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · rw [hst m hm]
  · rfl

/-- **The residual of forward substitution** for a lower-triangular `L`: the pivot times the
quotient error. -/
theorem fwd_resid (hL : ∀ i m : Fin d, i < m → L i m = 0) (i : Fin d) (c : Fin k)
    (hp : L i i ≠ 0) :
    (L * fwd rq L B - B) i c =
      L i i * (fwd rq L B i c -
        (B i c - ∑ m : Fin d, if m < i then L i m * fwd rq L B m c else 0) / L i i) := by
  rw [Matrix.sub_apply, Matrix.mul_apply, mul_sub, mul_div_cancel₀ _ hp]
  have e : ∀ m : Fin d, L i m * fwd rq L B m c =
      (if m < i then L i m * fwd rq L B m c else 0) +
        (if m = i then L i i * fwd rq L B i c else 0) := by
    intro m
    rcases lt_trichotomy m i with h | h | h
    · rw [ite_eq_left h, ite_eq_right (ne_of_lt h), add_zero]
    · subst h; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add]
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (ne_of_gt h), hL i m h, zero_mul, add_zero]
  rw [Finset.sum_congr rfl (fun m _ => e m), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **The residual of back substitution** for a lower-triangular `L`: the conjugate pivot times
the quotient error. -/
theorem bwd_resid (hL : ∀ i m : Fin d, i < m → L i m = 0) (Y : Matrix (Fin d) (Fin k) ℂ) (i : Fin d)
    (c : Fin k) (hp : star (L i i) ≠ 0) :
    (Lᴴ * bwd rq L Y - Y) i c =
      star (L i i) * (bwd rq L Y i c -
        (Y i c - ∑ m : Fin d, if i < m then star (L m i) * bwd rq L Y m c else 0) / star (L i i)) := by
  rw [Matrix.sub_apply, Matrix.mul_apply, mul_sub, mul_div_cancel₀ _ hp]
  have e : ∀ m : Fin d, Lᴴ i m * bwd rq L Y m c =
      (if i < m then star (L m i) * bwd rq L Y m c else 0) +
        (if m = i then star (L i i) * bwd rq L Y i c else 0) := by
    intro m
    rw [conjTranspose_apply]
    rcases lt_trichotomy m i with h | h | h
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (ne_of_lt h), hL m i h, star_zero, zero_mul,
        add_zero]
    · subst h; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add]
    · rw [ite_eq_left h, ite_eq_right (ne_of_gt h), add_zero]
  rw [Finset.sum_congr rfl (fun m _ => e m), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **The normal equations after the two substitutions**: for `X = bwd (fwd B)`,
`G X - B = R₁ + L R₂ - E X` with the residuals `R₁ = L Y - B`, `R₂ = L† X - Y` of the two
substitutions and `E = L L† - G` of the factorisation. -/
theorem normal_resid (G : Matrix (Fin d) (Fin d) ℂ) (Y X : Matrix (Fin d) (Fin k) ℂ) :
    G * X - B = (L * Y - B) + L * (Lᴴ * X - Y) - (L * Lᴴ - G) * X := by
  rw [Matrix.mul_sub L (Lᴴ * X) Y, Matrix.sub_mul (L * Lᴴ) G X, Matrix.mul_assoc L Lᴴ X]
  abel

end Solve

section SolveSpec

variable {k : ℕ} {rq : ℂ → ℂ} {rs : ℝ → ℝ} {G : Matrix (Fin d) (Fin d) ℂ} {a A h : ℝ}

/-- **The rounded solve for all right-hand sides** (Appendix H.5). Under the hypotheses of
`chol_spec`, the forward substitution `Y = fwd B` and the back substitution `X = bwd Y` with the
computed factor have entrywise residuals `|(L Y - B)_ic| ≤ h(√A + h)` and
`|(L† X - Y)_ic| ≤ h(√A + h)`, and `G X - B = (L Y - B) + L (L† X - Y) - (L L† - G) X` with
`|(L L† - G)_im| ≤ h(2√A + h)`. -/
theorem solve_spec (hG : Gᴴ = G) (ha : 0 < a)
    (hpos : ∀ v : Fin d → ℂ, a * ∑ i, ‖v i‖ ^ 2 ≤ (∑ i, ∑ k, star (v i) * G i k * v k).re)
    (hA : ∀ i, (G i i).re ≤ A) (hh : 0 ≤ h) (hrq : ∀ z, ‖rq z - z‖ ≤ h)
    (hrs : ∀ x, 0 ≤ x → |rs x - Real.sqrt x| ≤ h)
    (hsmall : (d : ℝ) * (h * (2 * Real.sqrt A + h)) ≤ a / 2) (B : Matrix (Fin d) (Fin k) ℂ) :
    (∀ i c, ‖(fac rq rs G * fwd rq (fac rq rs G) B - B) i c‖ ≤ h * (Real.sqrt A + h)) ∧
    (∀ i c, ‖((fac rq rs G)ᴴ * bwd rq (fac rq rs G) (fwd rq (fac rq rs G) B) -
      fwd rq (fac rq rs G) B) i c‖ ≤ h * (Real.sqrt A + h)) ∧
    (∀ i m, ‖(fac rq rs G * (fac rq rs G)ᴴ - G) i m‖ ≤ h * (2 * Real.sqrt A + h)) ∧
    G * bwd rq (fac rq rs G) (fwd rq (fac rq rs G) B) - B =
      (fac rq rs G * fwd rq (fac rq rs G) B - B) +
        fac rq rs G * ((fac rq rs G)ᴴ * bwd rq (fac rq rs G) (fwd rq (fac rq rs G) B) -
          fwd rq (fac rq rs G) B) -
        (fac rq rs G * (fac rq rs G)ᴴ - G) * bwd rq (fac rq rs G) (fwd rq (fac rq rs G) B) := by
  obtain ⟨hpiv, hres⟩ := chol_spec hG ha hpos hA hh hrq hrs hsmall
  set L := fac rq rs G with hLdef
  have hlow : ∀ i m : Fin d, i < m → L i m = 0 := fun i m h => fac_lower i m h
  have hdiag : ∀ i, L i i = ((rs (xs G L i) : ℝ) : ℂ) := fun i => fac_diag i
  have hp : ∀ i, 0 < rs (xs G L i) := fun i => (hpiv i).2.2.2.2
  have hpA : ∀ i, rs (xs G L i) ≤ Real.sqrt A + h := fun i => (hpiv i).2.2.2.1
  refine ⟨fun i c => ?_, fun i c => ?_, hres, normal_resid G _ _⟩
  · have hp0 : L i i ≠ 0 := by rw [hdiag]; exact_mod_cast (hp i).ne'
    rw [fwd_resid hlow i c hp0, norm_mul, hdiag, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hp i), ← hdiag, fwd_row i c]
    rw [mul_comm]
    exact mul_le_mul (hrq _) (hpA i) (hp i).le hh
  · have hp0 : star (L i i) ≠ 0 := by rw [hdiag, star_ne_zero]; exact_mod_cast (hp i).ne'
    rw [bwd_resid hlow _ i c hp0, norm_mul, norm_star, hdiag, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hp i), ← hdiag, bwd_row _ i c]
    rw [mul_comm]
    exact mul_le_mul (hrq _) (hpA i) (hp i).le hh

end SolveSpec

section Forward

/-- The Euclidean norm of a vector of `ℂ^d`. -/
noncomputable def n2 (v : Fin d → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)

theorem n2_nonneg (v : Fin d → ℂ) : 0 ≤ n2 v := Real.sqrt_nonneg _

theorem n2_sq (v : Fin d → ℂ) : n2 v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem n2_le_of_le {v : Fin d → ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hv : ∀ i, ‖v i‖ ≤ ε) :
    n2 v ≤ Real.sqrt d * ε := by
  rw [n2, ← Real.sqrt_sq hε, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, ε ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
    _ = d * ε ^ 2 := by simp

theorem sum_norm_le_n2 (v : Fin d → ℂ) : ∑ i, ‖v i‖ ≤ Real.sqrt d * n2 v := by
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ => (1 : ℝ)) (fun i => ‖v i‖)
  simpa [n2] using this

/-- A lower bound `a‖v‖² ≤ v†Gv` on the quadratic form gives `a‖e‖ ≤ ‖Ge‖`. -/
theorem lower_n2 {G : Matrix (Fin d) (Fin d) ℂ} {a : ℝ}
    (hpos : ∀ v : Fin d → ℂ, a * ∑ i, ‖v i‖ ^ 2 ≤ (∑ i, ∑ k, star (v i) * G i k * v k).re)
    (e : Fin d → ℂ) : a * n2 e ≤ n2 (G *ᵥ e) := by
  have h1 := hpos e
  have h2 : (∑ i, ∑ k, star (e i) * G i k * e k).re ≤ ∑ i, ‖e i‖ * ‖(G *ᵥ e) i‖ := by
    have : ∑ i, ∑ k, star (e i) * G i k * e k = ∑ i, star (e i) * (G *ᵥ e) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [this, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc (star (e i) * (G *ᵥ e) i).re ≤ ‖star (e i) * (G *ᵥ e) i‖ := Complex.re_le_norm _
      _ = ‖e i‖ * ‖(G *ᵥ e) i‖ := by rw [norm_mul, norm_star]
  have h3 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖e i‖) (fun i => ‖(G *ᵥ e) i‖)
  have h4 : a * n2 e ^ 2 ≤ n2 e * n2 (G *ᵥ e) := by
    rw [n2_sq]
    exact h1.trans (h2.trans h3)
  rcases (n2_nonneg e).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact n2_nonneg _
  · have h5 : a * n2 e * n2 e ≤ n2 (G *ᵥ e) * n2 e := by nlinarith
    exact le_of_mul_le_mul_right h5 h0

variable {k : ℕ} {rq : ℂ → ℂ} {rs : ℝ → ℝ} {G : Matrix (Fin d) (Fin d) ℂ} {a A h : ℝ}

/-- **The forward error of the rounded solve** (Appendix H.5). Under the hypotheses of
`chol_spec`, let `Ω` solve `G Ω = B` and let `X = bwd (fwd B)` be the computed solution. Every
column satisfies `‖X_c - Ω_c‖ ≤ (2/a)(√d·h(√A + h)(1 + √(d(A + η))) + (dη/a)‖B_c‖)` with
`η = h(2√A + h)`: a fixed polynomial in `d` times `h`, for `‖B_c‖` bounded. -/
theorem solve_forward (hG : Gᴴ = G) (ha : 0 < a)
    (hpos : ∀ v : Fin d → ℂ, a * ∑ i, ‖v i‖ ^ 2 ≤ (∑ i, ∑ k, star (v i) * G i k * v k).re)
    (hA : ∀ i, (G i i).re ≤ A) (hh : 0 ≤ h) (hrq : ∀ z, ‖rq z - z‖ ≤ h)
    (hrs : ∀ x, 0 ≤ x → |rs x - Real.sqrt x| ≤ h)
    (hsmall : (d : ℝ) * (h * (2 * Real.sqrt A + h)) ≤ a / 2) (B Ω : Matrix (Fin d) (Fin k) ℂ)
    (hΩ : G * Ω = B) (c : Fin k) :
    n2 (fun i => bwd rq (fac rq rs G) (fwd rq (fac rq rs G) B) i c - Ω i c) ≤
      2 / a * (Real.sqrt d * (h * (Real.sqrt A + h)) *
          (1 + Real.sqrt (d * (A + h * (2 * Real.sqrt A + h)))) +
        d * (h * (2 * Real.sqrt A + h)) / a * n2 (fun i => B i c)) := by
  obtain ⟨hR1, hR2, hE, hid⟩ := solve_spec hG ha hpos hA hh hrq hrs hsmall B
  set L := fac rq rs G with hLdef
  set Y := fwd rq L B with hYdef
  set X := bwd rq L Y with hXdef
  set η1 := h * (Real.sqrt A + h) with hη1
  set η := h * (2 * Real.sqrt A + h) with hη
  set e : Fin d → ℂ := fun i => X i c - Ω i c with hedef
  set ω : Fin d → ℂ := fun i => Ω i c with hωdef
  set bc : Fin d → ℂ := fun i => B i c with hbdef
  have hη1n : 0 ≤ η1 := mul_nonneg hh (add_nonneg (Real.sqrt_nonneg _) hh)
  have hηn : 0 ≤ η :=
    mul_nonneg hh (add_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hh)
  have hrow : ∀ i, ∑ m, ‖L i m‖ ≤ Real.sqrt (d * (A + η)) := by
    intro i
    have hs : ∑ m, ‖L i m‖ ^ 2 ≤ A + η := by
      have e1 : ((L * Lᴴ) i i).re = ∑ m, ‖L i m‖ ^ 2 := by
        rw [Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      have e2 : ((L * Lᴴ) i i).re = (G i i).re + ((L * Lᴴ - G) i i).re := by
        rw [Matrix.sub_apply, Complex.sub_re]; ring
      have e3 := Complex.re_le_norm ((L * Lᴴ - G) i i)
      rw [← e1, e2]
      linarith [hA i, hE i i]
    calc ∑ m, ‖L i m‖ ≤ Real.sqrt d * n2 (L i) := sum_norm_le_n2 _
      _ ≤ Real.sqrt d * Real.sqrt (A + η) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _)
      _ = Real.sqrt (d * (A + η)) := (Real.sqrt_mul (Nat.cast_nonneg d) _).symm
  have hGX : ∀ i, ‖(G * X - B) i c‖ ≤ η1 + η1 * Real.sqrt (d * (A + η)) +
      η * (Real.sqrt d * n2 ω + Real.sqrt d * n2 e) := by
    intro i
    rw [hid, Matrix.sub_apply, Matrix.add_apply]
    have t1 := hR1 i c
    have t2 : ‖(L * (Lᴴ * X - Y)) i c‖ ≤ η1 * Real.sqrt (d * (A + η)) := by
      rw [Matrix.mul_apply]
      calc ‖∑ m, L i m * (Lᴴ * X - Y) m c‖ ≤ ∑ m, ‖L i m‖ * η1 := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hR2 m c) (norm_nonneg _)
        _ = η1 * ∑ m, ‖L i m‖ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
        _ ≤ η1 * Real.sqrt (d * (A + η)) := mul_le_mul_of_nonneg_left (hrow i) hη1n
    have t3 : ‖((L * Lᴴ - G) * X) i c‖ ≤ η * (Real.sqrt d * n2 ω + Real.sqrt d * n2 e) := by
      rw [Matrix.mul_apply]
      calc ‖∑ m, (L * Lᴴ - G) i m * X m c‖ ≤ ∑ m, η * ‖X m c‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hE i m) (norm_nonneg _)
        _ = η * ∑ m, ‖X m c‖ := by rw [Finset.mul_sum]
        _ ≤ η * (∑ m, ‖ω m‖ + ∑ m, ‖e m‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hηn
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun m _ => ?_
            have hX : X m c = ω m + e m := by simp only [hωdef, hedef]; ring
            rw [hX]; exact norm_add_le _ _
        _ ≤ η * (Real.sqrt d * n2 ω + Real.sqrt d * n2 e) :=
            mul_le_mul_of_nonneg_left (add_le_add (sum_norm_le_n2 _) (sum_norm_le_n2 _)) hηn
    calc ‖(L * Y - B) i c + (L * (Lᴴ * X - Y)) i c - ((L * Lᴴ - G) * X) i c‖
        ≤ ‖(L * Y - B) i c‖ + ‖(L * (Lᴴ * X - Y)) i c‖ + ‖((L * Lᴴ - G) * X) i c‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add t1 t2) t3
  have hGe : G *ᵥ e = fun i => (G * X - B) i c := by
    ext i
    rw [← hΩ]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply, hedef, mul_sub,
      Finset.sum_sub_distrib]
  have hGω : G *ᵥ ω = bc := by
    ext i
    simp only [hbdef]
    rw [← hΩ]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, hωdef]
  have hlowe := lower_n2 hpos e
  have hlowω := lower_n2 hpos ω
  rw [hGe] at hlowe
  rw [hGω] at hlowω
  have hsd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  set S := Real.sqrt (d * (A + η)) with hS
  have hn2GX : n2 (fun i => (G * X - B) i c) ≤ Real.sqrt d *
      (η1 + η1 * S + η * (Real.sqrt d * n2 ω + Real.sqrt d * n2 e)) :=
    n2_le_of_le (add_nonneg (add_nonneg hη1n (mul_nonneg hη1n (Real.sqrt_nonneg _)))
      (mul_nonneg hηn (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (n2_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (n2_nonneg _))))) hGX
  have hw : n2 ω ≤ n2 bc / a := by
    rw [le_div_iff₀ ha]; linarith [hlowω]
  have hdηn : 0 ≤ (d : ℝ) * η := mul_nonneg (Nat.cast_nonneg d) hηn
  have h1 : a * n2 e ≤ Real.sqrt d * η1 * (1 + S) + d * η * n2 ω + d * η * n2 e := by
    calc a * n2 e ≤ _ := hlowe.trans hn2GX
      _ = _ := by linear_combination (η * n2 ω + η * n2 e) * hsd
  have h2 : a / 2 * n2 e ≤ Real.sqrt d * η1 * (1 + S) + d * η * n2 ω := by
    linarith [mul_le_mul_of_nonneg_right hsmall (n2_nonneg e)]
  have h3 : (d : ℝ) * η * n2 ω ≤ d * η / a * n2 bc := by
    calc (d : ℝ) * η * n2 ω ≤ d * η * (n2 bc / a) := mul_le_mul_of_nonneg_left hw hdηn
      _ = d * η / a * n2 bc := by ring
  have key : a / 2 * n2 e ≤ Real.sqrt d * η1 * (1 + S) + d * η / a * n2 bc := by linarith
  calc n2 e = 2 / a * (a / 2 * n2 e) := by field_simp
    _ ≤ 2 / a * (Real.sqrt d * η1 * (1 + S) + d * η / a * n2 bc) :=
        mul_le_mul_of_nonneg_left key (div_nonneg zero_le_two ha.le)

end Forward

section NormalEq

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem quad_eq_dot (G : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    ∑ i, ∑ k, star (v i) * G i k * v k = star v ⬝ᵥ (G *ᵥ v) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, mul_assoc]

/-- The hypotheses of `chol_spec` for the feedback normal equations: `G = (I - M)†(I - M)` with
`‖M‖ ≤ 5/8` is Hermitian, `(3/8)²‖v‖² ≤ v†Gv`, and its diagonal is at most `(13/8)²`
(`Refined.Numerics.normalEq_bounds`). -/
theorem normalEq_hyps {M : Matrix (Fin d) (Fin d) ℂ} (hM : ‖M‖ ≤ 5 / 8) :
    ((1 - M)ᴴ * (1 - M))ᴴ = (1 - M)ᴴ * (1 - M) ∧
    (∀ v : Fin d → ℂ, (3 / 8 : ℝ) ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤
      (∑ i, ∑ k, star (v i) * ((1 - M)ᴴ * (1 - M) : Matrix (Fin d) (Fin d) ℂ) i k * v k).re) ∧
    ∀ i, (((1 - M)ᴴ * (1 - M) : Matrix (Fin d) (Fin d) ℂ) i i).re ≤ (13 / 8 : ℝ) ^ 2 := by
  set G := (1 - M)ᴴ * (1 - M) with hGdef
  obtain ⟨hlo, hhi⟩ := Numerics.normalEq_bounds hM
  refine ⟨?_, fun v => ?_, fun i => ?_⟩
  · rw [hGdef, conjTranspose_mul, conjTranspose_conjTranspose]
  · have h1 := (Matrix.le_iff.1 hlo).dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.le_def] at h1
    have e : star v ⬝ᵥ ((((3 / 8 : ℝ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v) =
        (((3 / 8 : ℝ) ^ 2 * ∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
      simp only [dotProduct, Pi.star_apply]
      rw [Complex.real_smul]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [e, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h1
    rw [quad_eq_dot]
    linarith [h1.1]
  · have h1 := (Matrix.le_iff.1 hhi).diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Complex.le_def] at h1
    simp only [Complex.zero_re, Complex.sub_re, Complex.real_smul, Complex.ofReal_re,
      mul_one] at h1
    linarith [h1.1]

theorem sqrt_thirteen_eighths_sq : Real.sqrt ((13 / 8 : ℝ) ^ 2) = 13 / 8 :=
  Real.sqrt_sq (by norm_num)

/-- **The rounded Cholesky factorisation of the feedback normal equations.** For
`G = (I - M)†(I - M)` with `‖M‖ ≤ 5/8` (`M = D'Z̃`, Appendix H.5), the hypotheses of `chol_spec` hold
with `a = (3/8)²` and `A = (13/8)²` (`Refined.Numerics.normalEq_bounds`): if the roundings are
within `h` and `d·h(13/4 + h) ≤ 9/128`, every pivot is at least `3/(8√2) - h > 0` and every entry
of `L L† - G` has modulus at most `h(13/4 + h)`. -/
theorem chol_normalEq {M : Matrix (Fin d) (Fin d) ℂ} (hM : ‖M‖ ≤ 5 / 8) {rq : ℂ → ℂ}
    {rs : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (hrq : ∀ z, ‖rq z - z‖ ≤ h)
    (hrs : ∀ x, 0 ≤ x → |rs x - Real.sqrt x| ≤ h)
    (hsmall : (d : ℝ) * (h * (2 * (13 / 8) + h)) ≤ (3 / 8) ^ 2 / 2) :
    (∀ j : Fin d, Real.sqrt ((3 / 8) ^ 2 / 2) - h ≤
        rs (xs ((1 - M)ᴴ * (1 - M)) (fac rq rs ((1 - M)ᴴ * (1 - M))) j) ∧
      0 < rs (xs ((1 - M)ᴴ * (1 - M)) (fac rq rs ((1 - M)ᴴ * (1 - M))) j)) ∧
    ∀ i k : Fin d, ‖(fac rq rs ((1 - M)ᴴ * (1 - M)) * (fac rq rs ((1 - M)ᴴ * (1 - M)))ᴴ -
      (1 - M)ᴴ * (1 - M) : Matrix (Fin d) (Fin d) ℂ) i k‖ ≤ h * (2 * (13 / 8) + h) := by
  obtain ⟨hG, hpos, hA⟩ := normalEq_hyps hM
  have hsmall' : (d : ℝ) * (h * (2 * Real.sqrt ((13 / 8 : ℝ) ^ 2) + h)) ≤ (3 / 8 : ℝ) ^ 2 / 2 := by
    rw [sqrt_thirteen_eighths_sq]; exact hsmall
  obtain ⟨hpiv, hres⟩ := chol_spec hG (by norm_num) hpos hA hh hrq hrs hsmall'
  refine ⟨fun j => ⟨(hpiv j).2.2.1, (hpiv j).2.2.2.2⟩, fun i k => ?_⟩
  have := hres i k
  rwa [sqrt_thirteen_eighths_sq] at this

/-- **The rounded feedback solve** (Appendix H.5). For `G = (I - M)†(I - M)` with `‖M‖ ≤ 5/8`, roundings
within `h` and `d·h(13/4 + h) ≤ 9/128`, the Cholesky factor, the forward and the back
substitution solve `G Ω = B` for all columns of `B` together, and every column of the computed
`X` satisfies `‖X_c - Ω_c‖ ≤ (2/(3/8)²)(√d·h(13/8 + h)(1 + √(d((13/8)² + η))) + (dη/(3/8)²)‖B_c‖)`
with `η = h(13/4 + h)`. -/
theorem chol_normalEq_solve {M : Matrix (Fin d) (Fin d) ℂ} (hM : ‖M‖ ≤ 5 / 8) {k : ℕ}
    {rq : ℂ → ℂ} {rs : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (hrq : ∀ z, ‖rq z - z‖ ≤ h)
    (hrs : ∀ x, 0 ≤ x → |rs x - Real.sqrt x| ≤ h)
    (hsmall : (d : ℝ) * (h * (2 * (13 / 8) + h)) ≤ (3 / 8) ^ 2 / 2)
    (B Ω : Matrix (Fin d) (Fin k) ℂ) (hΩ : (1 - M)ᴴ * (1 - M) * Ω = B) (c : Fin k) :
    n2 (fun i => bwd rq (fac rq rs ((1 - M)ᴴ * (1 - M)))
        (fwd rq (fac rq rs ((1 - M)ᴴ * (1 - M))) B) i c - Ω i c) ≤
      2 / (3 / 8) ^ 2 * (Real.sqrt d * (h * (13 / 8 + h)) *
          (1 + Real.sqrt (d * ((13 / 8) ^ 2 + h * (2 * (13 / 8) + h)))) +
        d * (h * (2 * (13 / 8) + h)) / (3 / 8) ^ 2 * n2 (fun i => B i c)) := by
  obtain ⟨hG, hpos, hA⟩ := normalEq_hyps hM
  have hsmall' : (d : ℝ) * (h * (2 * Real.sqrt ((13 / 8 : ℝ) ^ 2) + h)) ≤ (3 / 8 : ℝ) ^ 2 / 2 := by
    rw [sqrt_thirteen_eighths_sq]; exact hsmall
  have := solve_forward hG (by norm_num) hpos hA hh hrq hrs hsmall' B Ω hΩ c
  rwa [sqrt_thirteen_eighths_sq] at this

end NormalEq

end Chol

end Refined

end LinearQuerySynthesis
