/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.Cholesky

/-!
# Bounds on the entries of the rounded Cholesky solve

Under the hypotheses of `chol_spec`, with `η = h(2√A + h)` and `η₁ = h(√A + h)`:

* `row_sq_le`: every row of the factor has `∑_m |L_im|² ≤ A + η`; `entry_le`: `|L_im| ≤ √(A + η)`;
* `G_entry_le`: `|G_ij| ≤ A + 2η`;
* `solve_bound`: if `|B_ic| ≤ β`, every column of the computed solution has
  `‖X_c‖ ≤ (2/a)√d(β + η₁(1 + √(d(A + η))))`;
* `fwd_entry_le`: `|Y_ic| ≤ η₁ + √(d(A + η))‖X_c‖` for the forward substitution.

These bound the integers of the fixed-point circuit.
-/

open scoped Matrix ComplexConjugate

namespace LinearQuerySynthesis

namespace Refined

namespace Chol

open Matrix

variable {d k : ℕ} {rq : ℂ → ℂ} {rs : ℝ → ℝ} {G : Matrix (Fin d) (Fin d) ℂ} {a A h : ℝ}

section Bounds

variable (hG : Gᴴ = G) (ha : 0 < a)
  (hpos : ∀ v : Fin d → ℂ, a * ∑ i, ‖v i‖ ^ 2 ≤ (∑ i, ∑ k, star (v i) * G i k * v k).re)
  (hA : ∀ i, (G i i).re ≤ A) (hh : 0 ≤ h) (hrq : ∀ z, ‖rq z - z‖ ≤ h)
  (hrs : ∀ x, 0 ≤ x → |rs x - Real.sqrt x| ≤ h)
  (hsmall : (d : ℝ) * (h * (2 * Real.sqrt A + h)) ≤ a / 2)
include hG ha hpos hA hh hrq hrs hsmall

theorem row_sq_le (i : Fin d) :
    ∑ m, ‖fac rq rs G i m‖ ^ 2 ≤ A + h * (2 * Real.sqrt A + h) := by
  obtain ⟨-, hE⟩ := chol_spec hG ha hpos hA hh hrq hrs hsmall
  set L := fac rq rs G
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

theorem entry_le (i m : Fin d) :
    ‖fac rq rs G i m‖ ≤ Real.sqrt (A + h * (2 * Real.sqrt A + h)) := by
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (row_sq_le hG ha hpos hA hh hrq hrs hsmall i)
  exact Finset.single_le_sum (f := fun m => ‖fac rq rs G i m‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ m)

theorem G_entry_le (i j : Fin d) :
    ‖G i j‖ ≤ A + 2 * (h * (2 * Real.sqrt A + h)) := by
  obtain ⟨-, hE⟩ := chol_spec hG ha hpos hA hh hrq hrs hsmall
  set L := fac rq rs G
  set η := h * (2 * Real.sqrt A + h)
  have hη : 0 ≤ η := mul_nonneg hh (by positivity)
  have hri := row_sq_le hG ha hpos hA hh hrq hrs hsmall i
  have hrj := row_sq_le hG ha hpos hA hh hrq hrs hsmall j
  have hLL : ‖(L * Lᴴ) i j‖ ≤ A + η := by
    rw [Matrix.mul_apply]
    calc ‖∑ m, L i m * Lᴴ m j‖ ≤ ∑ m, ‖L i m‖ * ‖L j m‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          rw [norm_mul, conjTranspose_apply, norm_star]
      _ ≤ Real.sqrt (∑ m, ‖L i m‖ ^ 2) * Real.sqrt (∑ m, ‖L j m‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ Real.sqrt (A + η) * Real.sqrt (A + η) :=
          mul_le_mul (Real.sqrt_le_sqrt hri) (Real.sqrt_le_sqrt hrj) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = A + η := Real.mul_self_sqrt (le_trans (by positivity) hri)
  have : G i j = (L * Lᴴ) i j - (L * Lᴴ - G) i j := by rw [Matrix.sub_apply]; ring
  rw [this]
  calc ‖(L * Lᴴ) i j - (L * Lᴴ - G) i j‖ ≤ ‖(L * Lᴴ) i j‖ + ‖(L * Lᴴ - G) i j‖ := norm_sub_le _ _
    _ ≤ (A + η) + η := add_le_add hLL (hE i j)
    _ = A + 2 * η := by ring

/-- **A bound on the computed solution.** -/
theorem solve_bound {β : ℝ} (B : Matrix (Fin d) (Fin k) ℂ) (hB : ∀ i c, ‖B i c‖ ≤ β) (c : Fin k) :
    n2 (fun i => bwd rq (fac rq rs G) (fwd rq (fac rq rs G) B) i c) ≤
      2 / a * (Real.sqrt d * (β + h * (Real.sqrt A + h) *
        (1 + Real.sqrt (d * (A + h * (2 * Real.sqrt A + h)))))) := by
  obtain ⟨hR1, hR2, hE, hid⟩ := solve_spec hG ha hpos hA hh hrq hrs hsmall B
  set L := fac rq rs G with hLdef
  set Y := fwd rq L B with hYdef
  set X := bwd rq L Y with hXdef
  set η1 := h * (Real.sqrt A + h) with hη1
  set η := h * (2 * Real.sqrt A + h) with hη
  set x : Fin d → ℂ := fun i => X i c with hxdef
  have hη1n : 0 ≤ η1 := mul_nonneg hh (add_nonneg (Real.sqrt_nonneg _) hh)
  have hηn : 0 ≤ η :=
    mul_nonneg hh (add_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hh)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : n2 x = 0 := by simp [n2]
    rw [this]; simp
  have hβ : 0 ≤ β := le_trans (norm_nonneg _) (hB ⟨0, hd⟩ c)
  have hrow : ∀ i, ∑ m, ‖L i m‖ ≤ Real.sqrt (d * (A + η)) := by
    intro i
    have hs := row_sq_le hG ha hpos hA hh hrq hrs hsmall i
    calc ∑ m, ‖L i m‖ ≤ Real.sqrt d * n2 (L i) := sum_norm_le_n2 _
      _ ≤ Real.sqrt d * Real.sqrt (A + η) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _)
      _ = Real.sqrt (d * (A + η)) := (Real.sqrt_mul (Nat.cast_nonneg d) _).symm
  set S := Real.sqrt (d * (A + η)) with hS
  have hGX : ∀ i, ‖(G * X) i c‖ ≤ β + η1 + η1 * S + η * (Real.sqrt d * n2 x) := by
    intro i
    have e := congrArg (fun M => M i c) hid
    simp only [Matrix.sub_apply, Matrix.add_apply] at e
    have e' : (G * X) i c = B i c + ((L * Y) i c - B i c) + (L * (Lᴴ * X - Y)) i c -
        ((L * Lᴴ - G) * X) i c := by linear_combination e
    have t1 : ‖(L * Y) i c - B i c‖ ≤ η1 := by
      have := hR1 i c; rwa [Matrix.sub_apply] at this
    have t2 : ‖(L * (Lᴴ * X - Y)) i c‖ ≤ η1 * S := by
      rw [Matrix.mul_apply]
      calc ‖∑ m, L i m * (Lᴴ * X - Y) m c‖ ≤ ∑ m, ‖L i m‖ * η1 := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hR2 m c) (norm_nonneg _)
        _ = η1 * ∑ m, ‖L i m‖ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
        _ ≤ η1 * S := mul_le_mul_of_nonneg_left (hrow i) hη1n
    have t3 : ‖((L * Lᴴ - G) * X) i c‖ ≤ η * (Real.sqrt d * n2 x) := by
      rw [Matrix.mul_apply]
      calc ‖∑ m, (L * Lᴴ - G) i m * X m c‖ ≤ ∑ m, η * ‖X m c‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hE i m) (norm_nonneg _)
        _ = η * ∑ m, ‖x m‖ := by rw [Finset.mul_sum]
        _ ≤ η * (Real.sqrt d * n2 x) := mul_le_mul_of_nonneg_left (sum_norm_le_n2 _) hηn
    rw [e']
    calc ‖B i c + ((L * Y) i c - B i c) + (L * (Lᴴ * X - Y)) i c - ((L * Lᴴ - G) * X) i c‖
        ≤ ‖B i c‖ + ‖(L * Y) i c - B i c‖ + ‖(L * (Lᴴ * X - Y)) i c‖ +
          ‖((L * Lᴴ - G) * X) i c‖ :=
          (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ β + η1 + η1 * S + η * (Real.sqrt d * n2 x) :=
          add_le_add (add_le_add (add_le_add (hB i c) t1) t2) t3
  have hGx : G *ᵥ x = fun i => (G * X) i c := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, hxdef]
  have hlow := lower_n2 hpos x
  rw [hGx] at hlow
  have hn2 : n2 (fun i => (G * X) i c) ≤
      Real.sqrt d * (β + η1 + η1 * S + η * (Real.sqrt d * n2 x)) :=
    n2_le_of_le (by have := n2_nonneg x; positivity) hGX
  have hsd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  have h1 : a * n2 x ≤ Real.sqrt d * (β + η1 * (1 + S)) + d * η * n2 x := by
    calc a * n2 x ≤ _ := hlow.trans hn2
      _ = _ := by linear_combination (η * n2 x) * hsd
  have h2 : a / 2 * n2 x ≤ Real.sqrt d * (β + η1 * (1 + S)) := by
    linarith [mul_le_mul_of_nonneg_right hsmall (n2_nonneg x)]
  calc n2 x = 2 / a * (a / 2 * n2 x) := by field_simp
    _ ≤ 2 / a * (Real.sqrt d * (β + η1 * (1 + S))) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_two ha.le)

/-- **A bound on the forward substitution** through the back substitution. -/
theorem fwd_entry_le (B : Matrix (Fin d) (Fin k) ℂ) (i : Fin d) (c : Fin k) :
    ‖fwd rq (fac rq rs G) B i c‖ ≤ h * (Real.sqrt A + h) +
      Real.sqrt (d * (A + h * (2 * Real.sqrt A + h))) *
        n2 (fun m => bwd rq (fac rq rs G) (fwd rq (fac rq rs G) B) m c) := by
  obtain ⟨-, hR2, -, -⟩ := solve_spec hG ha hpos hA hh hrq hrs hsmall B
  set L := fac rq rs G with hLdef
  set Y := fwd rq L B with hYdef
  set X := bwd rq L Y with hXdef
  set η := h * (2 * Real.sqrt A + h) with hη
  have hcol : ∑ m, ‖L m i‖ ^ 2 ≤ d * (A + η) := by
    calc ∑ m, ‖L m i‖ ^ 2 ≤ ∑ m, ∑ j, ‖L m j‖ ^ 2 := Finset.sum_le_sum fun m _ =>
          Finset.single_le_sum (f := fun j => ‖L m j‖ ^ 2) (fun _ _ => by positivity)
            (Finset.mem_univ i)
      _ ≤ ∑ _m : Fin d, (A + η) := Finset.sum_le_sum fun m _ =>
          row_sq_le hG ha hpos hA hh hrq hrs hsmall m
      _ = d * (A + η) := by simp; ring
  have hLX : ‖(Lᴴ * X) i c‖ ≤ Real.sqrt (d * (A + η)) * n2 (fun m => X m c) := by
    rw [Matrix.mul_apply]
    calc ‖∑ m, Lᴴ i m * X m c‖ ≤ ∑ m, ‖L m i‖ * ‖X m c‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          rw [norm_mul, conjTranspose_apply, norm_star]
      _ ≤ Real.sqrt (∑ m, ‖L m i‖ ^ 2) * Real.sqrt (∑ m, ‖X m c‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ Real.sqrt (d * (A + η)) * n2 (fun m => X m c) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcol) (Real.sqrt_nonneg _)
  have e : Y i c = (Lᴴ * X) i c - (Lᴴ * X - Y) i c := by rw [Matrix.sub_apply]; ring
  rw [e]
  calc ‖(Lᴴ * X) i c - (Lᴴ * X - Y) i c‖ ≤ ‖(Lᴴ * X) i c‖ + ‖(Lᴴ * X - Y) i c‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (d * (A + η)) * n2 (fun m => X m c) + h * (Real.sqrt A + h) :=
        add_le_add hLX (hR2 i c)
    _ = _ := by ring

end Bounds

end Chol

end Refined

end LinearQuerySynthesis
