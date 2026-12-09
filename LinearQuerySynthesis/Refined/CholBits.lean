/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.CholBool
import LinearQuerySynthesis.Refined.CholBound

/-!
# The fixed-point Cholesky solve: word ranges from the conditioning

* `dyAbs_le`, `dyProd_le`, `dyCross_le`: integer parts at scale `2^f` are bounded by `2^f` times the
  modulus, and their products by `4^f` times the product of the moduli.
* `Kb d f a A β`: the explicit constant of the word condition `4^f Kb < 2^{W-1}`.
* **`ranges_of_cond`**: under the hypotheses of `chol_spec` for the roundings `rqF f`, `rsF f`
  (`h = 2·2^{-f}`), right-hand sides bounded by `β`, `W ≥ 3` and `4^f Kb < 2^{W-1}`, the word ranges
  hold, the integer pivots are positive and the pivot arguments nonnegative.
* **`chol_bits`**: the standalone theorem: the circuit of `chol_circuit`, with at most
  `2 + 32W²(4d + 5)(d(2 + 10d) + 20dk)` gates, holds the integer parts of the factor and of both
  solutions of the rounded Cholesky solve, whose pivots, residuals and forward error are those of
  `chol_spec` and `solve_forward` with `h = 2·2^{-f}`.
-/

open scoped Matrix ComplexConjugate

namespace LinearQuerySynthesis

namespace Refined

namespace CholC

open SLC XC Chol

/-! ### Integer parts and moduli -/

theorem IsDy.dre_eq {f : ℕ} {z : ℂ} (h : IsDy f z) : (dre f z : ℝ) = 2 ^ f * z.re := by
  rw [dre, ← h.1]

theorem IsDy.dim_eq {f : ℕ} {z : ℂ} (h : IsDy f z) : (dim f z : ℝ) = 2 ^ f * z.im := by
  rw [dim, ← h.2]

theorem dyAbs_le {f : ℕ} {z : ℂ} (h : IsDy f z) :
    ((|dre f z| : ℤ) : ℝ) ≤ 2 ^ f * ‖z‖ ∧ ((|dim f z| : ℤ) : ℝ) ≤ 2 ^ f * ‖z‖ := by
  push_cast
  rw [h.dre_eq, h.dim_eq, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ f)]
  exact ⟨mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (by positivity),
    mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (by positivity)⟩

theorem two_dim_cs (x y z t : ℝ) :
    x * z + y * t ≤ Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (z ^ 2 + t ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (x * t - y * z)]

theorem norm_eq_sqrt_re_im (z : ℂ) : ‖z‖ = Real.sqrt (|z.re| ^ 2 + |z.im| ^ 2) := by
  rw [sq_abs, sq_abs, Complex.norm_eq_sqrt_sq_add_sq]

theorem dyProd_le {f : ℕ} {u w : ℂ} (hu : IsDy f u) (hw : IsDy f w) :
    ((|dre f u * dre f w| + |dim f u * dim f w| : ℤ) : ℝ) ≤ 4 ^ f * (‖u‖ * ‖w‖) := by
  have h4 : (4 : ℝ) ^ f = 2 ^ f * 2 ^ f := by rw [← mul_pow]; norm_num
  push_cast
  rw [hu.dre_eq, hu.dim_eq, hw.dre_eq, hw.dim_eq, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ f), norm_eq_sqrt_re_im u,
    norm_eq_sqrt_re_im w, h4]
  have := two_dim_cs |u.re| |u.im| |w.re| |w.im|
  have hp : (0 : ℝ) ≤ 2 ^ f * 2 ^ f := by positivity
  nlinarith

theorem dyCross_le {f : ℕ} {u w : ℂ} (hu : IsDy f u) (hw : IsDy f w) :
    ((|dre f u * dim f w| + |dim f u * dre f w| : ℤ) : ℝ) ≤ 4 ^ f * (‖u‖ * ‖w‖) := by
  have h4 : (4 : ℝ) ^ f = 2 ^ f * 2 ^ f := by rw [← mul_pow]; norm_num
  push_cast
  rw [hu.dre_eq, hu.dim_eq, hw.dre_eq, hw.dim_eq, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ f), norm_eq_sqrt_re_im u,
    norm_eq_sqrt_re_im w, h4]
  have := two_dim_cs |u.re| |u.im| |w.im| |w.re|
  have hp : (0 : ℝ) ≤ 2 ^ f * 2 ^ f := by positivity
  rw [add_comm (|w.im| ^ 2)] at this
  nlinarith

theorem ofNum_re {m n : Type*} {f : ℕ} {re im : m → n → ℤ} (i : m) (j : n) :
    (re i j : ℝ) = 4 ^ f * (ofNum f re im i j).re := by
  simp only [ofNum]; field_simp

theorem ofNum_im {m n : Type*} {f : ℕ} {re im : m → n → ℤ} (i : m) (j : n) :
    (im i j : ℝ) = 4 ^ f * (ofNum f re im i j).im := by
  simp only [ofNum]; field_simp

theorem ofNum_abs_le {m n : Type*} {f : ℕ} {re im : m → n → ℤ} (i : m) (j : n) :
    ((|re i j| : ℤ) : ℝ) ≤ 4 ^ f * ‖ofNum f re im i j‖ ∧
      ((|im i j| : ℤ) : ℝ) ≤ 4 ^ f * ‖ofNum f re im i j‖ := by
  push_cast
  rw [ofNum_re i j, ofNum_im i j, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ f)]
  exact ⟨mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity),
    mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)⟩

/-! ### The constant of the word condition -/

/-- The rounding error `2·2^{-f}`. -/
noncomputable def hF (f : ℕ) : ℝ := 2 / 2 ^ f
/-- `η = h(2√A + h)`. -/
noncomputable def etaF (f : ℕ) (A : ℝ) : ℝ := hF f * (2 * Real.sqrt A + hF f)
/-- `η₁ = h(√A + h)`. -/
noncomputable def eta1F (f : ℕ) (A : ℝ) : ℝ := hF f * (Real.sqrt A + hF f)
/-- The bound `√(A + η)` on the entries of the factor. -/
noncomputable def ellF (f : ℕ) (A : ℝ) : ℝ := Real.sqrt (A + etaF f A)
/-- The bound on the columns of the solution. -/
noncomputable def xiF (d f : ℕ) (a A β : ℝ) : ℝ :=
  2 / a * (Real.sqrt d * (β + eta1F f A * (1 + Real.sqrt (d * (A + etaF f A)))))
/-- The bound on the entries of the forward substitution. -/
noncomputable def upsF (d f : ℕ) (a A β : ℝ) : ℝ :=
  eta1F f A + Real.sqrt (d * (A + etaF f A)) * xiF d f a A β

/-- **The constant of the word condition** `4^f Kb < 2^{W-1}`. -/
noncomputable def Kb (d f : ℕ) (a A β : ℝ) : ℝ :=
  A + 2 * etaF f A + d * (A + etaF f A) + β + d * ellF f A * upsF d f a A β + upsF d f a A β +
    d * ellF f A * xiF d f a A β + ellF f A + xiF d f a A β + 1

/-! ### The conditioning hypotheses -/

/-- **The conditioning of the solve**: the hypotheses of `chol_spec` for the matrix of integer
numerators `G` and the rounding error `h = 2·2^{-f}`, with right-hand sides bounded by `β`. -/
structure Cond (d k f : ℕ) (gr gi br bi : ℕ → ℕ → ℤ) (a A β : ℝ) : Prop where
  hG : (ofNum f (gF d gr) (gF d gi))ᴴ = ofNum f (gF d gr) (gF d gi)
  ha : 0 < a
  hpos : ∀ v : Fin d → ℂ, a * ∑ i, ‖v i‖ ^ 2 ≤
    (∑ i, ∑ j, star (v i) * ofNum f (gF d gr) (gF d gi) i j * v j).re
  hA : ∀ i, (ofNum f (gF d gr) (gF d gi) i i).re ≤ A
  hA0 : 0 ≤ A
  hβ : 0 ≤ β
  hB : ∀ i c, ‖ofNum f (bF d k br) (bF d k bi) i c‖ ≤ β
  hsmall : (d : ℝ) * etaF f A ≤ a / 2

section Cond

variable {d k f W : ℕ} {gr gi br bi : ℕ → ℕ → ℤ} {a A β : ℝ}

theorem hF_nonneg (f : ℕ) : 0 ≤ hF f := by unfold hF; positivity

theorem hrqF (f : ℕ) : ∀ z, ‖rqF f z - z‖ ≤ hF f := fun z => rqF_err f z

theorem hrsF (f : ℕ) : ∀ x, 0 ≤ x → |rsF f x - Real.sqrt x| ≤ hF f := fun x hx => rsF_err f x hx

theorem etaF_nonneg (f : ℕ) (A : ℝ) : 0 ≤ etaF f A := by
  unfold etaF; have := hF_nonneg f; positivity

theorem eta1F_nonneg (f : ℕ) (A : ℝ) : 0 ≤ eta1F f A := by
  unfold eta1F; have := hF_nonneg f; positivity

theorem ellF_nonneg (f : ℕ) (A : ℝ) : 0 ≤ ellF f A := Real.sqrt_nonneg _

theorem xiF_nonneg (C : Cond d k f gr gi br bi a A β) : 0 ≤ xiF d f a A β := by
  unfold xiF
  have := C.ha; have := C.hβ; have := eta1F_nonneg f A
  positivity

theorem upsF_nonneg (C : Cond d k f gr gi br bi a A β) : 0 ≤ upsF d f a A β := by
  unfold upsF; have := xiF_nonneg C; have := eta1F_nonneg f A; positivity

theorem ellF_sq (f : ℕ) {A : ℝ} (hA0 : 0 ≤ A) : ellF f A * ellF f A = A + etaF f A :=
  Real.mul_self_sqrt (by have := etaF_nonneg f A; linarith)

/-- Every piece of the constant is below it. -/
theorem Kb_pieces (C : Cond d k f gr gi br bi a A β) :
    A + 2 * etaF f A + d * (A + etaF f A) ≤ Kb d f a A β ∧
      β + d * (ellF f A * upsF d f a A β) ≤ Kb d f a A β ∧
      upsF d f a A β + d * (ellF f A * xiF d f a A β) ≤ Kb d f a A β ∧
      ellF f A ≤ Kb d f a A β ∧ upsF d f a A β ≤ Kb d f a A β ∧ xiF d f a A β ≤ Kb d f a A β ∧
      1 ≤ Kb d f a A β := by
  have h1 := etaF_nonneg f A; have h2 := ellF_nonneg f A; have h3 := xiF_nonneg C
  have h4 := upsF_nonneg C; have h5 := C.hβ; have h6 := C.hA0
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have p1 : 0 ≤ (d : ℝ) * (A + etaF f A) := by positivity
  have p2 : 0 ≤ (d : ℝ) * ellF f A * upsF d f a A β := by positivity
  have p3 : 0 ≤ (d : ℝ) * ellF f A * xiF d f a A β := by positivity
  unfold Kb
  refine ⟨by linarith, by nlinarith, by nlinarith, by linarith, by linarith, by linarith,
    by linarith⟩

theorem two_pow_le_four_pow (f : ℕ) : (2 : ℝ) ^ f ≤ 4 ^ f :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) f

/-- A dot-product sum below the word size. -/
theorem field_bound {g : ℤ} {t : ℕ → ℤ} {n : ℕ} {G0 c0 : ℝ} (hg : ((|g| : ℤ) : ℝ) ≤ 4 ^ f * G0)
    (ht : ∀ m ∈ Finset.range n, (t m : ℝ) ≤ 4 ^ f * c0) (hn : n ≤ d) (hc0 : 0 ≤ c0)
    (hK : G0 + d * c0 ≤ Kb d f a A β) (hWK : (4 : ℝ) ^ f * Kb d f a A β < 2 ^ (W - 1)) :
    |g| + ∑ m ∈ Finset.range n, t m < 2 ^ (W - 1) := by
  have hs : (∑ m ∈ Finset.range n, (t m : ℝ)) ≤ n * (4 ^ f * c0) := by
    have := Finset.sum_le_card_nsmul (Finset.range n) (fun m => (t m : ℝ)) (4 ^ f * c0) ht
    simpa using this
  have h4 : (0 : ℝ) ≤ 4 ^ f := by positivity
  have hnd : (n : ℝ) ≤ d := by exact_mod_cast hn
  have key : ((|g| + ∑ m ∈ Finset.range n, t m : ℤ) : ℝ) < 2 ^ (W - 1) := by
    push_cast
    calc ((|g| : ℝ)) + ∑ m ∈ Finset.range n, (t m : ℝ) ≤ 4 ^ f * G0 + n * (4 ^ f * c0) := by
          push_cast at hg; linarith
      _ ≤ 4 ^ f * (G0 + d * c0) := by
          nlinarith [mul_le_mul_of_nonneg_right hnd (mul_nonneg h4 hc0)]
      _ ≤ 4 ^ f * Kb d f a A β := mul_le_mul_of_nonneg_left hK h4
      _ < 2 ^ (W - 1) := hWK
  exact_mod_cast key

end Cond

/-! ### The ranges from the conditioning -/

theorem norm_le_n2 {d : ℕ} (v : Fin d → ℂ) (i : Fin d) : ‖v i‖ ≤ n2 v := by
  rw [n2]
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ i)

section Main

variable {d k f W : ℕ} {gr gi br bi : ℕ → ℕ → ℤ} {a A β : ℝ}

/-- **The word ranges hold under the conditioning hypotheses**, and the integer pivots are positive
and the pivot arguments nonnegative. -/
theorem ranges_of_cond (C : Cond d k f gr gi br bi a A β) (hW : 3 ≤ W)
    (hWK : (4 : ℝ) ^ f * Kb d f a A β < 2 ^ (W - 1)) :
    Ranges d k f W gr gi br bi ∧ (∀ j < d, 1 ≤ pv d f gr gi j) ∧
      (∀ j < d, 0 ≤ xNv d f gr gi j) := by
  have hsm : (d : ℝ) * (hF f * (2 * Real.sqrt A + hF f)) ≤ a / 2 := C.hsmall
  have hchol := chol_spec C.hG C.ha C.hpos C.hA (hF_nonneg f) (hrqF f) (hrsF f) hsm
  have hL : ∀ i m : Fin d, ‖LF f (gF d gr) (gF d gi) i m‖ ≤ ellF f A := fun i m =>
    entry_le C.hG C.ha C.hpos C.hA (hF_nonneg f) (hrqF f) (hrsF f) hsm i m
  have hGe : ∀ i j : Fin d, ‖ofNum f (gF d gr) (gF d gi) i j‖ ≤ A + 2 * etaF f A := fun i j =>
    G_entry_le C.hG C.ha C.hpos C.hA (hF_nonneg f) (hrqF f) (hrsF f) hsm i j
  have hXc : ∀ c : Fin k,
      n2 (fun i => XF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) i c) ≤ xiF d f a A β :=
    fun c => solve_bound C.hG C.ha C.hpos C.hA (hF_nonneg f) (hrqF f) (hrsF f) hsm _ C.hB c
  have hX : ∀ (i : Fin d) (c : Fin k),
      ‖XF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) i c‖ ≤ xiF d f a A β :=
    fun i c => (norm_le_n2 _ i).trans (hXc c)
  have hY : ∀ (i : Fin d) (c : Fin k),
      ‖YF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) i c‖ ≤ upsF d f a A β := by
    intro i c
    refine (fwd_entry_le C.hG C.ha C.hpos C.hA (hF_nonneg f) (hrqF f) (hrsF f) hsm
      (ofNum f (bF d k br) (bF d k bi)) i c).trans ?_
    unfold upsF eta1F etaF
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hXc c) (Real.sqrt_nonneg _))
  obtain ⟨K1, K2, K3, K4, K5, K6, K7⟩ := Kb_pieces C
  have hK0 : 0 < Kb d f a A β := by linarith
  have h4 : (0 : ℝ) < 4 ^ f := by positivity
  have h24 := two_pow_le_four_pow f
  have hℓ := ellF_nonneg f A
  have hξ := xiF_nonneg C
  have hυ := upsF_nonneg C
  -- values below the word range
  have hval4 : ∀ {z : ℤ} {c0 : ℝ}, 0 ≤ c0 → ((|z| : ℤ) : ℝ) ≤ 4 ^ f * c0 →
      c0 ≤ Kb d f a A β → |z| < 2 ^ (W - 1) := by
    intro z c0 hc0 hz hc
    have : ((|z| : ℤ) : ℝ) < 2 ^ (W - 1) :=
      calc ((|z| : ℤ) : ℝ) ≤ 4 ^ f * c0 := hz
        _ ≤ 4 ^ f * Kb d f a A β := mul_le_mul_of_nonneg_left hc h4.le
        _ < 2 ^ (W - 1) := hWK
    exact_mod_cast this
  have hval : ∀ {z : ℤ} {c0 : ℝ}, 0 ≤ c0 → ((|z| : ℤ) : ℝ) ≤ 2 ^ f * c0 →
      c0 ≤ Kb d f a A β → |z| < 2 ^ (W - 1) := fun hc0 hz hc =>
    hval4 hc0 (hz.trans (mul_le_mul_of_nonneg_right h24 hc0)) hc
  -- the integer parts
  have hLre : ∀ i m, ((|Lre d f gr gi i m| : ℤ) : ℝ) ≤ 2 ^ f * ellF f A ∧
      ((|Lim d f gr gi i m| : ℤ) : ℝ) ≤ 2 ^ f * ellF f A := by
    intro i m
    by_cases h : i < d ∧ m < d
    · rw [Lre_fin h.1 h.2, Lim_fin h.1 h.2]
      obtain ⟨a1, a2⟩ := dyAbs_le (LF_isDy f (gF d gr) (gF d gi) ⟨i, h.1⟩ ⟨m, h.2⟩)
      exact ⟨a1.trans (mul_le_mul_of_nonneg_left (hL _ _) (by positivity)),
        a2.trans (mul_le_mul_of_nonneg_left (hL _ _) (by positivity))⟩
    · rw [Lre, Lim, dite_eq_right h, dite_eq_right h]
      refine ⟨?_, ?_⟩ <;> simp only [abs_zero, Int.cast_zero] <;>
        exact mul_nonneg (by positivity) hℓ
  have hYre : ∀ i c, ((|Yre d k f gr gi br bi i c| : ℤ) : ℝ) ≤ 2 ^ f * upsF d f a A β ∧
      ((|Yim d k f gr gi br bi i c| : ℤ) : ℝ) ≤ 2 ^ f * upsF d f a A β := by
    intro i c
    by_cases h : i < d ∧ c < k
    · rw [Yre_fin h.1 h.2, Yim_fin h.1 h.2]
      obtain ⟨a1, a2⟩ := dyAbs_le
        (YF_isDy f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, h.1⟩ ⟨c, h.2⟩)
      exact ⟨a1.trans (mul_le_mul_of_nonneg_left (hY _ _) (by positivity)),
        a2.trans (mul_le_mul_of_nonneg_left (hY _ _) (by positivity))⟩
    · rw [Yre, Yim, dite_eq_right h, dite_eq_right h]
      refine ⟨?_, ?_⟩ <;> simp only [abs_zero, Int.cast_zero] <;>
        exact mul_nonneg (by positivity) hυ
  have hXre : ∀ i c, ((|Xre d k f gr gi br bi i c| : ℤ) : ℝ) ≤ 2 ^ f * xiF d f a A β ∧
      ((|Xim d k f gr gi br bi i c| : ℤ) : ℝ) ≤ 2 ^ f * xiF d f a A β := by
    intro i c
    by_cases h : i < d ∧ c < k
    · rw [Xre_fin h.1 h.2, Xim_fin h.1 h.2]
      obtain ⟨a1, a2⟩ := dyAbs_le
        (XF_isDy f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, h.1⟩ ⟨c, h.2⟩)
      exact ⟨a1.trans (mul_le_mul_of_nonneg_left (hX _ _) (by positivity)),
        a2.trans (mul_le_mul_of_nonneg_left (hX _ _) (by positivity))⟩
    · rw [Xre, Xim, dite_eq_right h, dite_eq_right h]
      refine ⟨?_, ?_⟩ <;> simp only [abs_zero, Int.cast_zero] <;>
        exact mul_nonneg (by positivity) hξ
  -- the products
  have tLL : ∀ i j m, i < d → j < d → m < d →
      ((|Lre d f gr gi i m * Lre d f gr gi j m| + |Lim d f gr gi i m * Lim d f gr gi j m| : ℤ)
        : ℝ) ≤ 4 ^ f * (ellF f A * ellF f A) := by
    intro i j m hi hj hm
    rw [Lre_fin hi hm, Lre_fin hj hm, Lim_fin hi hm, Lim_fin hj hm]
    exact (dyProd_le (LF_isDy f _ _ _ _) (LF_isDy f _ _ _ _)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (hL _ _) (hL _ _) (norm_nonneg _) hℓ) h4.le)
  have tLLx : ∀ i j m, i < d → j < d → m < d →
      ((|Lim d f gr gi i m * Lre d f gr gi j m| + |Lre d f gr gi i m * Lim d f gr gi j m| : ℤ)
        : ℝ) ≤ 4 ^ f * (ellF f A * ellF f A) := by
    intro i j m hi hj hm
    rw [Lre_fin hi hm, Lre_fin hj hm, Lim_fin hi hm, Lim_fin hj hm, add_comm]
    exact (dyCross_le (LF_isDy f _ _ _ _) (LF_isDy f _ _ _ _)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (hL _ _) (hL _ _) (norm_nonneg _) hℓ) h4.le)
  have tLY : ∀ i m c, i < d → m < d → c < k →
      ((|Lre d f gr gi i m * Yre d k f gr gi br bi m c| +
        |Lim d f gr gi i m * Yim d k f gr gi br bi m c| : ℤ) : ℝ) ≤
        4 ^ f * (ellF f A * upsF d f a A β) := by
    intro i m c hi hm hc
    rw [Lre_fin hi hm, Lim_fin hi hm, Yre_fin hm hc, Yim_fin hm hc]
    exact (dyProd_le (LF_isDy f _ _ _ _) (YF_isDy f _ _ _ _ _ _)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (hL _ _) (hY _ _) (norm_nonneg _) hℓ) h4.le)
  have tLYx : ∀ i m c, i < d → m < d → c < k →
      ((|Lre d f gr gi i m * Yim d k f gr gi br bi m c| +
        |Lim d f gr gi i m * Yre d k f gr gi br bi m c| : ℤ) : ℝ) ≤
        4 ^ f * (ellF f A * upsF d f a A β) := by
    intro i m c hi hm hc
    rw [Lre_fin hi hm, Lim_fin hi hm, Yre_fin hm hc, Yim_fin hm hc]
    exact (dyCross_le (LF_isDy f _ _ _ _) (YF_isDy f _ _ _ _ _ _)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (hL _ _) (hY _ _) (norm_nonneg _) hℓ) h4.le)
  have tLX : ∀ r i c, r < d → i < d → c < k →
      ((|Lre d f gr gi r i * Xre d k f gr gi br bi r c| +
        |Lim d f gr gi r i * Xim d k f gr gi br bi r c| : ℤ) : ℝ) ≤
        4 ^ f * (ellF f A * xiF d f a A β) := by
    intro r i c hr hi hc
    rw [Lre_fin hr hi, Lim_fin hr hi, Xre_fin hr hc, Xim_fin hr hc]
    exact (dyProd_le (LF_isDy f _ _ _ _) (XF_isDy f _ _ _ _ _ _)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (hL _ _) (hX _ _) (norm_nonneg _) hℓ) h4.le)
  have tLXx : ∀ r i c, r < d → i < d → c < k →
      ((|Lre d f gr gi r i * Xim d k f gr gi br bi r c| +
        |Lim d f gr gi r i * Xre d k f gr gi br bi r c| : ℤ) : ℝ) ≤
        4 ^ f * (ellF f A * xiF d f a A β) := by
    intro r i c hr hi hc
    rw [Lre_fin hr hi, Lim_fin hr hi, Xre_fin hr hc, Xim_fin hr hc]
    exact (dyCross_le (LF_isDy f _ _ _ _) (XF_isDy f _ _ _ _ _ _)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (hL _ _) (hX _ _) (norm_nonneg _) hℓ) h4.le)
  -- the inputs
  have hgr : ∀ i j, i < d → j < d → ((|gr i j| : ℤ) : ℝ) ≤ 4 ^ f * (A + 2 * etaF f A) ∧
      ((|gi i j| : ℤ) : ℝ) ≤ 4 ^ f * (A + 2 * etaF f A) := by
    intro i j hi hj
    obtain ⟨a1, a2⟩ := ofNum_abs_le (f := f) (re := gF d gr) (im := gF d gi) ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨a1.trans (mul_le_mul_of_nonneg_left (hGe _ _) h4.le),
      a2.trans (mul_le_mul_of_nonneg_left (hGe _ _) h4.le)⟩
  have hbr : ∀ i c, i < d → c < k → ((|br i c| : ℤ) : ℝ) ≤ 4 ^ f * β ∧
      ((|bi i c| : ℤ) : ℝ) ≤ 4 ^ f * β := by
    intro i c hi hc
    obtain ⟨a1, a2⟩ := ofNum_abs_le (f := f) (re := bF d k br) (im := bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩
    exact ⟨a1.trans (mul_le_mul_of_nonneg_left (C.hB _ _) h4.le),
      a2.trans (mul_le_mul_of_nonneg_left (C.hB _ _) h4.le)⟩
  have hGK : A + 2 * etaF f A ≤ Kb d f a A β := by
    have := etaF_nonneg f A; have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : 0 ≤ (d : ℝ) * (A + etaF f A) := mul_nonneg hd (by linarith [C.hA0])
    linarith
  have hβK : β ≤ Kb d f a A β := by
    have : 0 ≤ (d : ℝ) * (ellF f A * upsF d f a A β) := by positivity
    linarith
  have hGK0 : 0 ≤ A + 2 * etaF f A := by have := etaF_nonneg f A; linarith [C.hA0]
  have hsq := ellF_sq f C.hA0
  -- the pivots and the arguments of the pivots
  have piv : ∀ j < d, 1 ≤ pv d f gr gi j := by
    intro j hj
    rw [pv_eq hj]
    have hp := (hchol.1 ⟨j, hj⟩).2.2.2.2
    have hd := fac_diag (rq := rqF f) (rs := rsF f) (G := ofNum f (gF d gr) (gF d gi)) ⟨j, hj⟩
    have hre : (LF f (gF d gr) (gF d gi) ⟨j, hj⟩ ⟨j, hj⟩).re =
        rsF f (xs (ofNum f (gF d gr) (gF d gi)) (fac (rqF f) (rsF f) (ofNum f (gF d gr) (gF d gi)))
          ⟨j, hj⟩) := by
      show (fac (rqF f) (rsF f) (ofNum f (gF d gr) (gF d gi)) ⟨j, hj⟩ ⟨j, hj⟩).re = _
      rw [hd, Complex.ofReal_re]
    have h1 : (0 : ℝ) < dre f (LF f (gF d gr) (gF d gi) ⟨j, hj⟩ ⟨j, hj⟩) := by
      rw [(LF_isDy f (gF d gr) (gF d gi) ⟨j, hj⟩ ⟨j, hj⟩).dre_eq, hre]; positivity
    have h2 : (0 : ℤ) < dre f (LF f (gF d gr) (gF d gi) ⟨j, hj⟩ ⟨j, hj⟩) := by exact_mod_cast h1
    omega
  have xn : ∀ j < d, 0 ≤ xNv d f gr gi j := by
    intro j hj
    rw [xNv, dite_eq_left hj]
    have hx := xs_mul f (gF d gr) (gF d gi) ⟨j, hj⟩
    have hx0 := (hchol.1 ⟨j, hj⟩).1
    have : (0 : ℝ) ≤ xN f (gF d gr) (gF d gi) ⟨j, hj⟩ := by
      rw [← hx]; have := C.ha; exact mul_nonneg (by linarith) h4.le
    exact_mod_cast this
  -- the ranges
  refine ⟨⟨hW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, piv, xn⟩
  · have : ((2 : ℤ) ^ f : ℝ) < 2 ^ (W - 1) := by
      push_cast
      calc (2 : ℝ) ^ f ≤ 4 ^ f := h24
        _ ≤ 4 ^ f * Kb d f a A β := le_mul_of_one_le_right h4.le K7
        _ < 2 ^ (W - 1) := hWK
    exact_mod_cast this
  · intro u hu
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; unfold nIn at hu; simp at hu
      · exact h
    unfold inp
    split_ifs with h1 h2 h3
    · exact hval4 hGK0 (hgr _ _ (Nat.div_lt_of_lt_mul h1) (Nat.mod_lt _ hd)).1 hGK
    · exact hval4 hGK0 (hgr _ _ (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt _ hd)).2 hGK
    · have hq : u - 2 * (d * d) < k * d := by rw [mul_comm k d]; omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h] at hq; simp at hq
        · exact h
      exact hval4 C.hβ (hbr _ _ (Nat.div_lt_of_lt_mul hq) (Nat.mod_lt _ hk)).1 hβK
    · have hq : u - 2 * (d * d) - d * k < k * d := by unfold nIn at hu; rw [mul_comm k d]; omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h] at hq; simp at hq
        · exact h
      exact hval4 C.hβ (hbr _ _ (Nat.div_lt_of_lt_mul hq) (Nat.mod_lt _ hk)).2 hβK
  · exact fun i j => ⟨hval hℓ (hLre i j).1 K4, hval hℓ (hLre i j).2 K4⟩
  · exact fun i c => ⟨hval hυ (hYre i c).1 K5, hval hυ (hYre i c).2 K5⟩
  · exact fun i c => ⟨hval hξ (hXre i c).1 K6, hval hξ (hXre i c).2 K6⟩
  · intro j hj
    exact field_bound (hgr j j hj hj).1 (fun m hm => tLL j j m hj hj
      (lt_trans (Finset.mem_range.1 hm) hj)) hj.le (mul_nonneg hℓ hℓ) (by rw [hsq]; exact K1) hWK
  · intro i j hji hi
    exact field_bound (hgr i j hi (lt_trans hji hi)).1 (fun m hm => tLL i j m hi (lt_trans hji hi)
      (lt_trans (Finset.mem_range.1 hm) (lt_trans hji hi))) (lt_trans hji hi).le
      (mul_nonneg hℓ hℓ) (by rw [hsq]; exact K1) hWK
  · intro i j hji hi
    exact field_bound (hgr i j hi (lt_trans hji hi)).2 (fun m hm => tLLx i j m hi (lt_trans hji hi)
      (lt_trans (Finset.mem_range.1 hm) (lt_trans hji hi))) (lt_trans hji hi).le
      (mul_nonneg hℓ hℓ) (by rw [hsq]; exact K1) hWK
  · intro i c hi hc
    exact field_bound (hbr i c hi hc).1 (fun m hm => tLY i m c hi
      (lt_trans (Finset.mem_range.1 hm) hi) hc) hi.le (mul_nonneg hℓ hυ) K2 hWK
  · intro i c hi hc
    exact field_bound (hbr i c hi hc).2 (fun m hm => tLYx i m c hi
      (lt_trans (Finset.mem_range.1 hm) hi) hc) hi.le (mul_nonneg hℓ hυ) K2 hWK
  · intro i c hi hc
    have hg : ((|Yre d k f gr gi br bi i c * 2 ^ f| : ℤ) : ℝ) ≤ 4 ^ f * upsF d f a A β := by
      have h1 := (hYre i c).1
      have e : ((|Yre d k f gr gi br bi i c * 2 ^ f| : ℤ) : ℝ) =
          ((|Yre d k f gr gi br bi i c| : ℤ) : ℝ) * 2 ^ f := by push_cast; rw [abs_mul]; simp
      rw [e, show (4 : ℝ) ^ f = 2 ^ f * 2 ^ f by rw [← mul_pow]; norm_num]
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) f]
    exact field_bound hg (fun n hn => tLX (i + 1 + n) i c (by simp at hn; omega) hi hc)
      (Nat.sub_le_of_le_add (by omega)) (mul_nonneg hℓ hξ) K3 hWK
  · intro i c hi hc
    have hg : ((|Yim d k f gr gi br bi i c * 2 ^ f| : ℤ) : ℝ) ≤ 4 ^ f * upsF d f a A β := by
      have h1 := (hYre i c).2
      have e : ((|Yim d k f gr gi br bi i c * 2 ^ f| : ℤ) : ℝ) =
          ((|Yim d k f gr gi br bi i c| : ℤ) : ℝ) * 2 ^ f := by push_cast; rw [abs_mul]; simp
      rw [e, show (4 : ℝ) ^ f = 2 ^ f * 2 ^ f by rw [← mul_pow]; norm_num]
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) f]
    exact field_bound hg (fun n hn => tLXx (i + 1 + n) i c (by simp at hn; omega) hi hc)
      (Nat.sub_le_of_le_add (by omega)) (mul_nonneg hℓ hξ) K3 hWK

/-- **The rounded Cholesky solve of Appendix H.5 as a Boolean circuit.** Let `G` and the `k`
right-hand sides `B` be given by integer numerators at scale `4^f`, with `G` Hermitian,
`a‖v‖² ≤ v†Gv`, diagonal at most `A`, `|B_ic| ≤ β`, and `d·η ≤ a/2` for `η = h(2√A + h)`,
`h = 2·2^{-f}` (`Cond`). If `W ≥ 3` and `4^f Kb < 2^{W-1}`, then:

* the straight-line circuit `cholCirc d k f W` is well formed and has at most
  `2 + 32W²(4d + 5)(d(2 + 10d) + 20dk)` gates, that is `O((d³ + d²k)W²)`;
* on the input numerators it outputs, in `W`-bit two's complement, the integer parts at scale `2^f`
  of the factor `L = fac (rqF f) (rsF f) G` below the diagonal, of its pivots, and of the forward
  and back substitutions `Y`, `X` for all right-hand sides together;
* `|(L L† - G)_im| ≤ η`, and every column of `X` is within
  `(2/a)(√d η₁(1 + √(d(A + η))) + (dη/a)‖B_c‖)` of the exact solution of `G Ω = B`. -/
theorem chol_bits (C : Cond d k f gr gi br bi a A β) (hW : 3 ≤ W)
    (hWK : (4 : ℝ) ^ f * Kb d f a A β < 2 ^ (W - 1)) :
    WF (nIn d k * W) (cholCirc d k f W) ∧
    (cholCirc d k f W).length ≤
      2 + 32 * W ^ 2 * ((4 * d + 5) * (d * (2 + 10 * d) + 20 * (d * k))) ∧
    (let w := run (inBits W (nIn d k) (inp d k gr gi br bi)) (nIn d k * W) (cholCirc d k f W)
    (∀ (i j : ℕ) (hji : j < i) (hi : i < d),
      Holds w (cholOut d k f W (lrV d k i j)) W
        (dre f (LF f (gF d gr) (gF d gi) ⟨i, hi⟩ ⟨j, lt_trans hji hi⟩)) ∧
      Holds w (cholOut d k f W (liV d k i j)) W
        (dim f (LF f (gF d gr) (gF d gi) ⟨i, hi⟩ ⟨j, lt_trans hji hi⟩))) ∧
    (∀ (j : ℕ) (hj : j < d), Holds w (cholOut d k f W (pI d k j)) W
      (dre f (LF f (gF d gr) (gF d gi) ⟨j, hj⟩ ⟨j, hj⟩))) ∧
    (∀ (i c : ℕ) (hi : i < d) (hc : c < k),
      Holds w (cholOut d k f W (yrV d k i c)) W
        (dre f (YF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩)) ∧
      Holds w (cholOut d k f W (yiV d k i c)) W
        (dim f (YF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩))) ∧
    (∀ (i c : ℕ) (hi : i < d) (hc : c < k),
      Holds w (cholOut d k f W (xrV d k i c)) W
        (dre f (XF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩)) ∧
      Holds w (cholOut d k f W (xiV d k i c)) W
        (dim f (XF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩)))) ∧
    (∀ i m : Fin d, ‖(LF f (gF d gr) (gF d gi) * (LF f (gF d gr) (gF d gi))ᴴ -
      ofNum f (gF d gr) (gF d gi)) i m‖ ≤ etaF f A) ∧
    (∀ Ω : Matrix (Fin d) (Fin k) ℂ, ofNum f (gF d gr) (gF d gi) * Ω = ofNum f (bF d k br) (bF d k bi) →
      ∀ c : Fin k, n2 (fun i => XF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) i c - Ω i c) ≤
        2 / a * (Real.sqrt d * eta1F f A * (1 + Real.sqrt (d * (A + etaF f A))) +
          d * etaF f A / a * n2 (fun i => ofNum f (bF d k br) (bF d k bi) i c))) := by
  obtain ⟨R, piv, xn⟩ := ranges_of_cond C hW hWK
  obtain ⟨c1, c2, -⟩ := chol_circuit R piv xn
  have hsm : (d : ℝ) * (hF f * (2 * Real.sqrt A + hF f)) ≤ a / 2 := C.hsmall
  refine ⟨c1, by unfold nEnt bc at c2; exact c2, chol_circuit_out R piv xn,
    (chol_spec C.hG C.ha C.hpos C.hA (hF_nonneg f) (hrqF f) (hrsF f) hsm).2, fun Ω hΩ c => ?_⟩
  exact solve_forward C.hG C.ha C.hpos C.hA (hF_nonneg f) (hrqF f) (hrsF f) hsm _ Ω hΩ c

end Main

end CholC

end Refined

end LinearQuerySynthesis
