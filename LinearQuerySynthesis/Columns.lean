/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Feedback

/-!
# Appendix F: columns of a fixed feedback family (algebraic parts)

* `woodbury_inv` and `woodbury_apply`: for `D = X Y†` and unitary `Z`,
  `(I - DZ)⁻¹ C = C + X (I - Y†ZX)⁻¹ Y† Z C` (eq. (F.2)), and
  `norm_woodbury_inv_le`: `‖(I - Y†ZX)⁻¹‖ ≤ (1 - r)⁻¹` for balanced factors `‖X‖, ‖Y‖ ≤ √r`.
* `neumann_iterate_error`: iterating `v ← C + D Z v` from zero gives `(I - DZ)⁻¹ C` to error
  `r^t ‖C‖/(1 - r)` after `t` steps.
* Prefix-probability proposal (paragraph "When prefix probabilities are also required"):
  `branch_ratio_ge`, `distortion_bounds`, `smoothed_leaf`, `proposal_lower_bound`,
  `acceptance_amplitude_le` and `rejection_selected_amplitude`.

The probabilistic flattening of the signed Walsh transform and the Johnson–Lindenstrauss estimate
are not formalized here; the exact amplification step `q` rounds at `γ = sin(π/(4q+2))` is
`oaa_exact_at` in `Amplification.lean`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

section Woodbury

variable {s h κ : Type*} [Fintype s] [Fintype h] [Fintype κ] [DecidableEq s] [DecidableEq h]
  [DecidableEq κ]

/-- **The small-inverse formula** (F.2): `(I - XY†Z)⁻¹ = I + X (I - Y†ZX)⁻¹ Y†Z`. -/
theorem woodbury_inv (X Y : Matrix s h ℂ) (Z : Matrix s s ℂ) (hK : ‖Yᴴ * Z * X‖ < 1) :
    (1 - X * Yᴴ * Z)⁻¹ = 1 + X * (1 - Yᴴ * Z * X)⁻¹ * (Yᴴ * Z) := by
  apply Matrix.inv_eq_right_inv
  set K := Yᴴ * Z * X
  have hK1 : (1 - K) * (1 - K)⁻¹ = 1 := one_sub_mul_inv hK
  -- `(I - XY†Z)(I + X(I-K)⁻¹Y†Z) = I + X[(I-K)⁻¹ - I - K(I-K)⁻¹]Y†Z = I`
  have key : (1 - K)⁻¹ - 1 - K * (1 - K)⁻¹ = 0 := by
    have : (1 - K) * (1 - K)⁻¹ = (1 - K)⁻¹ - K * (1 - K)⁻¹ := by
      rw [Matrix.sub_mul, Matrix.one_mul]
    rw [sub_right_comm, ← this, hK1, sub_self]
  calc (1 - X * Yᴴ * Z) * (1 + X * (1 - K)⁻¹ * (Yᴴ * Z))
      = 1 + X * ((1 - K)⁻¹ - 1 - K * (1 - K)⁻¹) * (Yᴴ * Z) := by
        simp only [K, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, Matrix.mul_assoc]
        abel
    _ = 1 := by rw [key, Matrix.mul_zero, Matrix.zero_mul, add_zero]

theorem woodbury_apply (X Y : Matrix s h ℂ) (Z : Matrix s s ℂ) (C : Matrix s κ ℂ)
    (hK : ‖Yᴴ * Z * X‖ < 1) :
    (1 - X * Yᴴ * Z)⁻¹ * C = C + X * (1 - Yᴴ * Z * X)⁻¹ * Yᴴ * Z * C := by
  rw [woodbury_inv X Y Z hK, Matrix.add_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem norm_woodbury_le {X Y : Matrix s h ℂ} {Z : Matrix s s ℂ} (hZ : Z ∈ unitaryGroup s ℂ)
    {r : ℝ} (hX : ‖X‖ ≤ Real.sqrt r) (hY : ‖Y‖ ≤ Real.sqrt r) (hr : 0 ≤ r) :
    ‖Yᴴ * Z * X‖ ≤ r := by
  calc ‖Yᴴ * Z * X‖ ≤ ‖Yᴴ * Z‖ * ‖X‖ := norm_mul_le' _ _
    _ ≤ ‖Yᴴ‖ * ‖Z‖ * ‖X‖ := by gcongr; exact norm_mul_le' _ _
    _ ≤ Real.sqrt r * 1 * Real.sqrt r := by
        gcongr
        · rw [norm_conjTranspose']; exact hY
        · exact norm_le_one_of_mem_unitaryGroup hZ
    _ = r := by rw [mul_one, Real.mul_self_sqrt hr]

/-- `‖(I - Y†ZX)⁻¹‖ ≤ (1 - r)⁻¹` for balanced factors. -/
theorem norm_woodbury_inv_le {X Y : Matrix s h ℂ} {Z : Matrix s s ℂ}
    (hZ : Z ∈ unitaryGroup s ℂ) {r : ℝ} (hX : ‖X‖ ≤ Real.sqrt r) (hY : ‖Y‖ ≤ Real.sqrt r)
    (hr0 : 0 ≤ r) (hr : r < 1) :
    ‖(1 - Yᴴ * Z * X)⁻¹‖ ≤ (1 - r)⁻¹ := by
  have hK := norm_woodbury_le hZ hX hY hr0
  refine (norm_inv_one_sub_le (hK.trans_lt hr)).trans ?_
  gcongr

/-- The fixed-point iteration `v_{t+1} = C + D Z v_t`, `v₀ = 0`. -/
def neumannIterate (DZ : Matrix s s ℂ) (C : Matrix s κ ℂ) : ℕ → Matrix s κ ℂ
  | 0 => 0
  | t + 1 => C + DZ * neumannIterate DZ C t

theorem neumannIterate_eq (DZ : Matrix s s ℂ) (C : Matrix s κ ℂ) (t : ℕ) :
    neumannIterate DZ C t = (∑ i ∈ Finset.range t, DZ ^ i) * C := by
  induction t with
  | zero => simp [neumannIterate]
  | succ t ih =>
    rw [neumannIterate, ih, Finset.sum_range_succ', pow_zero, Matrix.add_mul, Matrix.one_mul,
      ← Matrix.mul_assoc, Finset.mul_sum, add_comm]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']

/-- "Iterating `v ← C_j + X(Y†Zv)` from zero computes `v = (I-DZ)⁻¹C_j` to error `r^t/(1-r)` in
`t` steps." -/
theorem neumann_iterate_error {DZ : Matrix s s ℂ} {r : ℝ} (hDZ : ‖DZ‖ ≤ r) (hr : r < 1)
    (C : Matrix s κ ℂ) (t : ℕ) :
    ‖neumannIterate DZ C t - (1 - DZ)⁻¹ * C‖ ≤ r ^ t * ‖C‖ / (1 - r) := by
  have h1 : ‖DZ‖ < 1 := hDZ.trans_lt hr
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hDZ
  rw [neumannIterate_eq, inv_one_sub_eq_geom_add h1 t, Matrix.add_mul, sub_add_cancel_left,
    norm_neg]
  calc ‖DZ ^ t * (1 - DZ)⁻¹ * C‖ ≤ ‖DZ ^ t‖ * ‖(1 - DZ)⁻¹‖ * ‖C‖ := by
        refine (norm_mul_le' _ _).trans ?_
        gcongr; exact norm_mul_le' _ _
    _ ≤ r ^ t * (1 - r)⁻¹ * ‖C‖ := by
        gcongr
        · exact (norm_pow_le' _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hDZ t)
        · refine (norm_inv_one_sub_le h1).trans ?_
          gcongr
    _ = r ^ t * ‖C‖ / (1 - r) := by ring


/-- Appendix F, "Scope of the structural assumption": if `‖D - D₀‖ ≤ Δ` with `‖D‖ ≤ r < 1` and
`‖D₀‖ ≤ r₀ < 1`, the resolvent identity bounds the transfer error by
`‖B‖‖C‖Δ/((1-r)(1-r₀))`. -/
theorem resolvent_transfer_error {Bm : Matrix κ s ℂ} {Cm : Matrix s κ ℂ} {D D₀ Z : Matrix s s ℂ}
    (hZ : Z ∈ unitaryGroup s ℂ) {r r₀ Δ : ℝ} (hD : ‖D‖ ≤ r) (hr : r < 1) (hD₀ : ‖D₀‖ ≤ r₀)
    (hr₀ : r₀ < 1) (hΔ : ‖D - D₀‖ ≤ Δ) :
    ‖Bm * Z * (1 - D * Z)⁻¹ * Cm - Bm * Z * (1 - D₀ * Z)⁻¹ * Cm‖ ≤
      ‖Bm‖ * ‖Cm‖ * Δ / ((1 - r) * (1 - r₀)) := by
  have hZ1 : ‖Z‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hZ
  have hDZ : ‖D * Z‖ ≤ r := (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg D, norm_nonneg Z])
  have hD₀Z : ‖D₀ * Z‖ ≤ r₀ :=
    (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg D₀, norm_nonneg Z])
  have h1 : ‖D * Z‖ < 1 := hDZ.trans_lt hr
  have h0 : ‖D₀ * Z‖ < 1 := hD₀Z.trans_lt hr₀
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hD
  have hr₀0 : 0 ≤ r₀ := (norm_nonneg _).trans hD₀
  have e : (D - D₀) * Z = (1 - D₀ * Z) - (1 - D * Z) := by rw [Matrix.sub_mul]; abel
  have hres : (1 - D * Z)⁻¹ - (1 - D₀ * Z)⁻¹ =
      (1 - D * Z)⁻¹ * ((D - D₀) * Z) * (1 - D₀ * Z)⁻¹ := by
    rw [e, Matrix.mul_sub, Matrix.sub_mul, inv_mul_one_sub h1, Matrix.one_mul, Matrix.mul_assoc,
      one_sub_mul_inv h0, Matrix.mul_one]
  have hsplit : Bm * Z * (1 - D * Z)⁻¹ * Cm - Bm * Z * (1 - D₀ * Z)⁻¹ * Cm =
      Bm * Z * ((1 - D * Z)⁻¹ * ((D - D₀) * Z) * (1 - D₀ * Z)⁻¹) * Cm := by
    rw [← hres, Matrix.mul_sub, Matrix.sub_mul]
  have hA := (norm_inv_one_sub_le h1).trans (inv_anti₀ (by linarith) (by linarith : 1 - r ≤ 1 - ‖D * Z‖))
  have hB := (norm_inv_one_sub_le h0).trans
    (inv_anti₀ (by linarith) (by linarith : 1 - r₀ ≤ 1 - ‖D₀ * Z‖))
  have hmid : ‖(D - D₀) * Z‖ ≤ Δ :=
    (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg (D - D₀), norm_nonneg Z])
  rw [hsplit]
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans hΔ
  calc ‖Bm * Z * ((1 - D * Z)⁻¹ * ((D - D₀) * Z) * (1 - D₀ * Z)⁻¹) * Cm‖
      ≤ ‖Bm‖ * ‖Z‖ * (‖(1 - D * Z)⁻¹‖ * ‖(D - D₀) * Z‖ * ‖(1 - D₀ * Z)⁻¹‖) * ‖Cm‖ := by
        refine (norm_mul_le' _ _).trans ?_
        gcongr
        refine (norm_mul_le' _ _).trans ?_
        gcongr
        · exact norm_mul_le' _ _
        · refine (norm_mul_le' _ _).trans ?_
          gcongr
          exact norm_mul_le' _ _
    _ ≤ ‖Bm‖ * 1 * ((1 - r)⁻¹ * Δ * (1 - r₀)⁻¹) * ‖Cm‖ := by gcongr
    _ = ‖Bm‖ * ‖Cm‖ * Δ / ((1 - r) * (1 - r₀)) := by
        field_simp

end Woodbury

/-! ### The prefix-probability proposal -/

/-- One branch of the tree: if the estimated masses `m̂ₐ, m̂_b` are within factors `1 ± ζ` of the
smoothed masses `mₐ, m_b > 0`, the estimated branch probability is at least
`(1-ζ)/(1+ζ)` times the exact one. -/
theorem branch_ratio_ge {ma mb ea eb ζ : ℝ} (ha : 0 < ma) (hb : 0 < mb) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hea : (1 - ζ) * ma ≤ ea) (heb : (1 - ζ) * mb ≤ eb)
    (heb' : eb ≤ (1 + ζ) * mb) :
    (1 - ζ) / (1 + ζ) * (ma / (ma + mb)) ≤ ea / (ea + eb) := by
  have hea0 : 0 < ea := lt_of_lt_of_le (by nlinarith) hea
  have heb0 : 0 < eb := lt_of_lt_of_le (by nlinarith) heb
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hea) hb.le, mul_nonneg (sub_nonneg.2 heb') ha.le,
    mul_nonneg (mul_nonneg hζ0 ha.le) hea0.le, mul_nonneg (sub_nonneg.2 hea) (sub_nonneg.2 heb')]

/-- With `ζ ≤ 1/(16 max(1, ℓ))`, the product of the branch distortions over `ℓ` levels lies
between `7/8 ≥ 1/2` and `8/7 ≤ 2`. -/
theorem distortion_bounds {ζ : ℝ} {ℓ : ℕ} (hζ0 : 0 ≤ ζ) (hζ : ζ * (16 * max 1 (ℓ : ℝ)) ≤ 1) :
    7 / 8 ≤ ((1 - ζ) / (1 + ζ)) ^ ℓ ∧ ((1 + ζ) / (1 - ζ)) ^ ℓ ≤ 8 / 7 := by
  have hm : (1 : ℝ) ≤ max 1 (ℓ : ℝ) := le_max_left _ _
  have hℓ : (ℓ : ℝ) ≤ max 1 (ℓ : ℝ) := le_max_right _ _
  have hζ1 : ζ ≤ 1 / 16 := by nlinarith
  have hζℓ : ζ * ℓ ≤ 1 / 16 := by nlinarith
  have hbase : 1 - 2 * ζ ≤ (1 - ζ) / (1 + ζ) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hbern : 1 + ℓ * (-2 * ζ) ≤ (1 + -2 * ζ) ^ ℓ :=
    one_add_mul_le_pow (by linarith) ℓ
  have hlow : 7 / 8 ≤ ((1 - ζ) / (1 + ζ)) ^ ℓ := by
    calc (7 / 8 : ℝ) ≤ 1 + ℓ * (-2 * ζ) := by nlinarith
      _ ≤ (1 + -2 * ζ) ^ ℓ := hbern
      _ ≤ ((1 - ζ) / (1 + ζ)) ^ ℓ := by
          apply pow_le_pow_left₀ (by linarith); linarith
  refine ⟨hlow, ?_⟩
  have hinv : (1 + ζ) / (1 - ζ) = ((1 - ζ) / (1 + ζ))⁻¹ := by rw [inv_div]
  rw [hinv, inv_pow]
  have hpos : 0 < ((1 - ζ) / (1 + ζ)) ^ ℓ := by
    apply pow_pos; apply div_pos <;> linarith
  rw [inv_le_comm₀ hpos (by norm_num)]
  calc (8 / 7 : ℝ)⁻¹ = 7 / 8 := by norm_num
    _ ≤ _ := hlow

/-- The smoothed masses telescope: with floor `|I|/(16k')` and total mass one,
`m̃_leaf/m̃_root = (16/17) pᵢ + 1/(17k')`. -/
theorem smoothed_leaf {p : ℝ} {k' : ℝ} (hk : 0 < k') :
    (p + 1 / (16 * k')) / (1 + k' / (16 * k')) = 16 / 17 * p + 1 / (17 * k') := by
  field_simp
  ring

/-- "The resulting proposal obeys `qᵢ ≥ (8/17)pᵢ + 1/(34k')`." -/
theorem proposal_lower_bound {p q k' ρ : ℝ} (hk : 0 < k') (hp : 0 ≤ p) (hρ : 1 / 2 ≤ ρ)
    (hq : q = ρ * (16 / 17 * p + 1 / (17 * k'))) :
    8 / 17 * p + 1 / (34 * k') ≤ q := by
  have h0 : 0 ≤ 16 / 17 * p + 1 / (17 * k') := by positivity
  rw [hq]
  have : 8 / 17 * p + 1 / (34 * k') = 1 / 2 * (16 / 17 * p + 1 / (17 * k')) := by
    field_simp; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hρ h0

/-- The acceptance amplitude `fᵢ/(2√qᵢ)` lies in the unit disk: `|fᵢ|²/(4qᵢ) ≤ 17/32`. -/
theorem acceptance_amplitude_le {f : ℂ} {q k' : ℝ} (hk : 0 < k')
    (hq : 8 / 17 * ‖f‖ ^ 2 + 1 / (34 * k') ≤ q) :
    ‖f‖ ^ 2 / (4 * q) ≤ 17 / 32 := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  rw [div_le_iff₀ (by positivity)]
  have : 0 ≤ 1 / (34 * k') := by positivity
  nlinarith

/-- Accepting with amplitude `fᵢ/(2√qᵢ)` from a proposal amplitude `√qᵢ` selects exactly
`fᵢ/2`, i.e. the ideal selected vector `F(Z_λ) e_j / 2`. -/
theorem rejection_selected_amplitude {f : ℂ} {q : ℝ} (hq : 0 < q) :
    (Real.sqrt q : ℂ) * (f / (2 * Real.sqrt q)) = f / 2 := by
  have : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  field_simp

/-! ### Dyadic rounding of the branch probabilities -/

/-- Each augmented child estimate is at least `1/(16k')` and the two sum to less than `2`, so a
branch probability is at least `1/(32k')`. -/
theorem branch_prob_floor {a b k' : ℝ} (hk : 0 < k') (ha : 1 / (16 * k') ≤ a) (hb : 0 ≤ b)
    (hab : a + b < 2) : 1 / (32 * k') ≤ a / (a + b) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  rw [le_div_iff₀ (by linarith)]
  calc 1 / (32 * k') * (a + b) ≤ 1 / (32 * k') * 2 := by gcongr
    _ = 1 / (16 * k') := by field_simp; ring
    _ ≤ a := ha

/-- Rounding a branch probability `π ≥ 1/(32k')` with absolute error at most
`1/(1024 k' max(1, h₀))` loses at most the relative factor `1/(32 max(1, h₀))`. -/
theorem branch_rounding_loss {π πr k' h : ℝ} (hk : 0 < k') (hh : 1 ≤ h) (hπ : 1 / (32 * k') ≤ π)
    (hr : |πr - π| ≤ 1 / (1024 * k' * h)) : 1 - 1 / (32 * h) ≤ πr / π := by
  have hπ0 : 0 < π := lt_of_lt_of_le (by positivity) hπ
  have hh0 : 0 < h := by linarith
  rw [le_div_iff₀ hπ0]
  have h1 : π - πr ≤ 1 / (1024 * k' * h) := by
    have := neg_abs_le (πr - π); linarith [le_abs_self (πr - π)]
  have h2 : 1 / (1024 * k' * h) ≤ π / (32 * h) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1 ≤ 32 * k' * π := by
      have := mul_le_mul_of_nonneg_left hπ (by positivity : (0 : ℝ) ≤ 32 * k')
      rwa [show 32 * k' * (1 / (32 * k')) = 1 by field_simp] at this
    nlinarith
  have h3 : (1 - 1 / (32 * h)) * π = π - π / (32 * h) := by ring
  linarith

/-- The product of the `h₀` relative losses is at least `31/32`, and the net distortion
`(7/8)(31/32)` is at least `1/2`. -/
theorem rounding_product_bound {h₀ : ℕ} (hh : 1 ≤ h₀) :
    31 / 32 ≤ (1 - 1 / (32 * (h₀ : ℝ))) ^ h₀ ∧ (1 / 2 : ℝ) ≤ 7 / 8 * (31 / 32) := by
  refine ⟨?_, by norm_num⟩
  have hh' : (1 : ℝ) ≤ h₀ := by exact_mod_cast hh
  have hb := one_add_mul_le_pow (a := -(1 / (32 * (h₀ : ℝ)))) (by
    have : 1 / (32 * (h₀ : ℝ)) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith) h₀
  have : (h₀ : ℝ) * -(1 / (32 * h₀)) = -(1 / 32) := by field_simp
  rw [this] at hb
  have e : (1 + -(1 / (32 * (h₀ : ℝ)))) = 1 - 1 / (32 * h₀) := by ring
  rw [e] at hb
  linarith

end LinearQuerySynthesis
