/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.HouseHH1` (`refl_mulVec`, `star_mul_self_eq`, `refl_mem_unitaryGroup`, `norm_refl_le_one`, `refl_maps_pivot`, `refl_embed`, ...). -/
import LinearQuerySynthesis.Consistency.HouseQRDefs
import LinearQuerySynthesis.Consistency.HouseKill
import LinearQuerySynthesis.Feedback
import LinearQuerySynthesis.Precision
import LinearQuerySynthesis.Consistency.HouseQRRunGen

/-! ## Proposition G.1: the exact reflection and the total-error composition of Eq. (G.16) -/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

set_option synthInstance.maxSize 8192

namespace LinearQuerySynthesis

namespace Householder

open Matrix

/-! ### 1. The exact reflection -/

section Exact

variable {N : ℕ}

/-- The action of the reflection: `refl w *ᵥ x = x - (2/‖w‖²)(w†x) w`. -/
theorem refl_mulVec (w x : Fin N → ℂ) :
    refl w *ᵥ x = x - (((2 / ∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) * ∑ k, star (w k) * x k) • w := by
  funext i
  rw [Matrix.mulVec, dotProduct]
  simp only [refl, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Pi.sub_apply, Pi.smul_apply]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

/-- The reflection is unitary. -/
theorem refl_mem_unitaryGroup (w : Fin N → ℂ) : refl w ∈ unitaryGroup (Fin N) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, refl_conjTranspose, refl_mul_self]

theorem norm_refl_le_one (w : Fin N → ℂ) : ‖refl w‖ ≤ 1 :=
  norm_le_one_of_mem_unitaryGroup (refl_mem_unitaryGroup w)

/-- ms l.2227-2237, Eqs. (G.3)-(G.4): "the reflection with normal `x - y` maps `x` to `y`" for
`y = -e^{i arg x₁}‖x‖e₁` (phase one when `x₁ = 0`), and `‖x - y‖² = 2‖x‖² + 2|x₁|‖x‖ ≥ 2‖x‖²`.
Here `nx = ‖x‖` and `ph` is the unit phase with `x₁ = |x₁| ph`. -/
theorem refl_maps_pivot (x : Fin N → ℂ) (j : Fin N) {nx : ℝ} (hnx : nx ^ 2 = ∑ i, ‖x i‖ ^ 2)
    (hnx0 : 0 ≤ nx) {ph : ℂ} (hph : ‖ph‖ = 1) (hx1 : x j = (‖x j‖ : ℂ) * ph) :
    (∑ i, ‖(x + Pi.single j ((nx : ℂ) * ph) : Fin N → ℂ) i‖ ^ 2 = 2 * nx ^ 2 + 2 * ‖x j‖ * nx) ∧
      refl (x + Pi.single j ((nx : ℂ) * ph)) *ᵥ x = Pi.single j (-((nx : ℂ) * ph)) := by
  set w : Fin N → ℂ := x + Pi.single j ((nx : ℂ) * ph) with hw
  have hwj : w j = ((‖x j‖ + nx : ℝ) : ℂ) * ph := by
    rw [hw, Pi.add_apply, Pi.single_eq_same]
    conv_lhs => rw [hx1]
    push_cast; ring
  have hwi : ∀ i, i ≠ j → w i = x i := fun i hi => by
    rw [hw, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
  have hnwj : ‖w j‖ = ‖x j‖ + nx := by
    rw [hwj, norm_mul, hph, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  -- the squared norm
  have hdiff : ∑ i, (‖w i‖ ^ 2 - ‖x i‖ ^ 2) = ‖w j‖ ^ 2 - ‖x j‖ ^ 2 := by
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [hwi i hi]; ring) (by simp)]
  have hS : ∑ i, ‖w i‖ ^ 2 = 2 * nx ^ 2 + 2 * ‖x j‖ * nx := by
    have := hdiff
    rw [Finset.sum_sub_distrib, ← hnx, hnwj] at this
    linarith
  refine ⟨hS, ?_⟩
  -- the inner product `w†x = ‖x‖² + ‖x‖|x₁|`
  have hphc : star ph * ph = 1 := by
    rw [star_mul_self_eq, hph]; simp
  have hinner : ∑ k, star (w k) * x k = ((nx ^ 2 + nx * ‖x j‖ : ℝ) : ℂ) := by
    have e1 : ∑ k, (star (w k) * x k - star (x k) * x k) = star (w j) * x j - star (x j) * x j := by
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [hwi i hi]; ring) (by simp)]
    have e2 : ∑ k, star (x k) * x k = ((nx ^ 2 : ℝ) : ℂ) := by
      rw [hnx]; push_cast
      exact Finset.sum_congr rfl fun k _ => by rw [star_mul_self_eq]; push_cast; ring
    have e3 : star (w j) * x j - star (x j) * x j = ((nx * ‖x j‖ : ℝ) : ℂ) := by
      have : w j - x j = (nx : ℂ) * ph := by rw [hw, Pi.add_apply, Pi.single_eq_same]; ring
      calc star (w j) * x j - star (x j) * x j = star (w j - x j) * x j := by
            rw [star_sub]; ring
        _ = star ((nx : ℂ) * ph) * ((‖x j‖ : ℂ) * ph) := by rw [this, ← hx1]
        _ = (nx : ℂ) * ‖x j‖ * (star ph * ph) := by
            rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
        _ = _ := by rw [hphc]; push_cast; ring
    rw [Finset.sum_sub_distrib, e2, e3] at e1
    rw [sub_eq_iff_eq_add] at e1
    rw [e1]; push_cast; ring
  rw [refl_mulVec, hinner, hS]
  by_cases h0 : nx = 0
  · -- a zero column
    have hx0 : ∀ i, x i = 0 := by
      intro i
      have hsum0 : ∑ i, ‖x i‖ ^ 2 = 0 := by rw [← hnx, h0]; ring
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖x i‖)).1 hsum0 i
        (Finset.mem_univ _)
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have : x = 0 := funext hx0
    subst this
    funext i
    simp [h0]
  · have hpos : 0 < nx := lt_of_le_of_ne hnx0 (Ne.symm h0)
    have hden : (2 * nx ^ 2 + 2 * ‖x j‖ * nx : ℝ) ≠ 0 := by positivity
    have hcoef : ((2 / (2 * nx ^ 2 + 2 * ‖x j‖ * nx) : ℝ) : ℂ) *
        ((nx ^ 2 + nx * ‖x j‖ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have : 2 / (2 * nx ^ 2 + 2 * ‖x j‖ * nx) * (nx ^ 2 + nx * ‖x j‖) = (1 : ℝ) := by
        field_simp
      rw [this]; simp
    rw [hcoef, one_smul, hw]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply]
    by_cases hi : i = j
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]

end Exact

/-! ### 2. The total error on the embedded input (Eq. (G.16)) -/

section Total

variable {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}

/-- The exact reflections about the embedded vectors intertwine with the embedding:
`(I - 2(Jv)(Jv)†) J = J (I - 2vv†)` for an isometry `J`. -/
theorem refl_embed (J : Matrix X (Fin N) ℂ) (hJ : Jᴴ * J = 1) (v : Matrix (Fin N) Unit ℂ) :
    (1 - (2 : ℂ) • ((J * v) * (J * v)ᴴ)) * J = J * (1 - (2 : ℂ) • (v * vᴴ)) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, conjTranspose_mul]
  congr 2
  rw [show (J * v) * (vᴴ * Jᴴ) * J = J * (v * (vᴴ * (Jᴴ * J))) by simp only [Matrix.mul_assoc],
    hJ, Matrix.mul_one]

theorem list_prod_embed (J : Matrix X (Fin N) ℂ) (hJ : Jᴴ * J = 1)
    (v : ℕ → Matrix (Fin N) Unit ℂ) (L : ℕ) :
    ((List.range L).map fun i => 1 - (2 : ℂ) • ((J * v i) * (J * v i)ᴴ)).prod * J =
      J * ((List.range L).map fun i => 1 - (2 : ℂ) • (v i * (v i)ᴴ)).prod := by
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    rw [Matrix.mul_assoc, refl_embed J hJ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- **Eq. (G.16) (`eq:housetotalerror`), corrected**:
`‖Ũ J - J U‖ ≤ 4 Σ_v e_v + ‖Q_H V₀ - U‖ + e_diag` for the physical circuit
`Ũ = (∏_i P_i (I - 2|0,0⟩⟨0,0|) P_i†) D̃`, the clean embedding `J`, the clean-workspace preparation
errors `e_i = ‖P_i|0,0⟩ - J v_i‖` and the clean-input error `e_diag = ‖D̃ J - J V₀‖` of the diagonal
operation, for every `V₀` with `‖V₀‖ ≤ 1` (the manuscript's `V₀` is a diagonal unitary).

The hypothesis `hV₀ : ‖V₀‖ ≤ 1` is required (satisfied by the manuscript's diagonal unitary `V₀`);
without it the unrestricted inequality fails (`total_error_false`). -/
theorem total_error_of_norm_le_one (J : Matrix X (Fin N) ℂ) (hJ : Jᴴ * J = 1)
    (P : ℕ → Matrix X X ℂ) (hP : ∀ i, P i ∈ unitaryGroup X ℂ) {e₀ : Matrix X Unit ℂ}
    (he₀ : e₀ᴴ * e₀ = 1) (v : ℕ → Matrix (Fin N) Unit ℂ) (hv : ∀ i, (v i)ᴴ * v i = 1)
    (Dg : Matrix X X ℂ) (V₀ U : Matrix (Fin N) (Fin N) ℂ) (hV₀ : ‖V₀‖ ≤ 1) (L : ℕ) :
    ‖((List.range L).map fun i => P i * (1 - (2 : ℂ) • (e₀ * e₀ᴴ)) * (P i)ᴴ).prod * Dg * J -
        J * U‖ ≤
      4 * ∑ i ∈ Finset.range L, ‖P i * e₀ - J * v i‖ +
        ‖((List.range L).map fun i => 1 - (2 : ℂ) • (v i * (v i)ᴴ)).prod * V₀ - U‖ +
        ‖Dg * J - J * V₀‖ := by
  set A := ((List.range L).map fun i => P i * (1 - (2 : ℂ) • (e₀ * e₀ᴴ)) * (P i)ᴴ).prod with hA
  set B := ((List.range L).map fun i => 1 - (2 : ℂ) • ((J * v i) * (J * v i)ᴴ)).prod with hB
  set C := ((List.range L).map fun i => 1 - (2 : ℂ) • (v i * (v i)ᴴ)).prod with hC
  have hJv : ∀ i, (J * v i)ᴴ * (J * v i) = 1 := fun i => by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul, hv i]
  have hAB : ‖A - B‖ ≤ 4 * ∑ i ∈ Finset.range L, ‖P i * e₀ - J * v i‖ :=
    reflection_product_error P hP he₀ (fun i => J * v i) hJv L
  have hBJ : B * J = J * C := list_prod_embed J hJ v L
  have hA1 : ‖A‖ ≤ 1 := by
    refine norm_list_prod_le_one _ (fun i => ?_) L
    rw [householder_reflection (hP i) e₀]
    have hp : (P i * e₀)ᴴ * (P i * e₀) = 1 := by
      have hPP : (P i)ᴴ * P i = 1 := by simpa [star_eq_conjTranspose] using (hP i).1
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P i)ᴴ, hPP, Matrix.one_mul, he₀]
    exact norm_le_one_of_mem_unitaryGroup (reflection_mem_unitaryGroup hp)
  have hJ1 : ‖J‖ ≤ 1 := norm_le_one_of_isometry hJ
  have e : A * Dg * J - J * U =
      A * (Dg * J - J * V₀) + (A - B) * J * V₀ + J * (C * V₀ - U) := by
    have : B * J * V₀ = J * C * V₀ := by rw [hBJ]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, this]
    simp only [Matrix.mul_assoc]
    abel
  rw [e]
  have t1 : ‖A * (Dg * J - J * V₀)‖ ≤ ‖Dg * J - J * V₀‖ :=
    (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg (Dg * J - J * V₀)])
  have t2 : ‖(A - B) * J * V₀‖ ≤ 4 * ∑ i ∈ Finset.range L, ‖P i * e₀ - J * v i‖ := by
    refine (norm_mul_le' _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _)).trans ?_
    have h0 : 0 ≤ ‖A - B‖ := norm_nonneg _
    calc ‖A - B‖ * ‖J‖ * ‖V₀‖ ≤ ‖A - B‖ * 1 * 1 := by gcongr
      _ ≤ _ := by rw [mul_one, mul_one]; exact hAB
  have t3 : ‖J * (C * V₀ - U)‖ ≤ ‖C * V₀ - U‖ :=
    (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg (C * V₀ - U)])
  calc ‖A * (Dg * J - J * V₀) + (A - B) * J * V₀ + J * (C * V₀ - U)‖
      ≤ ‖A * (Dg * J - J * V₀)‖ + ‖(A - B) * J * V₀‖ + ‖J * (C * V₀ - U)‖ := norm_add₃_le
    _ ≤ ‖Dg * J - J * V₀‖ + 4 * ∑ i ∈ Finset.range L, ‖P i * e₀ - J * v i‖ +
          ‖C * V₀ - U‖ := by gcongr
    _ = _ := by ring

/-- Eq. (G.16) with the manuscript's unitary `V₀`. -/
theorem total_error_of_unitary (J : Matrix X (Fin N) ℂ) (hJ : Jᴴ * J = 1)
    (P : ℕ → Matrix X X ℂ) (hP : ∀ i, P i ∈ unitaryGroup X ℂ) {e₀ : Matrix X Unit ℂ}
    (he₀ : e₀ᴴ * e₀ = 1) (v : ℕ → Matrix (Fin N) Unit ℂ) (hv : ∀ i, (v i)ᴴ * v i = 1)
    (Dg : Matrix X X ℂ) (V₀ U : Matrix (Fin N) (Fin N) ℂ) (hV₀ : V₀ ∈ unitaryGroup (Fin N) ℂ)
    (L : ℕ) :
    ‖((List.range L).map fun i => P i * (1 - (2 : ℂ) • (e₀ * e₀ᴴ)) * (P i)ᴴ).prod * Dg * J -
        J * U‖ ≤
      4 * ∑ i ∈ Finset.range L, ‖P i * e₀ - J * v i‖ +
        ‖((List.range L).map fun i => 1 - (2 : ℂ) • (v i * (v i)ᴴ)).prod * V₀ - U‖ +
        ‖Dg * J - J * V₀‖ :=
  total_error_of_norm_le_one J hJ P hP he₀ v hv Dg V₀ U (norm_le_one_of_mem_unitaryGroup hV₀) L

end Total

/-! ### 3. Failure of the bound without a norm hypothesis on `V₀` -/

section Counterexample

/--
 **Failure of the `total_error` bound without a norm hypothesis on `V₀`**: with `X = Fin 2`,
`N = 1`, one reflection (`L = 1`, `P₀ = I`, `e₀ = |1⟩`, `v₀ = 1`, `J = |0⟩`), `D̃ = 4I`, `V₀ = 4I`
and `U = (I - 2v₀v₀†)V₀`, the left side is `‖8J‖ = 8` while the right side is
`4‖|1⟩ - |0⟩‖ = 4√2 < 8`.
-/
theorem total_error_false :
    ¬ ∀ (J : Matrix (Fin 2) (Fin 1) ℂ) (_hJ : Jᴴ * J = 1) (P : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
      (_hP : ∀ i, P i ∈ unitaryGroup (Fin 2) ℂ) (e₀ : Matrix (Fin 2) Unit ℂ) (_he₀ : e₀ᴴ * e₀ = 1)
      (v : ℕ → Matrix (Fin 1) Unit ℂ) (_hv : ∀ i, (v i)ᴴ * v i = 1) (Dg : Matrix (Fin 2) (Fin 2) ℂ)
      (V₀ U : Matrix (Fin 1) (Fin 1) ℂ) (L : ℕ),
      ‖((List.range L).map fun i => P i * (1 - (2 : ℂ) • (e₀ * e₀ᴴ)) * (P i)ᴴ).prod * Dg * J -
          J * U‖ ≤
        4 * ∑ i ∈ Finset.range L, ‖P i * e₀ - J * v i‖ +
          ‖((List.range L).map fun i => 1 - (2 : ℂ) • (v i * (v i)ᴴ)).prod * V₀ - U‖ +
          ‖Dg * J - J * V₀‖ := by
  intro h
  let J : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun x _ => if x = 0 then 1 else 0
  let e₀ : Matrix (Fin 2) Unit ℂ := Matrix.of fun x _ => if x = 1 then 1 else 0
  let v₀ : Matrix (Fin 1) Unit ℂ := Matrix.of fun _ _ => 1
  let V₀ : Matrix (Fin 1) (Fin 1) ℂ := (4 : ℂ) • 1
  let U : Matrix (Fin 1) (Fin 1) ℂ := (1 - (2 : ℂ) • (v₀ * v₀ᴴ)) * V₀
  have hJ : Jᴴ * J = 1 := by
    ext a b; fin_cases a; fin_cases b
    simp [J, Matrix.mul_apply]
  have he₀ : e₀ᴴ * e₀ = 1 := by
    ext a b
    simp [e₀, Matrix.mul_apply]
  have hv : (v₀)ᴴ * v₀ = 1 := by
    ext a b
    simp [v₀, Matrix.mul_apply]
  have h1 := h J hJ (fun _ => 1) (fun _ => Submonoid.one_mem _) e₀ he₀ (fun _ => v₀) (fun _ => hv)
    ((4 : ℂ) • 1) V₀ U 1
  simp only [List.range_one, List.map_singleton, List.prod_singleton, Finset.sum_range_one,
    Matrix.one_mul, conjTranspose_one, Matrix.mul_one, U, sub_self, norm_zero, add_zero] at h1
  -- the third term vanishes
  have h3 : (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) * J - J * V₀ = 0 := by
    simp only [V₀, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, sub_self]
  rw [h3, norm_zero, add_zero] at h1
  -- the left side is `8 J`
  have hL : (1 - (2 : ℂ) • (e₀ * e₀ᴴ)) * ((4 : ℂ) • 1) * J - J * ((1 - (2 : ℂ) • (v₀ * v₀ᴴ)) * V₀)
      = (8 : ℂ) • J := by
    ext a b; fin_cases a <;> fin_cases b
    · simp [J, e₀, v₀, V₀, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]; norm_num
    · simp [J, e₀, v₀, V₀, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
  rw [hL] at h1
  have hlow : (8 : ℝ) ≤ ‖(8 : ℂ) • J‖ := by
    have := norm_apply_le_norm ((8 : ℂ) • J) 0 0
    simpa [J] using this
  -- the right side is `4 √2`
  have hR : ‖e₀ - J * v₀‖ ≤ Real.sqrt 2 := by
    refine (norm_le_frobenius _).trans (le_of_eq ?_)
    congr 1
    simp [e₀, J, v₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]
    norm_num
  have hs : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end Counterexample

end Householder

end LinearQuerySynthesis
