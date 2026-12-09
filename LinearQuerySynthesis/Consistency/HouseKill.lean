/- Supporting definitions and lemmas (`reflection_product_error`, `triangular_remainder_error`). -/
import LinearQuerySynthesis.ScalarReduction
import LinearQuerySynthesis.Amplification

/-! ## Proposition G.1: the two standalone checks (reflection product and triangular remainder) -/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace LinearQuerySynthesis

namespace Householder

open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Eq. (G.5) (`eq:houseerror`) over the whole product**: the product of the implemented
reflections `P_i (I - 2|0,0⟩⟨0,0|) P_i†` is within `4 Σ_i e_i` of the product of the exact
reflections about the unit vectors `w_i`, where `e_i = ‖P_i|0,0⟩ - w_i‖`.  An operator-norm bound on
the whole physical space, so the work register can be reused. -/
theorem reflection_product_error (P : ℕ → Matrix X X ℂ) (hP : ∀ i, P i ∈ unitaryGroup X ℂ)
    {e₀ : Matrix X Unit ℂ} (he₀ : e₀ᴴ * e₀ = 1) (w : ℕ → Matrix X Unit ℂ)
    (hw : ∀ i, (w i)ᴴ * w i = 1) (L : ℕ) :
    ‖((List.range L).map fun i => P i * (1 - (2 : ℂ) • (e₀ * e₀ᴴ)) * (P i)ᴴ).prod -
        ((List.range L).map fun i => 1 - (2 : ℂ) • (w i * (w i)ᴴ)).prod‖ ≤
      4 * ∑ i ∈ Finset.range L, ‖P i * e₀ - w i‖ := by
  have hp : ∀ i, (P i * e₀)ᴴ * (P i * e₀) = 1 := fun i => by
    have hPP : (P i)ᴴ * P i = 1 := by simpa [star_eq_conjTranspose] using (hP i).1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P i)ᴴ, hPP, Matrix.one_mul, he₀]
  have hA' : ∀ i, P i * (1 - (2 : ℂ) • (e₀ * e₀ᴴ)) * (P i)ᴴ =
      1 - (2 : ℂ) • ((P i * e₀) * (P i * e₀)ᴴ) := fun i => householder_reflection (hP i) e₀
  have h1 : ∀ i, ‖P i * (1 - (2 : ℂ) • (e₀ * e₀ᴴ)) * (P i)ᴴ‖ ≤ 1 := fun i => by
    rw [hA' i]; exact norm_le_one_of_mem_unitaryGroup (reflection_mem_unitaryGroup (hp i))
  have h2 : ∀ i, ‖(1 : Matrix X X ℂ) - (2 : ℂ) • (w i * (w i)ᴴ)‖ ≤ 1 := fun i =>
    norm_le_one_of_mem_unitaryGroup (reflection_mem_unitaryGroup (hw i))
  refine (list_prod_telescope (fun i => 1 - (2 : ℂ) • (w i * (w i)ᴴ))
    (fun i => P i * (1 - (2 : ℂ) • (e₀ * e₀ᴴ)) * (P i)ᴴ) h2 h1 L).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  show ‖P i * (1 - (2 : ℂ) • (e₀ * e₀ᴴ)) * (P i)ᴴ - (1 - (2 : ℂ) • (w i * (w i)ᴴ))‖ ≤ _
  rw [hA' i]
  exact reflection_perturbation (hp i) (hw i)

/-- **Eq. (G.14) (`eq:housediagonalerror`)**: if `Q` and `U` are unitary, `R` is upper triangular
and `‖QR - U‖ ≤ δ ≤ 1/5`, then for the diagonal unitary `V₀ = diag(R_ii/|R_ii|)`,
`‖Q V₀ - U‖ ≤ √2 N (2δ + δ²) + δ`. -/
theorem triangular_remainder_error {N : ℕ} {Q R U : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q ∈ unitaryGroup (Fin N) ℂ) (hU : U ∈ unitaryGroup (Fin N) ℂ)
    (hup : R.BlockTriangular id) {δ : ℝ} (hδ : ‖Q * R - U‖ ≤ δ) (hδ5 : δ ≤ 1 / 5) :
    ‖Q * (diagonal fun i => R i i / (‖R i i‖ : ℂ)) - U‖ ≤
      Real.sqrt 2 * N * (2 * δ + δ ^ 2) + δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hQQ : Qᴴ * Q = 1 := by simpa [star_eq_conjTranspose] using hQ.1
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  set Δ := Q * R - U with hΔ
  have hQR : Q * R = U + Δ := by rw [hΔ]; abel
  have hE : Rᴴ * R - 1 = Uᴴ * Δ + Δᴴ * U + Δᴴ * Δ := by
    have h1 : Rᴴ * R = (Q * R)ᴴ * (Q * R) := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQQ, Matrix.one_mul]
    rw [h1, hQR, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hUU]
    abel
  have hU1 : ‖U‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hU
  have hUh1 : ‖Uᴴ‖ ≤ 1 := by rw [norm_conjTranspose']; exact hU1
  have hΔh : ‖Δᴴ‖ ≤ δ := by rw [norm_conjTranspose']; exact hδ
  have hEn : ‖Rᴴ * R - 1‖ ≤ 2 * δ + δ ^ 2 := by
    rw [hE]
    have a1 : ‖Uᴴ * Δ‖ ≤ 1 * δ := (norm_mul_le' _ _).trans (mul_le_mul hUh1 hδ (norm_nonneg _) zero_le_one)
    have a2 : ‖Δᴴ * U‖ ≤ δ * 1 := (norm_mul_le' _ _).trans (mul_le_mul hΔh hU1 (norm_nonneg _) hδ0)
    have a3 : ‖Δᴴ * Δ‖ ≤ δ * δ := (norm_mul_le' _ _).trans (mul_le_mul hΔh hδ (norm_nonneg _) hδ0)
    have := norm_add₃_le (a := Uᴴ * Δ) (b := Δᴴ * U) (c := Δᴴ * Δ)
    nlinarith
  have hE2 : ‖Rᴴ * R - 1‖ ≤ 1 / 2 := by nlinarith
  obtain ⟨hR, -, hh⟩ := triangular_inverse_norm hE2
  obtain ⟨-, hdiag⟩ := householder_diag_approx hR hup
  set V₀ : Matrix (Fin N) (Fin N) ℂ := diagonal fun i => R i i / (‖R i i‖ : ℂ) with hV₀
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hRV : ‖R - V₀‖ ≤ Real.sqrt 2 * N * (2 * δ + δ ^ 2) := by
    calc ‖R - V₀‖ ≤ N * ‖R - (R⁻¹)ᴴ‖ := hdiag
      _ ≤ N * (Real.sqrt 2 * ‖Rᴴ * R - 1‖) := by gcongr
      _ ≤ N * (Real.sqrt 2 * (2 * δ + δ ^ 2)) := by gcongr
      _ = Real.sqrt 2 * N * (2 * δ + δ ^ 2) := by ring
  have e : Q * V₀ - U = Δ - Q * (R - V₀) := by rw [hΔ, Matrix.mul_sub]; abel
  rw [e]
  calc ‖Δ - Q * (R - V₀)‖ ≤ ‖Δ‖ + ‖Q * (R - V₀)‖ := norm_sub_le _ _
    _ = ‖Δ‖ + ‖R - V₀‖ := by rw [norm_unitary_mul hQ]
    _ ≤ δ + Real.sqrt 2 * N * (2 * δ + δ ^ 2) := add_le_add hδ hRV
    _ = _ := by ring

end Householder

end LinearQuerySynthesis
