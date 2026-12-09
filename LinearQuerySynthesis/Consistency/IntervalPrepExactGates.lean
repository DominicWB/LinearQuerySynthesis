import LinearQuerySynthesis.GatePrep

/-!
# Lemma D.1: the exact form without gate hypotheses

* `lemma_4_1_exact_two_pow`: `lemma_4_1_exact` (Lemma D.1 with exact angles) with its two gate
  hypotheses discharged for `∑ d = 2^q` by the Hadamards and the attenuated preparations of the package.
-/

/-! ## Section definitions (`exists_gates_of_eq_two_pow`, `lemma_4_1_exact_two_pow`) -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix

/-- The gate hypotheses of `lemma_4_1_exact` hold for `Q = 2^q`. -/
theorem exists_gates_of_eq_two_pow (Q q : ℕ) (hQ : Q = 2 ^ q) :
    ∃ (Had : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ)
      (A : ℕ → Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ) (_ : NeZero Q),
      Had ∈ unitaryGroup _ ℂ ∧
      Had * ket ((0 : Fin Q), false) = ((Real.sqrt Q : ℝ) : ℂ)⁻¹ • ∑ t, ket (t, false) ∧
      (∀ n, A n ∈ unitaryGroup _ ℂ) ∧
      ∀ n, 1 ≤ n → n ≤ Q → A n * ket ((0 : Fin Q), false) = adOut Q n := by
  subst hQ
  refine ⟨hadAt q q ⊗ₖ (1 : Matrix Bool Bool ℂ), fun n => adGate q (flagH n) n (flagAngle n),
    inferInstance, kronecker_mem_unitary (hadAt_mem _ _) (Submonoid.one_mem _), ?_,
    fun n => adGate_mem _ _ _ _, fun n hn hnq => adGate_ket hn hnq⟩
  rw [kron_one_mul_ket, hadAt_ket_zero, min_self]
  ext ⟨t, f⟩ u
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, ket, Prod.mk.injEq,
    smul_eq_mul]
  rw [ite_eq_left t.2]
  have hQ : ((2 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ q := by push_cast; rfl
  rw [hQ]
  cases f
  · simp
  · simp

section Lemma41

variable {D₀ : ℕ} (d : Fin D₀ → ℕ) [NeZero (∑ x, d x)]
variable {Lb Rc : Type*} [AddCommGroup Lb] [AddCommGroup Rc] [Fintype Lb] [Fintype Rc]
  [DecidableEq Lb] [DecidableEq Rc]

/-- **Lemma 4.1 (D.1) on clean input, exact gates, no gate hypotheses**: for lengths summing to
`2^q` there are a unitary uniform-superposition gate and unitary attenuated preparations `A_n` such
that the two record lookups and the interval unitaries `intervalU (A n)` give
`∑_x e^{iφ_x} √(d_x/Q) |x⟩|0⟩_work` exactly. -/
theorem lemma_4_1_exact_two_pow (q : ℕ) (hq : ∑ x, d x = 2 ^ q) :
    ∃ (Had : Matrix (Fin (∑ x, d x) × Bool) (Fin (∑ x, d x) × Bool) ℂ)
      (A : ℕ → Matrix (Fin (∑ x, d x) × Bool) (Fin (∑ x, d x) × Bool) ℂ),
      Had ∈ unitaryGroup _ ℂ ∧ (∀ n, A n ∈ unitaryGroup _ ℂ) ∧
      ∀ (enc : Fin D₀ → Lb) (rec : Fin D₀ → Rc) {lRec : Rc → Fin (∑ x, d x)} {dRec : Rc → ℕ}
        {φRec : Rc → ℝ} {g : Lb → Rc} (φ : Fin D₀ → ℝ),
        (∀ x, 0 < d x → ((lRec (rec x) : Fin _) : ℕ) = leftEnd d x) →
        (∀ x, dRec (rec x) = d x) → (∀ x, φRec (rec x) = φ x) → (∀ x, g (enc x) = rec x) →
        intervalCircuit d Had (fun n => intervalU (A n)) enc rec lRec dRec φRec g *
            ket (((0 : Lb), (0 : Rc)), ((0 : Fin _), false)) =
          ∑ x, (Complex.exp (φ x * Complex.I) * ((Real.sqrt (d x / ∑ y, d y) : ℝ) : ℂ)) •
            ket ((enc x, (0 : Rc)), ((0 : Fin _), false)) := by
  obtain ⟨Had, A, _, hHadU, hHad, hA, hAψ⟩ := exists_gates_of_eq_two_pow (∑ x, d x) q hq
  refine ⟨Had, A, hHadU, hA, fun enc rec lRec dRec φRec g φ hl hd hφ hg => ?_⟩
  have hHad' : Had * ket ((0 : Fin (∑ x, d x)), false) =
      ((Real.sqrt (∑ x, d x) : ℝ) : ℂ)⁻¹ • ∑ t, ket (t, false) := by
    rw [hHad]; push_cast; rfl
  exact lemma_4_1_exact d hHad' hA (fun x hx => hAψ (d x) hx (d_le_sum d x)) enc rec φ hl hd hφ hg

end Lemma41

end LinearQuerySynthesis
