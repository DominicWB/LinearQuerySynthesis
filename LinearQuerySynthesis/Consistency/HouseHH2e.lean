/-
Single-step QR bound (`qrStep_bound48` with constant `48`, and `qrStep_bound` with constant `2^10`)
consumed by the pivot induction (`HouseStepIface.StepBound`).
-/
import LinearQuerySynthesis.Consistency.HouseHH2d

/-! # Proposition G.1: one QR step with the constant 48 (`qrStep_bound`) -/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

variable {N : ℕ}

/-- **Single-step Householder QR bound with constant `48`** (`StepBound N t 48`): under
`64 N u ≤ 1`, a step applied to a matrix within `1/2` of a unitary, reduced in its columns before
`j`, stores a vector with `1/16 ≤ ‖v_*‖² ≤ 16` and is within `48 N u` of the exact reflection about
it applied to the matrix. -/
theorem qrStep_bound48 {t : ℕ} (hu : 64 * (N : ℝ) * (1 / 2 : ℝ) ^ t ≤ 1)
    (st : QRState N) (j : Fin N) {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ unitaryGroup (Fin N) ℂ) (hM : ‖cm st.M - W‖ ≤ 1 / 2)
    (htri : ∀ i k : Fin N, k < j → k < i → st.M i k = 0) :
    (1 / 16 ≤ ∑ i, ‖QC.toC ((qrStep t st j).V i j)‖ ^ 2 ∧
        ∑ i, ‖QC.toC ((qrStep t st j).V i j)‖ ^ 2 ≤ 16) ∧
      ‖cm (qrStep t st j).M - refl (fun i => QC.toC ((qrStep t st j).V i j)) * cm st.M‖ ≤
        48 * N * (1 / 2 : ℝ) ^ t := by
  obtain ⟨-, hv, -, -, -, -, hE⟩ := qrStep_spec t st j htri hW hM le_rfl hu
  exact ⟨hv, hE⟩

/-- **Single-step Householder QR bound (`qrStep_bound`, from `qrStep_bound48`)**: one elimination step at pivot `j`, applied
to a matrix within `1/2` of a unitary `W` whose columns before `j` are already reduced, stores a
vector with `1/16 ≤ ‖v_*‖² ≤ 16` (Eq. (G.10) `eq:housenormalbounds`, squared) and its result is
within `2^10 N u` of the exact reflection about the stored vector applied to the matrix (ms
l.2293-2302). -/
theorem qrStep_bound {t : ℕ} (ht : 2 ^ 10 * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4)
    (st : QRState N) (j : Fin N) {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ unitaryGroup (Fin N) ℂ) (hM : ‖cm st.M - W‖ ≤ 1 / 2)
    (htri : ∀ i k : Fin N, k < j → k < i → st.M i k = 0) :
    (1 / 16 ≤ ∑ i, ‖QC.toC ((qrStep t st j).V i j)‖ ^ 2 ∧
        ∑ i, ‖QC.toC ((qrStep t st j).V i j)‖ ^ 2 ≤ 16) ∧
      ‖cm (qrStep t st j).M - refl (fun i => QC.toC ((qrStep t st j).V i j)) * cm st.M‖ ≤
        2 ^ 10 * N * (1 / 2 : ℝ) ^ t := by
  have hN : (1 : ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact j.elim0
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
  have hu : 64 * (N : ℝ) * (1 / 2 : ℝ) ^ t ≤ 1 := by
    have : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hu0]
  obtain ⟨hv, hE⟩ := qrStep_bound48 hu st j hW hM htri
  refine ⟨hv, hE.trans ?_⟩
  have : (0 : ℝ) ≤ N * (1 / 2 : ℝ) ^ t := by positivity
  nlinarith

end Householder

end LinearQuerySynthesis
