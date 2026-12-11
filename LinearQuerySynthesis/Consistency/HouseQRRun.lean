/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.HouseQRRun` (`qrRun_spec`, `qrRun_words`). -/
import LinearQuerySynthesis.Consistency.HouseStepIface

/-! ## Proposition G.1: the fixed-point QR bound `qrRun_spec` and the word bounds `qrRun_words` -/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

section QR

variable {N : ℕ}

/-- **Eqs. (G.13), (G.15), and (G.17) (`eq:houseactivebounds`, `eq:housenormalbounds`,
`eq:houseQRerror`)**: if the supplied matrix is within `δ ≤ 1/4` of a unitary `U` and
`c_QR N² u ≤ 1/4` (`u = 2^{-t}`, with the explicit `c_QR = 2^10`), then the stored `R` is upper
triangular, every stored vector obeys `1/4 ≤ ‖v_*‖ ≤ 4` (so no step is the identity), and
`‖Q_H R - U‖ ≤ δ + c_QR N² u`.

The explicit constant replaces the manuscript's "absolute constant `c_QR`" (per step the pivot
column is within `18(2N+6)u` and the later columns within `(30√N + 2N)u`). -/
theorem qrRun_spec {t : ℕ} (M : Matrix (Fin N) (Fin N) QC) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {δ : ℝ} (hδ : ‖cm M - U‖ ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (ht : 2 ^ 10 * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4) :
    (cm (qrRun t M).M).BlockTriangular id ∧
      (∀ j : Fin N, 1 / 16 ≤ ∑ i, ‖QC.toC ((qrRun t M).V i j)‖ ^ 2 ∧
        ∑ i, ‖QC.toC ((qrRun t M).V i j)‖ ^ 2 ≤ 16) ∧
      ‖qH (qrRun t M).V * cm (qrRun t M).M - U‖ ≤ δ + 2 ^ 10 * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t := by
  exact qrRun_spec_of_step (by norm_num) (stepBound_of_qrStep_bound ht) M hU hδ hδ4 ht

/-- **Appendix G.1, after Eq. (G.17) ("Before rounding, exact products, sums and rational ratios have `O(t + log N)`
bits")**: the stored matrix and vectors lie on the grid `2^{-t}` and are bounded by constants. -/
theorem qrRun_words {t : ℕ} (M : Matrix (Fin N) (Fin N) QC) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {δ : ℝ} (hδ : ‖cm M - U‖ ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (ht : 2 ^ 10 * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4)
    (hgrid : ∀ i j, ∃ a b : ℤ, (M i j).re = a / 2 ^ t ∧ (M i j).im = b / 2 ^ t) (i j : Fin N) :
    ‖QC.toC ((qrRun t M).V i j)‖ ≤ 4 ∧ ‖QC.toC ((qrRun t M).M i j)‖ ≤ 2 ∧
      (∃ a b : ℤ, ((qrRun t M).V i j).re = a / 2 ^ t ∧ ((qrRun t M).V i j).im = b / 2 ^ t) ∧
      ∃ a b : ℤ, ((qrRun t M).M i j).re = a / 2 ^ t ∧ ((qrRun t M).M i j).im = b / 2 ^ t := by
  obtain ⟨h1, h2⟩ :=
    qrRun_entry_bounds_of_step (by norm_num) (stepBound_of_qrStep_bound ht) M hU hδ hδ4 ht i j
  obtain ⟨g1, g2⟩ := qrRun_grid M hgrid i j
  exact ⟨h1, h2, g1, g2⟩

end QR

end Householder

end LinearQuerySynthesis
