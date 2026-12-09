import LinearQuerySynthesis.Consistency.DeterministicQuantum.Camp.D9.OracleA
import LinearQuerySynthesis.Refined.ChanW

/-! The amplitude route adds the residue term in H.4 to the shared block-error
estimate at channel precision. The resulting coefficient is 11/128. -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker


namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix SLC Elem PrepX PrepG PrepGW CoefG WireA

section Prec

variable (n p r : ℕ)

/-- **The residue term** (proved): for every `θ ≤ δ/2`,
`(L₂₆ + 128 J) θ ≤ (L₂₆ + 128 J) δ/2 ≤ 4η + 4Jη = 4 (J + 1) η = 2^{-p}/128`. -/
theorem resid_le {θ : ℝ} (hθ : θ ≤ Prm.δ n p / 2) :
    (ampLip 26 + 128 * Prm.J n) * θ ≤ (1 / 2 : ℝ) ^ p / 128 := by
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  have hJ0 : (0 : ℝ) ≤ Prm.J n := Nat.cast_nonneg _
  have hδdef : Prm.δ n p = min (Prm.η n p / 16) (8 * Prm.η n p / (ampLip 26 + 1)) := rfl
  have hδη : Prm.δ n p ≤ Prm.η n p / 16 := hδdef ▸ min_le_left _ _
  have hδ0 : 0 < Prm.δ n p := (Prm.ok n p).hδ
  have hδL : ampLip 26 * Prm.δ n p ≤ 8 * Prm.η n p := by
    have h1 : Prm.δ n p ≤ 8 * Prm.η n p / (ampLip 26 + 1) := hδdef ▸ min_le_right _ _
    have h2 : ampLip 26 * Prm.δ n p ≤ (ampLip 26 + 1) * Prm.δ n p := by nlinarith
    calc ampLip 26 * Prm.δ n p ≤ (ampLip 26 + 1) * Prm.δ n p := h2
      _ ≤ (ampLip 26 + 1) * (8 * Prm.η n p / (ampLip 26 + 1)) := by gcongr
      _ = 8 * Prm.η n p := by field_simp
  have hηdef : Prm.η n p = (1 / 2 : ℝ) ^ (p + 1) / (256 * ((Prm.J n : ℝ) + 1)) := rfl
  have h1 : (ampLip 26 + 128 * Prm.J n) * θ ≤ (ampLip 26 + 128 * Prm.J n) * (Prm.δ n p / 2) :=
    mul_le_mul_of_nonneg_left hθ (by positivity)
  have hJδ : (Prm.J n : ℝ) * Prm.δ n p ≤ (Prm.J n : ℝ) * (Prm.η n p / 16) :=
    mul_le_mul_of_nonneg_left hδη hJ0
  have h2 : (ampLip 26 + 128 * Prm.J n) * (Prm.δ n p / 2) ≤
      4 * ((Prm.J n : ℝ) + 1) * Prm.η n p := by
    have e1 : (ampLip 26 + 128 * Prm.J n) * (Prm.δ n p / 2) =
        ampLip 26 * Prm.δ n p / 2 + 64 * ((Prm.J n : ℝ) * Prm.δ n p) := by ring
    have e2 : 4 * ((Prm.J n : ℝ) + 1) * Prm.η n p =
        4 * Prm.η n p + 64 * ((Prm.J n : ℝ) * (Prm.η n p / 16)) := by ring
    rw [e1, e2]
    linarith
  have h3 : 4 * ((Prm.J n : ℝ) + 1) * Prm.η n p = (1 / 2 : ℝ) ^ p / 128 := by
    rw [hηdef]
    have hJ1 : (0 : ℝ) < (Prm.J n : ℝ) + 1 := by linarith
    field_simp
    ring
  linarith

/-- **The block error with a residue term `θ ≤ δ/2` at `rCh`, sharp form** (proved; stronger than
the target `err_le_chA`: any `θ ≤ δ/2`, and the constant `11/128` in place of `16/128`):
`5·2^{-p}/64 + 2^{-p}/128 = 11·2^{-p}/128`. -/
theorem err_le_chA_sharp_of (hr : RS.rCh n p ≤ r) {θ : ℝ} (hθ : θ ≤ Prm.δ n p / 2) :
    (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
        (ampLip 26 + 128 * Prm.J n) * θ +
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
        Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ≤
      11 * ((1 / 2 : ℝ) ^ p / 128) := by
  have h0 := RS.err_le_ch_slack n p r hr
  have h1 := resid_le n p hθ
  linarith

/-- Auxiliary specification `err_le_chA_of`. -/
theorem err_le_chA_of (hr : RS.rCh n p ≤ r) {θ : ℝ} (hθ : θ ≤ Prm.δ n p / 2) :
    (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
        (ampLip 26 + 128 * Prm.J n) * θ +
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
        Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r)))))) ≤
      (1 / 2 : ℝ) ^ p / 8 := by
  have h := err_le_chA_sharp_of n p r hr hθ
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  linarith

end Prec

end Bin

end Refined

end LinearQuerySynthesis
