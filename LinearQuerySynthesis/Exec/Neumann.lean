/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.Spectral

/-!
# Rounded Neumann doubling

For `(4/d) I ⪯ Q ⪯ I` the evaluator approximates `Q⁻¹` by the Neumann sum
`S_m = ∑_{a<m} (I - Q)^a` with `m = 2^k`, computed by `k` doublings
`P_{2m} = P_m²`, `S_{2m} = S_m + P_m S_m` from `(P_1, S_1) = (I - Q, I)`, rounding every update to
`b` fractional bits.

* `neuDouble b E k`, `neuInv b k Q`: the executable doubling and the approximate inverse.
* `neuDouble_err`: with `ρ = 2s·2^{-b}` (the rounding error of one `s × s` update in operator
  norm) and `‖E‖ ≤ 1`, after `k` doublings `‖P̃_k - E^{2^k}‖ ≤ (3^k - 1)ρ` and
  `‖S̃_k - ∑_{a<2^k} E^a‖ ≤ (6^k - 1)ρ`, provided `3^k ρ ≤ 1`.
* `neuInv_err`: `‖S̃_k - Q⁻¹‖ ≤ 6^k ρ + (d/4) exp(-4·2^k/d)`.

The manuscript rounds each update to a tolerance shrinking with the doubling index and obtains
`O((log d)²)` guard bits; the cruder bound here (the factor `6^k` with `2^k = O(d log d)`) costs
`O(log d)` guard bits, also polynomial.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

open Matrix

variable {s : ℕ}

/-- Rounded Neumann doubling: `(P̃_k, S̃_k)` approximating `(E^{2^k}, ∑_{a<2^k} E^a)`. -/
def neuDouble (b : ℕ) (E : Matrix (Fin s) (Fin s) QC) : ℕ → QArr s s × QArr s s
  | 0 => (QArr.ofMat E, QArr.ofMat 1)
  | k + 1 =>
    let p := neuDouble b E k
    let P := p.1.get
    let S := p.2.get
    (QArr.ofMat (rndM b (P * P)), QArr.ofMat (rndM b (S + P * S)))

/-- The approximate inverse of `Q`: `k` rounded doublings of the Neumann sum of `I - Q`. -/
def neuInv (b k : ℕ) (Q : Matrix (Fin s) (Fin s) QC) : QArr s s :=
  (neuDouble b (1 - Q) k).2

theorem normPow_le_one {A : Matrix (Fin s) (Fin s) ℂ} (hA : ‖A‖ ≤ 1) (h : ℕ) : ‖A ^ h‖ ≤ 1 := by
  induction h with
  | zero => rw [pow_zero]; exact norm_one_le'
  | succ h ih =>
    rw [pow_succ]
    calc ‖A ^ h * A‖ ≤ ‖A ^ h‖ * ‖A‖ := norm_mul_le' _ _
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := by ring

theorem norm_geom_le {A : Matrix (Fin s) (Fin s) ℂ} (hA : ‖A‖ ≤ 1) (m : ℕ) :
    ‖∑ a ∈ Finset.range m, A ^ a‖ ≤ m := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ Finset.range m, ‖A ^ a‖ ≤ ∑ _a ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => normPow_le_one hA a
    _ = m := by simp

theorem neuDouble_err (b : ℕ) (E : Matrix (Fin s) (Fin s) QC) (hE : ‖cm E‖ ≤ 1) (k : ℕ)
    (hρ : (3 : ℝ) ^ k * ((s + s) * (1 / 2) ^ b) ≤ 1) :
    ‖cm (neuDouble b E k).1.get - cm E ^ (2 ^ k)‖ ≤ ((3 : ℝ) ^ k - 1) * ((s + s) * (1 / 2) ^ b) ∧
      ‖cm (neuDouble b E k).2.get - ∑ a ∈ Finset.range (2 ^ k), cm E ^ a‖ ≤
        ((6 : ℝ) ^ k - 1) * ((s + s) * (1 / 2) ^ b) := by
  set ρ : ℝ := (s + s) * (1 / 2) ^ b with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  induction k with
  | zero =>
    simp only [neuDouble, QArr.get_ofMat, pow_zero, sub_self, zero_mul]
    refine ⟨by simp, ?_⟩
    simp [cm_one]
  | succ k ih =>
    have hρk : (3 : ℝ) ^ k * ρ ≤ 1 := by
      have : (3 : ℝ) ^ k ≤ 3 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      nlinarith
    obtain ⟨ihP, ihS⟩ := ih hρk
    set p := neuDouble b E k with hp
    set X := cm E
    set P := X ^ (2 ^ k)
    set S := ∑ a ∈ Finset.range (2 ^ k), X ^ a
    have hP1 : ‖P‖ ≤ 1 := normPow_le_one hE _
    have hS : ‖S‖ ≤ 2 ^ k := by
      have := norm_geom_le hE (2 ^ k); push_cast at this; exact this
    set π := ((3 : ℝ) ^ k - 1) * ρ
    set σ := ((6 : ℝ) ^ k - 1) * ρ
    have h3k : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    have h6k : (1 : ℝ) ≤ 6 ^ k := one_le_pow₀ (by norm_num)
    have hπ0 : 0 ≤ π := mul_nonneg (by linarith) hρ0
    have hσ0 : 0 ≤ σ := mul_nonneg (by linarith) hρ0
    have hπ1 : π ≤ 1 := by
      have : π ≤ 3 ^ k * ρ := by
        simp only [π]; nlinarith
      linarith
    have hPt : ‖cm p.1.get‖ ≤ 2 := by
      have := norm_sub_norm_le (cm p.1.get) P; linarith
    have hstep : neuDouble b E (k + 1) =
        (QArr.ofMat (rndM b (p.1.get * p.1.get)), QArr.ofMat (rndM b (p.2.get + p.1.get * p.2.get))) := rfl
    rw [hstep]
    simp only [QArr.get_ofMat]
    constructor
    · have e1 : X ^ (2 ^ (k + 1)) = P * P := by
        rw [pow_succ, pow_mul, sq]
      rw [e1]
      have hr := rndM_err b (p.1.get * p.1.get)
      simp only [Fintype.card_fin] at hr
      have e2 : cm (p.1.get * p.1.get) - P * P = cm p.1.get * (cm p.1.get - P) + (cm p.1.get - P) * P := by
        rw [cm_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
      have h2 : ‖cm (p.1.get * p.1.get) - P * P‖ ≤ 3 * π := by
        rw [e2]
        calc ‖cm p.1.get * (cm p.1.get - P) + (cm p.1.get - P) * P‖
            ≤ ‖cm p.1.get‖ * ‖cm p.1.get - P‖ + ‖cm p.1.get - P‖ * ‖P‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_mul_le' _ _) (norm_mul_le' _ _))
          _ ≤ 2 * π + π * 1 := by gcongr
          _ = 3 * π := by ring
      calc ‖cm (rndM b (p.1.get * p.1.get)) - P * P‖
          ≤ ‖cm (rndM b (p.1.get * p.1.get)) - cm (p.1.get * p.1.get)‖ + ‖cm (p.1.get * p.1.get) - P * P‖ := by
            have := norm_add_le (cm (rndM b (p.1.get * p.1.get)) - cm (p.1.get * p.1.get))
              (cm (p.1.get * p.1.get) - P * P)
            rwa [sub_add_sub_cancel] at this
        _ ≤ ρ + 3 * π := add_le_add hr h2
        _ ≤ ((3 : ℝ) ^ (k + 1) - 1) * ρ := by
            simp only [π]; rw [pow_succ]; nlinarith
    · have e1 : ∑ a ∈ Finset.range (2 ^ (k + 1)), X ^ a = S + P * S := by
        rw [pow_succ, mul_comm, (neumann_doubling X (2 ^ k)).2]
      rw [e1]
      have hr := rndM_err b (p.2.get + p.1.get * p.2.get)
      simp only [Fintype.card_fin] at hr
      have e2 : cm (p.2.get + p.1.get * p.2.get) - (S + P * S) =
          (cm p.2.get - S) + (cm p.1.get * (cm p.2.get - S) + (cm p.1.get - P) * S) := by
        rw [cm_add, cm_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
      have h2 : ‖cm (p.2.get + p.1.get * p.2.get) - (S + P * S)‖ ≤ 3 * σ + 2 ^ k * π := by
        rw [e2]
        calc ‖(cm p.2.get - S) + (cm p.1.get * (cm p.2.get - S) + (cm p.1.get - P) * S)‖
            ≤ ‖cm p.2.get - S‖ + (‖cm p.1.get‖ * ‖cm p.2.get - S‖ + ‖cm p.1.get - P‖ * ‖S‖) :=
              (norm_add_le _ _).trans (add_le_add le_rfl
                ((norm_add_le _ _).trans (add_le_add (norm_mul_le' _ _) (norm_mul_le' _ _))))
          _ ≤ σ + (2 * σ + π * 2 ^ k) := by gcongr
          _ = 3 * σ + 2 ^ k * π := by ring
      have h2k : (2 : ℝ) ^ k ≤ 6 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have h23 : (2 : ℝ) ^ k * 3 ^ k = 6 ^ k := by rw [← mul_pow]; norm_num
      calc ‖cm (rndM b (p.2.get + p.1.get * p.2.get)) - (S + P * S)‖
          ≤ ‖cm (rndM b (p.2.get + p.1.get * p.2.get)) - cm (p.2.get + p.1.get * p.2.get)‖ +
              ‖cm (p.2.get + p.1.get * p.2.get) - (S + P * S)‖ := by
            have := norm_add_le (cm (rndM b (p.2.get + p.1.get * p.2.get)) - cm (p.2.get + p.1.get * p.2.get))
              (cm (p.2.get + p.1.get * p.2.get) - (S + P * S))
            rwa [sub_add_sub_cancel] at this
        _ ≤ ρ + (3 * σ + 2 ^ k * π) := add_le_add hr h2
        _ ≤ ((6 : ℝ) ^ (k + 1) - 1) * ρ := by
            simp only [π, σ]
            rw [pow_succ]
            have e3 : (2 : ℝ) ^ k * ((3 ^ k - 1) * ρ) = (6 ^ k - 2 ^ k) * ρ := by
              rw [← h23]; ring
            rw [e3]
            nlinarith

/-- **The approximate inverse**: for `(4/d) I ⪯ Q ⪯ I`, `k` rounded doublings give
`‖S̃_k - Q⁻¹‖ ≤ 6^k ρ + (d/4) exp(-4·2^k/d)` with `ρ = 2s·2^{-b}`, provided `3^k ρ ≤ 1`. -/
theorem neuInv_err {Q : Matrix (Fin s) (Fin s) QC} {d : ℝ} (hd : 4 ≤ d)
    (hlo : (4 / d) • (1 : Matrix (Fin s) (Fin s) ℂ) ≤ cm Q) (hup : cm Q ≤ 1) (b k : ℕ)
    (hρ : (3 : ℝ) ^ k * ((s + s) * (1 / 2) ^ b) ≤ 1) :
    ‖cm (neuInv b k Q).get - (cm Q)⁻¹‖ ≤
      (6 : ℝ) ^ k * ((s + s) * (1 / 2) ^ b) + d / 4 * Real.exp (-4 * (2 ^ k : ℕ) / d) := by
  have hd0 : 0 < d := by linarith
  have hE : cm (1 - Q) = 1 - cm Q := by rw [cm_sub, cm_one]
  have h0 : 0 ≤ 1 - cm Q := sub_nonneg.2 hup
  have h1 : 1 - cm Q ≤ (1 - 4 / d) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
    rw [sub_smul, one_smul]
    exact sub_le_sub_left hlo 1
  have hc0 : 0 ≤ 1 - 4 / d := by rw [sub_nonneg, div_le_one hd0]; exact hd
  have hEn : ‖cm (1 - Q)‖ ≤ 1 := by
    rw [hE]
    exact (norm_le_of_nonneg_of_le h0 hc0 h1).trans (by linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 4) hd0.le])
  obtain ⟨-, hS⟩ := neuDouble_err b (1 - Q) hEn k hρ
  rw [hE] at hS
  have hN := neumann_inverse_approx hd h0 h1 (2 ^ k)
  have h6 : (0 : ℝ) ≤ (s + s) * (1 / 2) ^ b := by positivity
  calc ‖cm (neuInv b k Q).get - (cm Q)⁻¹‖
      ≤ ‖cm (neuInv b k Q).get - ∑ a ∈ Finset.range (2 ^ k), (1 - cm Q) ^ a‖ +
          ‖(cm Q)⁻¹ - ∑ a ∈ Finset.range (2 ^ k), (1 - cm Q) ^ a‖ := by
        have := norm_add_le (cm (neuInv b k Q).get - ∑ a ∈ Finset.range (2 ^ k), (1 - cm Q) ^ a)
          (∑ a ∈ Finset.range (2 ^ k), (1 - cm Q) ^ a - (cm Q)⁻¹)
        rw [sub_add_sub_cancel, norm_sub_rev (∑ a ∈ Finset.range (2 ^ k), (1 - cm Q) ^ a)] at this
        exact this
    _ ≤ ((6 : ℝ) ^ k - 1) * ((s + s) * (1 / 2) ^ b) + d / 4 * Real.exp (-4 * (2 ^ k : ℕ) / d) :=
        add_le_add hS hN
    _ ≤ _ := by nlinarith

end Exec

end LinearQuerySynthesis
