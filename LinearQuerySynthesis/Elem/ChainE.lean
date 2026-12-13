/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.LevelE

/-!
# The levels of the equal-register construction in elementary gates: the chain

* `LevelSpecE.mono`: weaker accuracy, smaller tolerance, larger counts.
* `nRmax`: the register wires of the top level (the terminal's and `J` stages' encoder registers).
* **`levelSpecE_chain`**: the induction over the stages, the elementary error growing by
  `18 (L + 1) qftErr(η, k) + 12 ε_P` per stage from `tErr (tUnErr pp d₀ η) 26`, the register wires
  by `cEW`, the pool wires by `poolB` and the gates by `stGB` at the register width `nRmax`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

theorem LevelSpecE.mono {J L K₁ KW i d w nR nP g nR' nP' g' : ℕ} {α α' τ τ' ε : ℝ}
    (h : LevelSpecE J L K₁ KW i d α w τ ε nR nP g) (hα : α ≤ α') (hτ : τ' ≤ τ)
    (hR : nR ≤ nR') (hP : nP ≤ nP') (hg : g ≤ g') :
    LevelSpecE J L K₁ KW i d α' w τ' ε nR' nP' g' := by
  obtain ⟨V, R, RW, WR, WP, iV, jV, nV, eV, iR, jR, nR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀,
    a₀, c, wd, NE, ci, e, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨V, R, RW, WR, WP, iV, jV, nV, eV, iR, jR, nR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀,
    a₀, c, wd, NE, ci, e, h0, h1, h2, h3, h4, fun U hU U' hU' => (h5 U hU U' (hU'.trans hτ)).trans hα,
    h6, h7, h8, h9.trans hR, h10.trans hP, h11.trans hg⟩

section Chain

variable {J L : ℕ}

/-- The register wires of the top level: the terminal's and `J` stages' encoder registers. -/
noncomputable abbrev nRmax (pp : PPar) (k L mb J : ℕ) : ℕ :=
  Fintype.card (TWr pp) + J * cEW pp k L mb

/-- **The induction over the stages in elementary gates**: as `levelSpecF_chain`, with the
elementary error `tErr (tUnErr pp d₀ η) 26 + i (18 (L + 1) qftErr(η, k) + 12 ε_P)` at level `i`,
`|TWr| + i·cEW` register wires, `|TPool| + i·poolB` pool wires and `trmB + i·stGB` gates (the
stage counts at the register width `nRmax` of the top level). -/
theorem levelSpecE_chain (pp : PPar) (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    (hK : 0 < pp.K₁) {wd : ℝ → List OG} {ηr : ℝ} (hwd : WordsOK wd ηr) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) {k mb : ℕ}
    (hmb : L + 1 ≤ 2 ^ mb) (hmbK : mb ≤ pp.K₁) {D : ℕ → ℕ} {Nmax : ℕ} (hD0 : 1 ≤ D 0)
    (hD0' : D 0 < 256) (hstep : ∀ i < J, 256 ≤ D (i + 1) ∧ D (i + 1) = D i + D (i + 1) / 128)
    (hDmax : ∀ i ≤ J, D i ≤ Nmax) {P : ℕ} (hP : P.Prime) (hNP : Nmax < P) (hLP : L < P)
    (hM : L * (P - 1) < 2 ^ k) (hL1 : 1 ≤ L) (hLM : 2 * L < 2 ^ k) {η δ τ₀ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) (hτ₀ : 0 ≤ τ₀) (hτ1 : τ₀ ≤ 1 / 16) (hτ3 : 2 * ((L : ℝ) + 1) ^ 2 * τ₀ ≤ 1 / 3)
    (hδτ : δ + 2 * ((L : ℝ) + 1) ^ 2 * τ₀ ≤ η / 8)
    (hK₁ : 2 * (L + 1) * Nmax ≤ 2 ^ pp.K₁) (hK' : Nmax + L ≤ 2 ^ pp.K₁)
    (h2Q : 2 * pp.Qn ≤ 2 ^ pp.KW) (hQ : 8 * (2 ^ pp.K₁ : ℝ) / δ ^ 2 ≤ pp.Qn)
    (hBB : 2 * Real.pi / δ ≤ pp.Bn) :
    ∀ i ≤ J, LevelSpecE J L pp.K₁ pp.KW i (D i)
      (ampLip 26 * (δ + τ₀ / 2) + i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)))
      (4 * pp.K₁ + 2 * pp.KW + 1 + i * (6 * pp.K₁ + 4 * pp.KW + 1 + k * (L + 1)))
      (τ₀ * (1 / 16) ^ i)
      (tErr (tUnErr pp (D 0) ηr) 26 + i * (18 * ((L + 1) * qftErr ηr k) + 12 * pErrS pp ηr))
      (Fintype.card (TWr pp) + i * cEW pp k L mb)
      (Fintype.card (TPool pp) + i * poolB pp k L mb (nRmax pp k L mb J))
      (trmB pp (D 0) Lw 26 + i * stGB pp k L mb Lw (nRmax pp k L mb J)) := by
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  have hLsq : (0 : ℝ) ≤ 2 * ((L : ℝ) + 1) ^ 2 := by positivity
  intro i
  induction i with
  | zero =>
    intro _
    have hKT : 2 * D 0 ≤ 2 ^ pp.K₁ := by
      have := hDmax 0 (Nat.zero_le _)
      calc 2 * D 0 ≤ 2 * (L + 1) * Nmax := by nlinarith
        _ ≤ 2 ^ pp.K₁ := hK₁
    have hdL : D 0 + L ≤ 2 ^ pp.K₁ := le_trans (by have := hDmax 0 (Nat.zero_le _); omega) hK'
    simpa using levelSpecE_zero (J := J) (L := L) pp hp hKh hb hK hwd hwL hD0 hD0' hδ
      (by linarith) hKT hdL h2Q hQ hBB
  | succ i ih =>
    intro hi
    obtain ⟨h256, hDs⟩ := hstep i (by omega)
    have hDi := hDmax i (by omega)
    have hDi1 := hDmax (i + 1) hi
    have hα : 0 ≤ ampLip 26 * (δ + τ₀ / 2) + i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)) := by
      positivity
    have hp1 : ((1 : ℝ) / 16) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hτle : τ₀ * (1 / 16) ^ (i + 1) ≤ τ₀ := mul_le_of_le_one_right hτ₀ hp1
    have h := levelSpecE_succ pp hp hKh hb hwd hwL (P := P) (k := k) (mb := mb)
      (s := D (i + 1) / 128) (τ := τ₀ * (1 / 16) ^ (i + 1)) (ih (by omega)) hi
      (by rw [← hDs]; exact h256) (by rw [← hDs])
      hP (by have := Nat.div_le_self (D (i + 1)) 128; omega) hLP hM hL1 hLM hη
      (by calc 2 * (L + 1) * D i ≤ 2 * (L + 1) * Nmax := Nat.mul_le_mul_left _ hDi
              _ ≤ 2 ^ pp.K₁ := hK₁)
      (by rw [← hDs]; omega) h2Q hmb hmbK hδ hQ hBB hα (hτle.trans hτ1)
      (le_of_eq (by rw [pow_succ]; ring))
      ((mul_le_mul_of_nonneg_left hτle hLsq).trans hτ3)
      (by have := mul_le_mul_of_nonneg_left hτle hLsq; linarith)
    rw [← hDs] at h
    have hRi : Fintype.card (TWr pp) + i * cEW pp k L mb ≤ nRmax pp k L mb J :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have h' := h.mono le_rfl le_rfl
      (nR' := Fintype.card (TWr pp) + (i + 1) * cEW pp k L mb) (le_of_eq (by
        generalize cEW pp k L mb = a
        generalize Fintype.card (TWr pp) = c
        ring))
      (nP' := Fintype.card (TPool pp) + (i + 1) * poolB pp k L mb (nRmax pp k L mb J))
      (by
        have h1 := poolB_mono pp k L mb hRi
        generalize poolB pp k L mb (Fintype.card (TWr pp) + i * cEW pp k L mb) = a at h1 ⊢
        generalize poolB pp k L mb (nRmax pp k L mb J) = b at h1 ⊢
        generalize Fintype.card (TPool pp) = c
        rw [Nat.succ_mul]
        omega)
      (g' := trmB pp (D 0) Lw 26 + (i + 1) * stGB pp k L mb Lw (nRmax pp k L mb J))
      (by
        have h1 := stGB_mono pp k L mb Lw hRi
        generalize stGB pp k L mb Lw (Fintype.card (TWr pp) + i * cEW pp k L mb) = a at h1 ⊢
        generalize stGB pp k L mb Lw (nRmax pp k L mb J) = b at h1 ⊢
        generalize trmB pp (D 0) Lw 26 = c
        rw [Nat.succ_mul]
        omega)
    convert h' using 1
    · push_cast; ring
    · ring
    · rw [stErr_eq]; push_cast; ring

end Chain

end Elem

end LinearQuerySynthesis
