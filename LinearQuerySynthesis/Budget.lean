/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Synthesis

/-!
# Error budgets and counts (Appendices D.2 and E)

* `clean_adjoint_estimate`: `‖⟨0|W† - ⟨φ|‖ = ‖W|0⟩ - |φ⟩‖`, valid as a functional on all
  inputs.
* `telescope_two`, `encoder_budget`: four clean-side factors with errors `η/8`
  change the selected block by at most `4(η/8)`, so `‖2K₀ - T‖ ≤ η` (`two_K0_sub_le`).
* `child_block_error`: the child's compressed block is block diagonal over the
  phase, and its error is the largest block error; no factor for the number of histories.
* `stage_bound_coherent`: `stage_bound` with the child hypothesis stated history by history.
* `final_accuracy_global`: `256` in place of `128` gives `α₀ ≤ e/8`, and then
  `4√2 α₀ ≤ e` for the joint data and returned work (`global_cleaning_error`).
* `query_count`: `26` queries per level and `106` at the terminal give `26J + 106`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

section Budget

variable {X₀ X₁ X₂ X₃ X₄ : Type*} [Fintype X₀] [Fintype X₁] [Fintype X₂] [Fintype X₃]
  [Fintype X₄] [DecidableEq X₀] [DecidableEq X₁] [DecidableEq X₂] [DecidableEq X₃]
  [DecidableEq X₄]

/-- The clean-adjoint estimate: the row functional `⟨0|W†` differs from `⟨φ|` by exactly the
clean-input state error of `W`. -/
theorem clean_adjoint_estimate (W : Matrix X₀ X₀ ℂ) (e₀ φ : Matrix X₀ Unit ℂ) :
    ‖e₀ᴴ * Wᴴ - φᴴ‖ = ‖W * e₀ - φ‖ := by
  rw [← conjTranspose_mul, ← conjTranspose_sub, norm_conjTranspose']

theorem telescope_two {P₁ Q₁ : Matrix X₁ X₀ ℂ} {P₂ Q₂ : Matrix X₂ X₁ ℂ} (hP₂ : ‖P₂‖ ≤ 1)
    (hQ₁ : ‖Q₁‖ ≤ 1) : ‖P₂ * P₁ - Q₂ * Q₁‖ ≤ ‖P₁ - Q₁‖ + ‖P₂ - Q₂‖ := by
  have e : P₂ * P₁ - Q₂ * Q₁ = P₂ * (P₁ - Q₁) + (P₂ - Q₂) * Q₁ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖P₂ * (P₁ - Q₁)‖ ≤ ‖P₂‖ * ‖P₁ - Q₁‖ := norm_mul_le' _ _
      _ ≤ 1 * ‖P₁ - Q₁‖ := by gcongr
      _ = _ := one_mul _
  · calc ‖(P₂ - Q₂) * Q₁‖ ≤ ‖P₂ - Q₂‖ * ‖Q₁‖ := norm_mul_le' _ _
      _ ≤ ‖P₂ - Q₂‖ * 1 := by gcongr
      _ = _ := mul_one _

/-- **The encoder budget**: column state, inverse transform, row functional and forward
transform, each a contraction with error at most `ε` from its ideal (contractive) counterpart. -/
theorem encoder_budget {P₁ Q₁ : Matrix X₁ X₀ ℂ} {P₂ Q₂ : Matrix X₂ X₁ ℂ} {P₃ Q₃ : Matrix X₃ X₂ ℂ}
    {P₄ Q₄ : Matrix X₄ X₃ ℂ} (hP₂ : ‖P₂‖ ≤ 1) (hP₃ : ‖P₃‖ ≤ 1) (hP₄ : ‖P₄‖ ≤ 1)
    (hQ₁ : ‖Q₁‖ ≤ 1) (hQ₂ : ‖Q₂‖ ≤ 1) (hQ₃ : ‖Q₃‖ ≤ 1) {ε : ℝ} (h₁ : ‖P₁ - Q₁‖ ≤ ε)
    (h₂ : ‖P₂ - Q₂‖ ≤ ε) (h₃ : ‖P₃ - Q₃‖ ≤ ε) (h₄ : ‖P₄ - Q₄‖ ≤ ε) :
    ‖P₄ * P₃ * P₂ * P₁ - Q₄ * Q₃ * Q₂ * Q₁‖ ≤ 4 * ε := by
  have hQ21 : ‖Q₂ * Q₁‖ ≤ 1 := (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg Q₂, norm_nonneg Q₁])
  have hQ321 : ‖Q₃ * (Q₂ * Q₁)‖ ≤ 1 :=
    (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg Q₃, norm_nonneg (Q₂ * Q₁)])
  have a1 := telescope_two (P₁ := P₁) (Q₁ := Q₁) (P₂ := P₂) (Q₂ := Q₂) hP₂ hQ₁
  have a2 := telescope_two (P₁ := P₂ * P₁) (Q₁ := Q₂ * Q₁) (P₂ := P₃) (Q₂ := Q₃) hP₃ hQ21
  have a3 := telescope_two (P₁ := P₃ * (P₂ * P₁)) (Q₁ := Q₃ * (Q₂ * Q₁)) (P₂ := P₄) (Q₂ := Q₄)
    hP₄ hQ321
  simp only [Matrix.mul_assoc] at a1 a2 a3 ⊢
  linarith

/-- `‖K₀ - T/2‖ ≤ η/2` is `‖2K₀ - T‖ ≤ η`. -/
theorem two_K0_sub_le {K₀ T : Matrix X₁ X₀ ℂ} {η : ℝ} (h : ‖K₀ - (1 / 2 : ℂ) • T‖ ≤ η / 2) :
    ‖(2 : ℂ) • K₀ - T‖ ≤ η := by
  have e : (2 : ℂ) • K₀ - T = (2 : ℂ) • (K₀ - (1 / 2 : ℂ) • T) := by
    rw [smul_sub, smul_smul]; norm_num
  rw [e, norm_smul]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]; linarith

end Budget

/-- **Coherent control**: the norm of a block-diagonal error is the largest block error. -/
theorem child_block_error {Γ κ : Type*} [Fintype Γ] [Fintype κ] [DecidableEq Γ] [DecidableEq κ]
    {A F : Γ → Matrix κ κ ℂ} {α : ℝ} (hα : 0 ≤ α) (h : ∀ z, ‖A z - F z‖ ≤ α) :
    ‖ctrl A - ctrl F‖ ≤ α := by
  rw [← ctrl_sub]; exact norm_ctrl_le hα h

/-- `stage_bound` with the child hypothesis stated for each phase point `z` of the grid: the
child's compressed block is `⊕_z A_z` and each `A_z` is within `α'` of `F(Z(z))`. -/
theorem stage_bound_coherent {κ : Type*} [Fintype κ] [DecidableEq κ] {s M L P : ℕ} [NeZero M]
    {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) (hL1 : 1 ≤ L) (hLM : 2 * L < M) {Y : Type*} [Fintype Y]
    [DecidableEq Y] {ιD : Matrix Y (κ ⊕ Fin s) ℂ} (hιD : ιDᴴ * ιD = 1)
    {ιG : Matrix Y (Grid M L × κ) ℂ} (hιG : ιGᴴ * ιG = 1) {Uin Uout C : Matrix Y Y ℂ}
    (hUin : Uin ∈ unitaryGroup Y ℂ) (hUout : Uout ∈ unitaryGroup Y ℂ) (hC : ‖C‖ ≤ 1)
    {η α' : ℝ} (hα' : 0 ≤ α')
    (hin : ‖(2 : ℂ) • (ιGᴴ * Uin * ιD) - gridInFieldMap P V L‖ ≤ η)
    (hout : ‖(2 : ℂ) • (ιGᴴ * Uout * ιD) - gridOutFieldMap P V L‖ ≤ η)
    {Achild : Grid M L → Matrix κ κ ℂ} (hchild : ιGᴴ * C * ιG = ctrl Achild)
    (hz : ∀ z, ‖Achild z - feedback V (gridPhase P z)‖ ≤ α') :
    ‖ιDᴴ * ((oaaRound Uout ιD ιG)ᴴ * C * oaaRound Uin ιD ιG) * ιD - V‖ ≤
      α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η) := by
  have hsmall : ‖ιGᴴ * C * ιG - gridCtrlFeedback P V‖ ≤ α' := by
    rw [hchild, gridCtrlFeedback]; exact child_block_error hα' hz
  exact stage_bound hV hD hL1 hLM hιD hιG hUin hUout hC hin hout hsmall

/-- with `256` in place of `128`, `α₀ ≤ e/8`. -/
theorem final_accuracy_global (J : ℕ) (α : ℕ → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hstage : ∀ j < J, α j ≤ α (j + 1) + 16 * ((1 / 2 : ℝ) ^
      (2 * max 1 ⌈Real.logb 2 (256 * (J + 1) / ε) / 2⌉₊) + ε / (256 * (J + 1))))
    (hterm : α J ≤ 16 * (ε / (256 * (J + 1)))) :
    α 0 ≤ ε / 8 := by
  set L := max 1 ⌈Real.logb 2 (256 * (J + 1) / ε) / 2⌉₊
  set η := ε / (256 * (J + 1))
  have hJ : (0 : ℝ) < J + 1 := by positivity
  have hx : (1 : ℝ) ≤ 256 * (J + 1) / ε := by
    rw [le_div_iff₀ hε0]; nlinarith [J.cast_nonneg (α := ℝ)]
  have htr : (1 / 2 : ℝ) ^ (2 * L) ≤ η := by
    have := truncation_choice _ hx
    rwa [one_div_div] at this
  have hrec := recursion_bound α _ J hstage
  have hJc : (J : ℝ) * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)) ≤ J * (32 * η) := by
    apply mul_le_mul_of_nonneg_left _ (J.cast_nonneg); linarith
  have hη : (J + 1 : ℝ) * η = ε / 256 := by simp only [η]; field_simp
  calc α 0 ≤ α J + J * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)) := hrec
    _ ≤ 16 * η + J * (32 * η) := by linarith
    _ ≤ 32 * ((J + 1) * η) := by
        have : (0 : ℝ) ≤ η := by positivity
        nlinarith
    _ = ε / 8 := by rw [hη]; ring

/-- "The diamond distance between the implemented and ideal isometric channels is at most twice the
isometry distance, i.e. `4√2 α₀ ≤ ε`": the arithmetic, from the clean-isometry error `2√2 α₀`. -/
theorem global_cleaning_error {α₀ ε : ℝ} (hε : 0 ≤ ε) (h : α₀ ≤ ε / 8) :
    2 * (2 * Real.sqrt 2 * α₀) ≤ ε := by
  have hs : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rcases le_total 0 α₀ with h0 | h0
  · nlinarith
  · nlinarith

/-- The query count: an unamplified encoder makes `2 + 2` lookups, amplification
uses three copies (`12`), two encoders and the permutation add `26` per level, and the terminal uses
`2(2q+1) = 106` at `q = 26`. With these, the total is `26J + 106`. -/
theorem query_count (J : ℕ) (Q : ℕ → ℕ) (hterm : Q J = 2 * (2 * 26 + 1))
    (hstep : ∀ j < J, Q j = Q (j + 1) + (2 * (3 * (2 + 2)) + 2)) : Q 0 = 26 * J + 106 := by
  have key : ∀ i ≤ J, Q (J - i) = 26 * i + 106 := by
    intro i hi
    induction i with
    | zero => simpa using hterm
    | succ i ih =>
      have h1 := hstep (J - (i + 1)) (by omega)
      have h2 : J - (i + 1) + 1 = J - i := by omega
      rw [h1, h2, ih (by omega)]; ring
  simpa using key J le_rfl

end LinearQuerySynthesis
