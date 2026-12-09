/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Amplification
import LinearQuerySynthesis.Feedback
import LinearQuerySynthesis.Terminal

/-!
# The terminal circuit and its error budget (Appendix E)

Let `U` be any unitary, `ι, υ` isometric ports and `B = υ† U ι` the actual (unamplified) block.
One round is `-U S₀ U† S_G`, i.e. `-groverIterate U ι υ`.

* `negGrover_pow_mul`: after `j` rounds, `(-G)^j U ι = (Uι) a_j(B†B) + υ B b_j(B†B)` for explicit
  polynomials `a_j, b_j` (`ampPair`).
* `block_after_rounds`: the compressed block after `q` rounds is `B^{(q)} = B c_q(B†B)` with
  `c_q = a_q + b_q`, i.e. `B^{(q)} = ∑_m a_m B(B†B)^m` with `p_q(x) = x c_q(x²) = ∑ a_m x^{2m+1}`
  (`polyBlock_eq_sum`).
* `ampPoly_succ_succ`: the recurrence `p_{j+1} = 2(1-2x²)p_j - p_{j-1}`; `ampPoly_sin`:
  `p_q(sin θ) = sin((2q+1)θ)`.
* `polyBlock_lipschitz`: for contractions, `‖B^{(q)} - B_*^{(q)}‖ ≤ L_q ‖B - B_*‖` with
  `L_q = ∑_m (2m+1)|a_m|` (`ampLip`), by telescoping each alternating word.
* `terminal_robust`: if `‖B - sin θ · U₀‖ ≤ ν` with `θ = π/(4q+2)` and `U₀` an isometry, then
  the actual terminal compressed block after `q` rounds is within `L_q ν` of `U₀`.
* `terminal_q26`: `q = 26` satisfies `q ≥ π√d/2` for every `1 ≤ d < 256`, and `2(2q+1) = 106`.
* `ampLip_le`: `L_q ≤ 2(q+1)(2q+1)·7^q`, from `|coeff| ≤ 7^j` for `a_j, b_j` and `deg ≤ j`;
  `ampLip_26_le`: `L_{26} + 8 ≤ 2^{85}`.
-/

open scoped Matrix Matrix.Norms.L2Operator
open Polynomial

namespace LinearQuerySynthesis

open Matrix

/-- The pair `(a_j, b_j)`: `a_{j+1} = (1 - 4X) a_j - 2X b_j`, `b_{j+1} = 2a_j + b_j`. -/
noncomputable def ampPair : ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (1, 0)
  | j + 1 => ((1 - C 4 * X) * (ampPair j).1 - C 2 * X * (ampPair j).2,
      C 2 * (ampPair j).1 + (ampPair j).2)

/-- `c_j = a_j + b_j`, so that `p_j(x) = x c_j(x²)`. -/
noncomputable def ampPoly (j : ℕ) : Polynomial ℂ := (ampPair j).1 + (ampPair j).2

/-- The terminal Lipschitz constant `L_q = ∑_m (2m+1)|a_m|`. -/
noncomputable def ampLip (q : ℕ) : ℝ :=
  ∑ m ∈ Finset.range ((ampPoly q).natDegree + 1), (2 * m + 1) * ‖(ampPoly q).coeff m‖

theorem ampPoly_zero : ampPoly 0 = 1 := by simp [ampPoly, ampPair]

theorem ampPoly_one : ampPoly 1 = C 3 - C 4 * X := by
  simp only [ampPoly, ampPair, map_ofNat]
  ring

/-- `p_{j+1} = 2(1 - 2x²) p_j - p_{j-1}` in the variable `X = x²`. -/
theorem ampPoly_succ_succ (j : ℕ) :
    ampPoly (j + 2) = C 2 * (1 - C 2 * X) * ampPoly (j + 1) - ampPoly j := by
  simp only [ampPoly, ampPair, map_ofNat]
  ring

/-- `p_j(sin θ) = sin θ · c_j(sin² θ) = sin((2j+1)θ)`. -/
theorem ampPoly_sin (θ : ℝ) (j : ℕ) :
    (Real.sin θ : ℂ) * (ampPoly j).eval ((Real.sin θ : ℂ) ^ 2) =
      (Real.sin ((2 * j + 1) * θ) : ℂ) := by
  have key : ∀ j : ℕ,
      (Real.sin θ : ℂ) * (ampPoly j).eval ((Real.sin θ : ℂ) ^ 2) =
          (Real.sin ((2 * j + 1) * θ) : ℂ) ∧
        (Real.sin θ : ℂ) * (ampPoly (j + 1)).eval ((Real.sin θ : ℂ) ^ 2) =
          (Real.sin ((2 * (j + 1 : ℕ) + 1) * θ) : ℂ) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simp [ampPoly_zero], ?_⟩
      rw [ampPoly_one]
      simp only [eval_sub, eval_C, eval_mul, eval_X]
      have : Real.sin ((2 * (1 : ℝ) + 1) * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by
        rw [show (2 * (1 : ℝ) + 1) * θ = 3 * θ by ring, Real.sin_three_mul]
      push_cast [this]; ring
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [ampPoly_succ_succ]
      simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one]
      have e1 := ih.1
      have e2 := ih.2
      -- `sin((2j+5)θ) = 2 cos(2θ) sin((2j+3)θ) - sin((2j+1)θ)`
      have trig : Real.sin ((2 * ((j + 1 + 1 : ℕ) : ℝ) + 1) * θ) =
          2 * (1 - 2 * Real.sin θ ^ 2) * Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * θ) -
            Real.sin ((2 * (j : ℝ) + 1) * θ) := by
        have hc : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := Real.cos_two_mul' θ ▸ by
          rw [Real.cos_sq']; ring
        have ha := Real.sin_add ((2 * ((j + 1 : ℕ) : ℝ) + 1) * θ) (2 * θ)
        have hb := Real.sin_sub ((2 * ((j + 1 : ℕ) : ℝ) + 1) * θ) (2 * θ)
        have e3 : (2 * ((j + 1 + 1 : ℕ) : ℝ) + 1) * θ = (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ + 2 * θ := by
          push_cast; ring
        have e4 : (2 * (j : ℝ) + 1) * θ = (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ - 2 * θ := by
          push_cast; ring
        rw [e3, e4, ha, hb, ← hc]; ring
      have : (Real.sin θ : ℂ) * ((2 : ℂ) * (1 - 2 * (Real.sin θ : ℂ) ^ 2) *
          (ampPoly (j + 1)).eval ((Real.sin θ : ℂ) ^ 2) - (ampPoly j).eval ((Real.sin θ : ℂ) ^ 2)) =
          (2 : ℂ) * (1 - 2 * (Real.sin θ : ℂ) ^ 2) *
            ((Real.sin θ : ℂ) * (ampPoly (j + 1)).eval ((Real.sin θ : ℂ) ^ 2)) -
          (Real.sin θ : ℂ) * (ampPoly j).eval ((Real.sin θ : ℂ) ^ 2) := by ring
      rw [this, e2, e1, trig]
      push_cast; ring
  exact (key j).1

section Structural

variable {X A O : Type*} [Fintype X] [Fintype A] [Fintype O] [DecidableEq X] [DecidableEq A]
  [DecidableEq O]

/-- One round on an isometry `K`: `-(I - 2KK†)(I - 2υυ†) K = K - 4 K B†B + 2 υ B`, `B = υ†K`. -/
theorem negRefl_mul_K {K : Matrix X A ℂ} {υ : Matrix X O ℂ} (hK : Kᴴ * K = 1) :
    -((1 - (2 : ℂ) • (K * Kᴴ)) * (1 - (2 : ℂ) • (υ * υᴴ))) * K =
      K - (4 : ℂ) • (K * ((υᴴ * K)ᴴ * (υᴴ * K))) + (2 : ℂ) • (υ * (υᴴ * K)) := by
  have hB : (υᴴ * K)ᴴ = Kᴴ * υ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hB]
  simp only [Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hK, smul_sub, smul_smul]
  module

/-- `-(I - 2KK†)(I - 2υυ†) υ = υ - 2 K B†`. -/
theorem negRefl_mul_υ (K : Matrix X A ℂ) {υ : Matrix X O ℂ} (hυ : υᴴ * υ = 1) :
    -((1 - (2 : ℂ) • (K * Kᴴ)) * (1 - (2 : ℂ) • (υ * υᴴ))) * υ =
      υ - (2 : ℂ) • (K * (υᴴ * K)ᴴ) := by
  have hB : (υᴴ * K)ᴴ = Kᴴ * υ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hB]
  simp only [Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hυ, smul_sub, smul_smul]
  module

/-- **After `j` rounds**: `(-G)^j K = K a_j(B†B) + υ B b_j(B†B)`. -/
theorem negRefl_pow_mul {K : Matrix X A ℂ} {υ : Matrix X O ℂ} (hK : Kᴴ * K = 1)
    (hυ : υᴴ * υ = 1) (j : ℕ) :
    (-((1 - (2 : ℂ) • (K * Kᴴ)) * (1 - (2 : ℂ) • (υ * υᴴ)))) ^ j * K =
      K * aeval ((υᴴ * K)ᴴ * (υᴴ * K)) (ampPair j).1 +
        υ * ((υᴴ * K) * aeval ((υᴴ * K)ᴴ * (υᴴ * K)) (ampPair j).2) := by
  induction j with
  | zero => simp [ampPair]
  | succ j ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_add, ← Matrix.mul_assoc _ K,
      ← Matrix.mul_assoc _ υ, negRefl_mul_K hK, negRefl_mul_υ K hυ]
    simp only [ampPair, map_add, map_sub, map_mul, aeval_C, aeval_X, map_one,
      Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc]
    module

theorem negGrover_pow_mul {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) {ι : Matrix X A ℂ}
    {υ : Matrix X O ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) (j : ℕ) :
    (-groverIterate U ι υ) ^ j * (U * ι) =
      (U * ι) * aeval ((υᴴ * (U * ι))ᴴ * (υᴴ * (U * ι))) (ampPair j).1 +
        υ * ((υᴴ * (U * ι)) * aeval ((υᴴ * (U * ι))ᴴ * (υᴴ * (U * ι))) (ampPair j).2) := by
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  have hKK : (U * ι)ᴴ * (U * ι) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul, hι]
  exact negRefl_pow_mul hKK hυ j

/-- **The compressed block after `q` rounds** is `B^{(q)} = B c_q(B†B)`. -/
theorem block_after_rounds {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) {ι : Matrix X A ℂ}
    {υ : Matrix X O ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) (q : ℕ) :
    υᴴ * ((-groverIterate U ι υ) ^ q * (U * ι)) =
      (υᴴ * U * ι) * aeval ((υᴴ * U * ι)ᴴ * (υᴴ * U * ι)) (ampPoly q) := by
  rw [negGrover_pow_mul hU hι hυ q, Matrix.mul_add, ← Matrix.mul_assoc υᴴ υ, hυ, Matrix.one_mul,
    ampPoly, map_add, Matrix.mul_add]
  simp only [Matrix.mul_assoc]

end Structural

section Lipschitz

variable {A O : Type*} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O]

/-- `B c(B†B) = ∑_m c_m B(B†B)^m`. -/
theorem polyBlock_eq_sum (Bk : Matrix O A ℂ) (p : Polynomial ℂ) :
    Bk * aeval (Bkᴴ * Bk) p =
      ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m • (Bk * (Bkᴴ * Bk) ^ m) := by
  rw [aeval_eq_sum_range, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_smul]

theorem norm_word_le {Bk : Matrix O A ℂ} (hB : ‖Bk‖ ≤ 1) (m : ℕ) : ‖Bk * (Bkᴴ * Bk) ^ m‖ ≤ 1 := by
  have hM : ‖Bkᴴ * Bk‖ ≤ 1 := by rw [norm_conjTranspose_mul_self']; nlinarith [norm_nonneg Bk]
  calc ‖Bk * (Bkᴴ * Bk) ^ m‖ ≤ ‖Bk‖ * ‖(Bkᴴ * Bk) ^ m‖ := norm_mul_le' _ _
    _ ≤ 1 * 1 := by
        gcongr
        exact (norm_pow_le' _ _).trans (pow_le_one₀ (norm_nonneg _) hM)
    _ = 1 := by ring

/-- Telescoping one alternating word with `2m+1` factors. -/
theorem word_lipschitz {Bk Bk' : Matrix O A ℂ} (hB : ‖Bk‖ ≤ 1) (hB' : ‖Bk'‖ ≤ 1) (m : ℕ) :
    ‖Bk * (Bkᴴ * Bk) ^ m - Bk' * (Bk'ᴴ * Bk') ^ m‖ ≤ (2 * m + 1) * ‖Bk - Bk'‖ := by
  have hgram : ‖Bkᴴ * Bk - Bk'ᴴ * Bk'‖ ≤ 2 * ‖Bk - Bk'‖ := by
    have e : Bkᴴ * Bk - Bk'ᴴ * Bk' = Bkᴴ * (Bk - Bk') + (Bk - Bk')ᴴ * Bk' := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖Bkᴴ * (Bk - Bk')‖ ≤ ‖Bk - Bk'‖ := by
      refine (norm_mul_le' _ _).trans ?_; rw [norm_conjTranspose']
      nlinarith [norm_nonneg (Bk - Bk')]
    have h2 : ‖(Bk - Bk')ᴴ * Bk'‖ ≤ ‖Bk - Bk'‖ := by
      refine (norm_mul_le' _ _).trans ?_; rw [norm_conjTranspose']
      nlinarith [norm_nonneg (Bk - Bk')]
    linarith
  have hM : ‖Bkᴴ * Bk‖ ≤ 1 := by rw [norm_conjTranspose_mul_self']; nlinarith [norm_nonneg Bk]
  induction m with
  | zero => simp
  | succ m ih =>
    have e0 : Bk * (Bkᴴ * Bk) ^ (m + 1) = Bk * (Bkᴴ * Bk) ^ m * (Bkᴴ * Bk) := by
      rw [pow_succ, Matrix.mul_assoc]
    have e0' : Bk' * (Bk'ᴴ * Bk') ^ (m + 1) = Bk' * (Bk'ᴴ * Bk') ^ m * (Bk'ᴴ * Bk') := by
      rw [pow_succ, Matrix.mul_assoc]
    rw [e0, e0']
    have e : Bk * (Bkᴴ * Bk) ^ m * (Bkᴴ * Bk) - Bk' * (Bk'ᴴ * Bk') ^ m * (Bk'ᴴ * Bk') =
        (Bk * (Bkᴴ * Bk) ^ m - Bk' * (Bk'ᴴ * Bk') ^ m) * (Bkᴴ * Bk) +
          Bk' * (Bk'ᴴ * Bk') ^ m * (Bkᴴ * Bk - Bk'ᴴ * Bk') := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e]
    have hw' := norm_word_le hB' m
    calc ‖(Bk * (Bkᴴ * Bk) ^ m - Bk' * (Bk'ᴴ * Bk') ^ m) * (Bkᴴ * Bk) +
          Bk' * (Bk'ᴴ * Bk') ^ m * (Bkᴴ * Bk - Bk'ᴴ * Bk')‖
        ≤ ‖Bk * (Bkᴴ * Bk) ^ m - Bk' * (Bk'ᴴ * Bk') ^ m‖ * ‖Bkᴴ * Bk‖ +
            ‖Bk' * (Bk'ᴴ * Bk') ^ m‖ * ‖Bkᴴ * Bk - Bk'ᴴ * Bk'‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le' _ _) (norm_mul_le' _ _))
      _ ≤ (2 * m + 1) * ‖Bk - Bk'‖ * 1 + 1 * (2 * ‖Bk - Bk'‖) := by
          gcongr
      _ = (2 * ((m + 1 : ℕ) : ℝ) + 1) * ‖Bk - Bk'‖ := by push_cast; ring

/-- `‖B^{(q)} - B'^{(q)}‖ ≤ L_q ‖B - B'‖` for contractions. -/
theorem polyBlock_lipschitz {Bk Bk' : Matrix O A ℂ} (hB : ‖Bk‖ ≤ 1) (hB' : ‖Bk'‖ ≤ 1) (q : ℕ) :
    ‖Bk * aeval (Bkᴴ * Bk) (ampPoly q) - Bk' * aeval (Bk'ᴴ * Bk') (ampPoly q)‖ ≤
      ampLip q * ‖Bk - Bk'‖ := by
  rw [polyBlock_eq_sum, polyBlock_eq_sum, ← Finset.sum_sub_distrib, ampLip, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← smul_sub, norm_smul]
  calc ‖(ampPoly q).coeff m‖ * ‖Bk * (Bkᴴ * Bk) ^ m - Bk' * (Bk'ᴴ * Bk') ^ m‖
      ≤ ‖(ampPoly q).coeff m‖ * ((2 * m + 1) * ‖Bk - Bk'‖) :=
        mul_le_mul_of_nonneg_left (word_lipschitz hB hB' m) (norm_nonneg _)
    _ = (2 * m + 1) * ‖(ampPoly q).coeff m‖ * ‖Bk - Bk'‖ := by ring

/-- For the ideal block `B_* = sin θ · U₀` with `U₀†U₀ = I`: `B_*^{(q)} = sin((2q+1)θ) U₀`. -/
theorem polyBlock_ideal {U₀ : Matrix O A ℂ} (hU₀ : U₀ᴴ * U₀ = 1) (θ : ℝ) (q : ℕ) :
    ((Real.sin θ : ℂ) • U₀) * aeval (((Real.sin θ : ℂ) • U₀)ᴴ * ((Real.sin θ : ℂ) • U₀))
      (ampPoly q) = (Real.sin ((2 * q + 1) * θ) : ℂ) • U₀ := by
  have hM : ((Real.sin θ : ℂ) • U₀)ᴴ * ((Real.sin θ : ℂ) • U₀) =
      algebraMap ℂ (Matrix A A ℂ) ((Real.sin θ : ℂ) ^ 2) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hU₀, smul_smul,
      Algebra.algebraMap_eq_smul_one, Complex.star_def, Complex.conj_ofReal, sq]
  rw [hM, aeval_algebraMap_apply, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, mul_comm, coe_aeval_eq_eval, ampPoly_sin]

end Lipschitz

section Terminal

variable {X A O : Type*} [Fintype X] [Fintype A] [Fintype O] [DecidableEq X] [DecidableEq A]
  [DecidableEq O]

/-- **The terminal error budget**. Let the actual unamplified block satisfy
`‖υ†Uι - sin θ · U₀‖ ≤ ν` with `θ = π/(4q+2)`, `U₀` an isometry and `U` any unitary. Then after `q`
ordinary rounds the actual compressed block is within `L_q ν` of `U₀`. -/
theorem terminal_robust {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) {ι : Matrix X A ℂ}
    {υ : Matrix X O ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) {U₀ : Matrix O A ℂ}
    (hU₀ : U₀ᴴ * U₀ = 1) (q : ℕ) {ν : ℝ}
    (hν : ‖υᴴ * U * ι - (Real.sin (Real.pi / (4 * q + 2)) : ℂ) • U₀‖ ≤ ν) :
    ‖υᴴ * ((-groverIterate U ι υ) ^ q * (U * ι)) - U₀‖ ≤ ampLip q * ν := by
  set θ := Real.pi / (4 * q + 2)
  have hB : ‖υᴴ * U * ι‖ ≤ 1 := norm_selectedBlock_le hU hι hυ
  have hB' : ‖(Real.sin θ : ℂ) • U₀‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.sin θ| * ‖U₀‖ ≤ 1 * 1 :=
          mul_le_mul (Real.abs_sin_le_one θ) (norm_le_one_of_isometry hU₀) (norm_nonneg _)
            zero_le_one
      _ = 1 := by ring
  have hexact : ((Real.sin θ : ℂ) • U₀) * aeval (((Real.sin θ : ℂ) • U₀)ᴴ *
      ((Real.sin θ : ℂ) • U₀)) (ampPoly q) = U₀ := by
    rw [polyBlock_ideal hU₀ θ q]
    have : (2 * (q : ℝ) + 1) * θ = Real.pi / 2 := by simp only [θ]; field_simp; ring
    rw [this, Real.sin_pi_div_two]; simp
  rw [block_after_rounds hU hι hυ q]
  conv_lhs => rw [← hexact]
  have hL : 0 ≤ ampLip q := Finset.sum_nonneg fun m _ => by positivity
  exact (polyBlock_lipschitz hB hB' q).trans (mul_le_mul_of_nonneg_left hν hL)

/-- "Choose `ν ≤ η/max(1, L_q)`": the terminal compressed error is then at most `η`. -/
theorem terminal_error_le {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) {ι : Matrix X A ℂ}
    {υ : Matrix X O ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) {U₀ : Matrix O A ℂ}
    (hU₀ : U₀ᴴ * U₀ = 1) (q : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hν : ‖υᴴ * U * ι - (Real.sin (Real.pi / (4 * q + 2)) : ℂ) • U₀‖ ≤ η / max 1 (ampLip q)) :
    ‖υᴴ * ((-groverIterate U ι υ) ^ q * (U * ι)) - U₀‖ ≤ η := by
  refine (terminal_robust hU hι hυ hU₀ q hν).trans ?_
  have hm : 0 < max 1 (ampLip q) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [mul_div_assoc', div_le_iff₀ hm, mul_comm η]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hη

end Terminal

/-- The choice `q = 26`: `q ≥ π√d/2` for every `d < 256`, so the attenuation `2√d sin θ` lies in
`(0, 1]`; the terminal uses `2(2q+1) = 106` queries. -/
theorem terminal_q26 {d : ℕ} (hd1 : 1 ≤ d) (hd : d < 256) :
    Real.pi * Real.sqrt d / 2 ≤ (26 : ℕ) ∧
      0 < 2 * Real.sqrt d * Real.sin (Real.pi / (4 * (26 : ℕ) + 2)) ∧
      2 * Real.sqrt d * Real.sin (Real.pi / (4 * (26 : ℕ) + 2)) ≤ 1 ∧ 2 * (2 * 26 + 1) = 106 := by
  have h := terminal_rounds_le hd
  have hle : Real.pi * Real.sqrt d / 2 ≤ (26 : ℕ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast h)
  obtain ⟨-, -, h3, h4⟩ := terminal_amplitude hd1 hle
  exact ⟨hle, h3, h4, rfl⟩

section LipBound

/-! ### An explicit bound on the terminal Lipschitz constant -/

theorem ampPair_coeff_bound (j : ℕ) : ∀ m : ℕ,
    ‖(ampPair j).1.coeff m‖ ≤ 7 ^ j ∧ ‖(ampPair j).2.coeff m‖ ≤ 7 ^ j ∧
    (j < m → (ampPair j).1.coeff m = 0 ∧ (ampPair j).2.coeff m = 0) := by
  induction j with
  | zero =>
    intro m
    simp only [ampPair, pow_zero]
    rcases m with _ | m
    · simp
    · simp [Polynomial.coeff_one]
  | succ j ih =>
    intro m
    have hX : ∀ (q : Polynomial ℂ), (∀ m, ‖q.coeff m‖ ≤ 7 ^ j) →
        ∀ m, ‖(X * q).coeff m‖ ≤ 7 ^ j := by
      intro q hq m
      rcases m with _ | m
      · simp
      · rw [coeff_X_mul]; exact hq m
    have hXz : ∀ (q : Polynomial ℂ), (∀ m, j < m → q.coeff m = 0) →
        ∀ m, j + 1 < m → (X * q).coeff m = 0 := by
      intro q hq m hm
      rcases m with _ | m
      · omega
      · rw [coeff_X_mul]; exact hq m (by omega)
    have e1 : (ampPair (j + 1)).1 =
        (ampPair j).1 - C 4 * (X * (ampPair j).1) - C 2 * (X * (ampPair j).2) := by
      simp only [ampPair]; ring
    have e2 : (ampPair (j + 1)).2 = C 2 * (ampPair j).1 + (ampPair j).2 := by simp only [ampPair]
    rw [e1, e2]
    simp only [coeff_sub, coeff_add, coeff_C_mul]
    have ha : ∀ m, ‖(ampPair j).1.coeff m‖ ≤ 7 ^ j := fun m => (ih m).1
    have hb : ∀ m, ‖(ampPair j).2.coeff m‖ ≤ 7 ^ j := fun m => (ih m).2.1
    have haz : ∀ m, j < m → (ampPair j).1.coeff m = 0 := fun m hm => ((ih m).2.2 hm).1
    have hbz : ∀ m, j < m → (ampPair j).2.coeff m = 0 := fun m hm => ((ih m).2.2 hm).2
    have hXa := hX _ ha m
    have hXb := hX _ hb m
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    set a := (ampPair j).1.coeff m with hadef
    set xa := (X * (ampPair j).1).coeff m with hxadef
    set xb := (X * (ampPair j).2).coeff m with hxbdef
    set b := (ampPair j).2.coeff m with hbdef
    have hA : ‖a‖ ≤ 7 ^ j := ha m
    have hB : ‖b‖ ≤ 7 ^ j := hb m
    have hpos : (0 : ℝ) ≤ 7 ^ j := by positivity
    have k1 : ‖a - 4 * xa - 2 * xb‖ ≤ 7 ^ (j + 1) := by
      have t1 : ‖a - 4 * xa - 2 * xb‖ ≤ ‖a‖ + ‖(4 : ℂ) * xa‖ + ‖(2 : ℂ) * xb‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      rw [norm_mul, norm_mul, h4, h2] at t1
      rw [pow_succ]
      linarith
    have k2 : ‖2 * a + b‖ ≤ 7 ^ (j + 1) := by
      have t1 : ‖2 * a + b‖ ≤ ‖(2 : ℂ) * a‖ + ‖b‖ := norm_add_le _ _
      rw [norm_mul, h2] at t1
      rw [pow_succ]
      linarith
    refine ⟨k1, k2, ?_⟩
    intro hm
    rw [hadef, hxadef, hxbdef, hbdef, haz m (by omega), hbz m (by omega), hXz _ haz m hm,
      hXz _ hbz m hm]
    simp

theorem ampPoly_coeff_bound (q m : ℕ) : ‖(ampPoly q).coeff m‖ ≤ 2 * 7 ^ q := by
  have h := ampPair_coeff_bound q m
  rw [ampPoly, coeff_add]
  calc ‖(ampPair q).1.coeff m + (ampPair q).2.coeff m‖
      ≤ ‖(ampPair q).1.coeff m‖ + ‖(ampPair q).2.coeff m‖ := norm_add_le _ _
    _ ≤ 7 ^ q + 7 ^ q := add_le_add h.1 h.2.1
    _ = 2 * 7 ^ q := by ring

theorem ampPoly_natDegree_le (q : ℕ) : (ampPoly q).natDegree ≤ q := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have h := (ampPair_coeff_bound q m).2.2 hm
  rw [ampPoly, coeff_add, h.1, h.2, add_zero]

/-- An explicit bound on the terminal Lipschitz constant: `L_q ≤ 2(q+1)(2q+1)·7^q`. -/
theorem ampLip_le (q : ℕ) : ampLip q ≤ 2 * (q + 1) * (2 * q + 1) * 7 ^ q := by
  unfold ampLip
  calc ∑ m ∈ Finset.range ((ampPoly q).natDegree + 1), (2 * (m : ℝ) + 1) * ‖(ampPoly q).coeff m‖
      ≤ ∑ m ∈ Finset.range (q + 1), (2 * (m : ℝ) + 1) * ‖(ampPoly q).coeff m‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => by positivity
        exact Finset.range_subset_range.2 (by have := ampPoly_natDegree_le q; omega)
    _ ≤ ∑ m ∈ Finset.range (q + 1), (2 * (q : ℝ) + 1) * (2 * 7 ^ q) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmq : (m : ℝ) ≤ q := by
          have := Finset.mem_range.1 hm; exact_mod_cast (by omega : m ≤ q)
        exact mul_le_mul (by linarith) (ampPoly_coeff_bound q m) (norm_nonneg _) (by positivity)
    _ = 2 * (q + 1) * (2 * q + 1) * 7 ^ q := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem ampLip_26_le : ampLip 26 + 8 ≤ (2 : ℝ) ^ 85 := by
  have h := ampLip_le 26
  norm_num at h ⊢
  linarith

end LipBound

end LinearQuerySynthesis
