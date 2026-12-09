/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Oblivious amplitude amplification (Appendix D.2, Appendix E, Appendix F)

A *port* of a unitary `U` on `ℓ₂(X)` is an isometry `ι : ℓ₂(A) → ℓ₂(X)` (`ι†ι = I`); the
selected block of `U` between ports `ι` and `υ` is `K₀ = υ† U ι`.

* `oaaRound_block`: one round of oblivious amplitude amplification,
  `W = -U (I - 2ιι†) U† (I - 2υυ†) U`, has selected block `3K₀ - 4K₀K₀†K₀` (Appendix D.2: "The
  amplified block is `3K₀ - 4K₀K₀†K₀`. This follows by expanding the two reflections").
* `amplify_scalar`: in terms of a singular value `x` of `2K₀`, `g(x) = (3x - x³)/2` and
  `1 - g(x)² = (1 - x²)²(4 - x²)/4` (eq. (D.24)).
* `clean_error_sq`: for a unitary `W` with selected block `K`,
  `(Wι - υT)†(Wι - υT) = (K - T)†(K - T) + (I - K†K)`, so the clean error is controlled by the
  block error and the leakage `I - K†K`.
* `oaaRound_clean_error`: with `S = 2K₀`, `‖Wι - υT‖² ≤ (‖S - T‖ + ‖I - S†S‖)² + ‖I - S†S‖²`
  (Appendix D.2: "The good block `S + S(I - S†S)/2` differs from `T` by `O(r^{2L} + η)`, and (D.24)
  bounds the leakage amplitude by the same quantity").
* `oaa_exact`: if the selected block is exactly `sin θ · U₀` for an isometry `U₀`, then `q`
  rounds give `(-1)^q (sin((2q+1)θ) υU₀ + cos((2q+1)θ) b)` for an isometry `b` orthogonal to the
  output port; at `θ = π/(4q+2)` the good branch is exactly `(-1)^q υ U₀` (Appendix D.3: "A single
  round of amplitude amplification rotates this component to amplitude one"; Appendix E: terminal
  stage; Theorem F.1: "`q` ordinary amplitude-amplification rounds prepare the normalised
  column").
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

open Matrix

variable {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq A] [DecidableEq B]

/-! ### One round -/

section OneRound

/-- One round of oblivious amplitude amplification: `W = -U (I - 2ιι†) U† (I - 2υυ†) U`. -/
noncomputable def oaaRound (U : Matrix X X ℂ) (ι : Matrix X A ℂ) (υ : Matrix X B ℂ) :
    Matrix X X ℂ :=
  -(U * (1 - (2 : ℂ) • (ι * ιᴴ)) * Uᴴ * (1 - (2 : ℂ) • (υ * υᴴ)) * U)

theorem reflection_mem_unitaryGroup {C : Type*} [Fintype C] [DecidableEq C] {ι : Matrix X C ℂ}
    (hι : ιᴴ * ι = 1) : 1 - (2 : ℂ) • (ι * ιᴴ) ∈ unitaryGroup X ℂ := by
  have hsa : (1 - (2 : ℂ) • (ι * ιᴴ))ᴴ = 1 - (2 : ℂ) • (ι * ιᴴ) := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_mul,
      conjTranspose_conjTranspose]; simp
  have hsq : (1 - (2 : ℂ) • (ι * ιᴴ)) * (1 - (2 : ℂ) • (ι * ιᴴ)) = 1 := by
    have : ι * ιᴴ * (ι * ιᴴ) = ι * ιᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ιᴴ, hι, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, this]
    module
  exact ⟨by rw [star_eq_conjTranspose, hsa, hsq], by rw [star_eq_conjTranspose, hsa, hsq]⟩

theorem oaaRound_mem_unitaryGroup {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ)
    {ι : Matrix X A ℂ} {υ : Matrix X B ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) :
    oaaRound U ι υ ∈ unitaryGroup X ℂ := by
  have hU' : Uᴴ ∈ unitaryGroup X ℂ := by rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU
  have h := (unitaryGroup X ℂ).mul_mem ((unitaryGroup X ℂ).mul_mem ((unitaryGroup X ℂ).mul_mem
    ((unitaryGroup X ℂ).mul_mem hU (reflection_mem_unitaryGroup hι)) hU')
    (reflection_mem_unitaryGroup hυ)) hU
  rw [oaaRound]
  refine ⟨?_, ?_⟩
  · rw [star_neg, neg_mul_neg]; exact h.1
  · rw [star_neg, neg_mul_neg]; exact h.2

/-- **The amplified block** (Appendix D.2): `υ† W ι = 3K₀ - 4K₀K₀†K₀` with `K₀ = υ† U ι`. -/
theorem oaaRound_block {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) {ι : Matrix X A ℂ}
    {υ : Matrix X B ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) :
    υᴴ * oaaRound U ι υ * ι =
      (3 : ℂ) • (υᴴ * U * ι) - (4 : ℂ) • ((υᴴ * U * ι) * (υᴴ * U * ι)ᴴ * (υᴴ * U * ι)) := by
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using hU.2
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  set K := υᴴ * U * ι with hKdef
  have hKc : Kᴴ = ιᴴ * Uᴴ * υ := by
    rw [hKdef, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have h1 : (1 - (2 : ℂ) • (υ * υᴴ)) * (U * ι) = U * ι - (2 : ℂ) • (υ * K) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hKdef]
    simp only [Matrix.mul_assoc]
  have h2 : Uᴴ * (U * ι - (2 : ℂ) • (υ * K)) = ι - (2 : ℂ) • (Uᴴ * υ * K) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hUU', Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  have h3 : (1 - (2 : ℂ) • (ι * ιᴴ)) * (ι - (2 : ℂ) • (Uᴴ * υ * K)) =
      -ι - (2 : ℂ) • (Uᴴ * υ * K) + (4 : ℂ) • (ι * (Kᴴ * K)) := by
    have e : ιᴴ * (Uᴴ * υ * K) = Kᴴ * K := by
      rw [hKc]; simp only [Matrix.mul_assoc]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc ι ιᴴ ι, hι,
      Matrix.mul_one, Matrix.mul_assoc ι ιᴴ, e, smul_smul]
    module
  have h4 : υᴴ * U * (-ι - (2 : ℂ) • (Uᴴ * υ * K) + (4 : ℂ) • (ι * (Kᴴ * K))) =
      -K - (2 : ℂ) • K + (4 : ℂ) • (K * (Kᴴ * K)) := by
    have e : υᴴ * U * (Uᴴ * υ * K) = K := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hUU, Matrix.one_mul,
        ← Matrix.mul_assoc, hυ, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul, e,
      ← Matrix.mul_assoc (υᴴ * U) ι, ← hKdef]
  have hW : υᴴ * oaaRound U ι υ * ι =
      -(υᴴ * U * ((1 - (2 : ℂ) • (ι * ιᴴ)) * (Uᴴ * ((1 - (2 : ℂ) • (υ * υᴴ)) * (U * ι))))) := by
    rw [oaaRound, Matrix.mul_neg, Matrix.neg_mul]
    simp only [Matrix.mul_assoc]
  rw [hW, h1, h2, h3, h4]
  simp only [Matrix.mul_assoc]
  module

/-- Eq. (D.23)–(D.24): `g(x) = (3x - x³)/2` and `1 - g(x)² = (1 - x²)²(4 - x²)/4`. -/
theorem amplify_scalar (x : ℝ) :
    1 - ((3 * x - x ^ 3) / 2) ^ 2 = (1 - x ^ 2) ^ 2 * (4 - x ^ 2) / 4 := by ring

/-- `0 ≤ 1 - g(x)² ≤ (1 - x²)²` on `0 ≤ x ≤ 2`: the leakage amplitude is at most `|1 - x²|`. -/
theorem amplify_leakage_le {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    0 ≤ 1 - ((3 * x - x ^ 3) / 2) ^ 2 ∧ 1 - ((3 * x - x ^ 3) / 2) ^ 2 ≤ (1 - x ^ 2) ^ 2 := by
  rw [amplify_scalar]
  have h4 : 0 ≤ 4 - x ^ 2 := by nlinarith
  have h4' : 4 - x ^ 2 ≤ 4 := by nlinarith
  constructor
  · positivity
  · have : 0 ≤ (1 - x ^ 2) ^ 2 := sq_nonneg _
    nlinarith

/-- The clean error of a unitary with selected block `K`:
`(Wι - υT)†(Wι - υT) = (K - T)†(K - T) + (I - K†K)`. -/
theorem clean_error_sq {W : Matrix X X ℂ} (hW : W ∈ unitaryGroup X ℂ) {ι : Matrix X A ℂ}
    {υ : Matrix X B ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) (T : Matrix B A ℂ) :
    (W * ι - υ * T)ᴴ * (W * ι - υ * T) =
      (υᴴ * W * ι - T)ᴴ * (υᴴ * W * ι - T) + (1 - (υᴴ * W * ι)ᴴ * (υᴴ * W * ι)) := by
  have hWW : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using hW.1
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul,
    Matrix.mul_sub]
  have e1 : ιᴴ * Wᴴ * (W * ι) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hWW, Matrix.one_mul, hι]
  have e2 : Tᴴ * υᴴ * (υ * T) = Tᴴ * T := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc υᴴ, hυ, Matrix.one_mul]
  rw [e1, e2]
  simp only [Matrix.mul_assoc]
  abel

theorem norm_selectedBlock_le {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) {ι : Matrix X A ℂ}
    {υ : Matrix X B ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) : ‖υᴴ * U * ι‖ ≤ 1 := by
  have h1 : ‖υᴴ‖ ≤ 1 := by rw [norm_conjTranspose']; exact norm_le_one_of_isometry hυ
  calc ‖υᴴ * U * ι‖ ≤ ‖υᴴ‖ * ‖U‖ * ‖ι‖ :=
        (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _))
    _ ≤ 1 * 1 * 1 := by
        gcongr
        · exact norm_le_one_of_mem_unitaryGroup hU
        · exact norm_le_one_of_isometry hι
    _ = 1 := by ring

/-- With `S = 2K₀` and `‖S‖ ≤ 2`, the amplified block `K = 3K₀ - 4K₀K₀†K₀` satisfies
`‖I - K†K‖ ≤ ‖I - S†S‖²`. -/
theorem leakage_le (S : Matrix B A ℂ) (hS : ‖S‖ ≤ 2) :
    ‖1 - ((3 / 2 : ℂ) • S - (1 / 2 : ℂ) • (S * Sᴴ * S))ᴴ *
        ((3 / 2 : ℂ) • S - (1 / 2 : ℂ) • (S * Sᴴ * S))‖ ≤ ‖1 - Sᴴ * S‖ ^ 2 := by
  set Q := Sᴴ * S with hQ
  have hQsa : Qᴴ = Q := by rw [hQ, conjTranspose_mul, conjTranspose_conjTranspose]
  have hK : ((3 / 2 : ℂ) • S - (1 / 2 : ℂ) • (S * Sᴴ * S))ᴴ *
      ((3 / 2 : ℂ) • S - (1 / 2 : ℂ) • (S * Sᴴ * S)) =
      ((3 / 2 : ℂ) • (1 : Matrix A A ℂ) - (1 / 2 : ℂ) • Q) * Q *
        ((3 / 2 : ℂ) • (1 : Matrix A A ℂ) - (1 / 2 : ℂ) • Q) := by
    have eS : (3 / 2 : ℂ) • S - (1 / 2 : ℂ) • (S * Sᴴ * S) =
        S * ((3 / 2 : ℂ) • (1 : Matrix A A ℂ) - (1 / 2 : ℂ) • Q) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hQ, Matrix.mul_assoc]
    rw [eS, conjTranspose_mul, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_one, hQsa, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ S, ← hQ]
    simp only [star_div₀, star_ofNat, star_one]
    simp only [Matrix.mul_assoc]
  have hpoly : 1 - ((3 / 2 : ℂ) • (1 : Matrix A A ℂ) - (1 / 2 : ℂ) • Q) * Q *
      ((3 / 2 : ℂ) • (1 : Matrix A A ℂ) - (1 / 2 : ℂ) • Q) =
      (1 - Q) * ((1 / 4 : ℂ) • ((4 : ℂ) • (1 : Matrix A A ℂ) - Q)) * (1 - Q) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul]
    have e3 : Q * Q * Q = Q * (Q * Q) := Matrix.mul_assoc _ _ _
    module
  rw [hK, hpoly]
  have hQ0 : 0 ≤ Q := conjTranspose_mul_self_nonneg S
  have hQ4 : Q ≤ (4 : ℝ) • (1 : Matrix A A ℂ) := by
    refine (conjTranspose_mul_self_le_norm_sq S).trans
      (smul_le_smul_of_nonneg_right ?_ zero_le_one)
    nlinarith [norm_nonneg S]
  have hmid : ‖(1 / 4 : ℂ) • ((4 : ℂ) • (1 : Matrix A A ℂ) - Q)‖ ≤ 1 := by
    have h41 : (4 : ℂ) • (1 : Matrix A A ℂ) = (4 : ℝ) • (1 : Matrix A A ℂ) := by
      rw [← Complex.coe_smul]; norm_num
    rw [norm_smul, h41, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    have h0 : 0 ≤ (4 : ℝ) • (1 : Matrix A A ℂ) - Q := sub_nonneg.2 hQ4
    have hle : (4 : ℝ) • (1 : Matrix A A ℂ) - Q ≤ (4 : ℝ) • (1 : Matrix A A ℂ) :=
      sub_le_self _ hQ0
    have := norm_le_of_nonneg_of_le h0 (by norm_num) hle
    linarith
  calc ‖(1 - Q) * ((1 / 4 : ℂ) • ((4 : ℂ) • (1 : Matrix A A ℂ) - Q)) * (1 - Q)‖
      ≤ ‖1 - Q‖ * ‖(1 / 4 : ℂ) • ((4 : ℂ) • (1 : Matrix A A ℂ) - Q)‖ * ‖1 - Q‖ :=
        (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _))
    _ ≤ ‖1 - Q‖ * 1 * ‖1 - Q‖ := by gcongr
    _ = ‖1 - Q‖ ^ 2 := by ring

/-- **The amplified encoder error** (Appendix D.2). For a unitary `U` with ports `ι, υ` and
selected block `K₀`, put `S = 2K₀`. The amplified circuit `W` satisfies
`‖Wι - υT‖² ≤ (‖S - T‖ + ‖I - S†S‖)² + ‖I - S†S‖²` for every map `T`. -/
theorem oaaRound_clean_error {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) {ι : Matrix X A ℂ}
    {υ : Matrix X B ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) (T : Matrix B A ℂ) :
    ‖oaaRound U ι υ * ι - υ * T‖ ^ 2 ≤
      (‖(2 : ℂ) • (υᴴ * U * ι) - T‖ + ‖1 - ((2 : ℂ) • (υᴴ * U * ι))ᴴ * ((2 : ℂ) • (υᴴ * U * ι))‖) ^ 2 +
        ‖1 - ((2 : ℂ) • (υᴴ * U * ι))ᴴ * ((2 : ℂ) • (υᴴ * U * ι))‖ ^ 2 := by
  set K₀ := υᴴ * U * ι
  set S := (2 : ℂ) • K₀
  have hW := oaaRound_mem_unitaryGroup hU hι hυ
  have hblk := oaaRound_block hU hι hυ
  have hK : υᴴ * oaaRound U ι υ * ι = (3 / 2 : ℂ) • S - (1 / 2 : ℂ) • (S * Sᴴ * S) := by
    rw [hblk]
    have h2 : star (2 : ℂ) = 2 := by norm_num [Complex.ext_iff]
    simp only [S, conjTranspose_smul, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    module
  have hS2 : ‖S‖ ≤ 2 := by
    rw [norm_smul]; simpa using norm_selectedBlock_le hU hι hυ
  have hid := clean_error_sq hW hι hυ T
  rw [hK] at hid
  -- the block error
  have hKT : ‖(3 / 2 : ℂ) • S - (1 / 2 : ℂ) • (S * Sᴴ * S) - T‖ ≤ ‖S - T‖ + ‖1 - Sᴴ * S‖ := by
    have e : (3 / 2 : ℂ) • S - (1 / 2 : ℂ) • (S * Sᴴ * S) - T =
        (S - T) + (1 / 2 : ℂ) • (S * (1 - Sᴴ * S)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; module
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul]
    calc ‖(1 / 2 : ℂ)‖ * ‖S * (1 - Sᴴ * S)‖ ≤ (1 / 2) * (‖S‖ * ‖1 - Sᴴ * S‖) := by
          gcongr
          · norm_num
          · exact norm_mul_le' _ _
      _ ≤ (1 / 2) * (2 * ‖1 - Sᴴ * S‖) := by gcongr
      _ = ‖1 - Sᴴ * S‖ := by ring
  have hleak := leakage_le S hS2
  calc ‖oaaRound U ι υ * ι - υ * T‖ ^ 2
      = ‖(oaaRound U ι υ * ι - υ * T)ᴴ * (oaaRound U ι υ * ι - υ * T)‖ :=
        (norm_conjTranspose_mul_self' _).symm
    _ ≤ ‖((3 / 2 : ℂ) • S - (1 / 2 : ℂ) • (S * Sᴴ * S) - T)ᴴ *
          ((3 / 2 : ℂ) • S - (1 / 2 : ℂ) • (S * Sᴴ * S) - T)‖ +
        ‖1 - ((3 / 2 : ℂ) • S - (1 / 2 : ℂ) • (S * Sᴴ * S))ᴴ *
          ((3 / 2 : ℂ) • S - (1 / 2 : ℂ) • (S * Sᴴ * S))‖ := by
        rw [hid]; exact norm_add_le _ _
    _ ≤ (‖S - T‖ + ‖1 - Sᴴ * S‖) ^ 2 + ‖1 - Sᴴ * S‖ ^ 2 := by
        rw [norm_conjTranspose_mul_self']
        gcongr

end OneRound

/-! ### Exact amplification of a scaled isometric block -/

section Exact

/-- The Grover iterate `G = (I - 2(Uι)(Uι)†)(I - 2υυ†) = U R_in U† R_out`. -/
noncomputable def groverIterate (U : Matrix X X ℂ) (ι : Matrix X A ℂ) (υ : Matrix X B ℂ) :
    Matrix X X ℂ :=
  (1 - (2 : ℂ) • ((U * ι) * (U * ι)ᴴ)) * (1 - (2 : ℂ) • (υ * υᴴ))

theorem groverIterate_eq {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) (ι : Matrix X A ℂ)
    (υ : Matrix X B ℂ) :
    groverIterate U ι υ = U * (1 - (2 : ℂ) • (ι * ιᴴ)) * Uᴴ * (1 - (2 : ℂ) • (υ * υᴴ)) := by
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using hU.2
  have h : U * (1 - (2 : ℂ) • (ι * ιᴴ)) * Uᴴ = 1 - (2 : ℂ) • ((U * ι) * (U * ι)ᴴ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hUU, Matrix.mul_smul, Matrix.smul_mul,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [groverIterate, ← h]

/-- The normalised bad branch `b = (Uι - sin θ · υU₀)/cos θ`. -/
noncomputable def oaaBad (U : Matrix X X ℂ) (ι : Matrix X A ℂ) (υ : Matrix X B ℂ)
    (U₀ : Matrix B A ℂ) (θ : ℝ) : Matrix X A ℂ :=
  ((Real.cos θ : ℂ))⁻¹ • (U * ι - (Real.sin θ : ℂ) • (υ * U₀))

/-- **Exact oblivious amplitude amplification.** Let `υ† U ι = sin θ · U₀` with `U₀†U₀ = I` and
`0 < θ < π/2`. Put `a = υ U₀` and `b = (Uι - sin θ · a)/cos θ`. Then `υ†b = 0`, `b†b = I`, and
after `q` rounds `G^q U ι = (-1)^q (sin((2q+1)θ) a + cos((2q+1)θ) b)`. -/
theorem oaa_exact {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) {ι : Matrix X A ℂ}
    {υ : Matrix X B ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) {U₀ : Matrix B A ℂ}
    (hU₀ : U₀ᴴ * U₀ = 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hblock : υᴴ * U * ι = (Real.sin θ : ℂ) • U₀) :
    υᴴ * oaaBad U ι υ U₀ θ = 0 ∧ (oaaBad U ι υ U₀ θ)ᴴ * oaaBad U ι υ U₀ θ = 1 ∧ ∀ q : ℕ,
      groverIterate U ι υ ^ q * (U * ι) =
        ((-1 : ℂ) ^ q) • ((Real.sin ((2 * q + 1) * θ) : ℂ) • (υ * U₀) +
          (Real.cos ((2 * q + 1) * θ) : ℂ) • oaaBad U ι υ U₀ θ) := by
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  have hcs : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hcs' : ((Real.cos θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hcs.ne'
  have hpy : (Real.sin θ : ℂ) * (Real.sin θ : ℂ) + (Real.cos θ : ℂ) * (Real.cos θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.sin_sq_add_cos_sq]; simp
  set a := υ * U₀ with ha
  set b := oaaBad U ι υ U₀ θ with hb
  have hUι : U * ι = (Real.sin θ : ℂ) • a + (Real.cos θ : ℂ) • b := by
    rw [hb, oaaBad, smul_smul, mul_inv_cancel₀ hcs', one_smul]; abel
  have haa : aᴴ * a = 1 := by
    rw [ha, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc υᴴ, hυ, Matrix.one_mul, hU₀]
  have hUιa : (U * ι)ᴴ * a = (Real.sin θ : ℂ) • (1 : Matrix A A ℂ) := by
    have : (U * ι)ᴴ * a = (υᴴ * U * ι)ᴴ * U₀ := by
      rw [ha]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [this, hblock, conjTranspose_smul, Matrix.smul_mul, hU₀, Complex.star_def,
      Complex.conj_ofReal]
  have haUι : aᴴ * (U * ι) = (Real.sin θ : ℂ) • (1 : Matrix A A ℂ) := by
    rw [← conjTranspose_conjTranspose (aᴴ * (U * ι)), conjTranspose_mul,
      conjTranspose_conjTranspose, hUιa, conjTranspose_smul, conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hυa : υᴴ * a = U₀ := by rw [ha, ← Matrix.mul_assoc, hυ, Matrix.one_mul]
  have hυb : υᴴ * b = 0 := by
    rw [hb, oaaBad, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, ← ha, hυa, ←
      Matrix.mul_assoc, hblock, sub_self, smul_zero]
  have hUιUι : (U * ι)ᴴ * (U * ι) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU', Matrix.one_mul, hι]
  have hscal : (1 : ℂ) - (Real.sin θ : ℂ) * (Real.sin θ : ℂ) =
      (Real.cos θ : ℂ) * (Real.cos θ : ℂ) := by linear_combination (-1 : ℂ) * hpy
  have hUιb : (U * ι)ᴴ * b = (Real.cos θ : ℂ) • (1 : Matrix A A ℂ) := by
    rw [hb, oaaBad, Matrix.mul_smul, Matrix.mul_sub, ← ha, hUιUι, Matrix.mul_smul, hUιa,
      smul_smul]
    calc ((Real.cos θ : ℂ))⁻¹ • ((1 : Matrix A A ℂ) -
          ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • (1 : Matrix A A ℂ))
        = ((Real.cos θ : ℂ))⁻¹ • (((1 : ℂ) - (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) •
            (1 : Matrix A A ℂ)) := by rw [sub_smul, one_smul]
      _ = (Real.cos θ : ℂ) • (1 : Matrix A A ℂ) := by
          rw [hscal, smul_smul, ← mul_assoc, inv_mul_cancel₀ hcs', one_mul]
  have hbb : bᴴ * b = 1 := by
    have e : bᴴ = ((Real.cos θ : ℂ))⁻¹ • ((U * ι)ᴴ - (Real.sin θ : ℂ) • aᴴ) := by
      rw [hb, oaaBad, conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, ← ha]
      simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    have hab : aᴴ * b = 0 := by
      rw [hb, oaaBad, Matrix.mul_smul, Matrix.mul_sub, ← ha, haUι, Matrix.mul_smul, haa,
        sub_self, smul_zero]
    rw [e, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, hUιb, hab, smul_zero, sub_zero,
      smul_smul, inv_mul_cancel₀ hcs', one_smul]
  refine ⟨hυb, hbb, ?_⟩
  -- action of the iterate on `a` and `b`
  set sC : ℂ := (Real.sin θ : ℂ)
  set cC : ℂ := (Real.cos θ : ℂ)
  have hRa : (1 - (2 : ℂ) • (υ * υᴴ)) * a = -a := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hυa, ← ha]; module
  have hRb : (1 - (2 : ℂ) • (υ * υᴴ)) * b = b := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hυb,
      Matrix.mul_zero, smul_zero, sub_zero]
  have hGa : groverIterate U ι υ * a = (2 * sC * sC - 1) • a + (2 * sC * cC) • b := by
    rw [groverIterate, Matrix.mul_assoc, hRa, Matrix.mul_neg, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_assoc, hUιa, Matrix.mul_smul, Matrix.mul_one, hUι]
    module
  have hGb : groverIterate U ι υ * b = (-(2 * sC * cC)) • a + (2 * sC * sC - 1) • b := by
    rw [groverIterate, Matrix.mul_assoc, hRb, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_assoc, hUιb, Matrix.mul_smul, Matrix.mul_one, hUι]
    have hc : cC * cC = 1 - sC * sC := by linear_combination hpy
    calc b - (2 : ℂ) • cC • (sC • a + cC • b) = (-(2 * sC * cC)) • a + (1 - 2 * (cC * cC)) • b := by
          module
      _ = _ := by rw [hc]; congr 1; ring_nf
  -- the real recursion of the coefficients
  have hstep : ∀ φ : ℝ,
      Real.sin φ * (2 * Real.sin θ * Real.sin θ - 1) - Real.cos φ * (2 * Real.sin θ * Real.cos θ) =
        -Real.sin (φ + 2 * θ) ∧
      Real.sin φ * (2 * Real.sin θ * Real.cos θ) + Real.cos φ * (2 * Real.sin θ * Real.sin θ - 1) =
        -Real.cos (φ + 2 * θ) := by
    intro φ
    have hp := Real.sin_sq_add_cos_sq θ
    constructor
    · rw [Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (2 * Real.sin φ) * hp
    · rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (2 * Real.cos φ) * hp
  intro q
  induction q with
  | zero =>
    simp only [pow_zero, Matrix.one_mul, Nat.cast_zero, mul_zero, zero_add, one_mul, one_smul]
    exact hUι
  | succ q ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, hGa, hGb]
    obtain ⟨h1, h2⟩ := hstep ((2 * q + 1) * θ)
    have harg : (2 * q + 1) * θ + 2 * θ = (2 * ((q + 1 : ℕ) : ℝ) + 1) * θ := by push_cast; ring
    rw [harg] at h1 h2
    have h1' := congrArg (fun x : ℝ => (x : ℂ)) h1
    have h2' := congrArg (fun x : ℝ => (x : ℂ)) h2
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_ofNat] at h1' h2'
    have e1 : ((Real.sin ((2 * ((q + 1 : ℕ) : ℝ) + 1) * θ) : ℝ) : ℂ) =
        -((Real.sin ((2 * q + 1) * θ) : ℂ) * (2 * sC * sC - 1) -
          (Real.cos ((2 * q + 1) * θ) : ℂ) * (2 * sC * cC)) := by
      linear_combination h1'
    have e2 : ((Real.cos ((2 * ((q + 1 : ℕ) : ℝ) + 1) * θ) : ℝ) : ℂ) =
        -((Real.sin ((2 * q + 1) * θ) : ℂ) * (2 * sC * cC) +
          (Real.cos ((2 * q + 1) * θ) : ℂ) * (2 * sC * sC - 1)) := by
      linear_combination h2'
    rw [e1, e2, pow_succ]
    module

/-- At `θ = π/(4q+2)`, `q` rounds prepare the good branch exactly:
`G^q U ι = (-1)^q υ U₀`. -/
theorem oaa_exact_at {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) {ι : Matrix X A ℂ}
    {υ : Matrix X B ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) {U₀ : Matrix B A ℂ}
    (hU₀ : U₀ᴴ * U₀ = 1) {q : ℕ} (hq : 1 ≤ q)
    (hblock : υᴴ * U * ι = (Real.sin (Real.pi / (4 * q + 2)) : ℂ) • U₀) :
    groverIterate U ι υ ^ q * (U * ι) = ((-1 : ℂ) ^ q) • (υ * U₀) := by
  have hθ0 : 0 < Real.pi / (4 * q + 2) := by positivity
  have hθ1 : Real.pi / (4 * q + 2) < Real.pi / 2 := by
    apply div_lt_div_of_pos_left Real.pi_pos (by norm_num)
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  obtain ⟨-, -, h⟩ := oaa_exact hU hι hυ hU₀ hθ0 hθ1 hblock
  rw [h q]
  have harg : (2 * (q : ℝ) + 1) * (Real.pi / (4 * q + 2)) = Real.pi / 2 := by
    field_simp; ring
  rw [harg, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp

end Exact

end LinearQuerySynthesis
