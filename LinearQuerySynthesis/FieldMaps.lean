/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Feedback
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Field maps and the truncation lemma (Appendix C.1, Lemma C.1)

The phase grid is `ZMod M × Γ'`: a common phase coordinate `z₀` and the remaining coordinates
`z'`. The phase matrices have the form `Z(z) = ω(z₀) W(z')`, where `ω(z₀) = e^{2πi z₀/M}` is
the common phase and every `W(z')` is unitary. For the grid `(ℤ/Mℤ)^{L+1}` of eq. (C.5), whose
frequencies all have first coordinate one, `Z(z) = diag(χ_{v_i}(z))` has this form with
`W(z') = diag(χ_{v_i'}(z'))` (`LinearQuerySynthesis.PhaseGrid`). The proof of Lemma C.1 uses only
this structure and the unitarity of `W(z')`.

Main results (Lemma C.1):
* `one_sub_gram_inFieldMap`, `one_sub_gram_outFieldMap`: `0 ≤ I - T†T` and `‖I - T†T‖ ≤ r^{2t}`
  for `T = 𝓔_t, 𝓡_t` and `t < M`;
* `norm_ctrlFeedback_mul_inFieldMap_sub_le`: eq. (C.18),
  `‖F̃ 𝓔_t - 𝓡_t V‖ ≤ 2 r^t / (1 - r)`;
* `sandwich_bound`: eq. (C.16), `‖𝓡_L† F̃ 𝓔_L - V‖ ≤ (3 + 2(1 + r^L)/(1 - r)) r^{2L}` for
  `2L < M`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

open Matrix

/-! ### The common phase and its averages -/

section CommonPhase

variable (M : ℕ) [NeZero M]

/-- The common phase `ω(z₀) = e^{2πi z₀ / M}`. -/
noncomputable def commonPhase (z₀ : ZMod M) : ℂ := ZMod.stdAddChar z₀

theorem norm_commonPhase (z₀ : ZMod M) : ‖commonPhase M z₀‖ = 1 :=
  AddChar.norm_apply _ _

theorem star_commonPhase (z₀ : ZMod M) : star (commonPhase M z₀) = commonPhase M (-z₀) := by
  rw [commonPhase, commonPhase, AddChar.map_neg_eq_conj]; rfl

theorem commonPhase_pow (z₀ : ZMod M) (a : ℕ) :
    commonPhase M z₀ ^ a = commonPhase M ((a : ZMod M) * z₀) := by
  rw [commonPhase, commonPhase, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

theorem star_commonPhase_mul_self (z₀ : ZMod M) :
    star (commonPhase M z₀) * commonPhase M z₀ = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    norm_commonPhase]; simp

/-- The scalar phase average `M⁻¹ ∑_{z₀} ω(z₀)^a conj(ω(z₀))^b = [a ≡ b mod M]`. -/
theorem commonPhase_avg (a b : ℕ) :
    (M : ℂ)⁻¹ * ∑ z₀ : ZMod M, commonPhase M z₀ ^ a * star (commonPhase M z₀) ^ b =
      if (a : ZMod M) = b then 1 else 0 := by
  have hterm : ∀ z₀ : ZMod M, commonPhase M z₀ ^ a * star (commonPhase M z₀) ^ b =
      ZMod.stdAddChar (z₀ * ((a : ZMod M) - (b : ZMod M))) := by
    intro z₀
    rw [star_commonPhase, commonPhase_pow, commonPhase_pow, commonPhase, commonPhase,
      ← AddChar.map_add_eq_mul]
    congr 1; ring
  simp_rw [hterm]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  by_cases h : (a : ZMod M) = b
  · simp [h, sub_self, hM]
  · simp [h, sub_ne_zero.2 h]

/-- Two degrees `a, b < M` are distinct modulo `M` exactly when they are distinct. -/
theorem natCast_zmod_eq_iff {a b : ℕ} (ha : a < M) (hb : b < M) :
    (a : ZMod M) = b ↔ a = b := by
  constructor
  · intro h
    have := (ZMod.natCast_eq_natCast_iff' a b M).1 h
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

variable {m n : Type*} [Fintype m] [Fintype n]

theorem avg_commonPhase_smul (a b : ℕ) (X : Matrix m n ℂ) :
    avg (ZMod M) (fun z₀ => (commonPhase M z₀ ^ a * star (commonPhase M z₀) ^ b) • X) =
      if (a : ZMod M) = b then X else 0 := by
  have h := commonPhase_avg M a b
  simp only [avg, ← Finset.sum_smul, ZMod.card]
  rw [← Complex.coe_smul, smul_smul]
  push_cast
  rw [h]; split_ifs <;> simp

theorem avg_commonPhase_pow_smul {a : ℕ} (ha0 : 0 < a) (ha : a < M) (X : Matrix m n ℂ) :
    avg (ZMod M) (fun z₀ => commonPhase M z₀ ^ a • X) = 0 := by
  have h := avg_commonPhase_smul M a 0 X
  simp only [pow_zero, mul_one] at h
  rw [h, ite_eq_right]
  rw [Nat.cast_zero, show (a : ZMod M) = 0 ↔ a = 0 from by
    rw [show (0 : ZMod M) = ((0 : ℕ) : ZMod M) by simp]
    exact natCast_zmod_eq_iff M ha (NeZero.pos M)]
  omega

theorem avg_star_commonPhase_pow_smul {a : ℕ} (ha0 : 0 < a) (ha : a < M) (X : Matrix m n ℂ) :
    avg (ZMod M) (fun z₀ => star (commonPhase M z₀) ^ a • X) = 0 := by
  have h := avg_commonPhase_smul M 0 a X
  simp only [pow_zero, one_mul] at h
  rw [h, ite_eq_right]
  rw [Nat.cast_zero, show (0 : ZMod M) = a ↔ 0 = a from by
    rw [show (0 : ZMod M) = ((0 : ℕ) : ZMod M) by simp]
    exact natCast_zmod_eq_iff M (NeZero.pos M) ha]
  omega

end CommonPhase

/-! ### Phase families and field maps -/

section Fields

variable {κ σ Γ' : Type*} [Fintype κ] [Fintype σ] [Fintype Γ']
  [DecidableEq κ] [DecidableEq σ] [DecidableEq Γ']
variable (M : ℕ) [NeZero M]

/-- The phase matrices `Z(z₀, z') = ω(z₀) W(z')` on the grid `ZMod M × Γ'`. -/
noncomputable def phaseFamily (W : Γ' → Matrix σ σ ℂ) (z : ZMod M × Γ') : Matrix σ σ ℂ :=
  commonPhase M z.1 • W z.2

variable {M}

theorem phaseFamily_mem_unitaryGroup {W : Γ' → Matrix σ σ ℂ}
    (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ) (z : ZMod M × Γ') :
    phaseFamily M W z ∈ unitaryGroup σ ℂ := by
  have h1 : (W z.2)ᴴ * W z.2 = 1 := by simpa [star_eq_conjTranspose] using (hW z.2).1
  have h2 : W z.2 * (W z.2)ᴴ = 1 := by simpa [star_eq_conjTranspose] using (hW z.2).2
  have hc : star (commonPhase M z.1) * commonPhase M z.1 = 1 := star_commonPhase_mul_self M z.1
  have hc' : commonPhase M z.1 * star (commonPhase M z.1) = 1 := by rw [mul_comm]; exact hc
  refine ⟨?_, ?_⟩
  · rw [star_eq_conjTranspose, phaseFamily, conjTranspose_smul, smul_mul_smul_comm, hc, h1,
      one_smul]
  · rw [star_eq_conjTranspose, phaseFamily, conjTranspose_smul, smul_mul_smul_comm, hc', h2,
      one_smul]

theorem phaseFamily_conjTranspose (W : Γ' → Matrix σ σ ℂ) (z : ZMod M × Γ') :
    (phaseFamily M W z)ᴴ = phaseFamily M (fun z' => (W z')ᴴ) (-z.1, z.2) := by
  rw [phaseFamily, phaseFamily, conjTranspose_smul, star_commonPhase]

variable (M)

/-- The input field map `𝓔_t x = |G|^{-1/2} ∑_z |z⟩ ⊗ E_t(Z(z))† x` (eq. (C.11)). -/
noncomputable def inFieldMap (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) (W : Γ' → Matrix σ σ ℂ) (t : ℕ) :
    Matrix ((ZMod M × Γ') × κ) (κ ⊕ σ) ℂ :=
  stack fun z => (inputField V t (phaseFamily M W z))ᴴ

/-- The output field map `𝓡_t x = |G|^{-1/2} ∑_z |z⟩ ⊗ R_t(Z(z))† x` (eq. (C.12)). -/
noncomputable def outFieldMap (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) (W : Γ' → Matrix σ σ ℂ) (t : ℕ) :
    Matrix ((ZMod M × Γ') × κ) (κ ⊕ σ) ℂ :=
  stack fun z => (outputField V t (phaseFamily M W z))ᴴ

/-- The phase-controlled feedback `F̃ = ∑_z |z⟩⟨z| ⊗ F(Z(z))` (Appendix C.1). -/
noncomputable def ctrlFeedback (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) (W : Γ' → Matrix σ σ ℂ) :
    Matrix ((ZMod M × Γ') × κ) ((ZMod M × Γ') × κ) ℂ :=
  ctrl fun z => feedback V (phaseFamily M W z)

variable {M}

/-! ### Degree expansion of the input field -/

/-- The degree-`(h+1)` term of the lower block of `E_t(Z)`, with the common phase removed:
`Y_h(z') = (W D)^h W C`. -/
noncomputable def degreeTerm (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) (W : Γ' → Matrix σ σ ℂ) (h : ℕ)
    (z' : Γ') : Matrix σ κ ℂ :=
  (W z' * blkD V) ^ h * (W z' * blkC V)

/-- The lower block `S_t(z) = ∑_{h<t} ω(z₀)^{h+1} Y_h(z')` of `E_t(Z(z))`. -/
noncomputable def lowerBlock (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) (W : Γ' → Matrix σ σ ℂ) (t : ℕ)
    (z : ZMod M × Γ') : Matrix σ κ ℂ :=
  ∑ h ∈ Finset.range t, commonPhase M z.1 ^ (h + 1) • degreeTerm V W h z.2

theorem inputField_phaseFamily (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) (W : Γ' → Matrix σ σ ℂ) (t : ℕ)
    (z : ZMod M × Γ') :
    inputField V t (phaseFamily M W z) = fromRows 1 (lowerBlock V W t z) := by
  rw [inputField, lowerBlock]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [phaseFamily, Matrix.mul_smul, Matrix.smul_mul, smul_pow, smul_smul, degreeTerm]
  rw [← pow_succ]
  congr 1
  rw [← Matrix.mul_assoc (_ ^ h), pow_mul_eq_mul_pow]

theorem lowerBlock_mul_conjTranspose (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) (W : Γ' → Matrix σ σ ℂ)
    (t t' : ℕ) (z : ZMod M × Γ') :
    lowerBlock V W t z * (lowerBlock V W t' z)ᴴ =
      ∑ h ∈ Finset.range t, ∑ h' ∈ Finset.range t',
        (commonPhase M z.1 ^ (h + 1) * star (commonPhase M z.1) ^ (h' + 1)) •
          (degreeTerm V W h z.2 * (degreeTerm V W h' z.2)ᴴ) := by
  rw [lowerBlock, lowerBlock, conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [conjTranspose_smul, star_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem avg_lowerBlock [Nonempty Γ'] (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) (W : Γ' → Matrix σ σ ℂ)
    {t : ℕ} (ht : t < M) : avg (ZMod M × Γ') (fun z => lowerBlock V W t z) = 0 := by
  simp only [lowerBlock]
  rw [avg_prod]
  simp only [avg_sum, avg_smul]
  refine Finset.sum_eq_zero fun h hh => ?_
  have := Finset.mem_range.1 hh
  exact avg_commonPhase_pow_smul M (Nat.succ_pos h) (by omega) _

theorem avg_lowerBlock_conjTranspose [Nonempty Γ'] (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ)
    (W : Γ' → Matrix σ σ ℂ) {t : ℕ} (ht : t < M) :
    avg (ZMod M × Γ') (fun z => (lowerBlock V W t z)ᴴ) = 0 := by
  rw [← avg_conjTranspose, avg_lowerBlock V W ht, conjTranspose_zero]

/-- Only equal degrees survive the average (proof of Lemma C.1: "Distinct powers of `ω` are
orthogonal under the uniform average"). -/
theorem avg_lowerBlock_mul_conjTranspose [Nonempty Γ'] (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ)
    (W : Γ' → Matrix σ σ ℂ) {t t' : ℕ} (htt : t ≤ t') (ht' : t' < M) :
    avg (ZMod M × Γ') (fun z => lowerBlock V W t z * (lowerBlock V W t' z)ᴴ) =
      ∑ h ∈ Finset.range t, avg Γ' fun z' => degreeTerm V W h z' * (degreeTerm V W h z')ᴴ := by
  simp_rw [lowerBlock_mul_conjTranspose]
  rw [avg_prod]
  simp only [avg_sum, avg_smul, avg_commonPhase_smul]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hht := Finset.mem_range.1 hh
  have key : ∀ h' ∈ Finset.range t', (if ((h + 1 : ℕ) : ZMod M) = ((h' + 1 : ℕ) : ZMod M)
      then avg Γ' (fun z' => degreeTerm V W h z' * (degreeTerm V W h' z')ᴴ) else 0) =
      if h = h' then avg Γ' (fun z' => degreeTerm V W h z' * (degreeTerm V W h' z')ᴴ)
        else 0 := by
    intro h' hh'
    have := Finset.mem_range.1 hh'
    have e : (((h + 1 : ℕ) : ZMod M) = ((h' + 1 : ℕ) : ZMod M)) ↔ h = h' := by
      rw [natCast_zmod_eq_iff M (by omega) (by omega)]; omega
    by_cases hc : h = h'
    · rw [ite_eq_left (e.2 hc), ite_eq_left hc]
    · rw [ite_eq_right (mt e.1 hc), ite_eq_right hc]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (by omega))]

theorem avg_fromBlocks {Γ m₁ m₂ n₁ n₂ : Type*} [Fintype Γ] (f₁₁ : Γ → Matrix m₁ n₁ ℂ)
    (f₁₂ : Γ → Matrix m₁ n₂ ℂ) (f₂₁ : Γ → Matrix m₂ n₁ ℂ) (f₂₂ : Γ → Matrix m₂ n₂ ℂ) :
    avg Γ (fun z => fromBlocks (f₁₁ z) (f₁₂ z) (f₂₁ z) (f₂₂ z)) =
      fromBlocks (avg Γ f₁₁) (avg Γ f₁₂) (avg Γ f₂₁) (avg Γ f₂₂) := by
  ext (i | i) (j | j) <;> simp [avg, Matrix.sum_apply]

/-- The average of `E_t E_{t'}†` over the grid for `t ≤ t' < M`. -/
theorem avg_inputField_mul_conjTranspose [Nonempty Γ'] (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ)
    (W : Γ' → Matrix σ σ ℂ) {t t' : ℕ} (htt : t ≤ t') (ht' : t' < M) :
    avg (ZMod M × Γ') (fun z => inputField V t (phaseFamily M W z) *
        (inputField V t' (phaseFamily M W z))ᴴ) =
      fromBlocks 1 0 0
        (∑ h ∈ Finset.range t, avg Γ' fun z' => degreeTerm V W h z' * (degreeTerm V W h z')ᴴ) := by
  simp_rw [inputField_phaseFamily, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [avg_fromBlocks, avg_const, avg_lowerBlock_conjTranspose V W ht',
    avg_lowerBlock V W (lt_of_le_of_lt htt ht'), avg_lowerBlock_mul_conjTranspose V W htt ht']

/-! ### Gram matrices -/

theorem sum_range_pow_gram {X : Matrix σ σ ℂ} (t : ℕ) :
    ∑ h ∈ Finset.range t, X ^ h * (1 - X * Xᴴ) * (X ^ h)ᴴ = 1 - X ^ t * (X ^ t)ᴴ := by
  have hterm : ∀ h, X ^ h * (1 - X * Xᴴ) * (X ^ h)ᴴ =
      X ^ h * (X ^ h)ᴴ - X ^ (h + 1) * (X ^ (h + 1))ᴴ := by
    intro h
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, pow_succ, conjTranspose_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc (X ^ h) X]
    simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun h => X ^ h * (X ^ h)ᴴ) t]
  simp

variable {V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ} {W : Γ' → Matrix σ σ ℂ} {r : ℝ}

/-- The telescoping identity of Lemma C.1: with `T₀ = W D`,
`∑_{h<t} Y_h Y_h† = I - T₀^t (T₀^t)†`. -/
theorem sum_degreeTerm_gram (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ) (t : ℕ) (z' : Γ') :
    ∑ h ∈ Finset.range t, degreeTerm V W h z' * (degreeTerm V W h z')ᴴ =
      1 - (W z' * blkD V) ^ t * ((W z' * blkD V) ^ t)ᴴ := by
  have hCC : blkC V * (blkC V)ᴴ = 1 - blkD V * (blkD V)ᴴ := by
    have := (mul_conjTranspose_self_blocks hV).2.2.2
    rw [← this]; abel
  have hWW : W z' * (W z')ᴴ = 1 := by simpa [star_eq_conjTranspose] using (hW z').2
  rw [← sum_range_pow_gram t]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [degreeTerm, conjTranspose_mul, conjTranspose_mul]
  have : W z' * blkC V * ((blkC V)ᴴ * (W z')ᴴ) = 1 - W z' * blkD V * (W z' * blkD V)ᴴ := by
    calc W z' * blkC V * ((blkC V)ᴴ * (W z')ᴴ) = W z' * (blkC V * (blkC V)ᴴ) * (W z')ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W z' * (1 - blkD V * (blkD V)ᴴ) * (W z')ᴴ := by rw [hCC]
      _ = W z' * (W z')ᴴ - W z' * blkD V * ((blkD V)ᴴ * (W z')ᴴ) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW, conjTranspose_mul]
  rw [← this]
  simp only [Matrix.mul_assoc]

theorem pow_mul_conjTranspose_pow_le {X : Matrix σ σ ℂ} {r : ℝ} (hX : ‖X‖ ≤ r) (t : ℕ) :
    X ^ t * (X ^ t)ᴴ ≤ (r ^ (2 * t)) • (1 : Matrix σ σ ℂ) := by
  have h := conjTranspose_mul_self_le_norm_sq ((X ^ t)ᴴ)
  rw [conjTranspose_conjTranspose, norm_conjTranspose'] at h
  refine h.trans (smul_le_smul_of_nonneg_right ?_ zero_le_one)
  have h1 : ‖X ^ t‖ ≤ r ^ t := (norm_pow_le' X t).trans (pow_le_pow_left₀ (norm_nonneg _) hX t)
  calc ‖X ^ t‖ ^ 2 ≤ (r ^ t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = r ^ (2 * t) := by rw [← pow_mul, mul_comm]

/-! ### The projection onto the eliminated block -/

/-- `fromBlocks 0 0 0 Q = P† Q P` for the coordinate projection `P = (0 I)`. -/
theorem fromBlocks_zero_eq_conj (Q : Matrix σ σ ℂ) :
    fromBlocks (0 : Matrix κ κ ℂ) 0 0 Q =
      (fromCols (0 : Matrix σ κ ℂ) 1)ᴴ * Q * fromCols (0 : Matrix σ κ ℂ) 1 := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_zero, conjTranspose_one,
    fromRows_mul, fromRows_mul_fromCols]
  simp

theorem fromBlocks_sub' {m₁ m₂ n₁ n₂ : Type*} (A A' : Matrix m₁ n₁ ℂ) (B B' : Matrix m₁ n₂ ℂ)
    (C C' : Matrix m₂ n₁ ℂ) (D D' : Matrix m₂ n₂ ℂ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (i | i) (j | j) <;> simp

theorem norm_fromCols_zero_one_le :
    ‖fromCols (0 : Matrix σ κ ℂ) (1 : Matrix σ σ ℂ)‖ ≤ 1 := by
  rw [← norm_conjTranspose']
  apply norm_le_one_of_isometry
  rw [conjTranspose_conjTranspose, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromCols_mul_fromRows]
  simp

theorem norm_fromBlocks_zero_le (Q : Matrix σ σ ℂ) :
    ‖fromBlocks (0 : Matrix κ κ ℂ) 0 0 Q‖ ≤ ‖Q‖ := by
  rw [fromBlocks_zero_eq_conj]
  have h1 := norm_fromCols_zero_one_le (κ := κ) (σ := σ)
  calc ‖(fromCols (0 : Matrix σ κ ℂ) 1)ᴴ * Q * fromCols 0 1‖
      ≤ ‖(fromCols (0 : Matrix σ κ ℂ) 1)ᴴ‖ * ‖Q‖ * ‖fromCols (0 : Matrix σ κ ℂ) 1‖ :=
        (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _))
    _ ≤ 1 * ‖Q‖ * 1 := by
        rw [norm_conjTranspose']
        gcongr
    _ = ‖Q‖ := by ring

theorem fromBlocks_zero_nonneg {Q : Matrix σ σ ℂ} (hQ : 0 ≤ Q) :
    0 ≤ fromBlocks (0 : Matrix κ κ ℂ) 0 0 Q := by
  rw [fromBlocks_zero_eq_conj]; exact conj_nonneg hQ _

theorem norm_blkD_le (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ) : ‖blkD V‖ ≤ 1 := by
  rw [norm_le_iff_conjTranspose_mul_self_le _ zero_le_one, one_pow, one_smul]
  have h := (conjTranspose_mul_self_blocks hV).2.2.2
  rw [← h]
  exact le_add_of_nonneg_left (conjTranspose_mul_self_nonneg _)

/-! ### Gram bounds (Lemma C.1, first statement) -/

variable [Nonempty Γ']

theorem gram_inFieldMap (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ) (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ)
    {t t' : ℕ} (htt : t ≤ t') (ht' : t' < M) :
    (inFieldMap M V W t)ᴴ * inFieldMap M V W t' =
      1 - fromBlocks 0 0 0 (avg Γ' fun z' => (W z' * blkD V) ^ t * ((W z' * blkD V) ^ t)ᴴ) := by
  rw [inFieldMap, inFieldMap, stack_conjTranspose_mul_stack]
  simp only [conjTranspose_conjTranspose]
  rw [avg_inputField_mul_conjTranspose V W htt ht', ← avg_sum]
  simp_rw [sum_degreeTerm_gram hV hW t]
  rw [avg_sub', avg_const, ← fromBlocks_one, fromBlocks_sub']
  simp

theorem gram_eq_of_le (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ) (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ)
    {t t' : ℕ} (htt : t ≤ t') (ht' : t' < M) :
    (inFieldMap M V W t)ᴴ * inFieldMap M V W t' = (inFieldMap M V W t)ᴴ * inFieldMap M V W t := by
  rw [gram_inFieldMap hV hW htt ht', gram_inFieldMap hV hW le_rfl (lt_of_le_of_lt htt ht')]

variable {r : ℝ}

theorem avg_pow_gram_nonneg_le (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r)
    (t : ℕ) :
    0 ≤ avg Γ' (fun z' => (W z' * blkD V) ^ t * ((W z' * blkD V) ^ t)ᴴ) ∧
    ‖avg Γ' (fun z' => (W z' * blkD V) ^ t * ((W z' * blkD V) ^ t)ᴴ)‖ ≤ r ^ (2 * t) := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hD
  have hWD : ∀ z', ‖W z' * blkD V‖ ≤ r := fun z' => by rw [norm_unitary_mul (hW z')]; exact hD
  have h0 : 0 ≤ avg Γ' (fun z' => (W z' * blkD V) ^ t * ((W z' * blkD V) ^ t)ᴴ) :=
    avg_nonneg fun z' => mul_conjTranspose_self_nonneg _
  refine ⟨h0, norm_le_of_nonneg_of_le h0 (by positivity) ?_⟩
  exact avg_le_const fun z' => pow_mul_conjTranspose_pow_le (hWD z') t

/-- Lemma C.1, first statement, for the input field map: `0 ≤ I - 𝓔_t† 𝓔_t ≤ r^{2t} I`, in the
form `0 ≤ I - 𝓔_t† 𝓔_t` and `‖I - 𝓔_t† 𝓔_t‖ ≤ r^{2t}`, for `t < M`. -/
theorem one_sub_gram_inFieldMap (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) {t : ℕ} (ht : t < M) :
    0 ≤ 1 - (inFieldMap M V W t)ᴴ * inFieldMap M V W t ∧
    ‖1 - (inFieldMap M V W t)ᴴ * inFieldMap M V W t‖ ≤ r ^ (2 * t) := by
  rw [gram_inFieldMap hV hW le_rfl ht, sub_sub_cancel]
  obtain ⟨h0, h1⟩ := avg_pow_gram_nonneg_le hW hD t (V := V)
  exact ⟨fromBlocks_zero_nonneg h0, (norm_fromBlocks_zero_le _).trans h1⟩

theorem norm_inFieldMap_le (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) {t : ℕ} (ht : t < M) :
    ‖inFieldMap M V W t‖ ≤ 1 := by
  rw [norm_le_iff_conjTranspose_mul_self_le _ zero_le_one, one_pow, one_smul]
  exact sub_nonneg.1 (one_sub_gram_inFieldMap hV hW hD ht).1

/-- Orthogonality of the retained and omitted degrees: `𝓔_t† (𝓔_{t'} - 𝓔_t) = 0` for
`t ≤ t' < M`. -/
theorem inFieldMap_conjTranspose_mul_sub (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ) {t t' : ℕ} (htt : t ≤ t') (ht' : t' < M) :
    (inFieldMap M V W t)ᴴ * (inFieldMap M V W t' - inFieldMap M V W t) = 0 := by
  rw [Matrix.mul_sub, gram_eq_of_le hV hW htt ht', sub_self]

/-- `‖𝓔_{t'} - 𝓔_t‖ ≤ r^t` for `t ≤ t' < M` (proof of Lemma C.1, "the Gram bounds give
`‖X‖ ≤ r^L`"). -/
theorem norm_inFieldMap_sub_le (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) {t t' : ℕ} (htt : t ≤ t')
    (ht' : t' < M) : ‖inFieldMap M V W t' - inFieldMap M V W t‖ ≤ r ^ t := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hD
  set E := inFieldMap M V W t
  set E' := inFieldMap M V W t'
  have hX : (E' - E)ᴴ * (E' - E) = E'ᴴ * E' - Eᴴ * E := by
    have h1 : Eᴴ * E' = Eᴴ * E := gram_eq_of_le hV hW htt ht'
    have h2 : E'ᴴ * E = Eᴴ * E := by
      rw [← conjTranspose_conjTranspose (E'ᴴ * E), conjTranspose_mul, conjTranspose_conjTranspose,
        h1, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1, h2]
    abel
  have hG := gram_inFieldMap hV hW (le_refl t') ht' (V := V) (W := W)
  have hG' := gram_inFieldMap hV hW (le_refl t) (lt_of_le_of_lt htt ht') (V := V) (W := W)
  rw [hG, hG', sub_sub_sub_cancel_left, fromBlocks_sub'] at hX
  simp only [sub_self] at hX
  -- bound the eliminated block
  have hWD : ∀ z', ‖W z' * blkD V‖ ≤ r := fun z' => by rw [norm_unitary_mul (hW z')]; exact hD
  have hWD1 : ∀ z', ‖W z' * blkD V‖ ≤ 1 := fun z' => by
    rw [norm_unitary_mul (hW z')]; exact norm_blkD_le hV
  have hterm : ∀ z', 0 ≤ (W z' * blkD V) ^ t * ((W z' * blkD V) ^ t)ᴴ -
      (W z' * blkD V) ^ t' * ((W z' * blkD V) ^ t')ᴴ := by
    intro z'
    set T := W z' * blkD V
    have hsplit : T ^ t' * (T ^ t')ᴴ = (T ^ t) * (T ^ (t' - t) * (T ^ (t' - t))ᴴ) * (T ^ t)ᴴ := by
      rw [show t' = t + (t' - t) by omega, pow_add, conjTranspose_mul, Nat.add_sub_cancel_left]
      simp only [Matrix.mul_assoc]
    have hle : T ^ (t' - t) * (T ^ (t' - t))ᴴ ≤ 1 := by
      have := pow_mul_conjTranspose_pow_le (hWD1 z') (t' - t)
      rwa [one_pow, one_smul] at this
    have := conj_le_conj hle ((T ^ t)ᴴ)
    rw [conjTranspose_conjTranspose, Matrix.mul_one] at this
    rw [hsplit]
    exact sub_nonneg.2 this
  set Q := avg Γ' (fun z' => (W z' * blkD V) ^ t * ((W z' * blkD V) ^ t)ᴴ) -
    avg Γ' (fun z' => (W z' * blkD V) ^ t' * ((W z' * blkD V) ^ t')ᴴ) with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ, ← avg_sub']; exact avg_nonneg hterm
  have hQle : Q ≤ (r ^ (2 * t)) • (1 : Matrix σ σ ℂ) := by
    rw [hQ, ← avg_sub']
    refine avg_le_const fun z' => ?_
    refine (sub_le_self _ ?_).trans (pow_mul_conjTranspose_pow_le (hWD z') t)
    exact mul_conjTranspose_self_nonneg _
  have hQn : ‖Q‖ ≤ r ^ (2 * t) := norm_le_of_nonneg_of_le hQ0 (by positivity) hQle
  have h2 : ‖E' - E‖ ^ 2 ≤ (r ^ t) ^ 2 := by
    rw [← norm_conjTranspose_mul_self', hX, ← pow_mul, mul_comm t 2]
    exact (norm_fromBlocks_zero_le Q).trans hQn
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-! ### The output field map, by the symmetry `V ↦ V†`, `z₀ ↦ -z₀` -/

omit [Nonempty Γ'] in
/-- The Gram products of the output field maps of `V` are those of the input field maps of
`V†` (with `W†`): `R_t(V, Z) = E_t(V†, Z†)` and `Z(z)† = Z'(-z₀, z')`. -/
theorem gram_outFieldMap_eq (V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ) (W : Γ' → Matrix σ σ ℂ) (t t' : ℕ) :
    (outFieldMap M V W t)ᴴ * outFieldMap M V W t' =
      (inFieldMap M Vᴴ (fun z' => (W z')ᴴ) t)ᴴ * inFieldMap M Vᴴ (fun z' => (W z')ᴴ) t' := by
  rw [outFieldMap, outFieldMap, inFieldMap, inFieldMap, stack_conjTranspose_mul_stack,
    stack_conjTranspose_mul_stack]
  simp only [conjTranspose_conjTranspose]
  simp_rw [outputField_eq_inputField_conjTranspose, phaseFamily_conjTranspose]
  exact avg_equiv (Equiv.prodCongr (Equiv.neg (ZMod M)) (Equiv.refl Γ'))
    (fun z => inputField Vᴴ t (phaseFamily M (fun z' => (W z')ᴴ) z) *
      (inputField Vᴴ t' (phaseFamily M (fun z' => (W z')ᴴ) z))ᴴ)

theorem conjTranspose_family_mem (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ) :
    ∀ z', (fun z' => (W z')ᴴ) z' ∈ unitaryGroup σ ℂ := fun z' => by
  show (W z')ᴴ ∈ unitaryGroup σ ℂ
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem (hW z')

theorem norm_blkD_conjTranspose_le (hD : ‖blkD V‖ ≤ r) : ‖blkD Vᴴ‖ ≤ r := by
  rw [blkD_conjTranspose, norm_conjTranspose']; exact hD

/-- Lemma C.1, first statement, for the output field map. -/
theorem one_sub_gram_outFieldMap (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) {t : ℕ} (ht : t < M) :
    0 ≤ 1 - (outFieldMap M V W t)ᴴ * outFieldMap M V W t ∧
    ‖1 - (outFieldMap M V W t)ᴴ * outFieldMap M V W t‖ ≤ r ^ (2 * t) := by
  rw [gram_outFieldMap_eq]
  exact one_sub_gram_inFieldMap (conjTranspose_mem_unitaryGroup hV) (conjTranspose_family_mem hW)
    (norm_blkD_conjTranspose_le hD) ht

theorem norm_outFieldMap_le (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) {t : ℕ} (ht : t < M) :
    ‖outFieldMap M V W t‖ ≤ 1 := by
  rw [norm_le_iff_conjTranspose_mul_self_le _ zero_le_one, one_pow, one_smul]
  exact sub_nonneg.1 (one_sub_gram_outFieldMap hV hW hD ht).1

theorem outFieldMap_conjTranspose_mul_sub (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ) {t t' : ℕ} (htt : t ≤ t') (ht' : t' < M) :
    (outFieldMap M V W t)ᴴ * (outFieldMap M V W t' - outFieldMap M V W t) = 0 := by
  rw [Matrix.mul_sub, gram_outFieldMap_eq, gram_outFieldMap_eq, ← Matrix.mul_sub]
  exact inFieldMap_conjTranspose_mul_sub (conjTranspose_mem_unitaryGroup hV)
    (conjTranspose_family_mem hW) htt ht'

theorem norm_outFieldMap_sub_le (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) {t t' : ℕ} (htt : t ≤ t')
    (ht' : t' < M) : ‖outFieldMap M V W t' - outFieldMap M V W t‖ ≤ r ^ t := by
  have h := norm_inFieldMap_sub_le (conjTranspose_mem_unitaryGroup hV)
    (conjTranspose_family_mem hW) (norm_blkD_conjTranspose_le hD) htt ht' (M := M)
  have hsq : (outFieldMap M V W t' - outFieldMap M V W t)ᴴ *
      (outFieldMap M V W t' - outFieldMap M V W t) =
      (inFieldMap M Vᴴ (fun z' => (W z')ᴴ) t' - inFieldMap M Vᴴ (fun z' => (W z')ᴴ) t)ᴴ *
      (inFieldMap M Vᴴ (fun z' => (W z')ᴴ) t' - inFieldMap M Vᴴ (fun z' => (W z')ᴴ) t) := by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, gram_outFieldMap_eq]
  have e1 := norm_conjTranspose_mul_self' (outFieldMap M V W t' - outFieldMap M V W t)
  have e2 := norm_conjTranspose_mul_self'
    (inFieldMap M Vᴴ (fun z' => (W z')ᴴ) t' - inFieldMap M Vᴴ (fun z' => (W z')ᴴ) t)
  rw [hsq, e2] at e1
  have := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e1
  rw [← this]; exact h

end Fields

/-! ### The intertwining estimate (C.18) and the sandwich bound (C.16) -/

section Sandwich

variable {κ σ Γ' : Type*} [Fintype κ] [Fintype σ] [Fintype Γ']
  [DecidableEq κ] [DecidableEq σ] [DecidableEq Γ']
variable {M : ℕ} [NeZero M]
variable {V : Matrix (κ ⊕ σ) (κ ⊕ σ) ℂ} {W : Γ' → Matrix σ σ ℂ} {r : ℝ}

/-- Eq. (C.18): `‖F̃ 𝓔_t - 𝓡_t V‖ ≤ 2 r^t / (1 - r)`. -/
theorem norm_ctrlFeedback_mul_inFieldMap_sub_le (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) (hr : r < 1) (t : ℕ) :
    ‖ctrlFeedback M V W * inFieldMap M V W t - outFieldMap M V W t * V‖ ≤
      2 * r ^ t / (1 - r) := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hD
  rw [ctrlFeedback, inFieldMap, outFieldMap, ctrl_mul_stack, stack_mul_right, ← stack_sub]
  refine norm_stack_le _ (div_nonneg (by positivity) (by linarith)) fun z => ?_
  have hZ := phaseFamily_mem_unitaryGroup hW z (M := M)
  set Z := phaseFamily M W z
  have hF := feedback_mem_unitaryGroup hV hZ hD hr
  have hI := feedback_mul_exactInputField_conjTranspose hV hZ hD hr
  have e : feedback V Z * (inputField V t Z)ᴴ - (outputField V t Z)ᴴ * V =
      -(feedback V Z * (exactInputField V Z - inputField V t Z)ᴴ) +
        (exactOutputField V Z - outputField V t Z)ᴴ * V := by
    rw [conjTranspose_sub, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, hI]; abel
  rw [e]
  calc ‖-(feedback V Z * (exactInputField V Z - inputField V t Z)ᴴ) +
        (exactOutputField V Z - outputField V t Z)ᴴ * V‖
      ≤ ‖feedback V Z * (exactInputField V Z - inputField V t Z)ᴴ‖ +
          ‖(exactOutputField V Z - outputField V t Z)ᴴ * V‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_neg]
    _ ≤ r ^ t / (1 - r) + r ^ t / (1 - r) := by
        rw [norm_unitary_mul hF, norm_mul_unitary hV, norm_conjTranspose', norm_conjTranspose']
        exact add_le_add (norm_exactInputField_sub_le hV hZ hD hr t)
          (norm_exactOutputField_sub_le hV hZ hD hr t)
    _ = 2 * r ^ t / (1 - r) := by ring

/-- The algebraic core of the sandwich estimate (proof of Lemma C.1): with `E = 𝓔 + X`,
`R = 𝓡 + Y`, `H = F E - R V`, `𝓔† X = 0` and `𝓡† Y = 0`,
`𝓡† F 𝓔 - V = (𝓡†𝓡 - I) V + 𝓡† H - (V X†X - V H† F X - Y† F X)`. -/
theorem sandwich_identity {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {Ein Rout X Y H : Matrix m n ℂ} {F : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hF : F ∈ unitaryGroup m ℂ) (hV : V ∈ unitaryGroup n ℂ)
    (hH : H = F * (Ein + X) - (Rout + Y) * V) (hX : Einᴴ * X = 0) (hY : Routᴴ * Y = 0) :
    Routᴴ * F * Ein - V =
      (Routᴴ * Rout - 1) * V + Routᴴ * H - (V * (Xᴴ * X) - V * (Hᴴ * (F * X)) - Yᴴ * (F * X)) := by
  have hFF : Fᴴ * F = 1 := by simpa [star_eq_conjTranspose] using hF.1
  have hVV : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using hV.2
  have hR : Rout + Y = (F * (Ein + X) - H) * Vᴴ := by
    rw [hH, sub_sub_cancel, Matrix.mul_assoc, hVV, Matrix.mul_one]
  -- `(R)† F X = V X† X - V H† F X`
  have hRFX : (Rout + Y)ᴴ * (F * X) = V * (Xᴴ * X) - V * (Hᴴ * (F * X)) := by
    rw [hR, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc Fᴴ F X, hFF, Matrix.one_mul, conjTranspose_add, Matrix.add_mul, hX,
      zero_add]
  have hRout : Routᴴ * (F * X) = V * (Xᴴ * X) - V * (Hᴴ * (F * X)) - Yᴴ * (F * X) := by
    rw [← hRFX, conjTranspose_add, Matrix.add_mul]; abel
  have hFE : F * (Ein + X) = H + (Rout + Y) * V := by rw [hH]; abel
  calc Routᴴ * F * Ein - V = Routᴴ * (F * (Ein + X)) - Routᴴ * (F * X) - V := by
        rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = Routᴴ * H + Routᴴ * Rout * V + Routᴴ * Y * V - Routᴴ * (F * X) - V := by
        rw [hFE, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
          Matrix.mul_assoc, add_assoc]
    _ = _ := by
        rw [hY, Matrix.zero_mul, add_zero, hRout, Matrix.sub_mul, Matrix.one_mul]; abel

theorem sandwich_norm_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {Ein Rout X Y H : Matrix m n ℂ} {F : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hF : F ∈ unitaryGroup m ℂ) (hV : V ∈ unitaryGroup n ℂ)
    (hH : H = F * (Ein + X) - (Rout + Y) * V) (hX : Einᴴ * X = 0) (hY : Routᴴ * Y = 0) :
    ‖Routᴴ * F * Ein - V‖ ≤
      ‖1 - Routᴴ * Rout‖ + ‖Rout‖ * ‖H‖ + ‖X‖ ^ 2 + ‖H‖ * ‖X‖ + ‖Y‖ * ‖X‖ := by
  rw [sandwich_identity hF hV hH hX hY]
  have h1 : ‖(Routᴴ * Rout - 1) * V‖ = ‖1 - Routᴴ * Rout‖ := by
    rw [norm_mul_unitary hV, ← norm_neg, neg_sub]
  have h2 : ‖Routᴴ * H‖ ≤ ‖Rout‖ * ‖H‖ := by
    refine (norm_mul_le' _ _).trans ?_; rw [norm_conjTranspose']
  have h3 : ‖V * (Xᴴ * X)‖ = ‖X‖ ^ 2 := by rw [norm_unitary_mul hV, norm_conjTranspose_mul_self']
  have h4 : ‖V * (Hᴴ * (F * X))‖ ≤ ‖H‖ * ‖X‖ := by
    rw [norm_unitary_mul hV]
    refine (norm_mul_le' _ _).trans ?_
    rw [norm_conjTranspose', norm_unitary_mul hF]
  have h5 : ‖Yᴴ * (F * X)‖ ≤ ‖Y‖ * ‖X‖ := by
    refine (norm_mul_le' _ _).trans ?_
    rw [norm_conjTranspose', norm_unitary_mul hF]
  calc ‖(Routᴴ * Rout - 1) * V + Routᴴ * H -
        (V * (Xᴴ * X) - V * (Hᴴ * (F * X)) - Yᴴ * (F * X))‖
      ≤ ‖(Routᴴ * Rout - 1) * V‖ + ‖Routᴴ * H‖ +
          (‖V * (Xᴴ * X)‖ + ‖V * (Hᴴ * (F * X))‖ + ‖Yᴴ * (F * X)‖) := by
        refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by rw [h1, h3]; linarith

/-- **Lemma C.1**, eq. (C.16): for `2L < M`,
`‖𝓡_L† F̃ 𝓔_L - V‖ ≤ (3 + 2(1 + r^L)/(1 - r)) r^{2L}`. -/
theorem sandwich_bound [Nonempty Γ'] (hV : V ∈ unitaryGroup (κ ⊕ σ) ℂ)
    (hW : ∀ z', W z' ∈ unitaryGroup σ ℂ) (hD : ‖blkD V‖ ≤ r) (hr : r < 1) {L : ℕ}
    (hL : 2 * L < M) :
    ‖(outFieldMap M V W L)ᴴ * ctrlFeedback M V W * inFieldMap M V W L - V‖ ≤
      (3 + 2 * (1 + r ^ L) / (1 - r)) * r ^ (2 * L) := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hD
  have hLL : L ≤ 2 * L := by omega
  have hF : ctrlFeedback M V W ∈ unitaryGroup _ ℂ := ctrl_mem_unitaryGroup fun z =>
    feedback_mem_unitaryGroup hV (phaseFamily_mem_unitaryGroup hW z) hD hr
  set X := inFieldMap M V W (2 * L) - inFieldMap M V W L
  set Y := outFieldMap M V W (2 * L) - outFieldMap M V W L
  set H := ctrlFeedback M V W * inFieldMap M V W (2 * L) - outFieldMap M V W (2 * L) * V
  have hH : H = ctrlFeedback M V W * (inFieldMap M V W L + X) - (outFieldMap M V W L + Y) * V := by
    simp only [X, Y, H, add_sub_cancel]
  have key := sandwich_norm_le hF hV hH (inFieldMap_conjTranspose_mul_sub hV hW hLL hL)
    (outFieldMap_conjTranspose_mul_sub hV hW hLL hL)
  have b1 := (one_sub_gram_outFieldMap hV hW hD (lt_of_le_of_lt hLL hL)).2
  have b2 := norm_outFieldMap_le hV hW hD (lt_of_le_of_lt hLL hL)
  have b3 : ‖H‖ ≤ 2 * r ^ (2 * L) / (1 - r) := norm_ctrlFeedback_mul_inFieldMap_sub_le hV hW hD hr _
  have b4 : ‖X‖ ≤ r ^ L := norm_inFieldMap_sub_le hV hW hD hLL hL
  have b5 : ‖Y‖ ≤ r ^ L := norm_outFieldMap_sub_le hV hW hD hLL hL
  have h1r : 0 < 1 - r := by linarith
  have hrL : 0 ≤ r ^ L := by positivity
  have hsq : r ^ (2 * L) = r ^ L * r ^ L := by rw [two_mul, pow_add]
  refine key.trans ?_
  have hH0 : 0 ≤ ‖H‖ := norm_nonneg _
  have hX0 : 0 ≤ ‖X‖ := norm_nonneg _
  calc ‖1 - (outFieldMap M V W L)ᴴ * outFieldMap M V W L‖ + ‖outFieldMap M V W L‖ * ‖H‖ +
        ‖X‖ ^ 2 + ‖H‖ * ‖X‖ + ‖Y‖ * ‖X‖
      ≤ r ^ (2 * L) + 1 * (2 * r ^ (2 * L) / (1 - r)) + (r ^ L) ^ 2 +
          (2 * r ^ (2 * L) / (1 - r)) * r ^ L + r ^ L * r ^ L := by
        gcongr
    _ = (3 + 2 * (1 + r ^ L) / (1 - r)) * r ^ (2 * L) := by
        rw [hsq]; field_simp; ring

end Sandwich


end LinearQuerySynthesis
