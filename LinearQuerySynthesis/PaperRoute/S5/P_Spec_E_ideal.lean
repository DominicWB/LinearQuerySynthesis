/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Appendix F, Theorem F.1, block E: the ideal signed rounds

`Spec_E_ideal` (`S5/Build.lean`) along the argument.
With `k' = 2^m`, `m = ⌈log₂ k⌉`, `W = walshSigned σ = H S_σ`, `q = ⌈8√B_λ⌉` and
`γ = sin(π/(4q+2))`:

* the preparation `𝒫 = rotBlock(γ√k' y) · H^{⊗m}` on the zero input puts amplitude
  `(1/√k') γ√k' y_a = γ (W F(Z_λ))_{aj}` on flag one at output index `a` (no clipping,
  since `γ · 4√B_λ ≤ 1/2 < 3/4` on the success event), so the selected block is `γ` times the
  isometry `isoE` (`|λ, j⟩ ↦ |λ⟩ ⊗ W F(Z_λ)|j⟩`, norm one because `W` and `F(Z_λ)` preserve
  norm) (`block_eq`);
* `q` signed rounds then give exactly `υ · isoE` with no sign `(-1)^q`, and the flag flip carries
  it to flag zero (`Sec6.signed_rounds_flip`);
* `W† = S_σ H` (`sign_mul_had_apply`) returns the padded column `F(Z_λ)|j⟩` (`final_eq`).

The unitarity of `H^{⊗m}` and of the block rotation (facts of `Spec_E_small`) is reproved here
(`hadS_mem`, `rotBlock_mem`). No hypothesis is added.
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Gates

namespace Col

open Matrix

namespace EIdeal

section IdealRounds

variable {b k m : ℕ}

/-- `H^{⊗m}` acts on the output index only. -/
theorem hadS_mul_apply {ι : Type*} (X : Matrix (Sm b k m) ι ℂ) (p : Sm b k m) (c : ι) :
    ((hadS : Matrix (Sm b k m) (Sm b k m) ℂ) * X) p c =
      ∑ a, walshSigned (fun _ => false) p.2.1 a * X (p.1, (a, p.2.2)) c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single p.2.2]
    · simp [hadS]
    · intro f _ hf; simp [hadS, Ne.symm hf]
    · simp
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => ?_; simp [hadS, Ne.symm hx]
  · simp

/-- The block rotation acts on the flag only, with the amplitude of the block. -/
theorem rotBlock_mul_apply {ι : Type*} (amp : Lab b k → (Fin m → Bool) → ℂ)
    (X : Matrix (Sm b k m) ι ℂ) (p : Sm b k m) (c : ι) :
    (rotBlock amp * X) p c = ∑ f, flagRot (amp p.1 p.2.1) p.2.2 f * X (p.1, (p.2.1, f)) c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single p.2.1]
    · simp [rotBlock]
    · intro a _ ha; refine Finset.sum_eq_zero fun f _ => ?_; simp [rotBlock, Ne.symm ha]
    · simp
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => ?_; simp [rotBlock, Ne.symm hx]
  · simp

/-- The flag flip. -/
theorem flipS_mul_apply {ι : Type*} (X : Matrix (Sm b k m) ι ℂ) (p : Sm b k m) (c : ι) :
    ((flipS : Matrix (Sm b k m) (Sm b k m) ℂ) * X) p c = X (p.1, (p.2.1, !p.2.2)) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (p.1, (p.2.1, !p.2.2))]
  · simp [flipS]
  · rintro ⟨l, a, f⟩ _ hne
    have h : ¬ (p.1 = l ∧ p.2.1 = a ∧ p.2.2 = !f) := by
      rintro ⟨rfl, rfl, e⟩; exact hne (by simp [e])
    simp only [flipS, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    exact ite_eq_right h
  · simp

/-- The input port selects output index zero and flag zero. -/
theorem mul_iota0_apply {ι : Type*} (X : Matrix ι (Sm b k m) ℂ) (c : ι) (l : Lab b k) :
    (X * (iota0 : Matrix (Sm b k m) (Lab b k) ℂ)) c l = X c (l, (zeros _, false)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (l, (zeros _, false))]
  · simp [iota0]
  · rintro ⟨l', a, f⟩ _ hne
    have h : ¬ (l' = l ∧ a = zeros (Fin m) ∧ f = false) := by
      rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
    simp only [iota0, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    exact ite_eq_right h
  · simp

/-- The adjoint of the success port reads flag one. -/
theorem ups_conjTranspose_mul_apply {ι : Type*} (X : Matrix (Sm b k m) ι ℂ)
    (r : Lab b k × (Fin m → Bool)) (c : ι) :
    ((ups : Matrix (Sm b k m) (Lab b k × (Fin m → Bool)) ℂ)ᴴ * X) r c =
      X (r.1, (r.2, true)) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (r.1, (r.2, true))]
  · simp [ups]
  · rintro ⟨l', a, f⟩ _ hne
    have h : ¬ (l' = r.1 ∧ a = r.2 ∧ f = true) := by
      rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
    simp only [ups, conjTranspose_apply, Matrix.of_apply]
    rw [ite_eq_right h, star_zero, zero_mul]
  · simp

/-- The success port writes flag one. -/
theorem ups_mul_apply {ι : Type*} (X : Matrix (Lab b k × (Fin m → Bool)) ι ℂ) (p : Sm b k m)
    (c : ι) :
    ((ups : Matrix (Sm b k m) (Lab b k × (Fin m → Bool)) ℂ) * X) p c =
      if p.2.2 = true then X (p.1, p.2.1) c else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (p.1, p.2.1)]
  · by_cases h : p.2.2 = true <;> simp [ups, h]
  · rintro ⟨l', a⟩ _ hne
    have h : ¬ (p.1 = l' ∧ p.2.1 = a ∧ p.2.2 = true) := by
      rintro ⟨rfl, rfl, -⟩; exact hne rfl
    simp only [ups, Matrix.of_apply]
    rw [ite_eq_right h, zero_mul]
  · simp

/-- `S_σ H = Wᴴ` entrywise (`W = H S_σ`, `H` real symmetric). -/
theorem sign_mul_had_apply (σ : (Fin m → Bool) → Bool) (c a : Fin m → Bool) :
    (if σ c then -1 else 1) * walshSigned (fun _ => false) c a = star (walshSigned σ a c) := by
  have hf : (Finset.univ.filter fun i => (c i && a i) = true) =
      Finset.univ.filter fun i => (a i && c i) = true :=
    Finset.filter_congr fun i _ => by rw [Bool.and_comm]
  simp only [walshSigned, Matrix.of_apply, hf]
  rw [Complex.star_def, map_mul, map_mul, map_inv₀, Complex.conj_ofReal, map_pow, map_neg,
    map_one, apply_ite (starRingEnd ℂ), map_neg, map_one]
  simp only [Bool.false_eq_true, ite_false, mul_one]
  ring

/-- `H` is self-adjoint. -/
theorem had_conjTranspose :
    (walshSigned (m := m) fun _ => false)ᴴ = walshSigned fun _ => false := by
  ext a c
  rw [conjTranspose_apply, ← sign_mul_had_apply]
  simp

/-- `H` is self-inverse. -/
theorem had_mul_had :
    (walshSigned (m := m) fun _ => false) * walshSigned (fun _ => false) = 1 := by
  have h := walshSigned_mem_unitaryGroup (m := m) fun _ => false
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, had_conjTranspose] at h
  exact h

/-- `H^{⊗m}` on the output index is unitary. -/
theorem hadS_mem : (hadS : Matrix (Sm b k m) (Sm b k m) ℂ) ∈ unitaryGroup (Sm b k m) ℂ := by
  have hst : star (hadS : Matrix (Sm b k m) (Sm b k m) ℂ) = hadS := by
    rw [star_eq_conjTranspose]
    ext p p'
    simp only [hadS, conjTranspose_apply, Matrix.of_apply]
    by_cases h : p'.1 = p.1 ∧ p'.2.2 = p.2.2
    · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
      have := congrFun (congrFun (had_conjTranspose (m := m)) p.2.1) p'.2.1
      rwa [conjTranspose_apply] at this
    · rw [ite_eq_right h, ite_eq_right fun e => h ⟨e.1.symm, e.2.symm⟩, star_zero]
  rw [mem_unitaryGroup_iff', hst]
  ext ⟨l, a, f⟩ ⟨l', a', f'⟩
  rw [hadS_mul_apply]
  have hH := congrFun (congrFun (had_mul_had (m := m)) a) a'
  rw [Matrix.mul_apply] at hH
  simp only [hadS, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : l = l' ∧ f = f'
  · simp only [h, and_self, ite_true, hH, Matrix.one_apply]
    by_cases ha : a = a' <;> simp [ha]
  · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]
    rw [ite_eq_right]
    exact fun e => h ⟨e.1, e.2.2⟩

/-- The block rotation is unitary (`flagRot` is unitary for every amplitude). -/
theorem rotBlock_mem (amp : Lab b k → (Fin m → Bool) → ℂ) :
    rotBlock amp ∈ unitaryGroup (Sm b k m) ℂ := by
  have h : rotBlock amp = ctrl (fun l => ctrl fun a => flagRot (amp l a)) := by
    ext p p'
    simp only [rotBlock, ctrl_apply, Matrix.of_apply, ite_and]
  rw [h]
  exact ctrl_mem_unitaryGroup fun l => ctrl_mem_unitaryGroup fun a => flagRot_mem_unitaryGroup _

variable {s : ℕ}

/-- The isometry of the selected block: `|λ, j⟩ ↦ |λ⟩ ⊗ W F(Z_λ)|j⟩`. -/
noncomputable def isoE (σ : (Fin m → Bool) → Bool) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (z : (Fin b → Bool) → Fin s → ℂ) : Matrix (Lab b k × (Fin m → Bool)) (Lab b k) ℂ :=
  Matrix.of fun r l =>
    if r.1 = l then (walshSigned σ * padRows m k * feedback V (diagonal (z l.1))) r.2 l.2 else 0

/-- `W · pad · F(Z_λ)` is an isometry: `W` is unitary, the padding is an isometry and `F(Z_λ)` is
unitary ("`W` and `F(Z_λ)` preserve norm"). -/
theorem walsh_pad_feedback_isometry (σ : (Fin m → Bool) → Bool)
    (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (z : (Fin b → Bool) → Fin s → ℂ)
    (hk : k ≤ 2 ^ m) (hF : ∀ l, feedback V (diagonal (z l)) ∈ unitaryGroup (Fin k) ℂ)
    (l : Fin b → Bool) :
    (walshSigned σ * padRows m k * feedback V (diagonal (z l)))ᴴ *
      (walshSigned σ * padRows m k * feedback V (diagonal (z l))) = 1 := by
  have hW := walshSigned_mem_unitaryGroup σ
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hW
  have hFl := hF l
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hFl
  rw [conjTranspose_mul, conjTranspose_mul]
  calc _ = (feedback V (diagonal (z l)))ᴴ *
        ((padRows m k)ᴴ * ((walshSigned σ)ᴴ * walshSigned σ) * padRows m k) *
          feedback V (diagonal (z l)) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hW, Matrix.mul_one, padRows_isometry hk, Matrix.mul_one, hFl]

/-- The selected block is an isometry. -/
theorem isoE_isometry (σ : (Fin m → Bool) → Bool) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (z : (Fin b → Bool) → Fin s → ℂ) (hk : k ≤ 2 ^ m)
    (hF : ∀ l, feedback V (diagonal (z l)) ∈ unitaryGroup (Fin k) ℂ) :
    (isoE σ V z)ᴴ * isoE σ V z = 1 := by
  ext l l'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single l]
  · simp only [isoE, conjTranspose_apply, Matrix.of_apply, ite_true, Matrix.one_apply]
    by_cases h : l = l'
    · subst h
      have := congrFun (congrFun (walsh_pad_feedback_isometry σ V z hk hF l.1) l.2) l.2
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
      simpa [conjTranspose_apply] using this
    · simp [h]
  · intro l'' _ hl; refine Finset.sum_eq_zero fun a _ => ?_; simp [isoE, hl]
  · simp

/-- **The selected block of the ideal preparation**: on the success event no
amplitude is clipped, and the flag-one component of `rotBlock · H^{⊗m}` on the zero input is
`γ` times the isometry `isoE`. -/
theorem block_eq {q : ℕ} (σ : (Fin m → Bool) → Bool)
    (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (z : (Fin b → Bool) → Fin s → ℂ)
    (hamp : ∀ l a, ‖ampStar σ V z (colCst q m) l a‖ ≤ 3 / 4) :
    (ups : Matrix (Sm b k m) (Lab b k × (Fin m → Bool)) ℂ)ᴴ *
        (rotBlock (ampStar σ V z (colCst q m)) * hadS) * iota0 =
      (Real.sin (Real.pi / (4 * q + 2)) : ℂ) • isoE σ V z := by
  ext ⟨l', a⟩ l
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ups_conjTranspose_mul_apply, rotBlock_mul_apply]
  simp only [mul_iota0_apply]
  rw [Fintype.sum_bool, flagRot_of_norm_le (hamp l' a)]
  simp only [hadS, isoE, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : l' = l
  · subst h
    have hH0 : walshSigned (fun _ => false) a (zeros (Fin m)) =
        ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ := by
      simp [walshSigned, zeros]
    have hc : ((Real.sqrt (2 ^ m) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 ^ m)).ne'
    simp only [and_self, ite_true, Bool.true_eq_false, and_false, ite_false, mul_zero, zero_add,
      hH0, rotMat, Matrix.of_apply, ampStar, colCst, colGam]
    rw [Complex.ofReal_mul, mul_right_comm, mul_assoc _ _ (_ : ℂ)⁻¹, mul_inv_cancel₀ hc, mul_one]
  · simp [h]

/-- **`W† = S_σ H` returns the flag-zero padded column**. -/
theorem final_eq (σ : (Fin m → Bool) → Bool) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (z : (Fin b → Bool) → Fin s → ℂ) :
    signS σ * hadS * (flipS * ups * isoE σ V z) = (tgtS V z : Matrix (Sm b k m) (Lab b k) ℂ) := by
  have hW := walshSigned_mem_unitaryGroup σ
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hW
  ext ⟨l', c, f⟩ l
  rw [Matrix.mul_assoc, signS, diagonal_mul, hadS_mul_apply]
  simp only [Matrix.mul_assoc flipS, flipS_mul_apply, ups_mul_apply]
  cases f
  · simp only [Bool.not_false, ite_true, isoE, Matrix.of_apply, tgtS]
    by_cases h : l' = l
    · subst h
      simp only [ite_true, and_true]
      have e : (walshSigned σ)ᴴ * (walshSigned σ * padRows m k * feedback V (diagonal (z l'.1))) =
          padRows m k * feedback V (diagonal (z l'.1)) := by
        rw [Matrix.mul_assoc (walshSigned σ), ← Matrix.mul_assoc, hW, Matrix.one_mul]
      have e' := congrFun (congrFun e c) l'.2
      rw [Matrix.mul_apply] at e'
      rw [← e', Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, sign_mul_had_apply, conjTranspose_apply]
    · simp [h]
  · simp [tgtS]

/-- The ideal signed rounds for every `m` with `k ≤ 2^m`, every `q ≥ 1` and amplitudes in the
disk of radius `3/4`. -/
theorem core {q : ℕ} (σ : (Fin m → Bool) → Bool) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (z : (Fin b → Bool) → Fin s → ℂ) (hk : k ≤ 2 ^ m) (hq : 1 ≤ q)
    (hF : ∀ l, feedback V (diagonal (z l)) ∈ unitaryGroup (Fin k) ℂ)
    (hamp : ∀ l a, ‖ampStar σ V z (colCst q m) l a‖ ≤ 3 / 4) :
    signS σ * hadS * flipS *
        (-groverIterate (rotBlock (ampStar σ V z (colCst q m)) * hadS) iota0 ups) ^ q *
        (rotBlock (ampStar σ V z (colCst q m)) * hadS * iota0) =
      (tgtS V z : Matrix (Sm b k m) (Lab b k) ℂ) := by
  have hU := mul_mem (rotBlock_mem (ampStar σ V z (colCst q m)))
    (hadS_mem (b := b) (k := k) (m := m))
  have key := signed_rounds_flip hU iota0_isometry ups_isometry (isoE_isometry σ V z hk hF) hq
    (block_eq σ V z hamp) (F := flipS) (ι₀ := flipS * ups) rfl
  rw [Matrix.mul_assoc _ _ (rotBlock _ * hadS * iota0), Matrix.mul_assoc (signS σ * hadS) flipS,
    key]
  exact final_eq σ V z

end IdealRounds

end EIdeal

/-- **Block E (the ideal signed rounds)** of Theorem F.1: on the success event of
block D, with `q = ⌈8√B_λ⌉` and `γ = sin(π/(4q+2))`, every ideal amplitude `γ√k' (W F(Z_λ))_{aj}`
has norm at most `γ · 4√B_λ ≤ 1/2 < 3/4` (no clipping), the selected block of the preparation is
`γ` times an isometry, and `q` signed rounds, the flag flip and `W† = S_σ H` prepare exactly the
padded column `F(Z_λ)|j⟩` with the flag zero. -/
theorem Spec_E_ideal_holds : Spec_E_ideal := by
  intro b k s δ σ V z _ hδ0 hδ1 hF hspread
  have hB : 1 ≤ Blam b k δ := one_le_Blam b hδ0 (by linarith)
  have hsB : 1 ≤ Real.sqrt (Blam b k δ) := Real.one_le_sqrt.2 hB
  have hq8 : 8 * Real.sqrt (Blam b k δ) ≤ (colQ b k δ : ℝ) := Nat.le_ceil _
  have hq : 1 ≤ colQ b k δ := by exact_mod_cast (show (1 : ℝ) ≤ colQ b k δ by linarith)
  refine EIdeal.core σ V z (Nat.le_pow_clog (by norm_num) k) hq hF fun l a => ?_
  have hx0 : 0 ≤ Real.pi / (4 * (colQ b k δ : ℝ) + 2) := by positivity
  have hγ0 : 0 ≤ colGam (colQ b k δ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0
      (div_le_self Real.pi_pos.le (by linarith [(Nat.cast_nonneg (colQ b k δ) : (0 : ℝ) ≤ _)]))
  have hγ : colGam (colQ b k δ) ≤ Real.pi / (4 * (colQ b k δ : ℝ) + 2) := Real.sin_le hx0
  have hY := hspread l.1 l.2 a
  rw [ampStar, colCst, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hγ0 (Real.sqrt_nonneg _)), mul_assoc]
  calc colGam (colQ b k δ) * (Real.sqrt (2 ^ Nat.clog 2 k) *
        ‖(walshSigned σ * padRows (Nat.clog 2 k) k * feedback V (diagonal (z l.1))) a l.2‖)
      ≤ Real.pi / (4 * (colQ b k δ : ℝ) + 2) * (4 * Real.sqrt (Blam b k δ)) :=
        mul_le_mul hγ hY (by positivity) hx0
    _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_le_four, mul_nonneg (sub_nonneg.2 Real.pi_le_four)
          (Real.sqrt_nonneg (Blam b k δ))]
    _ ≤ 3 / 4 := by norm_num

end Col

end Sec6

end LinearQuerySynthesis
