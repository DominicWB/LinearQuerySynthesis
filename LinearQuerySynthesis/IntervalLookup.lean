/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.IntervalCircuit

/-!
# Lemma D.1 as a circuit: two record lookups and the interval unitary

The two record lookups and
the interval unitary realise the isometry of Lemma D.1 on the clean input.

The model, for one fixed value of the preserved control `c` (all gates are block diagonal in `c`,
so the controlled error is the largest branch error, `child_block_error`):

* registers `(label, record) × (offset, aux)`: the label and record registers are XOR registers,
  modelled as additive groups `Lb`, `Rc`; the offset register is `Fin Q` with `Q = ∑ d_x`; `aux` is
  the local flag and scratch of `U_d`;
* the intervals `[l_x, l_x + d_x)` are given by `finSigmaFinEquiv`: `t = l_x + v` with `v < d_x`;
* gates (each is a permutation matrix or a unitary controlled by the record register):
  `H` (uniform `t`), the first lookup `t ↦ (x(t), R_{x(t)})`, subtraction of `l_x` modulo `Q`,
  `U_{d_x}†`, the phase `e^{iφ_x}`, and the second lookup `x ↦ R_x` erasing the record.

* `interval_circuit_exact`: on the clean input the circuit gives
  `∑_x e^{iφ_x} √(d_x/Q) |x⟩|0⟩_work` exactly (empty intervals included).
* `intervalCircuit_mem_unitaryGroup`: the circuit is unitary.
* The query-free `U_d` is `uniform_interval_round`; finite-precision gates telescope
  (`list_prod_telescope`).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

section Gates

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The basis column `|s⟩`. -/
def ket (s : S) : Matrix S Unit ℂ := Matrix.of fun p _ => if p = s then 1 else 0

/-- The permutation matrix `|s⟩ ↦ |σ s⟩`. -/
def permMat (σ : Equiv.Perm S) : Matrix S S ℂ := Matrix.of fun p q => if p = σ q then 1 else 0

theorem permMat_mul_ket (σ : Equiv.Perm S) (s : S) : permMat σ * ket s = ket (σ s) := by
  ext p u
  simp only [permMat, ket, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']

theorem permMat_mul (σ τ : Equiv.Perm S) : permMat σ * permMat τ = permMat (σ * τ) := by
  ext p q
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ q)]
  · by_cases h : p = σ (τ q) <;> simp [h]
  · intro r _ hr; simp [hr]
  · simp

theorem permMat_one : permMat (1 : Equiv.Perm S) = 1 := by
  ext p q; by_cases h : p = q <;> simp [permMat, Matrix.one_apply, h]

theorem permMat_conjTranspose (σ : Equiv.Perm S) : (permMat σ)ᴴ = permMat σ⁻¹ := by
  ext p q
  simp only [conjTranspose_apply, permMat, Matrix.of_apply]
  have h' : (p = σ⁻¹ q) ↔ (q = σ p) := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp only [h']
  split_ifs <;> simp

theorem permMat_mem_unitaryGroup (σ : Equiv.Perm S) : permMat σ ∈ unitaryGroup S ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, permMat_conjTranspose, permMat_mul,
    mul_inv_cancel, permMat_one]

end Gates

section Controlled

variable {Γ T : Type*} [Fintype Γ] [Fintype T] [DecidableEq Γ] [DecidableEq T]

/-- `|γ⟩ ⊗ v`. -/
def ketC (γ : Γ) (v : Matrix T Unit ℂ) : Matrix (Γ × T) Unit ℂ :=
  Matrix.of fun p u => if p.1 = γ then v p.2 u else 0

theorem ket_pair (γ : Γ) (τ : T) : ket (γ, τ) = ketC γ (ket τ) := by
  ext p u
  simp only [ket, ketC, Matrix.of_apply, Prod.ext_iff]
  by_cases h : p.1 = γ <;> simp [h]

theorem ctrl_mul_ketC (F : Γ → Matrix T T ℂ) (γ : Γ) (v : Matrix T Unit ℂ) :
    ctrl F * ketC γ v = ketC γ (F γ * v) := by
  ext p u
  simp only [ctrl, ketC, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h : p.1 = γ
  · subst h
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro b _ hb; simp [Ne.symm hb, hb]
    · simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hb : p.1 = b
    · subst hb; simp [h]
    · simp [hb]

theorem ketC_smul (γ : Γ) (c : ℂ) (v : Matrix T Unit ℂ) : ketC γ (c • v) = c • ketC γ v := by
  ext p u; simp only [ketC, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem ketC_sum {ι : Type*} (s : Finset ι) (γ : Γ) (v : ι → Matrix T Unit ℂ) :
    ketC γ (∑ i ∈ s, v i) = ∑ i ∈ s, ketC γ (v i) := by
  ext p u
  simp only [ketC, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

theorem ketC_zero (γ : Γ) : ketC γ (0 : Matrix T Unit ℂ) = 0 := by
  ext p u; simp [ketC]

end Controlled

section Interval

variable {D₀ : ℕ} (d : Fin D₀ → ℕ) [NeZero (∑ x, d x)]
variable {Ax : Type*} [Fintype Ax] [DecidableEq Ax]
variable {Lb Rc : Type*} [AddCommGroup Lb] [AddCommGroup Rc] [Fintype Lb] [Fintype Rc]
  [DecidableEq Lb] [DecidableEq Rc]

/-- The left endpoint `l_x = ∑_{y<x} d_y`. -/
def leftEnd (x : Fin D₀) : ℕ := ∑ i : Fin x, d (Fin.castLE x.2.le i)

/-- The interval decomposition `t = l_x + v`, `v < d_x`, of `0 ≤ t < Q`. -/
abbrev intervalEquiv : (Σ x : Fin D₀, Fin (d x)) ≃ Fin (∑ x, d x) := finSigmaFinEquiv

theorem intervalEquiv_val (k : Σ x : Fin D₀, Fin (d x)) :
    ((intervalEquiv d k : Fin _) : ℕ) = leftEnd d k.1 + k.2 := finSigmaFinEquiv_apply k

theorem d_le_sum (x : Fin D₀) : d x ≤ ∑ y, d y :=
  Finset.single_le_sum (fun y _ => Nat.zero_le (d y)) (Finset.mem_univ x)

/-- The offset `v < d_x` as a value of the `t` register. -/
def offsetEmb (x : Fin D₀) (v : Fin (d x)) : Fin (∑ y, d y) :=
  ⟨v, lt_of_lt_of_le v.2 (d_le_sum d x)⟩

/-- The first lookup `(ℓ, ρ, t) ↦ (ℓ + enc x(t), ρ + rec x(t), t)`. -/
def lookup1Equiv (enc : Fin D₀ → Lb) (rec : Fin D₀ → Rc) :
    Equiv.Perm ((Lb × Rc) × (Fin (∑ x, d x) × Ax)) where
  toFun p := ((p.1.1 + enc ((intervalEquiv d).symm p.2.1).1,
    p.1.2 + rec ((intervalEquiv d).symm p.2.1).1), p.2)
  invFun p := ((p.1.1 - enc ((intervalEquiv d).symm p.2.1).1,
    p.1.2 - rec ((intervalEquiv d).symm p.2.1).1), p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Subtraction of `l_x` (read from the record) modulo `Q` in the `t` register. -/
def subEquiv (lRec : Rc → Fin (∑ x, d x)) :
    Equiv.Perm ((Lb × Rc) × (Fin (∑ x, d x) × Ax)) where
  toFun p := (p.1, (p.2.1 - lRec p.1.2, p.2.2))
  invFun p := (p.1, (p.2.1 + lRec p.1.2, p.2.2))
  left_inv p := by simp
  right_inv p := by simp

/-- The second lookup `(ℓ, ρ) ↦ (ℓ, ρ - g(ℓ))`, addressed by the label only. -/
def lookup2Equiv (g : Lb → Rc) : Equiv.Perm ((Lb × Rc) × (Fin (∑ x, d x) × Ax)) where
  toFun p := ((p.1.1, p.1.2 - g p.1.1), p.2)
  invFun p := ((p.1.1, p.1.2 + g p.1.1), p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The circuit of Lemma D.1: `H`, lookup, subtraction, `U_{d_x}†`, phase, lookup. -/
noncomputable def intervalCircuit (Had : Matrix (Fin (∑ x, d x) × Ax) (Fin (∑ x, d x) × Ax) ℂ)
    (U : ℕ → Matrix (Fin (∑ x, d x) × Ax) (Fin (∑ x, d x) × Ax) ℂ) (enc : Fin D₀ → Lb)
    (rec : Fin D₀ → Rc) (lRec : Rc → Fin (∑ x, d x)) (dRec : Rc → ℕ) (φRec : Rc → ℝ)
    (g : Lb → Rc) : Matrix ((Lb × Rc) × (Fin (∑ x, d x) × Ax))
      ((Lb × Rc) × (Fin (∑ x, d x) × Ax)) ℂ :=
  permMat (lookup2Equiv d g) *
    ctrl (fun γ : Lb × Rc => Complex.exp (φRec γ.2 * Complex.I) •
      (1 : Matrix (Fin (∑ x, d x) × Ax) (Fin (∑ x, d x) × Ax) ℂ)) *
    ctrl (fun γ : Lb × Rc => (U (dRec γ.2))ᴴ) * permMat (subEquiv d lRec) *
    permMat (lookup1Equiv d enc rec) * ctrl (fun _ : Lb × Rc => Had)

theorem intervalCircuit_mem_unitaryGroup {Had : Matrix (Fin (∑ x, d x) × Ax) (Fin (∑ x, d x) × Ax) ℂ}
    (hHad : Had ∈ unitaryGroup _ ℂ) {U : ℕ → Matrix (Fin (∑ x, d x) × Ax) (Fin (∑ x, d x) × Ax) ℂ}
    (hU : ∀ n, U n ∈ unitaryGroup _ ℂ) (enc : Fin D₀ → Lb) (rec : Fin D₀ → Rc)
    (lRec : Rc → Fin (∑ x, d x)) (dRec : Rc → ℕ) (φRec : Rc → ℝ) (g : Lb → Rc) :
    intervalCircuit d Had U enc rec lRec dRec φRec g ∈ unitaryGroup _ ℂ := by
  have hph : ∀ γ : Lb × Rc, Complex.exp (φRec γ.2 * Complex.I) •
      (1 : Matrix (Fin (∑ x, d x) × Ax) (Fin (∑ x, d x) × Ax) ℂ) ∈ unitaryGroup _ ℂ := by
    intro γ
    have hc : Complex.exp (φRec γ.2 * Complex.I) * star (Complex.exp (φRec γ.2 * Complex.I)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]; simp
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, hc, one_smul]
  have hUi : ∀ γ : Lb × Rc, (U (dRec γ.2))ᴴ ∈ unitaryGroup _ ℂ := fun γ => by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem (hU _)
  unfold intervalCircuit
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) (ctrl_mem_unitaryGroup hph))
    (ctrl_mem_unitaryGroup hUi)) (permMat_mem_unitaryGroup _)) (permMat_mem_unitaryGroup _))
    (ctrl_mem_unitaryGroup fun _ => hHad)

/-- **Lemma D.1, exact circuit**: on the clean input `|0⟩`, the two record lookups and the interval
unitary produce `∑_x e^{iφ_x} √(d_x/Q) |x⟩` with label retained and record, offset and auxiliary
registers clean. Empty intervals never occur in the output, and `U_0` is never used. -/
theorem interval_circuit_exact (a0 : Ax)
    {Had : Matrix (Fin (∑ x, d x) × Ax) (Fin (∑ x, d x) × Ax) ℂ}
    (hHad : Had * ket ((0 : Fin (∑ x, d x)), a0) =
      ((Real.sqrt (∑ x, d x) : ℝ) : ℂ)⁻¹ • ∑ t, ket (t, a0))
    {U : ℕ → Matrix (Fin (∑ x, d x) × Ax) (Fin (∑ x, d x) × Ax) ℂ}
    (hUu : ∀ n, U n ∈ unitaryGroup _ ℂ)
    (hU : ∀ x, 0 < d x → U (d x) * ket ((0 : Fin (∑ y, d y)), a0) =
      ((Real.sqrt (d x) : ℝ) : ℂ)⁻¹ • ∑ v : Fin (d x), ket (offsetEmb d x v, a0))
    (enc : Fin D₀ → Lb) (rec : Fin D₀ → Rc) {lRec : Rc → Fin (∑ x, d x)} {dRec : Rc → ℕ}
    {φRec : Rc → ℝ} {g : Lb → Rc} (φ : Fin D₀ → ℝ)
    (hl : ∀ x, 0 < d x → ((lRec (rec x) : Fin _) : ℕ) = leftEnd d x)
    (hd : ∀ x, dRec (rec x) = d x) (hφ : ∀ x, φRec (rec x) = φ x) (hg : ∀ x, g (enc x) = rec x) :
    intervalCircuit d Had U enc rec lRec dRec φRec g * ket (((0 : Lb), (0 : Rc)), ((0 : Fin _), a0)) =
      ∑ x, (Complex.exp (φ x * Complex.I) * ((Real.sqrt (d x / ∑ y, d y) : ℝ) : ℂ)) •
        ket ((enc x, (0 : Rc)), ((0 : Fin _), a0)) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((Real.sqrt (∑ x, d x) : ℝ) : ℂ)⁻¹ := ⟨_, rfl⟩
  rw [← hc] at hHad
  -- step 1: Hadamards
  have s1 : ctrl (fun _ : Lb × Rc => Had) * ket (((0 : Lb), (0 : Rc)), ((0 : Fin (∑ y, d y)), a0)) =
      c • ∑ t, ket (((0 : Lb), (0 : Rc)), (t, a0)) := by
    rw [ket_pair, ctrl_mul_ketC, hHad, ketC_smul, ketC_sum]
    simp only [← ket_pair]
  -- step 2: first lookup
  have s2 : permMat (lookup1Equiv d enc rec) * (c • ∑ t, ket (((0 : Lb), (0 : Rc)), (t, a0))) =
      c • ∑ t, ket ((enc ((intervalEquiv d).symm t).1, rec ((intervalEquiv d).symm t).1),
        (t, a0)) := by
    rw [Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [permMat_mul_ket]
    simp [lookup1Equiv]
  -- step 3: subtraction, then regrouping by intervals
  have s3 : permMat (subEquiv d lRec) * (c • ∑ t, ket ((enc ((intervalEquiv d).symm t).1,
        rec ((intervalEquiv d).symm t).1), (t, a0))) =
      c • ∑ x, ketC (enc x, rec x) (∑ v : Fin (d x), ket (offsetEmb d x v, a0)) := by
    rw [Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    simp only [permMat_mul_ket, subEquiv, Equiv.coe_fn_mk]
    rw [← (intervalEquiv d).sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ketC_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Equiv.symm_apply_apply]
    rw [← ket_pair]
    congr 3
    -- `(l_x + v) - l_x = v` in `Fin (∑ y, d y)`
    have hpos : 0 < d x := lt_of_le_of_lt (Nat.zero_le _) v.2
    have hval := intervalEquiv_val d ⟨x, v⟩
    ext
    rw [Fin.sub_val_of_le]
    · rw [hval, hl x hpos]; simp [offsetEmb]
    · rw [Fin.le_def, hval, hl x hpos]; dsimp only; omega
  -- step 4: `U_{d_x}†`
  have s4 : ∀ x, ctrl (fun γ : Lb × Rc => (U (dRec γ.2))ᴴ) *
      ketC (enc x, rec x) (∑ v : Fin (d x), ket (offsetEmb d x v, a0)) =
      ((Real.sqrt (d x) : ℝ) : ℂ) • ket ((enc x, rec x), ((0 : Fin (∑ y, d y)), a0)) := by
    intro x
    rw [ctrl_mul_ketC]
    dsimp only
    rw [hd x]
    rcases Nat.eq_zero_or_pos (d x) with h0 | hpos
    · have : (∑ v : Fin (d x), ket (offsetEmb d x v, a0)) = 0 := by
        have : IsEmpty (Fin (d x)) := by rw [h0]; infer_instance
        simp
      rw [this, Matrix.mul_zero, ketC_zero, h0]; simp
    · have hsum : (∑ v : Fin (d x), ket (offsetEmb d x v, a0)) =
          ((Real.sqrt (d x) : ℝ) : ℂ) • (U (d x) * ket ((0 : Fin (∑ y, d y)), a0)) := by
        rw [hU x hpos, smul_smul, mul_inv_cancel₀, one_smul]
        exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hpos)).ne'
      have hUU : (U (d x))ᴴ * U (d x) = 1 := by
        simpa [star_eq_conjTranspose] using (hUu (d x)).1
      rw [hsum, Matrix.mul_smul, ← Matrix.mul_assoc, hUU, Matrix.one_mul, ketC_smul, ← ket_pair]
  -- step 5: phase; step 6: second lookup
  have s5 : ∀ x, permMat (lookup2Equiv d g) * (ctrl (fun γ : Lb × Rc =>
      Complex.exp (φRec γ.2 * Complex.I) • (1 : Matrix (Fin (∑ y, d y) × Ax) (Fin (∑ y, d y) × Ax) ℂ)) *
        ket ((enc x, rec x), ((0 : Fin (∑ y, d y)), a0))) =
      Complex.exp (φ x * Complex.I) • ket ((enc x, (0 : Rc)), ((0 : Fin (∑ y, d y)), a0)) := by
    intro x
    rw [ket_pair, ctrl_mul_ketC, Matrix.smul_mul, Matrix.one_mul, ketC_smul, ← ket_pair,
      Matrix.mul_smul, permMat_mul_ket]
    simp [lookup2Equiv, hg x, hφ x]
  -- assemble
  unfold intervalCircuit
  simp only [Matrix.mul_assoc]
  rw [s1, s2, s3, Matrix.mul_smul, Matrix.mul_sum]
  simp only [s4, Matrix.mul_smul, Matrix.mul_sum]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [s5 x, smul_smul, smul_smul]
  congr 1
  rw [Real.sqrt_div (Nat.cast_nonneg _), hc]
  push_cast
  ring

end Interval

end LinearQuerySynthesis
