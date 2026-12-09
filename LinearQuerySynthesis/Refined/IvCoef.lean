/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.PrepScr
import LinearQuerySynthesis.Refined.CoefRec
import LinearQuerySynthesis.Refined.CoefGates

/-!
# The interval unitary and the interval phase from coefficient rotations (Appendix H.4)

The interval preparation of Lemma D.1 with the rotations of Appendix H.4: the flag rotation of
`A_d` and the record-dependent phase are each one amplification round of the coefficient gadget
(`Gadget.coefV`), reading the signed coefficients of the record word `cwC`. The gadget's workspace
(the uniform register and the failure bit) sits beside the flag in the flag register
`FW r = Unif r × Fin 2 × Bool`, and it is **not** reset exactly: the leakage is charged on the
clean input.

* `Jw`: the clean embedding `|v, f⟩ ↦ |v, 0, 0, f⟩`; `pyB`: `σ_y` on the flag,
  `rotD_pyB`: `cos(α/2) I - i sin(α/2) σ_y = R_y(α)`.
* `wRot a b P`: one amplification round of the gadget (`wRot_clean`: within `8·2^{-r}` of
  `cI - isP` on the clean workspace, for coefficients within `2^{-r}`).
* `oaaRound_clean`: an amplification round of a contraction-close unitary on the image of an
  isometry `J`, with reflections about `J ι` and `J υ`, is within `3δ`: the preparation occurs
  three times, once reversed, and **the reversed use is justified by unitarity**
  (`Gadget.clean_error_adjoint`), not by the forward column alone.
* `wRot_one_clean`: the gadget with the coefficients `(2^r, 0)` is within `8·2^{-r}` of the
  identity on the clean workspace.
* `crotW`, `adW`, `flipW`, `ivW`: the attenuated preparation and the interval unitary with the
  gadget. On the offsets `v ≥ d` the rotation is the gadget with the coefficients of the identity,
  so that the elementary circuit runs one gadget whose coefficients a comparison selects;
  **`ivW_clean`**: `‖U_W J - J U_d‖ ≤ 3δ`; **`ivW_col`**: at the exact width and with gadgets within `ε` of the
  flag rotation and of the identity, `U_W|0, 0⟩` is within `3ε` of the uniform interval state
  with clean workspace, for every `1 ≤ d ≤ 2^q` (`24·2^{-r}` in `famX`, with `wRot_clean` and `wRot_one_clean`).
* `phW`, **`phW_col`**: the phase gate (the gadget with `P = I`), within `8·2^{-r}` of the phase on
  the clean workspace.
* **`famX`**: the `PrepFamX` on the coefficient record words `cwC` (`B = 2^β`): Hadamards on all
  offset bits, `ivW` and `phW` read from the word, `ε_U = 24·2^{-r}` and `ε_Φ = 8·2^{-r}`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace IvC

open Matrix

/-- The flag register with the rotation workspace: the uniform register, the failure bit and the
flag. -/
abbrev FW (r : ℕ) := Gadget.Sp r Bool

/-- The clean flag register. -/
def fw₀ (r : ℕ) : FW r := (Gadget.u0 r, 0, false)

/-! ### Permutations commuting with an embedding -/

theorem permMat_mul_eq {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (σ : Equiv.Perm X) (τ : Equiv.Perm A) (J : Matrix X A ℂ) (h : ∀ x a, J (σ x) (τ a) = J x a) :
    permMat σ * J = J * permMat τ := by
  ext x a
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (σ.symm x),
    Finset.sum_eq_single (τ a)]
  · simp only [permMat, Matrix.of_apply, Equiv.apply_symm_apply, ite_true, one_mul, mul_one]
    rw [← h (σ.symm x) a, Equiv.apply_symm_apply]
  · intro b _ hb
    simp [permMat, hb]
  · simp
  · intro y _ hy
    have : x ≠ σ y := by
      intro hx; exact hy (by rw [hx, Equiv.symm_apply_apply])
    simp [permMat, this]
  · simp

/-! ### An amplification round on the image of an isometry -/

section Round

variable {X A B C : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] [Fintype C] [DecidableEq C]

/-- **One amplification round on the image of an isometry.** If `‖V J - J V₀‖ ≤ δ` for unitaries
`V`, `V₀` and an isometry `J`, the round of `V` with the reflections about `J ι` and `J υ` is within
`3δ` of `J` times the round of `V₀`: two forward uses and one reversed use, the reversed one by
unitarity. -/
theorem oaaRound_clean {V : Matrix X X ℂ} {V₀ : Matrix A A ℂ} (hV : V ∈ unitaryGroup X ℂ)
    (hV₀ : V₀ ∈ unitaryGroup A ℂ) {J : Matrix X A ℂ} (hJ : Jᴴ * J = 1) {ι : Matrix A B ℂ}
    {υ : Matrix A C ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) {δ : ℝ}
    (h : ‖V * J - J * V₀‖ ≤ δ) :
    ‖oaaRound V (J * ι) (J * υ) * J - J * oaaRound V₀ ι υ‖ ≤ 3 * δ := by
  have hJι : (J * ι)ᴴ * (J * ι) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul, hι]
  have hJυ : (J * υ)ᴴ * (J * υ) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul, hυ]
  obtain ⟨R₀', hR₀'⟩ : ∃ R : Matrix X X ℂ, R = 1 - (2 : ℂ) • ((J * ι) * (J * ι)ᴴ) := ⟨_, rfl⟩
  obtain ⟨R₁', hR₁'⟩ : ∃ R : Matrix X X ℂ, R = 1 - (2 : ℂ) • ((J * υ) * (J * υ)ᴴ) := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R : Matrix A A ℂ, R = 1 - (2 : ℂ) • (ι * ιᴴ) := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R : Matrix A A ℂ, R = 1 - (2 : ℂ) • (υ * υᴴ) := ⟨_, rfl⟩
  have k₀ : R₀' * J = J * R₀ := by
    rw [hR₀', hR₀, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, conjTranspose_mul]
    congr 2
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have k₁ : R₁' * J = J * R₁ := by
    rw [hR₁', hR₁, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, conjTranspose_mul]
    congr 2
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have u₀' : R₀' ∈ unitaryGroup X ℂ := hR₀' ▸ reflection_mem_unitaryGroup hJι
  have u₁' : R₁' ∈ unitaryGroup X ℂ := hR₁' ▸ reflection_mem_unitaryGroup hJυ
  have u₀ : R₀ ∈ unitaryGroup A ℂ := hR₀ ▸ reflection_mem_unitaryGroup hι
  have u₁ : R₁ ∈ unitaryGroup A ℂ := hR₁ ▸ reflection_mem_unitaryGroup hυ
  have hVs : Vᴴ ∈ unitaryGroup X ℂ := by rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
  have hV₀s : V₀ᴴ ∈ unitaryGroup A ℂ := by rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV₀
  have hVd : ‖Vᴴ * J - J * V₀ᴴ‖ ≤ δ := by rw [Gadget.clean_error_adjoint hV J hV₀]; exact h
  have hk₀ : ‖R₀' * J - J * R₀‖ ≤ 0 := by rw [k₀, sub_self, norm_zero]
  have hk₁ : ‖R₁' * J - J * R₁‖ ≤ 0 := by rw [k₁, sub_self, norm_zero]
  have eO : oaaRound V (J * ι) (J * υ) = -(V * R₀' * Vᴴ * R₁' * V) := by rw [oaaRound, hR₀', hR₁']
  have eO₀ : oaaRound V₀ ι υ = -(V₀ * R₀ * V₀ᴴ * R₁ * V₀) := by rw [oaaRound, hR₀, hR₁]
  have m1 : V * R₀' ∈ unitaryGroup X ℂ := Submonoid.mul_mem _ hV u₀'
  have m2 : V * R₀' * Vᴴ ∈ unitaryGroup X ℂ := Submonoid.mul_mem _ m1 hVs
  have m3 : V * R₀' * Vᴴ * R₁' ∈ unitaryGroup X ℂ := Submonoid.mul_mem _ m2 u₁'
  rw [eO, eO₀, Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← norm_neg,
    neg_sub]
  have e1 := Gadget.clean_error_mul (norm_le_one_of_mem_unitaryGroup m3) J
    (norm_le_one_of_mem_unitaryGroup hV₀) (U₁ := V) (V₂ := V₀ * R₀ * V₀ᴴ * R₁)
  have e2 := Gadget.clean_error_mul (norm_le_one_of_mem_unitaryGroup m2) J
    (norm_le_one_of_mem_unitaryGroup u₁) (U₁ := R₁') (V₂ := V₀ * R₀ * V₀ᴴ)
  have e3 := Gadget.clean_error_mul (norm_le_one_of_mem_unitaryGroup m1) J
    (norm_le_one_of_mem_unitaryGroup hV₀s) (U₁ := Vᴴ) (V₂ := V₀ * R₀)
  have e4 := Gadget.clean_error_mul (norm_le_one_of_mem_unitaryGroup hV) J
    (norm_le_one_of_mem_unitaryGroup u₀) (U₁ := R₀') (V₂ := V₀)
  rw [norm_sub_rev] at e1
  linarith [norm_sub_rev (V * R₀' * Vᴴ * R₁' * V * J) (J * (V₀ * R₀ * V₀ᴴ * R₁ * V₀))]

end Round

section Emb

variable {Q : ℕ} (r : ℕ)

/-- **The clean embedding of the offset and the flag**: the workspace at zero. -/
noncomputable def Jw : Matrix (Fin Q × FW r) (Fin Q × Bool) ℂ := ctrl fun _ : Fin Q => Gadget.port r

theorem Jw_apply (p : Fin Q × FW r) (a : Fin Q × Bool) :
    Jw r p a = if p.1 = a.1 ∧ p.2.1 = Gadget.u0 r ∧ p.2.2.1 = 0 ∧ p.2.2.2 = a.2 then 1 else 0 := by
  obtain ⟨v, u, f, t⟩ := p
  obtain ⟨v', t'⟩ := a
  simp only [Jw, ctrl_apply, Gadget.port, Matrix.of_apply]
  by_cases h : v = v' <;> simp [h]

theorem Jw_isometry : (Jw (Q := Q) r)ᴴ * Jw (Q := Q) r = (1 : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ) := by
  rw [Jw, ctrl_conjTranspose, ctrl_mul_ctrl]
  simp only [Gadget.port_isometry]
  exact ctrl_one

theorem port_mul_ket (t : Bool) : Gadget.port r * ket t = ket ((Gadget.u0 r, 0, t) : FW r) := by
  ext p u
  rw [Matrix.mul_apply, Finset.sum_eq_single t]
  · obtain ⟨u', f, t'⟩ := p
    simp [Gadget.port, ket]
  · intro b _ hb; simp [ket, hb]
  · simp

theorem Jw_mul_ket (v : Fin Q) (t : Bool) :
    Jw r * ket (v, t) = ket ((v, (Gadget.u0 r, 0, t)) : Fin Q × FW r) := by
  ext p u
  rw [Matrix.mul_apply, Finset.sum_eq_single (v, t)]
  · rw [Jw_apply]
    obtain ⟨v', u', f, t'⟩ := p
    simp [ket]
  · intro b _ hb; simp [ket, hb]
  · simp

theorem Jw_eq_kron : Jw (Q := Q) r = (1 : Matrix (Fin Q) (Fin Q) ℂ) ⊗ₖ Gadget.port r := by
  ext ⟨v, w⟩ ⟨v', t⟩
  simp only [Jw, ctrl_apply, kroneckerMap_apply, one_apply]
  by_cases h : v = v' <;> simp [h]

end Emb

/-! ### The flag rotation and the gadget -/

section Gadget

variable (r : ℕ)

/-- `σ_y` on the flag (`false` is `|0⟩`). -/
noncomputable def pyB : Matrix Bool Bool ℂ :=
  Matrix.of fun f f' => if f = f' then 0 else if f then Complex.I else -Complex.I

theorem pyB_conjTranspose : pyBᴴ = pyB := by
  ext i j; cases i <;> cases j <;> simp [pyB, conjTranspose_apply]

theorem pyB_mul_self : pyB * pyB = 1 := by
  ext i j
  cases i <;> cases j <;> simp [pyB, Matrix.mul_apply]

theorem pyB_mem : pyB ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, pyB_conjTranspose, pyB_mul_self]

theorem rotD_pyB_eq (c s : ℝ) :
    Gadget.rotD c s pyB = Matrix.of fun f f' =>
      if f = f' then (c : ℂ) else if f then (s : ℂ) else -(s : ℂ) := by
  have hI : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  ext i j
  simp only [Gadget.rotD, pyB, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul]
  cases i <;> cases j <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, mul_one, mul_zero,
      sub_zero, zero_sub] <;>
    first | linear_combination (s : ℂ) * hI | linear_combination (-(s : ℂ)) * hI

/-- **`cos(α/2) I - i sin(α/2) σ_y` is the flag rotation `R_y(α)`.** -/
theorem rotD_pyB (α : ℝ) : Gadget.rotD (Real.cos (α / 2)) (Real.sin (α / 2)) pyB = ryM α := by
  rw [rotD_pyB_eq]; rfl

/-- **One amplification round of the coefficient gadget** on the flag register. -/
noncomputable def wRot (a b : ℤ) (P : Matrix Bool Bool ℂ) : Matrix (FW r) (FW r) ℂ :=
  oaaRound (Gadget.coefV r (CoefG.Qh r) a b P) (Gadget.port r) (Gadget.port r)

theorem wRot_mem {P : Matrix Bool Bool ℂ} (hP : P ∈ unitaryGroup Bool ℂ) (a b : ℤ) :
    wRot r a b P ∈ unitaryGroup (FW r) ℂ :=
  oaaRound_mem_unitaryGroup (Gadget.coefV_mem_unitaryGroup (CoefG.Qh_mem_unitaryGroup r) a b hP)
    Gadget.port_isometry Gadget.port_isometry

/-- **The clean-input error of the gadget** (`Gadget.coefRot_clean_error`). -/
theorem wRot_clean {P : Matrix Bool Bool ℂ} (hP : P ∈ unitaryGroup Bool ℂ) (hPh : Pᴴ = P)
    {a b : ℤ} (ha : a.natAbs ≤ 2 ^ r) (hb : b.natAbs ≤ 2 ^ r) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hc : |(a : ℝ) / 2 ^ r - c| ≤ 1 / 2 ^ r) (hs : |(b : ℝ) / 2 ^ r - s| ≤ 1 / 2 ^ r) :
    ‖wRot r a b P * Gadget.port r - Gadget.port r * Gadget.rotD c s P‖ ≤ 8 * (1 / 2 ^ r) :=
  Gadget.coefRot_clean_error (CoefG.Qh_mem_unitaryGroup r) (CoefG.Qh_uniform r) ha hb hP hPh hcs hc
    hs

/-- **The gadget with the coefficients `(2^r, 0)` of the identity** is within `8·2^{-r}` of the
identity on the clean workspace. -/
theorem wRot_one_clean :
    ‖wRot r (2 ^ r) 0 pyB * Gadget.port r - Gadget.port r‖ ≤ 8 * (1 / 2 ^ r) := by
  have h := wRot_clean r pyB_mem pyB_conjTranspose (a := 2 ^ r) (b := 0) (c := 1) (s := 0)
    (by simp) (by simp) (by norm_num) (by simp) (by simp)
  have e : Gadget.rotD 1 0 pyB = 1 := by simp [Gadget.rotD]
  rwa [e, Matrix.mul_one] at h

end Gadget

/-! ### The interval unitary with the gadget -/

section Interval

variable (r : ℕ) {Q : ℕ}

/-- The rotation of the flag register by `W` on the offsets `v < d`, and by `W₁` on the others.
The gate-level circuit runs one gadget whose coefficients a comparison selects: the record's
coefficients below `d`, those of the identity, `(2^r, 0)`, from `d` on (`W₁` is the gadget with
those coefficients, which is the identity on the clean workspace). -/
noncomputable def crotW (d : ℕ) (W W₁ : Matrix (FW r) (FW r) ℂ) :
    Matrix (Fin Q × FW r) (Fin Q × FW r) ℂ :=
  ctrl fun v : Fin Q => if (v : ℕ) < d then W else W₁

theorem crotW_mem (d : ℕ) {W W₁ : Matrix (FW r) (FW r) ℂ} (hW : W ∈ unitaryGroup _ ℂ)
    (hW₁ : W₁ ∈ unitaryGroup _ ℂ) :
    crotW (Q := Q) r d W W₁ ∈ unitaryGroup _ ℂ :=
  ctrl_mem_unitaryGroup fun v => by
    split_ifs
    · exact hW
    · exact hW₁

/-- **The attenuated preparation with the gadget**: Hadamards on the low `h` offset bits, then the
gadget on the flag register on the offsets `v < d`. -/
noncomputable def adW (q h d : ℕ) (W W₁ : Matrix (FW r) (FW r) ℂ) :
    Matrix (Fin (2 ^ q) × FW r) (Fin (2 ^ q) × FW r) ℂ :=
  crotW r d W W₁ * (hadAt q h ⊗ₖ (1 : Matrix (FW r) (FW r) ℂ))

theorem adW_mem (q h d : ℕ) {W W₁ : Matrix (FW r) (FW r) ℂ} (hW : W ∈ unitaryGroup _ ℂ)
    (hW₁ : W₁ ∈ unitaryGroup _ ℂ) : adW r q h d W W₁ ∈ unitaryGroup _ ℂ :=
  Submonoid.mul_mem _ (crotW_mem r d hW hW₁)
    (kronecker_mem_unitary (hadAt_mem q h) (Submonoid.one_mem _))

/-- The flip of the flag. -/
def flipW : Equiv.Perm (Fin Q × FW r) where
  toFun p := (p.1, (p.2.1, p.2.2.1, !p.2.2.2))
  invFun p := (p.1, (p.2.1, p.2.2.1, !p.2.2.2))
  left_inv p := by simp
  right_inv p := by simp

/-- **The interval unitary with the gadget**: one amplification round of `A` with the reflections
about the clean offset, flag and workspace and about the flag `1` with clean workspace, then the
flag flip. -/
noncomputable def ivW [NeZero Q] (A : Matrix (Fin Q × FW r) (Fin Q × FW r) ℂ) :
    Matrix (Fin Q × FW r) (Fin Q × FW r) ℂ :=
  permMat (flipW r) * oaaRound A (Jw r * ket ((0 : Fin Q), false)) (Jw r * flagOne)

theorem ivW_mem [NeZero Q] {A : Matrix (Fin Q × FW r) (Fin Q × FW r) ℂ}
    (hA : A ∈ unitaryGroup _ ℂ) : ivW r A ∈ unitaryGroup _ ℂ := by
  have h1 : (Jw (Q := Q) r * ket ((0 : Fin Q), false))ᴴ * (Jw (Q := Q) r * ket ((0 : Fin Q), false)) =
      (1 : Matrix Unit Unit ℂ) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Jw r)ᴴ, Jw_isometry,
      Matrix.one_mul, ket_isometry]
  have h2 : (Jw (Q := Q) r * flagOne (Q := Q))ᴴ * (Jw (Q := Q) r * flagOne (Q := Q)) =
      (1 : Matrix (Fin Q) (Fin Q) ℂ) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Jw r)ᴴ, Jw_isometry,
      Matrix.one_mul, flagOne_isometry]
  exact Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) (oaaRound_mem_unitaryGroup hA h1 h2)

theorem flipW_Jw [NeZero Q] : permMat (flipW (Q := Q) r) * Jw r = Jw r * permMat flagFlip := by
  refine permMat_mul_eq _ _ _ fun x a => ?_
  rw [Jw_apply, Jw_apply]
  simp only [flipW, flagFlip, Equiv.coe_fn_mk]
  obtain ⟨v, u, f, t⟩ := x
  obtain ⟨v', t'⟩ := a
  cases t <;> cases t' <;> simp

/-- **The interval unitary with the gadget is close to the ideal one on the clean workspace**: if
`‖A' J - J A‖ ≤ δ` then `‖U(A') J - J U(A)‖ ≤ 3δ`. -/
theorem ivW_clean [NeZero Q] {A' : Matrix (Fin Q × FW r) (Fin Q × FW r) ℂ}
    (hA' : A' ∈ unitaryGroup _ ℂ) {A : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ}
    (hA : A ∈ unitaryGroup _ ℂ) {δ : ℝ} (h : ‖A' * Jw r - Jw r * A‖ ≤ δ) :
    ‖ivW r A' * Jw r - Jw r * intervalU A‖ ≤ 3 * δ := by
  rw [ivW, intervalU, Matrix.mul_assoc, ← Matrix.mul_assoc (Jw r) (permMat flagFlip),
    ← flipW_Jw, Matrix.mul_assoc, ← Matrix.mul_sub, norm_unitary_mul (permMat_mem_unitaryGroup _)]
  exact oaaRound_clean hA' hA (Jw_isometry r) (ket_isometry _) flagOne_isometry h

/-- **The attenuated preparation with the gadget** is within `ε` of `A_d(α)` on the clean
workspace when the gadget is within `ε` of `R_y(α)`. -/
theorem adW_clean (q h d : ℕ) {W W₁ : Matrix (FW r) (FW r) ℂ} {α ε : ℝ} (hε : 0 ≤ ε)
    (hWc : ‖W * Gadget.port r - Gadget.port r * ryM α‖ ≤ ε)
    (hW₁c : ‖W₁ * Gadget.port r - Gadget.port r‖ ≤ ε) :
    ‖adW r q h d W W₁ * Jw r - Jw r * adGate q h d α‖ ≤ ε := by
  have hHJ : (hadAt q h ⊗ₖ (1 : Matrix (FW r) (FW r) ℂ)) * Jw r =
      Jw r * (hadAt q h ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
    rw [Jw_eq_kron, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hcrot : ‖crotW r d W W₁ * Jw r - Jw r * crot (2 ^ q) d α‖ ≤ ε := by
    have := Gadget.ctrl_clean_error (fun v : Fin (2 ^ q) => if (v : ℕ) < d then W else W₁)
      (Gadget.port r) (fun v : Fin (2 ^ q) => if (v : ℕ) < d then ryM α else 1) hε (fun v => by
        split_ifs
        · exact hWc
        · rw [Matrix.mul_one]; exact hW₁c)
    exact this
  rw [adW, adGate, Matrix.mul_assoc, hHJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul,
    norm_mul_unitary (kronecker_mem_unitary (hadAt_mem q h) (Submonoid.one_mem _))]
  exact hcrot

/-- **The first column of the interval unitary with the gadget**: at the width `h_d` and a gadget
within `ε` of `R_y(θ_d)`, `U|0, 0⟩` is within `3ε` of the uniform interval state with clean
workspace. -/
theorem ivW_col {q d : ℕ} (hd : 1 ≤ d) (hdq : d ≤ 2 ^ q) {W W₁ : Matrix (FW r) (FW r) ℂ}
    (hW : W ∈ unitaryGroup _ ℂ) (hW₁ : W₁ ∈ unitaryGroup _ ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hWc : ‖W * Gadget.port r - Gadget.port r * ryM (flagAngle d)‖ ≤ ε)
    (hW₁c : ‖W₁ * Gadget.port r - Gadget.port r‖ ≤ ε) :
    ‖ivW r (adW r q (flagH d) d W W₁) * ket ((0 : Fin (2 ^ q)), fw₀ r) -
      PrepX.uStateX (2 ^ q) d (fw₀ r) hdq‖ ≤ 3 * ε := by
  have h := ivW_clean r (adW_mem r q _ d hW hW₁) (adGate_mem q (flagH d) d (flagAngle d))
    (adW_clean r q (flagH d) d hε hWc hW₁c)
  have e1 : ket ((0 : Fin (2 ^ q)), fw₀ r) = Jw r * ket ((0 : Fin (2 ^ q)), false) := by
    rw [Jw_mul_ket]; rfl
  have e2 : PrepX.uStateX (2 ^ q) d (fw₀ r) hdq =
      Jw r * (gateU q (flagH d) d (flagAngle d) * ket ((0 : Fin (2 ^ q)), false)) := by
    rw [gateU_clean hd hdq, Matrix.mul_smul, Matrix.mul_sum, PrepX.uStateX]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Jw_mul_ket]; rfl
  rw [e1, e2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul]
  refine (norm_mul_le_of_norm_le_one_right h (norm_le_one_of_isometry (ket_isometry _))).trans ?_
  exact le_rfl

/-- **The phase gate**: the gadget with `P = I` on the flag register, the offset untouched. -/
noncomputable def phW (a b : ℤ) : Matrix (Fin Q × FW r) (Fin Q × FW r) ℂ :=
  ctrl fun _ : Fin Q => wRot r a b 1

theorem phW_mem (a b : ℤ) : phW (Q := Q) r a b ∈ unitaryGroup _ ℂ :=
  ctrl_mem_unitaryGroup fun _ => wRot_mem r (Submonoid.one_mem _) a b

/-- **The phase gate on the clean workspace**: within `8·2^{-r}` of the scalar `c - is`. -/
theorem phW_col {a b : ℤ} (ha : a.natAbs ≤ 2 ^ r) (hb : b.natAbs ≤ 2 ^ r) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : |(a : ℝ) / 2 ^ r - c| ≤ 1 / 2 ^ r)
    (hs : |(b : ℝ) / 2 ^ r - s| ≤ 1 / 2 ^ r) (v : Fin Q) :
    ‖phW r a b * ket (v, fw₀ r) - ((c : ℂ) - Complex.I * s) • ket (v, fw₀ r)‖ ≤ 8 * (1 / 2 ^ r) := by
  have hw := wRot_clean r (Submonoid.one_mem _) conjTranspose_one ha hb hcs hc hs
  have hctrl := Gadget.ctrl_clean_error (Γ := Fin Q) (fun _ => wRot r a b 1) (Gadget.port r)
    (fun _ => Gadget.rotD c s (1 : Matrix Bool Bool ℂ)) (by positivity) (fun _ => hw)
  have hrot : Gadget.rotD c s (1 : Matrix Bool Bool ℂ) = ((c : ℂ) - Complex.I * s) • 1 := by
    rw [Gadget.rotD, sub_smul]
  have e1 : ket ((v, fw₀ r) : Fin Q × FW r) = Jw r * ket (v, false) := by rw [Jw_mul_ket]; rfl
  have e2 : ctrl (fun _ : Fin Q => Gadget.rotD c s (1 : Matrix Bool Bool ℂ)) * ket (v, false) =
      ((c : ℂ) - Complex.I * s) • ket (v, false) := by
    rw [hrot, ket_pair, ctrl_mul_ketC, Matrix.smul_mul, Matrix.one_mul, ketC_smul, ← ket_pair]
  have e : phW r a b * ket (v, fw₀ r) - ((c : ℂ) - Complex.I * s) • ket (v, fw₀ r) =
      (ctrl (fun _ : Fin Q => wRot r a b 1) * ctrl (fun _ : Fin Q => Gadget.port r) -
        ctrl (fun _ : Fin Q => Gadget.port r) *
          ctrl (fun _ : Fin Q => Gadget.rotD c s (1 : Matrix Bool Bool ℂ))) * ket (v, false) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, e2, Matrix.mul_smul]
    rw [e1]
    rfl
  rw [e]
  exact (norm_mul_le_of_norm_le_one_right hctrl (norm_le_one_of_isometry (ket_isometry _)))

end Interval

/-! ### The phase as a cosine and a sine -/

theorem cos_sub_I_neg_sin (B : ℕ) (k : ℤ) :
    ((Real.cos (2 * Real.pi * k / B) : ℝ) : ℂ) - Complex.I * ((-Real.sin (2 * Real.pi * k / B) : ℝ) : ℂ) =
      binPhase B k := by
  apply Complex.ext
  · rw [CoefR.binPhase_re]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  · rw [CoefR.binPhase_im]
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring

/-! ### The preparation family on the coefficient record words -/

section Fam

variable (q K₂ Kh r β : ℕ)

/-- The uniform-offset gate: Hadamards on all offset bits, the flag register untouched. -/
noncomputable def hadW : Matrix (Fin (2 ^ q) × FW r) (Fin (2 ^ q) × FW r) ℂ :=
  hadAt q q ⊗ₖ (1 : Matrix (FW r) (FW r) ℂ)

theorem hadW_ket : hadW q r * ket ((0 : Fin (2 ^ q)), fw₀ r) =
    ((Real.sqrt (2 ^ q : ℕ) : ℝ) : ℂ)⁻¹ • ∑ t : Fin (2 ^ q), ket (t, fw₀ r) := by
  have hHJ : hadW q r * Jw r = Jw r * hadF q := by
    rw [hadW, hadF, Jw_eq_kron, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have e1 : ket ((0 : Fin (2 ^ q)), fw₀ r) = Jw r * ket ((0 : Fin (2 ^ q)), false) := by
    rw [Jw_mul_ket]; rfl
  rw [e1, ← Matrix.mul_assoc, hHJ, Matrix.mul_assoc, hadF_ket, Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Jw_mul_ket]; rfl

/-- The interval unitary read from a coefficient record word: width and flag coefficients from the
gate fields, length from the record part. -/
noncomputable def famWU (w : Fin (K₂ + CoefR.KC Kh r) → ZMod 2) :
    Matrix (Fin (2 ^ q) × FW r) (Fin (2 ^ q) × FW r) ℂ :=
  ivW r (adW r q (CoefR.hFW (splitR w)) (dFld K₂ (2 ^ q) (2 ^ β) (splitL w))
    (wRot r (CoefR.aFW (splitR w)) (CoefR.bFW (splitR w)) pyB) (wRot r (2 ^ r) 0 pyB))

/-- The phase gate read from a coefficient record word. -/
noncomputable def famWΦ (w : Fin (K₂ + CoefR.KC Kh r) → ZMod 2) :
    Matrix (Fin (2 ^ q) × FW r) (Fin (2 ^ q) × FW r) ℂ :=
  phW r (CoefR.cFW (splitR w)) (CoefR.sFW (splitR w))

theorem natAbs_natCast_le {m N : ℕ} (h : m ≤ N) : ((m : ℤ)).natAbs ≤ N := by simpa using h

/-- **The preparation with coefficient rotations on the coefficient record words** (`B = 2^β`): the
record word `cwC`, the Hadamards on all offset bits, the interval unitaries `ivW` and the phase
gates `phW` read from the word, with clean-input errors `24·2^{-r}` and `8·2^{-r}`. -/
noncomputable def famX (hrec : (2 ^ q + 1) * (2 ^ q + 1) * 2 ^ β ≤ 2 ^ K₂)
    (hKh : flagH (2 ^ q) < 2 ^ Kh) :
    PrepX.PrepFamX (K₂ + CoefR.KC Kh r) (2 ^ q) (2 ^ β) (FW r) where
  cw := CoefR.cwC K₂ (2 ^ q) (2 ^ β) Kh r β
  lF w := lFld K₂ (2 ^ q) (2 ^ β) (splitL w)
  lF_cw ρ := by rw [lFld, CoefR.recDec_cwC hrec]
  f₀ := fw₀ r
  had := hadW q r
  had_mem := kronecker_mem_unitary (hadAt_mem q q) (Submonoid.one_mem _)
  had_ket := hadW_ket q r
  famU := famWU q K₂ Kh r β
  famΦ := famWΦ q K₂ Kh r
  famU_mem w := ivW_mem r (adW_mem r q _ _ (wRot_mem r pyB_mem _ _) (wRot_mem r pyB_mem _ _))
  famΦ_mem w := phW_mem r _ _
  εU := 3 * (8 * (1 / 2 ^ r))
  εΦ := 8 * (1 / 2 ^ r)
  εU_nonneg := by positivity
  εΦ_nonneg := by positivity
  famU_col ρ hd hdQ := by
    have hdF : dFld K₂ (2 ^ q) (2 ^ β) (splitL (CoefR.cwC K₂ (2 ^ q) (2 ^ β) Kh r β ρ)) =
        (ρ.2.1 : ℕ) := by rw [dFld, CoefR.recDec_cwC hrec]
    simp only [famWU, hdF, CoefR.hFW_cwC hKh, CoefR.aFW_cwC, CoefR.bFW_cwC]
    have hd1 : 1 ≤ (ρ.2.1 : ℕ) := hd
    refine ivW_col r hd1 hdQ (wRot_mem r pyB_mem _ _) (wRot_mem r pyB_mem _ _) (by positivity) ?_
      (wRot_one_clean r)
    rw [← rotD_pyB]
    refine wRot_clean r pyB_mem pyB_conjTranspose
      (natAbs_natCast_le (CoefR.flagCN_le r _)) (natAbs_natCast_le (CoefR.flagSN_le r _))
      (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _) ?_ ?_
    · have := CoefR.flagCN_err r hd1
      simpa using this
    · have := CoefR.flagSN_err r hd1
      simpa using this
  famΦ_col ρ hd := by
    simp only [famWΦ, CoefR.cFW_cwC, CoefR.sFW_cwC]
    have hk : (ρ.2.2 : ℕ) < 2 ^ β := ρ.2.2.2
    have h := phW_col (Q := 2 ^ q) r (CoefR.phCN_natAbs_le r β _) (CoefR.phSN_natAbs_le r β _)
      (c := Real.cos (2 * Real.pi * ((ρ.2.2 : ℕ) : ℤ) / (2 ^ β : ℕ)))
      (s := -Real.sin (2 * Real.pi * ((ρ.2.2 : ℕ) : ℤ) / (2 ^ β : ℕ)))
      (by rw [neg_sq, add_comm]; exact Real.sin_sq_add_cos_sq _)
      (CoefR.phCN_err r β hk) (CoefR.phSN_err r β hk) 0
    rwa [cos_sub_I_neg_sin] at h

end Fam

end IvC

end Refined

end LinearQuerySynthesis
