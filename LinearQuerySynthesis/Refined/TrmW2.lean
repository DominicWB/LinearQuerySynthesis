/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.TrmW1

/-!
# Coefficient rotations on clean ancillas

A round of the coefficient gadget acts on its workspace and a target qubit. To rotate a qubit of a
register (or a pair of basis states of a register) the target is a clean ancilla: a permutation
`τ` moves the information into the ancilla, the gadget round rotates it, `τ` moves it back. On the
clean workspace and ancilla the result is within the gadget's clean-input error of the intended
gate, whatever the round does elsewhere.

* `wsE`, `tgE`, `spE`: the gadget's workspace and target in binary; `spE_clean`.
* **`Impl.of_clean`**: an exact implementation on an extended register gives an implementation on
  the clean sub-register, within the defect of the gate on the clean embedding.
* `norm_ctrl_le'`: a controlled map (rectangular blocks) has norm at most its largest block.
* **`gad_block_le`**: a controlled round with blocks `W ρ`, read on the embedding of a register by
  `π` into (block, target) pairs with clean workspace, is within `max ‖W ρ J₀ − J₀ R ρ‖` of the
  gate with blocks `R ρ`.
* **`Impl.gad_clean`**: the combination: `τ`, the controlled round, `τ` implement, on the clean
  workspace and ancilla, the gate with blocks `R ρ` within `ε`.
* `gadW_clean`: the round with coefficients within `2^{-r}` of `(cos, sin)` is within `8·2^{-r}` of
  the `y`-rotation on the clean workspace, in the target's `ZMod 2` coordinates.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin

/-! ### The workspace and target in binary -/

section SpEnc

variable (r : ℕ)

theorem wsSt_lo (u : Gadget.Unif r) (f : Fin 2) (i : Fin (r + 1)) :
    wsSt u f ⟨i, by unfold nW; omega⟩ = ue r u i := by
  simp only [wsSt]
  rw [dite_eq_left i.2]

theorem wsSt_fail (u : Gadget.Unif r) (f : Fin 2) :
    wsSt u f ⟨r + 1, by unfold nW; omega⟩ = fz f := by
  simp [wsSt]

/-- **The gadget's workspace in binary**: the uniform register and the failure bit. -/
def wsE : Enc (Gadget.Unif r × Fin 2) (Fin (nW r)) where
  enc p := wsSt p.1 p.2
  dec x := ((ue r).symm fun i => x ⟨i, by unfold nW; omega⟩, fz.symm (x ⟨r + 1, by unfold nW; omega⟩))
  dec_enc p := by
    obtain ⟨u, f⟩ := p
    simp only
    congr 1
    · have : (fun i : Fin (r + 1) => wsSt u f ⟨i, by unfold nW; omega⟩) = ue r u := by
        funext i; exact wsSt_lo r u f i
      rw [this, Equiv.symm_apply_apply]
    · rw [wsSt_fail, Equiv.symm_apply_apply]

/-- The target qubit on one wire. -/
def tgE : Enc (ZMod 2) (Fin 1) where
  enc t _ := t
  dec x := x 0
  dec_enc _ := rfl

/-- The split of the gadget's space: workspace, target. -/
def spSplit : Gadget.Sp r (ZMod 2) ≃ (Gadget.Unif r × Fin 2) × ZMod 2 where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun p := (p.1.1, (p.1.2, p.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The gadget's space in binary**: the workspace on `nW r` wires, the target on one. -/
def spE : Enc (Gadget.Sp r (ZMod 2)) (Fin (nW r) ⊕ Fin 1) :=
  Enc.prod (spSplit r) (wsE r) tgE

theorem spE_clean : (spE r).enc (Gadget.u0 r, 0, 0) = 0 := by
  funext w
  rcases w with j | j
  · show wsSt (Gadget.u0 r) 0 j = 0
    rw [RefP.wsSt_u0]; rfl
  · rfl

end SpEnc

/-! ### Implementations on the clean sub-register -/

section Clean

variable {Y Y' W : Type*} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype W]
  [DecidableEq W]

/-- **An exact implementation on an extended register gives one on the clean sub-register**, within
the defect of the gate on the clean embedding `J`. -/
theorem Impl.of_clean {E : Enc Y W} {E' : Enc Y' W} (J : Y → Y') (hJ : ∀ y, E.enc y = E'.enc (J y))
    {M : Matrix (St W) (St W) ℂ} {G' : Matrix Y' Y' ℂ} {G : Matrix Y Y ℂ} {ε : ℝ}
    (h : Impl E' M G' 0) (hb : ‖G' * basisEmb J - basisEmb J * G‖ ≤ ε) : Impl E M G ε := by
  unfold Impl at h ⊢
  have hE : E.emb = E'.emb * basisEmb J := by
    rw [Enc.emb, Enc.emb, Elem.basisEmb_mul_basisEmb]
    congr 1
    funext y
    exact hJ y
  have h0 : M * E'.emb = E'.emb * G' := by
    have := norm_le_zero_iff.1 h
    exact sub_eq_zero.1 this
  have e : M * E.emb - E.emb * G = E'.emb * (G' * basisEmb J - basisEmb J * G) := by
    rw [hE, ← Matrix.mul_assoc, h0, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [e]
  exact (norm_mul_le' _ _).trans (by
    have := norm_basisEmb_le (E'.enc_injective)
    rw [Enc.emb]
    nlinarith [norm_nonneg (G' * basisEmb J - basisEmb J * G)])

end Clean

/-! ### Controlled maps with rectangular blocks -/

section Ctrl

variable {Γ κ κ' : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype κ] [DecidableEq κ] [Fintype κ']
  [DecidableEq κ']

/-- A controlled map has norm at most the largest norm of its blocks. -/
theorem norm_ctrl_le' {F : Γ → Matrix κ κ' ℂ} {c : ℝ} (hc : 0 ≤ c) (hF : ∀ z, ‖F z‖ ≤ c) :
    ‖ctrl F‖ ≤ c := by
  rw [norm_le_iff_conjTranspose_mul_self_le _ hc, ctrl_conjTranspose, ctrl_mul_ctrl]
  have h : ∀ z, 0 ≤ (c ^ 2) • (1 : Matrix κ' κ' ℂ) - (F z)ᴴ * F z := fun z =>
    sub_nonneg.2 ((norm_le_iff_conjTranspose_mul_self_le _ hc).1 (hF z))
  have := ctrl_nonneg h
  rw [ctrl_sub, ctrl_smul_one] at this
  exact sub_nonneg.1 this

end Ctrl

/-! ### The block bound -/

section Block

variable {r : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The embedding of a register into (block, gadget space) through `π`, with clean workspace. -/
def gEmb (π : Z → Z × ZMod 2) (z : Z) : Z × Gadget.Sp r (ZMod 2) :=
  ((π z).1, (Gadget.u0 r, 0, (π z).2))

theorem gEmb_injective {π : Z → Z × ZMod 2} (hπ : Function.Injective π) :
    Function.Injective (gEmb (r := r) π) := by
  intro z z' e
  apply hπ
  simp only [gEmb, Prod.mk.injEq] at e
  exact Prod.ext e.1 e.2.2.2

/-- **The block bound** (see the module docstring). -/
theorem gad_block_le (π : Z → Z × ZMod 2) (hπ : Function.Injective π)
    (Wb : Z → Matrix (Gadget.Sp r (ZMod 2)) (Gadget.Sp r (ZMod 2)) ℂ)
    (Rm : Z → Matrix (ZMod 2) (ZMod 2) ℂ) (G : Matrix Z Z ℂ)
    (hG : ∀ z₁ z₂, G z₁ z₂ = if (π z₁).1 = (π z₂).1 then Rm (π z₁).1 (π z₁).2 (π z₂).2 else 0)
    (hR : ∀ z t, (∀ z', π z' ≠ ((π z).1, t)) → Rm (π z).1 t (π z).2 = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hW : ∀ ρ, ‖Wb ρ * Gadget.port r - Gadget.port r * Rm ρ‖ ≤ ε) :
    ‖ctrl Wb * basisEmb (gEmb (r := r) π) - basisEmb (gEmb (r := r) π) * G‖ ≤ ε := by
  have e : ctrl Wb * basisEmb (gEmb (r := r) π) - basisEmb (gEmb (r := r) π) * G =
      (ctrl fun ρ => Wb ρ * Gadget.port r - Gadget.port r * Rm ρ).submatrix id π := by
    ext ⟨ρ', s'⟩ z
    obtain ⟨u, f, t'⟩ := s'
    have hW1 : ∀ ρ t, (Wb ρ * Gadget.port (T := ZMod 2) r : Matrix (Gadget.Sp r (ZMod 2)) (ZMod 2) ℂ)
        (u, f, t') t = Wb ρ (u, f, t') (Gadget.u0 r, 0, t) := by
      intro ρ t
      rw [Matrix.mul_apply, Finset.sum_eq_single (Gadget.u0 r, 0, t)]
      · simp [Gadget.port]
      · intro x _ hx
        have hx0 : Gadget.port r x t = 0 := by
          simp only [Gadget.port, Matrix.of_apply]
          rw [ite_eq_right]
          rintro ⟨a1, a2, a3⟩
          exact hx (Prod.ext a1 (Prod.ext a2 a3))
        rw [hx0, mul_zero]
      · simp
    have hP1 : ∀ ρ t, (Gadget.port (T := ZMod 2) r * Rm ρ : Matrix (Gadget.Sp r (ZMod 2)) (ZMod 2) ℂ)
        (u, f, t') t = if u = Gadget.u0 r ∧ f = 0 then Rm ρ t' t else 0 := by
      intro ρ t
      rw [Matrix.mul_apply, Finset.sum_eq_single t']
      · by_cases hs : u = Gadget.u0 r ∧ f = 0
        · obtain ⟨rfl, rfl⟩ := hs
          simp [Gadget.port]
        · rw [ite_eq_right hs]
          have h0 : Gadget.port r (u, f, t') t' = 0 := by
            simp only [Gadget.port, Matrix.of_apply]
            rw [ite_eq_right]
            rintro ⟨h1, h2, -⟩
            exact hs ⟨h1, h2⟩
          rw [h0, zero_mul]
      · intro x _ hx
        have hx0 : Gadget.port r (u, f, t') x = 0 := by
          simp only [Gadget.port, Matrix.of_apply]
          rw [ite_eq_right]
          rintro ⟨-, -, h3⟩
          exact hx h3.symm
        rw [hx0, zero_mul]
      · simp
    have hB : (basisEmb (gEmb (r := r) π) * G) (ρ', (u, f, t')) z =
        if ρ' = (π z).1 ∧ u = Gadget.u0 r ∧ f = 0 then Rm (π z).1 t' (π z).2 else 0 := by
      rw [Matrix.mul_apply]
      by_cases hex : ∃ x, gEmb (r := r) π x = (ρ', (u, f, t'))
      · obtain ⟨x₀, hx₀⟩ := hex
        simp only [gEmb, Prod.mk.injEq] at hx₀
        obtain ⟨h1, h2, h3, h4⟩ := hx₀
        subst h1 h2 h3 h4
        rw [Finset.sum_eq_single x₀]
        · have hb1 : basisEmb (gEmb (r := r) π) ((π x₀).1, (Gadget.u0 r, 0, (π x₀).2)) x₀ = 1 := by
            simp [basisEmb, gEmb]
          rw [hb1, one_mul, hG]
          by_cases hc : (π x₀).1 = (π z).1
          · simp [hc]
          · simp [hc]
        · intro b _ hb
          have hb0 : basisEmb (gEmb (r := r) π) ((π x₀).1, (Gadget.u0 r, 0, (π x₀).2)) b = 0 := by
            simp only [basisEmb, Matrix.of_apply]
            rw [ite_eq_right]
            intro hb'
            exact hb (gEmb_injective (r := r) hπ
              (show gEmb (r := r) π b = gEmb (r := r) π x₀ from hb'.symm))
          rw [hb0, zero_mul]
        · simp
      · rw [Finset.sum_eq_zero]
        · split_ifs with hc
          · obtain ⟨rfl, rfl, rfl⟩ := hc
            refine (hR z t' fun z' hz' => hex ⟨z', ?_⟩).symm
            simp [gEmb, hz']
          · rfl
        · intro x _
          have hx0 : basisEmb (gEmb (r := r) π) (ρ', (u, f, t')) x = 0 := by
            simp only [basisEmb, Matrix.of_apply]
            rw [ite_eq_right]
            intro hx
            exact hex ⟨x, hx.symm⟩
          rw [hx0, zero_mul]
    rw [Matrix.sub_apply, mul_basisEmb_apply, Matrix.submatrix_apply, ctrl_apply, ctrl_apply, hB]
    dsimp only [gEmb, id]
    rw [Matrix.sub_apply, hW1, hP1]
    by_cases hρ : ρ' = (π z).1
    · subst hρ
      by_cases hs : u = Gadget.u0 r ∧ f = 0
      · obtain ⟨rfl, rfl⟩ := hs
        simp
      · simp [hs]
    · simp [hρ]
  rw [e]
  exact (norm_submatrix_le _ (fun _ _ h => h) hπ).trans (norm_ctrl_le' hε hW)

end Block

/-! ### Rounds on clean ancillas -/

section GadClean

variable {r : ℕ} {Z WZ : Type*} [Fintype Z] [DecidableEq Z] [Fintype WZ] [DecidableEq WZ]

/-- **A permutation, a controlled round and the permutation again, on the clean workspace and
ancilla** (see the module docstring). -/
theorem Impl.gad_clean {EZ : Enc Z WZ} {EZ' : Enc (Z × Gadget.Sp r (ZMod 2)) WZ}
    (hJ : ∀ z, EZ.enc z = EZ'.enc (z, (Gadget.u0 r, 0, 0)))
    {M : Matrix (St WZ) (St WZ) ℂ} (τ : Equiv.Perm (Z × Gadget.Sp r (ZMod 2)))
    (hτ : ∀ x, τ (τ x) = x)
    (Wb : Z → Matrix (Gadget.Sp r (ZMod 2)) (Gadget.Sp r (ZMod 2)) ℂ)
    (hM : Impl EZ' M (permMat τ * ctrl Wb * permMat τ) 0)
    (π : Z → Z × ZMod 2) (hπ : Function.Injective π)
    (hτJ : ∀ z, τ (z, (Gadget.u0 r, 0, 0)) = gEmb (r := r) π z)
    (Rm : Z → Matrix (ZMod 2) (ZMod 2) ℂ) (G : Matrix Z Z ℂ)
    (hG : ∀ z₁ z₂, G z₁ z₂ = if (π z₁).1 = (π z₂).1 then Rm (π z₁).1 (π z₁).2 (π z₂).2 else 0)
    (hR : ∀ z t, (∀ z', π z' ≠ ((π z).1, t)) → Rm (π z).1 t (π z).2 = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hW : ∀ ρ, ‖Wb ρ * Gadget.port r - Gadget.port r * Rm ρ‖ ≤ ε) :
    Impl EZ M G ε := by
  refine Impl.of_clean (fun z => (z, (Gadget.u0 r, 0, 0))) hJ hM ?_
  have hττ : permMat τ * permMat τ = (1 : Matrix (Z × Gadget.Sp r (ZMod 2))
      (Z × Gadget.Sp r (ZMod 2)) ℂ) := by
    rw [permMat_mul]
    have : τ * τ = 1 := Equiv.ext fun x => hτ x
    rw [this, permMat_one]
  have hJ2 : permMat τ * basisEmb (fun z : Z => ((z, (Gadget.u0 r, 0, 0)) :
      Z × Gadget.Sp r (ZMod 2))) = basisEmb (gEmb (r := r) π) := by
    rw [permMat_mul_basisEmb]
    congr 1
    funext z
    exact hτJ z
  have e : permMat τ * ctrl Wb * permMat τ * basisEmb (fun z : Z => ((z, (Gadget.u0 r, 0, 0)) :
      Z × Gadget.Sp r (ZMod 2))) - basisEmb (fun z : Z => ((z, (Gadget.u0 r, 0, 0)) :
      Z × Gadget.Sp r (ZMod 2))) * G =
      permMat τ * (ctrl Wb * basisEmb (gEmb (r := r) π) - basisEmb (gEmb (r := r) π) * G) := by
    rw [Matrix.mul_sub, ← hJ2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (permMat τ) (permMat τ), hττ, Matrix.one_mul]
  rw [e]
  refine (norm_mul_le' _ _).trans ?_
  have h1 := norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup τ)
  have h2 := gad_block_le π hπ Wb Rm G hG hR hε hW
  nlinarith [norm_nonneg (ctrl Wb * basisEmb (gEmb (r := r) π) - basisEmb (gEmb (r := r) π) * G),
    norm_nonneg (permMat τ : Matrix (Z × Gadget.Sp r (ZMod 2)) (Z × Gadget.Sp r (ZMod 2)) ℂ)]

end GadClean

/-! ### The round with rounded coefficients on the clean workspace -/

section Round

variable {r : ℕ}

/-- The round of the gadget with the `y`-generator. -/
noncomputable def gadW (r : ℕ) (a b : ℤ) : Matrix (Gadget.Sp r (ZMod 2)) (Gadget.Sp r (ZMod 2)) ℂ :=
  oaaRound (Gadget.coefV r (Qh r) a b (PK.mat .y)) (Gadget.port r) (Gadget.port r)

/-- **The round with coefficients within `2^{-r}` of `(c, s)` is within `8·2^{-r}` of
`c I - i s σ_y`** on the clean workspace (`Gadget.coefRot_clean_error`). -/
theorem gadW_clean {a b : ℤ} (ha : a.natAbs ≤ 2 ^ r) (hb : b.natAbs ≤ 2 ^ r) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : |(a : ℝ) / 2 ^ r - c| ≤ 1 / 2 ^ r)
    (hs : |(b : ℝ) / 2 ^ r - s| ≤ 1 / 2 ^ r) :
    ‖gadW r a b * Gadget.port r - Gadget.port r * Gadget.rotD c s (PK.mat .y)‖ ≤
      8 * (1 / 2 ^ r) :=
  Gadget.coefRot_clean_error (CoefG.Qh_mem_unitaryGroup r) (CoefG.Qh_uniform r) ha hb
    (PK.mat_mem .y) (PK.mat_conjTranspose .y) hcs hc hs

/-- The rotation `c I - i s P` in relabelled coordinates. -/
theorem rotD_submatrix {T T' : Type*} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
    (e : T ≃ T') (c s : ℝ) (P : Matrix T' T' ℂ) :
    Gadget.rotD c s (P.submatrix e e) = (Gadget.rotD c s P).submatrix e e := by
  ext i j
  simp [Gadget.rotD, Matrix.one_apply, e.injective.eq_iff]

end Round

end RS

end Refined

end LinearQuerySynthesis
