/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.PrepG1
import LinearQuerySynthesis.Refined.CoefGates

/-!
# The coefficient gadget on an encoded register

The rotation round `CoefG.roundW` is exact on the codes of a system register `CoefG.Sys`, for
every record (`CoefG.roundW_mul`). Here it is moved to any register whose encoding is that of the
gadget after a relabelling of the wires, and its target type is changed from `ZMod 2` to `Bool`
(the flag of the preparations).

* `Enc.comapE`, `Impl.comapE`: an encoding through an equivalence of registers.
* **`roundW_impl_reg`**: through a relabelling `ψ : Wg X r ≃ W` and an equivalence
  `e : Y ≃ R × Sp r (ZMod 2)` of codes, the relabelled round implements the controlled round
  `ctrl ρ ↦ oaaRound (coefV …) J₀ J₀`, exactly.
* `spMap`, `coefV_submatrix`, `port_submatrix`, **`oaaRound_submatrix`**, **`wRot_eq`**: the round
  of `IvC.wRot` on `Sp r Bool` is the round on `Sp r (ZMod 2)` with the target relabelled by `bz`;
  `pyB` becomes `σ_y`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Refined

namespace PrepG

open Matrix SLC Elem CoefG

/-! ### Encodings through an equivalence -/

section Comap

variable {Y Z W : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype W] [DecidableEq W]

/-- An encoding of `Z`, as an encoding of `Y ≃ Z`. -/
def Enc.comapE (E : Enc Z W) (e : Y ≃ Z) : Enc Y W where
  enc y := E.enc (e y)
  dec x := e.symm (E.dec x)
  dec_enc y := by simp [E.dec_enc]

theorem Enc.comapE_emb (E : Enc Z W) (e : Y ≃ Z) :
    (E.comapE e).emb = E.emb.submatrix id e := by
  ext x y
  rfl

/-- **An implementation through an equivalence of registers.** -/
theorem Impl.comapE {E : Enc Z W} {M : Matrix (St W) (St W) ℂ} {G : Matrix Z Z ℂ} {ε : ℝ}
    (h : Impl E M G ε) (e : Y ≃ Z) : Impl (E.comapE e) M (G.submatrix e e) ε := by
  unfold Impl at h ⊢
  rw [Enc.comapE_emb]
  have e1 : M * E.emb.submatrix id e = (M * E.emb).submatrix id e := by
    rw [← Matrix.submatrix_id_id M, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    simp
  have e2 : E.emb.submatrix id e * G.submatrix e e = (E.emb * G).submatrix id e :=
    (Matrix.submatrix_mul E.emb G id e e e.bijective).symm
  rw [e1, e2, ← submatrix_sub']
  exact (norm_submatrix_le _ (fun _ _ h => h) e.injective).trans h

end Comap

/-! ### The round on a register -/

section Reg

variable {r : ℕ} {X : Type*} [Fintype X] [DecidableEq X] {W : Type*} [Fintype W] [DecidableEq W]
  {Y : Type*} [Fintype Y] [DecidableEq Y] {R : Type*} [Fintype R] [DecidableEq R]

/-- **The round of the gadget on a register**: if the codes of `Y` are those of the gadget's
register after the relabelling `ψ` of the wires and the equivalence `e` of the registers, the
relabelled round implements the controlled round, exactly. -/
theorem roundW_impl_reg {cw : Fin (2 * r + 5) ↪ X} (S : Sys r cw R) (ψ : Wg X r ≃ W)
    (E : Enc Y W) (e : Y ≃ R × Gadget.Sp r (ZMod 2))
    (hE : ∀ y w, E.enc y (ψ w) = encB S (e y) w) (k : PK) :
    Impl E ((roundW cw k).map ψ).eval
      ((ctrl fun ρ => oaaRound (Gadget.coefV r (Qh r) (S.a ρ) (S.b ρ) (PK.mat k))
        (Gadget.port r) (Gadget.port r)).submatrix e e) 0 := by
  have h0 : Impl (encE S) (roundW cw k).eval
      (ctrl fun ρ => oaaRound (Gadget.coefV r (Qh r) (S.a ρ) (S.b ρ) (PK.mat k))
        (Gadget.port r) (Gadget.port r)) 0 := Impl.of_eq (roundW_mul S k)
  have h1 := Impl.comapE (Impl.relabel h0 ψ) e
  refine Impl.congr_enc (fun y => ?_) h1
  funext w
  show (encE S).enc (e y) (ψ.symm w) = E.enc y w
  have h2 := hE y (ψ.symm w)
  rw [Equiv.apply_symm_apply] at h2
  rw [h2]
  rfl

end Reg

/-! ### The target of the gadget as a bit -/

section Target

variable {r : ℕ} {T T' : Type*} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']

/-- The relabelling of the target of the gadget's space. -/
def spMap (r : ℕ) (τ : T ≃ T') : Gadget.Sp r T ≃ Gadget.Sp r T' :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) τ)

theorem prepM_submatrix (τ : T ≃ T') (Q : Matrix (Gadget.Unif r) (Gadget.Unif r) ℂ) :
    (Gadget.prepM (T := T') r Q).submatrix (spMap r τ) (spMap r τ) = Gadget.prepM r Q := by
  ext ⟨u, f, t⟩ ⟨u', f', t'⟩
  simp [Gadget.prepM, spMap, τ.injective.eq_iff]

theorem flipM_submatrix (τ : T ≃ T') (a b : ℤ) :
    (Gadget.flipM (T := T') r a b).submatrix (spMap r τ) (spMap r τ) = Gadget.flipM r a b := by
  ext ⟨u, f, t⟩ ⟨u', f', t'⟩
  simp [Gadget.flipM, spMap, τ.injective.eq_iff]

theorem selM_submatrix (τ : T ≃ T') (a b : ℤ) (P : Matrix T' T' ℂ) :
    (Gadget.selM r a b P).submatrix (spMap r τ) (spMap r τ) =
      Gadget.selM r a b (P.submatrix τ τ) := by
  ext ⟨u, f, t⟩ ⟨u', f', t'⟩
  simp only [Gadget.selM, submatrix_apply, Matrix.of_apply, spMap, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map_apply, id_eq, Gadget.branchOp]
  split_ifs <;> simp [Matrix.smul_apply, Matrix.one_apply, τ.injective.eq_iff]

theorem coefV_submatrix (τ : T ≃ T') (Q : Matrix (Gadget.Unif r) (Gadget.Unif r) ℂ) (a b : ℤ)
    (P : Matrix T' T' ℂ) :
    (Gadget.coefV r Q a b P).submatrix (spMap r τ) (spMap r τ) =
      Gadget.coefV r Q a b (P.submatrix τ τ) := by
  rw [Gadget.coefV, Gadget.coefV, ← prepM_submatrix τ Q, ← flipM_submatrix τ a b,
    ← selM_submatrix τ a b P, conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem port_submatrix (τ : T ≃ T') :
    (Gadget.port (T := T') r).submatrix (spMap r τ) τ = Gadget.port r := by
  ext ⟨u, f, t⟩ t'
  simp [Gadget.port, spMap, τ.injective.eq_iff]

/-- **Amplification rounds through equivalences** of the space and of the ports. -/
theorem oaaRound_submatrix {S S' A A' B B' : Type*} [Fintype S] [DecidableEq S] [Fintype S']
    [DecidableEq S'] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
    [DecidableEq B] [Fintype B'] [DecidableEq B'] (f : S ≃ S') (g : A ≃ A') (h : B ≃ B')
    (U : Matrix S' S' ℂ) (ι : Matrix S' A' ℂ) (υ : Matrix S' B' ℂ) :
    (oaaRound U ι υ).submatrix f f =
      oaaRound (U.submatrix f f) (ι.submatrix f g) (υ.submatrix f h) := by
  have hι : (ι.submatrix f g) * (ι.submatrix f g)ᴴ = (ι * ιᴴ).submatrix f f := by
    rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  have hυ : (υ.submatrix f h) * (υ.submatrix f h)ᴴ = (υ * υᴴ).submatrix f f := by
    rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  have hr : ∀ M : Matrix S' S' ℂ,
      (1 : Matrix S S ℂ) - (2 : ℂ) • M.submatrix f f = (1 - (2 : ℂ) • M).submatrix f f := by
    intro M
    ext x y
    simp [Matrix.one_apply, f.injective.eq_iff]
  rw [oaaRound, oaaRound, hι, hυ, hr, hr, conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

/-- **The round of `IvC.wRot` is the gadget's round with the target relabelled by `bz`.** -/
theorem wRot_eq (a b : ℤ) (P : Matrix (ZMod 2) (ZMod 2) ℂ) :
    IvC.wRot r a b (P.submatrix bz bz) =
      (oaaRound (Gadget.coefV r (Qh r) a b P) (Gadget.port r) (Gadget.port r)).submatrix
        (spMap r bz) (spMap r bz) := by
  rw [oaaRound_submatrix (spMap r bz) bz bz, coefV_submatrix, port_submatrix]
  rfl

theorem pyB_eq : IvC.pyB = (PK.mat .y).submatrix bz bz := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  ext f f'
  cases f <;> cases f' <;> simp [IvC.pyB, PK.mat, sigY, bz, sgn, h11]

theorem one_eq_ph : (1 : Matrix Bool Bool ℂ) = (PK.mat .ph).submatrix bz bz := by
  rw [PK.mat, Matrix.submatrix_one_equiv]

end Target

end PrepG

end Refined

end LinearQuerySynthesis
