/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Appendix F, Theorem F.1, block A: transport to the wires of the root

`Spec_A_transport` (`S5/Build.lean`): the template of Theorem F.1 is built on the structured wires
`Wire`, while the root `labelled_columns` states
the error of the column isometry (F.1) on the wires `ColWire b m w`, `w = |Work|`. The paper names
its registers freely; here the naming is the bijection `colEquiv`, and the error is the same on
either wire set.

* `colEquiv` is a bijection, so a relabelled circuit is the conjugate of the original by the
  basis-state bijection `stEquiv : x ↦ x ∘ colEquiv` (`Circ.eval_relabel`, `liftMat_colEquiv`).
* The clean root state `colState λ jc a` corresponds to `mkState λ jc a` with the flag and every
  work register zero (`stEquiv_colState`), so the clean inputs `colIn` and the target `colTarget`
  are `J₀ ι` and `J₀ tgtS` read through `stEquiv` (`colIn_eq`, `colTarget_eq`). Both sides write
  the column index `j` and the output index `i` by `binCode m`, so no bound `k ≤ 2^m` is needed.
* Reading the rows through a bijection is an isometry (`norm_submatrix_stEquiv`).

This file adds no hypothesis.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Gates

namespace Col

open Matrix

section Transport

variable {b k s h m P t wM wR wP : ℕ}

private theorem colEquiv_surjective (b s h m P t wM wR wP : ℕ) :
    Function.Surjective (colEquiv b s h m P t wM wR wP) :=
  Sum.map_surjective.2 ⟨Function.surjective_id, Sum.map_surjective.2 ⟨Function.surjective_id,
    Sum.map_surjective.2 ⟨Function.surjective_id, (Fintype.equivFin _).surjective⟩⟩⟩

/-- `colEquiv` as an equivalence. -/
private noncomputable def colEquivE (b s h m P t wM wR wP : ℕ) :
    Wire b s h m P t wM wR wP ≃ ColWire b m (Fintype.card (Work s h m P t wM wR wP)) :=
  Equiv.ofBijective _ ⟨colEquiv_injective b s h m P t wM wR wP,
    colEquiv_surjective b s h m P t wM wR wP⟩

/-- The basis states of the root wires and of the structured wires: `x ↦ x ∘ colEquiv`. -/
private noncomputable def stEquiv (b s h m P t wM wR wP : ℕ) :
    (ColWire b m (Fintype.card (Work s h m P t wM wR wP)) → Bool) ≃
      (Wire b s h m P t wM wR wP → Bool) :=
  (Equiv.arrowCongr (colEquivE b s h m P t wM wR wP) (Equiv.refl Bool)).symm

/-- **Relabelling along the bijection `colEquiv` is conjugation by `stEquiv`**: the condition of
`liftMat` (wires outside the range are untouched) is empty. -/
private theorem liftMat_colEquiv
    (M : Matrix (Wire b s h m P t wM wR wP → Bool) (Wire b s h m P t wM wR wP → Bool) ℂ) :
    liftMat (colEquiv b s h m P t wM wR wP) M =
      M.submatrix (stEquiv b s h m P t wM wR wP) (stEquiv b s h m P t wM wR wP) := by
  ext x y
  have hc : ∀ w', (∀ w, colEquiv b s h m P t wM wR wP w ≠ w') → x w' = y w' := fun w' hw => by
    obtain ⟨w, hw'⟩ := colEquiv_surjective b s h m P t wM wR wP w'
    exact absurd hw' (hw w)
  simp only [liftMat, Matrix.of_apply, Matrix.submatrix_apply, ite_eq_left hc]
  rfl

/-- **The clean states correspond**: `|λ, jc, a, 0⟩` on the root wires is `mkState` with the flag
and every work register zero. -/
private theorem stEquiv_colState (l : Fin b → Bool) (jc a : Fin m → Bool) :
    stEquiv b s h m P t wM wR wP
        (colState b m (Fintype.card (Work s h m P t wM wR wP)) l jc a) =
      mkState l jc a false (fun _ => zw _) (fun _ => zeros _) := by
  funext w
  rcases w with i | i | i | u | i | p | p | i | i | i <;> rfl

private theorem J0_mul_apply {ι : Type*} (M : Matrix (Sm b k m) ι ℂ)
    (u : Wire b s h m P t wM wR wP → Bool) (l : ι) :
    ((J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) * M) u l =
      ∑ p : Sm b k m, if u = mkState p.1.1 (binCode m p.1.2) p.2.1 p.2.2 (fun _ => zw _)
        (fun _ => zeros _) then M p l else 0 := by
  simp only [Matrix.mul_apply, J0, JL, JW, Matrix.of_apply, ite_mul, one_mul, zero_mul]

/-- **The clean inputs**: `colIn = J₀ ι` read through `stEquiv`. -/
private theorem colIn_eq :
    colIn b m (Fintype.card (Work s h m P t wM wR wP)) k =
      ((J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) *
        iota0 (b := b) (k := k) (m := m)).submatrix (stEquiv b s h m P t wM wR wP) id := by
  ext x l
  rw [Matrix.submatrix_apply, id, J0_mul_apply, Finset.sum_eq_single (l, (zeros (Fin m), false))]
  · dsimp only
    rw [← stEquiv_colState]
    simp only [(stEquiv b s h m P t wM wR wP).injective.eq_iff, colIn, iota0, Matrix.of_apply,
      and_self, ite_true]
  · rintro ⟨l', a, f⟩ _ hne
    have h : ¬ (l' = l ∧ a = zeros (Fin m) ∧ f = false) := by
      rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
    simp only [iota0, Matrix.of_apply, ite_eq_right h, ite_self]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The target**: `colTarget = J₀ tgtS` read through `stEquiv`. -/
private theorem colTarget_eq (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (z : (Fin b → Bool) → Fin s → ℂ) :
    colTarget b m (Fintype.card (Work s h m P t wM wR wP)) V z =
      ((J0 : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) *
        tgtS (m := m) V z).submatrix (stEquiv b s h m P t wM wR wP) id := by
  ext x l
  rw [Matrix.submatrix_apply, id, J0_mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single l]
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, tgtS, Matrix.of_apply, Bool.true_eq_false, and_false, and_self,
      ite_false, ite_true, ite_self, zero_add, ← stEquiv_colState, Equiv.apply_eq_iff_eq]
    simp only [colTarget, Matrix.of_apply, padRows, Matrix.mul_apply, ite_mul, one_mul, zero_mul]
    calc _ = ∑ i : Fin k, ∑ a : Fin m → Bool, if binCode m i = a then
          (if x = colState b m (Fintype.card (Work s h m P t wM wR wP)) l.1 (binCode m l.2) a then
            feedback V (diagonal (z l.1)) i l.2 else 0) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ite_true]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hx : x = colState b m (Fintype.card (Work s h m P t wM wR wP)) l.1
            (binCode m l.2) a
          · simp only [hx, ite_true]
          · simp only [hx, ite_false, ite_self, Finset.sum_const_zero]
  · intro l' _ hl'
    refine Finset.sum_eq_zero fun q _ => ?_
    simp only [tgtS, Matrix.of_apply, hl', false_and, ite_false, ite_self]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Reading the rows through the bijection `stEquiv` preserves the norm. -/
private theorem norm_submatrix_stEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix (Wire b s h m P t wM wR wP → Bool) ι ℂ) :
    ‖X.submatrix (stEquiv b s h m P t wM wR wP) id‖ = ‖X‖ := by
  have hU : ((1 : Matrix (Wire b s h m P t wM wR wP → Bool) (Wire b s h m P t wM wR wP → Bool)
      ℂ).submatrix (stEquiv b s h m P t wM wR wP) id)ᴴ *
      (1 : Matrix (Wire b s h m P t wM wR wP → Bool) (Wire b s h m P t wM wR wP → Bool)
        ℂ).submatrix (stEquiv b s h m P t wM wR wP) id = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one, Matrix.submatrix_mul_equiv, Matrix.mul_one,
      Matrix.submatrix_id_id]
  rw [← norm_isometry_mul hU X]
  congr 1
  ext x l
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem sub_submatrix_id {ι μ ν : Type*} (X Y : Matrix μ ι ℂ) (g : ν → μ) :
    X.submatrix g id - Y.submatrix g id = (X - Y).submatrix g id := rfl

end Transport

/-- **Block A** of Theorem F.1: the error of a template on the wires of the
root equals its error on the structured wires. -/
theorem Spec_A_transport_holds : Spec_A_transport := by
  intro b k s h m P t wM wR wP T mem V z
  rw [inst_mrelabel]
  rw [Circ.eval_relabel (colEquiv_injective b s h m P t wM wR wP)]
  rw [liftMat_colEquiv]
  rw [colIn_eq, colTarget_eq]
  rw [Matrix.submatrix_mul_equiv]
  rw [sub_submatrix_id]
  rw [norm_submatrix_stEquiv]

end Col

end Sec6

end LinearQuerySynthesis
