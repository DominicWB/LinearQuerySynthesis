/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.GridFourier

/-!
# Gates on parts of a register

Most fixed gates of the construction act on one part of a register (`regGate e (fun _ => G)`,
`liftR G`), the rest untouched. With the register stored as a product encoding whose wires are a
relabelling of `WZ ⊕ WS` (the part, the rest), a circuit implementing `G` on the part implements
the gate on the register, with the same error.

* `Enc.relabel`, `Impl.relabel`: relabelling the wires of an encoding and of a circuit.
* `Impl.congr_enc`: implementations depend only on the codes.
* **`Impl.part`**: a circuit on the wires of the part, for an encoding that is a relabelled product.
* `regGate_unit_eq`, `liftR_eq_kron`: the uncontrolled gates as Kronecker products.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Elem

open Matrix

variable {V W : Type*} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **Relabel the wires of an encoding** along `φ : V ≃ W`. -/
def Enc.relabel (E : Enc Y V) (φ : V ≃ W) : Enc Y W where
  enc y := (stMap φ).symm (E.enc y)
  dec x := E.dec (stMap φ x)
  dec_enc y := by simp [E.dec_enc]

theorem Enc.relabel_enc (E : Enc Y V) (φ : V ≃ W) (y : Y) (w : W) :
    (E.relabel φ).enc y w = E.enc y (φ.symm w) := rfl

theorem Enc.relabel_emb (E : Enc Y V) (φ : V ≃ W) :
    (E.relabel φ).emb = E.emb.submatrix (stMap φ) id := by
  rw [Enc.emb, Enc.emb, basisEmb_submatrix_equiv]; rfl

/-- **Relabelled circuits implement the same gates** through the relabelled encoding. -/
theorem Impl.relabel {E : Enc Y V} {c : ECirc V} {G : Matrix Y Y ℂ} {ε : ℝ}
    (h : Impl E c.eval G ε) (φ : V ≃ W) : Impl (E.relabel φ) (c.map φ).eval G ε := by
  unfold Impl at h ⊢
  rw [ECirc.eval_map_equiv, Enc.relabel_emb, Matrix.submatrix_mul_equiv,
    ← Matrix.submatrix_id_id G, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    ← submatrix_sub']
  exact (norm_submatrix_le _ (stMap φ).injective (fun _ _ h => h)).trans h

/-- **Implementations depend only on the codes.** -/
theorem Impl.congr_enc {E E' : Enc Y W} (h : ∀ y, E.enc y = E'.enc y) {M : Matrix (St W) (St W) ℂ}
    {G : Matrix Y Y ℂ} {ε : ℝ} (hI : Impl E M G ε) : Impl E' M G ε := by
  have : E.emb = E'.emb := by
    unfold Enc.emb; congr 1; funext y; exact h y
  unfold Impl at hI ⊢
  rwa [← this]

variable {Z S : Type*} [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S]
variable {WZ WS : Type*} [DecidableEq WZ] [Fintype WZ] [DecidableEq WS] [Fintype WS]

/-- **A circuit on the wires of a part implements the gate on the part.** For an encoding of `Y`
that is the product encoding of `e : Y ≃ Z × S` relabelled along `φ : WZ ⊕ WS ≃ W`, a circuit
implementing `G` on `Z` implements `(G ⊗ 1)` conjugated by `e`, with the same error. -/
theorem Impl.part (e : Y ≃ Z × S) {EZ : Enc Z WZ} (ES : Enc S WS) (φ : WZ ⊕ WS ≃ W)
    {E : Enc Y W} (hE : ∀ y, E.enc y = ((Enc.prod e EZ ES).relabel φ).enc y) {c : ECirc WZ}
    {G : Matrix Z Z ℂ} {ε : ℝ} (h : Impl EZ c.eval G ε) :
    Impl E ((c.map Sum.inl).map φ).eval
      ((G ⊗ₖ (1 : Matrix S S ℂ)).submatrix e e) ε := by
  have h1 := Impl.prod_left e ES h
  rw [← ECirc.eval_map_inl] at h1
  exact Impl.congr_enc (fun y => (hE y).symm) (h1.relabel φ)

/-- `liftR` is the Kronecker product with the identity. -/
theorem liftR_eq_kron {G' R : Type*} [Fintype G'] [DecidableEq G'] [Fintype R] [DecidableEq R]
    (F : Matrix G' G' ℂ) : (liftR F : Matrix (G' × R) (G' × R) ℂ) = F ⊗ₖ (1 : Matrix R R ℂ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [liftR, Matrix.of_apply, kroneckerMap_apply, one_apply]
  by_cases h : b = b' <;> simp [h]

/-- **An uncontrolled register gate** is the Kronecker product with the identity, conjugated. -/
theorem regGate_unit_eq (e : Y ≃ Unit × (Z × S)) (G : Matrix Z Z ℂ) :
    regGate e (fun _ => G) =
      (G ⊗ₖ (1 : Matrix S S ℂ)).submatrix (e.trans (Equiv.punitProd _))
        (e.trans (Equiv.punitProd _)) := by
  ext y y'
  rw [regGate_apply]
  simp only [submatrix_apply, Equiv.trans_apply, kroneckerMap_apply, one_apply]
  have hu : (e y).1 = (e y').1 := Subsingleton.elim _ _
  simp only [true_and]
  show (if (e y).2.2 = (e y').2.2 then G (e y).2.1 (e y').2.1 else 0) =
    G (e y).2.1 (e y').2.1 * if (e y).2.2 = (e y').2.2 then 1 else 0
  by_cases h : (e y).2.2 = (e y').2.2 <;> simp [h]

/-! ### Parts given by their wires -/

theorem EG.map_map {A B C : Type*} (f : A → B) (g : B → C) (x : EG A) :
    (x.map f).map g = x.map (g ∘ f) := by
  cases x <;> rfl

theorem ECirc.map_map {A B C : Type*} (f : A → B) (g : B → C) (c : ECirc A) :
    (c.map f).map g = c.map (g ∘ f) := by
  simp only [ECirc.map, List.map_map]
  congr 1
  funext x
  exact EG.map_map f g x

/-- The wires off a part. -/
abbrev Comp (ι : WZ ↪ W) := {w : W // w ∉ Set.range ι}

/-- The wires as the part and the rest. -/
noncomputable def compEquiv (ι : WZ ↪ W) : WZ ⊕ Comp ι ≃ W :=
  (Equiv.sumCongr (Equiv.ofInjective ι ι.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range ι))

theorem compEquiv_inl (ι : WZ ↪ W) (w : WZ) : compEquiv ι (Sum.inl w) = ι w := rfl

theorem compEquiv_inr (ι : WZ ↪ W) (w : Comp ι) : compEquiv ι (Sum.inr w) = w.1 := rfl

/-- **A circuit on the wires of a part implements the gate on the part**, for any encoding in which
the part is stored on the wires `ι` (`h1`) and the other wires depend only on the rest (`h2`). -/
theorem Impl.sub (e : Y ≃ Z × S) (ι : WZ ↪ W) {EZ : Enc Z WZ} {E : Enc Y W} (z₀ : Z) (s₀ : S)
    (h1 : ∀ y w, E.enc y (ι w) = EZ.enc (e y).1 w)
    (h2 : ∀ y y', (e y).2 = (e y').2 → ∀ w, w ∉ Set.range ι → E.enc y w = E.enc y' w)
    {c : ECirc WZ} {G : Matrix Z Z ℂ} {ε : ℝ} (h : Impl EZ c.eval G ε) :
    Impl E (c.map ι).eval ((G ⊗ₖ (1 : Matrix S S ℂ)).submatrix e e) ε := by
  classical
  set encS : S → St (Comp ι) := fun s w => E.enc (e.symm (z₀, s)) w.1 with hencS
  have hinj : Function.Injective encS := by
    intro s s' hss'
    have hall : E.enc (e.symm (z₀, s)) = E.enc (e.symm (z₀, s')) := by
      funext w
      by_cases hw : w ∈ Set.range ι
      · obtain ⟨wz, rfl⟩ := hw
        rw [h1, h1]; simp
      · exact congrFun hss' ⟨w, hw⟩
    have := congrArg e (E.enc_injective hall)
    simpa using this
  have : Nonempty S := ⟨s₀⟩
  set ES : Enc S (Comp ι) := ⟨encS, Function.invFun encS, Function.leftInverse_invFun hinj⟩
  have hE : ∀ y, E.enc y = ((Enc.prod e EZ ES).relabel (compEquiv ι)).enc y := by
    intro y
    funext w
    rw [Enc.relabel_enc]
    by_cases hw : w ∈ Set.range ι
    · obtain ⟨wz, rfl⟩ := hw
      rw [show (compEquiv ι).symm (ι wz) = Sum.inl wz from (compEquiv ι).symm_apply_eq.2 rfl, h1]
      rfl
    · rw [show w = compEquiv ι (Sum.inr ⟨w, hw⟩) from rfl, Equiv.symm_apply_apply]
      show E.enc y w = E.enc (e.symm (z₀, (e y).2)) w
      exact h2 _ _ (by simp) w hw
  have := Impl.part e ES (compEquiv ι) hE h
  rwa [ECirc.map_map] at this

/-- **The adjoint of an implementation**, for unitary circuits and gates. -/
theorem Impl.adj {E : Enc Y W} {M : Matrix (St W) (St W) ℂ} {G : Matrix Y Y ℂ} {ε : ℝ}
    (h : Impl E M G ε) (hM : M ∈ unitaryGroup (St W) ℂ) (hG : G ∈ unitaryGroup Y ℂ) :
    Impl E Mᴴ Gᴴ ε := by
  unfold Impl at h ⊢
  have hMs : Mᴴ ∈ unitaryGroup (St W) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hM
  have hGs : Gᴴ ∈ unitaryGroup Y ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hG
  have hGG : G * Gᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 hG
  have hMM : Mᴴ * M = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 hM
  have e : Mᴴ * E.emb - E.emb * Gᴴ = Mᴴ * (E.emb * G - M * E.emb) * Gᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Mᴴ M, hMM, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hGG, Matrix.mul_one]
  rw [e, norm_mul_unitary hGs, norm_unitary_mul hMs, norm_sub_rev]
  exact h

/-- **The adjoint circuit implements the adjoint gate.** -/
theorem Impl.adj_circ {E : Enc Y W} {c : ECirc W} {G : Matrix Y Y ℂ} {ε : ℝ}
    (h : Impl E c.eval G ε) (hG : G ∈ unitaryGroup Y ℂ) : Impl E c.adj.eval Gᴴ ε := by
  rw [ECirc.eval_adj]
  exact h.adj (ECirc.eval_mem_unitaryGroup c) hG

end Elem

end LinearQuerySynthesis
