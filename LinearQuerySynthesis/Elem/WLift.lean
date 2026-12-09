/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.DegTest

/-!
# Implementations of word circuits on parts, and of adjoints

The stage circuits run word circuits on sub-registers (`WCirc.lift`) and use adjoints of word
circuits (`WCirc.adj`). Both carry over to the elementary implementations:

* `EOps.ofCirc_map`, `EOps.looks_map`, `EOps.gates_map`: relabelling elementary operations along a
  wire embedding (`EOp.map`, `Elem/Lift.lean`).
* `ctrl_const_submatrix`: the lifted gate as a Kronecker product with the identity, conjugated.
* `LensEnc.liftPart`: a lens stored literally on the wires of a part, lifted.
* **`WImpl.liftPart`**: an implementation on the part's encoding, relabelled, implements the lifted
  circuit, with the same error, for any encoding storing the part on the embedded wires and the
  rest elsewhere (`WImpl.lift` of `Elem/Lift.lean` is the case of a product encoding).
* `EOp.adj`, `EOps.adj`, **`WImpl.adj`**: the reversed operations with adjoint gates implement the
  adjoint circuit, with the same error.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Elem

open Matrix

variable {T : Type*} {K : ℕ}

/-! ### Relabelling elementary operations -/

section Map

variable {W WZ : Type*}

theorem EOps.ofCirc_map (ι : WZ ↪ W) (c : ECirc WZ) :
    (EOps.ofCirc (c.map ι) : List (EOp T K W)) = (EOps.ofCirc c).map (EOp.map ι) := by
  simp only [EOps.ofCirc, ECirc.map, List.map_map]
  rfl

theorem EOps.looks_map (ι : WZ ↪ W) (os : List (EOp T K WZ)) :
    EOps.looks (os.map (EOp.map ι)) = EOps.looks os := by
  induction os with
  | nil => rfl
  | cons o os ih => cases o <;> simp only [List.map_cons, EOp.map, EOps.looks, ih]

theorem EOps.gates_map (ι : WZ ↪ W) (os : List (EOp T K WZ)) :
    EOps.gates (os.map (EOp.map ι)) = EOps.gates os := by
  induction os with
  | nil => rfl
  | cons o os ih => cases o <;> simp only [List.map_cons, EOp.map, EOps.gates, ih]

end Map

/-! ### Lifting to a part -/

section Lift

variable {Y S Y' : Type*} [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S] [Fintype Y']
  [DecidableEq Y']

omit [Fintype Y] [DecidableEq Y] [Fintype S] [Fintype Y'] [DecidableEq Y'] in
/-- **The lifted gate is the Kronecker product with the identity**, conjugated. -/
theorem ctrl_const_submatrix (e : Y ≃ S × Y') (G : Matrix Y' Y' ℂ) :
    (ctrl fun _ : S => G).submatrix e e =
      (G ⊗ₖ (1 : Matrix S S ℂ)).submatrix (e.trans (Equiv.prodComm S Y'))
        (e.trans (Equiv.prodComm S Y')) := by
  ext y y'
  simp only [submatrix_apply, ctrl_apply, Equiv.trans_apply, Equiv.prodComm_apply,
    kroneckerMap_apply, one_apply, Prod.fst_swap, Prod.snd_swap]
  split_ifs <;> simp

variable {W WZ : Type*} [DecidableEq W] [Fintype W] [DecidableEq WZ] [Fintype WZ]

omit [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S] [Fintype Y'] [DecidableEq Y'] in
/-- **A lens stored literally on the wires of a part, lifted**: the lifted lens is stored on the
embedded wires. -/
theorem LensEnc.liftPart (e : Y ≃ S × Y') (ι : WZ ↪ W) {EZ : Enc Y' WZ} {E : Enc Y W}
    (h1 : ∀ y w, E.enc y (ι w) = EZ.enc (e y).2 w)
    (h2 : ∀ y y', (e y).1 = (e y').1 → ∀ w, w ∉ Set.range ι → E.enc y w = E.enc y' w)
    {L : BitLens Y' K} {tgt : Fin K ↪ WZ} (h : LensEnc EZ L tgt) :
    LensEnc E (L.lift e) (tgt.trans ι) where
  get_enc y := by
    funext k
    show E.enc y (ι (tgt k)) = L.get (e y).2 k
    rw [h1, ← h.get_enc]
    rfl
  enc_set y v := by
    funext w
    by_cases hw : w ∈ Set.range ι
    · obtain ⟨w', rfl⟩ := hw
      show E.enc (e.symm ((e y).1, L.set (e y).2 v)) (ι w') = _
      rw [h1, Equiv.apply_symm_apply, h.enc_set]
      by_cases hk : ∃ k, tgt k = w'
      · obtain ⟨k, rfl⟩ := hk
        rw [wireLens_set_tgt, show ι (tgt k) = (tgt.trans ι) k from rfl, wireLens_set_tgt]
      · simp only [not_exists] at hk
        rw [wireLens_set_of_not hk, wireLens_set_of_not (fun k e' => hk k (ι.injective e')), h1]
    · rw [wireLens_set_of_not (fun k e' => hw ⟨tgt k, e'⟩)]
      show E.enc (e.symm ((e y).1, L.set (e y).2 v)) w = E.enc y w
      exact h2 _ _ (by simp) w hw

/-- **An implementation on a part implements the lifted circuit**, relabelled along the part's
wires, with the same error. -/
theorem WImpl.liftPart (e : Y ≃ S × Y') (ι : WZ ↪ W) {EZ : Enc Y' WZ} {E : Enc Y W} (z₀ : Y')
    (s₀ : S) (h1 : ∀ y w, E.enc y (ι w) = EZ.enc (e y).2 w)
    (h2 : ∀ y y', (e y).1 = (e y').1 → ∀ w, w ∉ Set.range ι → E.enc y w = E.enc y' w)
    {eZ : List (EOp T K WZ)} {c : WCirc T K Y'} {ε : ℝ} (h : WImpl EZ eZ c ε) :
    WImpl E (eZ.map (EOp.map ι)) (WCirc.lift e c) ε := by
  induction h with
  | @gate c G ε h =>
    rw [← EOps.ofCirc_map]
    show WImpl E _ (.gate ((ctrl fun _ : S => G).submatrix e e)) ε
    refine WImpl.gate ?_
    rw [ctrl_const_submatrix]
    exact Impl.sub (e.trans (Equiv.prodComm S Y')) ι z₀ s₀ (fun y w => h1 y w)
      (fun y y' hyy w hw => h2 y y' hyy w hw) h
  | look h => exact WImpl.look (LensEnc.liftPart e ι h1 h2 h)
  | seq h₁ h₂ ih₁ ih₂ =>
    rw [List.map_append]
    exact WImpl.seq ih₁ ih₂

end Lift

/-! ### Adjoints -/

section Adj

variable {W : Type*} [DecidableEq W] [Fintype W] {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The adjoint of an elementary operation: the adjoint gate; a lookup is its own inverse. -/
def EOp.adj : EOp T K W → EOp T K W
  | .g e => .g e.adj
  | .look t tgt => .look t tgt

/-- The adjoint of a list of elementary operations: reversed, each operation adjoint. -/
def EOps.adj (os : List (EOp T K W)) : List (EOp T K W) := (os.map EOp.adj).reverse

omit [DecidableEq W] [Fintype W] in
theorem EOps.adj_append (o₁ o₂ : List (EOp T K W)) :
    EOps.adj (o₁ ++ o₂) = EOps.adj o₂ ++ EOps.adj o₁ := by
  simp [EOps.adj]

omit [DecidableEq W] [Fintype W] in
theorem EOps.adj_ofCirc (c : ECirc W) :
    EOps.adj (EOps.ofCirc c : List (EOp T K W)) = EOps.ofCirc c.adj := by
  simp only [EOps.adj, EOps.ofCirc, ECirc.adj, List.map_map, List.map_reverse]
  rfl

theorem EOps.looks_adj (os : List (EOp T K W)) : EOps.looks (EOps.adj os) = EOps.looks os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [show o :: os = [o] ++ os from rfl, EOps.adj_append, EOps.looks_append,
      EOps.looks_append, ih]
    cases o <;> simp [EOps.adj, EOp.adj, EOps.looks, Nat.add_comm]

theorem EOps.gates_adj (os : List (EOp T K W)) : EOps.gates (EOps.adj os) = EOps.gates os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [show o :: os = [o] ++ os from rfl, EOps.adj_append, EOps.gates_append,
      EOps.gates_append, ih]
    cases o <;> simp [EOps.adj, EOp.adj, EOps.gates, Nat.add_comm]

/-- **The adjoint operations implement the adjoint circuit**, with the same error, for unitary
circuits. -/
theorem WImpl.adj {E : Enc Y W} {e : List (EOp T K W)} {c : WCirc T K Y} {ε : ℝ}
    (h : WImpl E e c ε) (hc : c.IsUnitary) : WImpl E (EOps.adj e) c.adj ε := by
  induction h with
  | @gate c G ε h =>
    rw [EOps.adj_ofCirc]
    exact WImpl.gate (h.adj_circ hc)
  | look h => exact WImpl.look h
  | @seq e₁ e₂ c₁ c₂ ε₁ ε₂ h₁ h₂ ih₁ ih₂ =>
    rw [EOps.adj_append, add_comm]
    exact WImpl.seq (ih₂ hc.2) (ih₁ hc.1)

end Adj

end Elem

end LinearQuerySynthesis
