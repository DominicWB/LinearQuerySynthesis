/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GridQft
import LinearQuerySynthesis.Elem.WLift

/-!
# Exact implementation on one shared phase reference (Appendix H.4)

H.4 prepares the phase-gradient reference once and lets every Fourier transform of the circuit use
it: with the ideal reference every controlled translation returns it exactly, so its preparation
error is paid twice in the whole circuit. A gate-by-gate implementation on basis encodings
(`Elem.WImpl`) cannot state this, because the ideal reference is not a basis state. Here the
elementary word circuits act on the data wires `X` and the reference wires of `Xg X E`, and their
action is compared with a word circuit through the isometry `rJ E Ed`: the data encoded by `Ed`,
the reference in `|g_E⟩`, its copy and gate wires clean.

* `liftP σ`: a permutation of the data states, on the wires; **`liftP_mul_refJ`**: it passes the
  reference. `xor_lift`: a lookup into data wires whose word reads the data wires is such a lift.
* `rJ E Ed = refJ E · Ed.emb` (an isometry, `rJ_isometry`) and the words `rWords Ed G` read through
  the decoding of the data wires.
* **`RImpl E Ed e c`**: the elementary word circuit `e` implements the word circuit `c` exactly on
  the ideal reference, gate by gate: a gate by an elementary circuit `g` with
  `g · rJ = rJ · M`, a lookup by the lookup into the data wires of its lens. **`RImpl.eval`**: for
  every word assignment `G`, `eval e (rWords G) · rJ = rJ · c.evalW G`. **`RImpl.adj`**: the
  reversed operations implement the reversed circuit. `RImpl.looks_eq`: the same number of
  lookups.
* `gate_data`: a circuit on the data wires that is exact on the codes; `gate_kick`: a circuit that
  acts as `C'` on the ideal reference (`GridQ.Kick`) and `C'` exact on the codes (the transforms).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RImp

open Matrix SLC Elem GradG GridQ

section Lift

variable {X : Type*} [Fintype X] [DecidableEq X] {E : ℕ}

/-- The data wires inside `Xg X E`. -/
def inlE : X ↪ Xg X E := ⟨Sum.inl, Sum.inl_injective⟩

/-- **A permutation of the data states, on the wires**: the data wires move, the reference and
its work wires stay. -/
def liftP (σ : Equiv.Perm (St X)) : Equiv.Perm (St (Xg X E)) :=
  (sumSt X (Fin (gW E))).trans ((Equiv.prodCongr σ (Equiv.refl _)).trans
    (sumSt X (Fin (gW E))).symm)

theorem liftP_apply (σ : Equiv.Perm (St X)) (z : St (Xg X E)) :
    liftP σ z = (sumSt X (Fin (gW E))).symm (σ (z ∘ Sum.inl), z ∘ Sum.inr) := rfl

/-- **A data permutation passes the reference.** -/
theorem liftP_mul_refJ (σ : Equiv.Perm (St X)) :
    permMat (liftP (E := E) σ) * refJ E = refJ E * permMat σ := by
  have h1 : permMat (liftP (E := E) σ) * (gEnc E).emb =
      (gEnc E).emb * (permMat σ ⊗ₖ (1 : Matrix (ZMod (2 ^ E)) (ZMod (2 ^ E)) ℂ)) := by
    rw [← permMat_prodCongr_refl, Enc.emb, permMat_mul_basisEmb, basisEmb_mul_permMat]
    congr 1
  rw [refJ, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, Gradient.kron_one_mul_refPort,
    ← Matrix.mul_assoc]

/-- **A lookup into data wires, with a word read from the data wires, is a lifted data
permutation.** -/
theorem xor_lift {K : ℕ} (tgt : Fin K ↪ X) (w : St X → Fin K → ZMod 2) :
    (wireLens (tgt.trans (inlE (E := E)))).xorEquiv (fun z => w (z ∘ Sum.inl)) =
      liftP ((wireLens tgt).xorEquiv w) := by
  have hset : ∀ (x : St (Xg X E)) (u : Fin K → ZMod 2),
      ((wireLens (tgt.trans (inlE (E := E)))).set x u) ∘ Sum.inl =
        (wireLens tgt).set (x ∘ Sum.inl) u := by
    intro x u
    funext a
    simp only [Function.comp_apply]
    by_cases h : ∃ k, tgt k = a
    · obtain ⟨k, rfl⟩ := h
      rw [wireLens_set_tgt]
      exact wireLens_set_tgt (tgt.trans (inlE (E := E))) x u k
    · simp only [not_exists] at h
      have h' : ∀ k, (tgt.trans (inlE (E := E))) k ≠ Sum.inl a := by
        intro k hk
        exact h k (Sum.inl_injective hk)
      rw [wireLens_set_of_not h, wireLens_set_of_not h']
      rfl
  have hsetr : ∀ (x : St (Xg X E)) (u : Fin K → ZMod 2) (j : Fin (gW E)),
      (wireLens (tgt.trans (inlE (E := E)))).set x u (Sum.inr j) = x (Sum.inr j) := by
    intro x u j
    have h' : ∀ k, (tgt.trans (inlE (E := E))) k ≠ Sum.inr j := by
      intro k hk
      cases hk
    exact wireLens_set_of_not h' x u
  have hget : ∀ x : St (Xg X E), (wireLens (tgt.trans (inlE (E := E)))).get x =
      (wireLens tgt).get (x ∘ Sum.inl) := fun x => rfl
  ext z v
  show (wireLens (tgt.trans (inlE (E := E)))).set z
      ((wireLens (tgt.trans (inlE (E := E)))).get z +
        w (((wireLens (tgt.trans (inlE (E := E)))).set z 0) ∘ Sum.inl)) v =
    (sumSt X (Fin (gW E))).symm ((wireLens tgt).set (z ∘ Sum.inl)
      ((wireLens tgt).get (z ∘ Sum.inl) + w ((wireLens tgt).set (z ∘ Sum.inl) 0)), z ∘ Sum.inr) v
  rcases v with a | j
  · have h1 := congrFun (hset z ((wireLens (tgt.trans (inlE (E := E)))).get z +
      w (((wireLens (tgt.trans (inlE (E := E)))).set z 0) ∘ Sum.inl))) a
    simp only [Function.comp_apply] at h1
    rw [h1, hget, hset]
    rfl
  · rw [hsetr]
    rfl

end Lift

section RImpl

variable {X : Type*} [Fintype X] [DecidableEq X] {E : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
  {T : Type*} {K : ℕ}

/-- **The data encoded by `Ed`, with the ideal reference.** -/
noncomputable def rJ (E : ℕ) (Ed : Enc Y X) : Matrix (St (Xg X E)) Y ℂ := refJ E * Ed.emb

theorem rJ_isometry (Ed : Enc Y X) : (rJ E Ed)ᴴ * rJ E Ed = 1 := by
  rw [rJ, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (refJ E)ᴴ, refJ_isometry,
    Matrix.one_mul, Ed.emb_isometry]

/-- The words on the wires: the words of the register decoded from the data wires. -/
def rWords (Ed : Enc Y X) (G : T → Y → Fin K → ZMod 2) : T → St (Xg X E) → Fin K → ZMod 2 :=
  fun t z => G t (Ed.dec (z ∘ Sum.inl))

/-- **The elementary word circuit `e` implements the word circuit `c` exactly on the ideal
reference**, gate by gate: every gate by an elementary circuit that acts as the gate through `rJ`,
every lookup by the lookup into the data wires of its lens. -/
inductive RImpl (E : ℕ) (Ed : Enc Y X) : List (EOp T K (Xg X E)) → WCirc T K Y → Prop
  | gate {g : ECirc (Xg X E)} {M : Matrix Y Y ℂ} (h : g.eval * rJ E Ed = rJ E Ed * M) :
      RImpl E Ed (EOps.ofCirc g) (.gate M)
  | look {t : T} {L : BitLens Y K} {tgt : Fin K ↪ X} (h : LensEnc Ed L tgt) :
      RImpl E Ed [.look t (tgt.trans inlE)] (.look t L)
  | seq {e₁ e₂ : List (EOp T K (Xg X E))} {c₁ c₂ : WCirc T K Y} :
      RImpl E Ed e₁ c₁ → RImpl E Ed e₂ c₂ → RImpl E Ed (e₁ ++ e₂) (.seq c₁ c₂)

/-- A lookup into data wires acts through `rJ` as the lookup of its lens. -/
theorem look_mul_rJ (Ed : Enc Y X) {L : BitLens Y K} {tgt : Fin K ↪ X} (h : LensEnc Ed L tgt)
    (g : Y → Fin K → ZMod 2) :
    permMat ((wireLens (tgt.trans (inlE (E := E)))).xorEquiv
        (fun z => g (Ed.dec (z ∘ Sum.inl)))) * rJ E Ed =
      rJ E Ed * permMat (L.xorEquiv g) := by
  rw [xor_lift tgt (fun x => g (Ed.dec x)), rJ, ← Matrix.mul_assoc, liftP_mul_refJ,
    Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  have h1 := Impl.of_perm (E := Ed) (τ := (wireLens tgt).xorEquiv (fun x => g (Ed.dec x)))
    (σ := L.xorEquiv g) (fun y => h.xor_enc g y)
  unfold Impl at h1
  rw [norm_le_zero_iff, sub_eq_zero] at h1
  exact h1

/-- **The action through `rJ`**: for every word assignment. -/
theorem RImpl.eval {Ed : Enc Y X} {e : List (EOp T K (Xg X E))} {c : WCirc T K Y}
    (h : RImpl E Ed e c) (G : T → Y → Fin K → ZMod 2) :
    EOps.eval (rWords Ed G) e * rJ E Ed = rJ E Ed * c.evalW G := by
  induction h with
  | gate h => rw [EOps.eval_ofCirc]; exact h
  | @look t L tgt h =>
    simp only [EOps.eval, Matrix.one_mul, WCirc.evalW]
    exact look_mul_rJ Ed h (G t)
  | seq h₁ h₂ ih₁ ih₂ =>
    rw [EOps.eval_append, Matrix.mul_assoc, ih₁, ← Matrix.mul_assoc, ih₂, Matrix.mul_assoc]
    rfl

/-- The reversed circuit of an exact gate is exact for the adjoint gate. -/
theorem gate_adj {Ed : Enc Y X} {g : ECirc (Xg X E)} {M : Matrix Y Y ℂ}
    (h : g.eval * rJ E Ed = rJ E Ed * M) (hM : M ∈ unitaryGroup Y ℂ) :
    (ECirc.adj g).eval * rJ E Ed = rJ E Ed * Mᴴ := by
  have hg : (g.eval)ᴴ * g.eval = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 (ECirc.eval_mem_unitaryGroup g)
  have hM' : M * Mᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 hM
  have h2 : rJ E Ed = (g.eval)ᴴ * rJ E Ed * M := by
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, hg, Matrix.one_mul]
  rw [ECirc.eval_adj]
  calc (g.eval)ᴴ * rJ E Ed = (g.eval)ᴴ * rJ E Ed * (M * Mᴴ) := by rw [hM', Matrix.mul_one]
    _ = (g.eval)ᴴ * rJ E Ed * M * Mᴴ := by rw [Matrix.mul_assoc _ M]
    _ = rJ E Ed * Mᴴ := by rw [← h2]

/-- **The reversed operations implement the reversed circuit.** -/
theorem RImpl.adj {Ed : Enc Y X} {e : List (EOp T K (Xg X E))} {c : WCirc T K Y}
    (h : RImpl E Ed e c) (hc : c.IsUnitary) : RImpl E Ed (EOps.adj e) c.adj := by
  induction h with
  | @gate g M h =>
    rw [EOps.adj_ofCirc]
    exact RImpl.gate (gate_adj h hc)
  | look h => exact RImpl.look h
  | @seq e₁ e₂ c₁ c₂ h₁ h₂ ih₁ ih₂ =>
    rw [EOps.adj_append]
    exact RImpl.seq (ih₂ hc.2) (ih₁ hc.1)

/-- The same number of lookups. -/
theorem RImpl.looks_eq {Ed : Enc Y X} {e : List (EOp T K (Xg X E))} {c : WCirc T K Y}
    (h : RImpl E Ed e c) : EOps.looks e = c.queries := by
  induction h with
  | gate h => rw [EOps.looks_ofCirc]; rfl
  | look h => rfl
  | seq h₁ h₂ ih₁ ih₂ => rw [EOps.looks_append, ih₁, ih₂]; rfl

/-- **A circuit on the data wires, exact on the codes.** -/
theorem gate_data (Ed : Enc Y X) {d : ECirc X} {M : Matrix Y Y ℂ}
    (h : d.eval * Ed.emb = Ed.emb * M) :
    (d.map (Sum.inl : X → Xg X E)).eval * rJ E Ed = rJ E Ed * M := by
  rw [rJ, ← Matrix.mul_assoc, kick_data d, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

/-- **A circuit acting as `C'` on the ideal reference, `C'` exact on the codes.** -/
theorem gate_kick (Ed : Enc Y X) {g : ECirc (Xg X E)} {C' : Matrix (St X) (St X) ℂ}
    {M : Matrix Y Y ℂ} (hk : Kick E g C') (h : C' * Ed.emb = Ed.emb * M) :
    g.eval * rJ E Ed = rJ E Ed * M := by
  unfold Kick at hk
  rw [rJ, ← Matrix.mul_assoc, hk, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

/-- An exact implementation on the codes gives the equation of `gate_data`. -/
theorem emb_eq_of_impl {Ed : Enc Y X} {M' : Matrix (St X) (St X) ℂ} {M : Matrix Y Y ℂ}
    (h : Impl Ed M' M 0) : M' * Ed.emb = Ed.emb * M := by
  unfold Impl at h
  rw [norm_le_zero_iff, sub_eq_zero] at h
  exact h

end RImpl

end RImp

end Refined

end LinearQuerySynthesis
