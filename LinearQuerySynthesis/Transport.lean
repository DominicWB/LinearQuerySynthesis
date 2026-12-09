/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.MainTheorem

/-!
# Moving an oracle circuit to binary addresses

An oracle circuit on an address set `A` is moved to a larger address set `A'` (for us, the binary
words of a fixed length) along an injection `ι : A → A'`: every gate acts as before on the image
of the registers and as the identity elsewhere (`extG`), and every query is a query to the new
oracle (`OCirc.transport`).

* **`transport_eval`**: `C'[f'] E = E C[f' ∘ ι]` for the embedding `E` of the registers: on the
  image the transported circuit with the oracle `f'` acts as the original circuit with the oracle
  `f' ∘ ι`.
* `discardChannel_emb`: embedding the workspace isometrically does not change the channel.
* **`transport_channel`**: a diamond-norm guarantee for `C[f' ∘ ι]` with workspace `Wk` and clean
  state `w₀` becomes the same guarantee for `C'[f']`, for a workspace `Wk'` and an extension of the
  register splitting, whenever the cardinalities allow it.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

section Transport

variable {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']

/-- The register map induced by an address map. -/
def regMap (ι : A → A') (p : (A × ZMod 2) × Unit) : (A' × ZMod 2) × Unit :=
  ((ι p.1.1, p.1.2), p.2)

theorem regMap_injective {ι : A → A'} (hι : Function.Injective ι) :
    Function.Injective (regMap ι) := by
  rintro ⟨⟨a, b⟩, u⟩ ⟨⟨a', b'⟩, u'⟩ h
  simp only [regMap, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  rw [hι h1, h2]

/-- The embedding of the registers. -/
noncomputable def regE (ι : A → A') : Matrix ((A' × ZMod 2) × Unit) ((A × ZMod 2) × Unit) ℂ :=
  basisEmb (regMap ι)

theorem regE_isometry {ι : A → A'} (hι : Function.Injective ι) : (regE ι)ᴴ * regE ι = 1 :=
  basisEmb_isometry (regMap_injective hι)

/-- A gate on the image of the registers, extended by the identity. -/
noncomputable def extG (ι : A → A') (G : Matrix ((A × ZMod 2) × Unit) ((A × ZMod 2) × Unit) ℂ) :
    Matrix ((A' × ZMod 2) × Unit) ((A' × ZMod 2) × Unit) ℂ :=
  regE ι * G * (regE ι)ᴴ + (1 - regE ι * (regE ι)ᴴ)

theorem extG_mul_regE {ι : A → A'} (hι : Function.Injective ι)
    (G : Matrix ((A × ZMod 2) × Unit) ((A × ZMod 2) × Unit) ℂ) :
    extG ι G * regE ι = regE ι * G := by
  have hE := regE_isometry hι
  rw [extG, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    hE, Matrix.mul_one, Matrix.mul_assoc (regE ι), hE, Matrix.mul_one, sub_self, add_zero]

theorem extG_mem_unitaryGroup {ι : A → A'} (hι : Function.Injective ι)
    {G : Matrix ((A × ZMod 2) × Unit) ((A × ZMod 2) × Unit) ℂ} (hG : G ∈ unitaryGroup _ ℂ) :
    extG ι G ∈ unitaryGroup _ ℂ := by
  have hE := regE_isometry hι
  have hGG : G * Gᴴ = 1 := by simpa [star_eq_conjTranspose] using hG.2
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  set E := regE ι
  have h1 : Eᴴ * (1 - E * Eᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hE, Matrix.one_mul, sub_self]
  have h2 : (1 - E * Eᴴ) * E = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hE, Matrix.mul_one, sub_self]
  have h3 : (1 - E * Eᴴ) * (1 - E * Eᴴ) = 1 - E * Eᴴ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc E,
      ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul]; abel
  have hc : (1 - E * Eᴴ)ᴴ = 1 - E * Eᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hc' : (E * G * Eᴴ)ᴴ = E * Gᴴ * Eᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  unfold extG
  rw [conjTranspose_add, hc, hc', Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h3]
  have e1 : E * G * Eᴴ * (E * Gᴴ * Eᴴ) = E * Eᴴ := by
    rw [show E * G * Eᴴ * (E * Gᴴ * Eᴴ) = E * G * (Eᴴ * E) * Gᴴ * Eᴴ by
      simp only [Matrix.mul_assoc], hE, Matrix.mul_one, Matrix.mul_assoc E G Gᴴ, hGG,
      Matrix.mul_one]
  have e2 : E * G * Eᴴ * (1 - E * Eᴴ) = 0 := by
    rw [Matrix.mul_assoc, h1, Matrix.mul_zero]
  have e3 : (1 - E * Eᴴ) * (E * Gᴴ * Eᴴ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.zero_mul, Matrix.zero_mul]
  rw [e1, e2, e3]; abel

theorem liftR_permMat_unit {G : Type*} [Fintype G] [DecidableEq G] (σ : Equiv.Perm G) :
    (liftR (permMat σ) : Matrix (G × Unit) (G × Unit) ℂ) =
      permMat (Equiv.prodCongr σ (Equiv.refl Unit)) := by
  ext p q
  simp only [liftR, permMat, Matrix.of_apply, Equiv.prodCongr_apply, Equiv.coe_refl]
  obtain ⟨p1, ⟨⟩⟩ := p
  obtain ⟨q1, ⟨⟩⟩ := q
  simp

theorem query_mul_regE (ι : A → A') (f' : A' → ZMod 2) :
    (liftR (bitOracle f') : Matrix ((A' × ZMod 2) × Unit) _ ℂ) * regE ι =
      regE ι * liftR (bitOracle (f' ∘ ι)) := by
  rw [bitOracle_eq_permMat, bitOracle_eq_permMat, liftR_permMat_unit, liftR_permMat_unit, regE,
    permMat_mul_basisEmb, basisEmb_mul_permMat]
  congr 1

/-- Transport a circuit along an address map. -/
noncomputable def OCirc.transport (ι : A → A') : OCirc A Unit → OCirc A' Unit
  | .gate G => .gate (extG ι G)
  | .query => .query
  | .seq c₁ c₂ => .seq (OCirc.transport ι c₁) (OCirc.transport ι c₂)

theorem transport_queries (ι : A → A') (C : OCirc A Unit) : (C.transport ι).queries = C.queries := by
  induction C with
  | gate G => rfl
  | query => rfl
  | seq c₁ c₂ ih₁ ih₂ => simp only [OCirc.transport, OCirc.queries, ih₁, ih₂]

theorem transport_isUnitary {ι : A → A'} (hι : Function.Injective ι) {C : OCirc A Unit}
    (hC : C.IsUnitary) : (C.transport ι).IsUnitary := by
  induction C with
  | gate G => exact extG_mem_unitaryGroup hι hC
  | query => trivial
  | seq c₁ c₂ ih₁ ih₂ => exact ⟨ih₁ hC.1, ih₂ hC.2⟩

/-- **The transported circuit on the image**: `C'[f'] E = E C[f' ∘ ι]`. -/
theorem transport_eval {ι : A → A'} (hι : Function.Injective ι) (f' : A' → ZMod 2)
    (C : OCirc A Unit) : (C.transport ι).eval f' * regE ι = regE ι * C.eval (f' ∘ ι) := by
  induction C with
  | gate G => exact extG_mul_regE hι G
  | query => exact query_mul_regE ι f'
  | seq c₁ c₂ ih₁ ih₂ =>
    show (OCirc.transport ι c₂).eval f' * (OCirc.transport ι c₁).eval f' * regE ι =
      regE ι * (c₂.eval (f' ∘ ι) * c₁.eval (f' ∘ ι))
    rw [Matrix.mul_assoc, ih₁, ← Matrix.mul_assoc, ih₂, Matrix.mul_assoc]

/-! ### The workspace -/

variable {N : ℕ} {Wk Wk' : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Wk'] [DecidableEq Wk']

theorem workspaceKraus_emb {ιW : Wk → Wk'} (hιW : Function.Injective ιW)
    (V : Matrix (Fin N × Wk) (Fin N) ℂ) (w : Wk) :
    Channels.workspaceKraus (basisEmb (Prod.map id ιW) * V) (ιW w) =
      Channels.workspaceKraus V w := by
  ext d x
  simp only [Channels.workspaceKraus, Matrix.of_apply, Matrix.mul_apply, basisEmb, Prod.map,
    id_eq, Prod.mk.injEq, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (d, w)]
  · simp
  · rintro ⟨d', w'⟩ _ hne
    rw [ite_eq_right]
    rintro ⟨rfl, h⟩
    exact hne (by rw [hιW h])
  · simp

theorem workspaceKraus_emb_zero {ιW : Wk → Wk'} (V : Matrix (Fin N × Wk) (Fin N) ℂ) (w' : Wk')
    (hw' : w' ∉ Set.range ιW) :
    Channels.workspaceKraus (basisEmb (Prod.map id ιW) * V) w' = 0 := by
  ext d x
  simp only [Channels.workspaceKraus, Matrix.of_apply, Matrix.mul_apply, basisEmb, Prod.map,
    id_eq, Prod.mk.injEq, ite_mul, one_mul, zero_mul, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [ite_eq_right]
  rintro ⟨-, h⟩
  exact hw' ⟨q.2, h.symm⟩

/-- **Embedding the workspace does not change the channel.** -/
theorem discardChannel_emb {ιW : Wk → Wk'} (hιW : Function.Injective ιW)
    (V : Matrix (Fin N × Wk) (Fin N) ℂ) :
    Channels.discardChannel (basisEmb (Prod.map id ιW) * V) = Channels.discardChannel V := by
  rw [Channels.discardChannel_eq_krausMap, Channels.discardChannel_eq_krausMap, Channels.krausMap,
    Channels.krausMap]
  symm
  classical
  refine Fintype.sum_of_injective ιW hιW _ _ (fun w' hw' => ?_) (fun w => ?_)
  · rw [workspaceKraus_emb_zero V w' hw']
    refine LinearMap.ext fun ρ => ?_
    simp [Channels.conjMap]
  · rw [workspaceKraus_emb hιW]

theorem hasDiscardedWorkspaceError_emb {ιW : Wk → Wk'} (hιW : Function.Injective ιW)
    {V : Matrix (Fin N × Wk) (Fin N) ℂ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    (h : Channels.HasDiscardedWorkspaceError V U ε) :
    Channels.HasDiscardedWorkspaceError (basisEmb (Prod.map id ιW) * V) U ε := by
  unfold Channels.HasDiscardedWorkspaceError at h ⊢
  rw [discardChannel_emb hιW]
  exact h

theorem basisEmb_comp {X Y Z : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq Z] (f : Y → Z)
    (g : X → Y) : basisEmb (f ∘ g) = basisEmb f * basisEmb g := by
  ext z x
  simp only [basisEmb, Matrix.of_apply, Matrix.mul_apply, Function.comp_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem basisEmb_equiv_conjTranspose {S T : Type*} [DecidableEq S] [DecidableEq T] (e : S ≃ T) :
    (basisEmb e)ᴴ = basisEmb e.symm := by
  ext s t
  simp only [conjTranspose_apply, basisEmb, Matrix.of_apply]
  by_cases h : t = e s
  · rw [ite_eq_left h, ite_eq_left (by rw [h, Equiv.symm_apply_apply])]; simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', Equiv.apply_symm_apply]))]; simp

theorem submatrix_equiv_eq {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (M : Matrix S S ℂ) (e : S ≃ T) :
    M.submatrix e.symm e.symm = basisEmb e * M * (basisEmb e)ᴴ := by
  have h1 : basisEmb e = (basisEmb e.symm)ᴴ := by
    rw [basisEmb_equiv_conjTranspose, Equiv.symm_symm]
  rw [basisEmb_equiv_conjTranspose, h1, basisEmb_compress]
  rfl

/-- Extend an injection between finite types of equal cardinality to a bijection. -/
theorem exists_equiv_extend {X S T : Type*} [Fintype X] [Fintype S] [Fintype T] [DecidableEq S]
    [DecidableEq T] {j : X → S} (hj : Function.Injective j) {k : X → T}
    (hk : Function.Injective k) (hcard : Fintype.card S = Fintype.card T) :
    ∃ e : S ≃ T, ∀ x, e (j x) = k x := by
  classical
  let φ : S ≃ T := Fintype.equivOfCardEq hcard
  have hφj : Function.Injective (φ ∘ j) := φ.injective.comp hj
  let eSub : {t // t ∈ Set.range (φ ∘ j)} ≃ {t // t ∈ Set.range k} :=
    (Equiv.ofInjective (φ ∘ j) hφj).symm.trans (Equiv.ofInjective k hk)
  refine ⟨φ.trans (Equiv.extendSubtype eSub), fun x => ?_⟩
  have hx : φ (j x) ∈ Set.range (φ ∘ j) := ⟨x, rfl⟩
  rw [Equiv.trans_apply, Equiv.extendSubtype_apply_of_mem eSub _ hx]
  have : (Equiv.ofInjective (φ ∘ j) hφj).symm ⟨φ (j x), hx⟩ = x := by
    apply (Equiv.ofInjective (φ ∘ j) hφj).injective
    rw [Equiv.apply_symm_apply]
    rfl
  simp only [eSub, Equiv.trans_apply, this, Equiv.ofInjective_apply]

/-- **The channel guarantee moves to the transported circuit.** Let `C` be an oracle circuit on
`A` whose register splits by `eR` into the data register `Fin N` and a workspace `Wk` with clean
state `w₀`, and let `ι : A → A'` be injective. If the channel of `C[f' ∘ ι]` is within `ε` of `U`,
then for every splitting of the larger register with `|A'| · 2 = N |Wk'|` and `|Wk| ≤ |Wk'|`, there
is a splitting `eR'` and a clean state `w₀'` for which the channel of the transported circuit
`C'[f']` is within `ε` of `U`. -/
theorem transport_channel {ι : A → A'} (hι : Function.Injective ι) (C : OCirc A Unit)
    (eR : (A × ZMod 2) × Unit ≃ Fin N × Wk) (w₀ : Wk)
    (hcard : Fintype.card ((A' × ZMod 2) × Unit) = N * Fintype.card Wk')
    (hWk : Fintype.card Wk ≤ Fintype.card Wk') :
    ∃ (eR' : (A' × ZMod 2) × Unit ≃ Fin N × Wk') (w₀' : Wk'),
      ∀ (f' : A' → ZMod 2) (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ),
        Channels.HasDiscardedWorkspaceError
          ((C.eval (f' ∘ ι)).submatrix eR.symm eR.symm * basisEmb fun u => (u, w₀)) U ε →
        Channels.HasDiscardedWorkspaceError
          (((C.transport ι).eval f').submatrix eR'.symm eR'.symm * basisEmb fun u => (u, w₀'))
          U ε := by
  classical
  obtain ⟨ιW, hιW⟩ : ∃ ιW : Wk → Wk', Function.Injective ιW := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hWk
    exact ⟨e, e.injective⟩
  have hk : Function.Injective (fun x => Prod.map id ιW (eR x)) := by
    intro x x' h
    apply eR.injective
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext h1 (hιW h2)
  have hcard' : Fintype.card ((A' × ZMod 2) × Unit) = Fintype.card (Fin N × Wk') := by
    rw [hcard, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨eR', heR'⟩ := exists_equiv_extend (regMap_injective hι) hk hcard'
  refine ⟨eR', ιW w₀, fun f' U ε h => ?_⟩
  have hin : ∀ u : Fin N, eR'.symm (u, ιW w₀) = regMap ι (eR.symm (u, w₀)) := by
    intro u
    rw [Equiv.symm_apply_eq, heR', Equiv.apply_symm_apply]
    rfl
  have key : ((C.transport ι).eval f').submatrix eR'.symm eR'.symm *
      basisEmb (fun u => (u, ιW w₀)) = basisEmb (Prod.map id ιW) *
        ((C.eval (f' ∘ ι)).submatrix eR.symm eR.symm * basisEmb fun u => (u, w₀)) := by
    set E' := basisEmb (fun u : Fin N => (u, ιW w₀)) with hE'
    set E := basisEmb (fun u : Fin N => (u, w₀)) with hE
    have h1 : (basisEmb eR')ᴴ * E' = regE ι * ((basisEmb eR)ᴴ * E) := by
      rw [basisEmb_equiv_conjTranspose, basisEmb_equiv_conjTranspose, hE', hE, ← basisEmb_comp,
        ← basisEmb_comp, regE, ← basisEmb_comp]
      congr 1
      funext u
      exact hin u
    have h2 : basisEmb eR' * regE ι = basisEmb (Prod.map id ιW) * basisEmb eR := by
      rw [regE, ← basisEmb_comp, ← basisEmb_comp]
      congr 1
      funext x
      exact heR' x
    calc ((C.transport ι).eval f').submatrix eR'.symm eR'.symm * E'
        = basisEmb eR' * (C.transport ι).eval f' * ((basisEmb eR')ᴴ * E') := by
          rw [submatrix_equiv_eq, Matrix.mul_assoc]
      _ = basisEmb eR' * ((C.transport ι).eval f' * regE ι) * ((basisEmb eR)ᴴ * E) := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = (basisEmb eR' * regE ι) * C.eval (f' ∘ ι) * ((basisEmb eR)ᴴ * E) := by
          rw [transport_eval hι f' C]; simp only [Matrix.mul_assoc]
      _ = basisEmb (Prod.map id ιW) * (basisEmb eR * C.eval (f' ∘ ι) * (basisEmb eR)ᴴ * E) := by
          rw [h2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← submatrix_equiv_eq]
  rw [key]
  exact hasDiscardedWorkspaceError_emb hιW h

end Transport

end LinearQuerySynthesis
