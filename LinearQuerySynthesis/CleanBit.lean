/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.OracleBit

/-!
# Clean workspace with the executable oracle bit

`oracle_synthesis_bit` states the discarded-workspace guarantee for the named executable oracle
`Prm.oracleBit`, and `oracle_synthesis_clean` states the clean-workspace guarantee for an oracle
given by an abstract map `F`. This file joins the two. The cleaning construction of
`topClean_of_levelSpec` (attenuate the circuit by `1/2` with two Hadamard ancillas and amplify
once) is run on the word circuit of the generic evaluator, and the compressed-block
estimate `clean_isometry_error` gives the clean guarantee; the compiled circuit is then moved to
binary addresses with the two ancillas kept outside the oracle's address register, so that every
query of the final circuit is a query to `Prm.oracleBit` itself.

* `isoExt`: a gate on the image of an isometry, extended by the identity.
* `OCirc.transportW`, **`transportW_eval`**: moving an oracle circuit along an injection
  `A → A' × W'` into the addresses `A'` of a new oracle and an extra register `W'` that the
  queries do not touch; `transportW_clean` moves an operator-norm clean guarantee.
* `topCleanG_of_levelSpecG`: the cleaned top of the recursion for any evaluator.
* `topBitClean_of_levelSpecG`: the same on binary addresses, with the oracle `oracleN`.
* **`oracle_synthesis_bit_clean`**: one oracle circuit on `Prm.width n p`-bit addresses with two
  extra qubits and at most `3 (4680 n + 106)` queries such that, for every unitary `U` and every
  dyadic input `Uin` within `2^{-800(n+p+1)}` entrywise of that target `U`, with the oracle `Prm.oracleBit n p Uin` the circuit maps the data with
  clean workspace to `(U ψ) ⊗ |w₀⟩` within `2^{-p}` in operator norm, and the joint channel on data
  and workspace is within diamond norm `2^{-p}` of `ρ ↦ (U ρ U†) ⊗ |w₀⟩⟨w₀|`.

The clean guarantee is not read off from the discarded-workspace channel: it comes from the
compressed-block estimate of the cleaning construction, which triples the number of queries.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

/-! ### Gates on the image of an isometry -/

section IsoExt

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- A gate on the image of an isometry `E`, extended by the identity on the complement. -/
noncomputable def isoExt (E : Matrix Y X ℂ) (G : Matrix X X ℂ) : Matrix Y Y ℂ :=
  E * G * Eᴴ + (1 - E * Eᴴ)

theorem isoExt_mul {E : Matrix Y X ℂ} (hE : Eᴴ * E = 1) (G : Matrix X X ℂ) :
    isoExt E G * E = E * G := by
  rw [isoExt, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    hE, Matrix.mul_one, Matrix.mul_assoc E, hE, Matrix.mul_one, sub_self, add_zero]

theorem isoExt_mem_unitaryGroup {E : Matrix Y X ℂ} (hE : Eᴴ * E = 1) {G : Matrix X X ℂ}
    (hG : G ∈ unitaryGroup X ℂ) : isoExt E G ∈ unitaryGroup Y ℂ := by
  have hGG : G * Gᴴ = 1 := by simpa [star_eq_conjTranspose] using hG.2
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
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
  unfold isoExt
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

end IsoExt

/-! ### Moving a circuit to new addresses and an extra register -/

section TransportW

variable {A A' W' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  [Fintype W'] [DecidableEq W']

/-- The register map induced by an injection `ι : A → A' × W'`: the address `a` goes to the new
address `(ι a).1` and the extra register value `(ι a).2`, the response bit is kept. -/
def regMapW (ι : A → A' × W') (q : (A × ZMod 2) × Unit) : (A' × ZMod 2) × W' :=
  (((ι q.1.1).1, q.1.2), (ι q.1.1).2)

theorem regMapW_injective {ι : A → A' × W'} (hι : Function.Injective ι) :
    Function.Injective (regMapW ι) := by
  rintro ⟨⟨a, b⟩, u⟩ ⟨⟨a', b'⟩, u'⟩ h
  simp only [regMapW, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e : ι a = ι a' := Prod.ext h1 h3
  rw [hι e, h2]

/-- The embedding of the registers. -/
noncomputable def regEW (ι : A → A' × W') :
    Matrix ((A' × ZMod 2) × W') ((A × ZMod 2) × Unit) ℂ :=
  basisEmb (regMapW ι)

theorem regEW_isometry {ι : A → A' × W'} (hι : Function.Injective ι) :
    (regEW ι)ᴴ * regEW ι = 1 :=
  basisEmb_isometry (regMapW_injective hι)

theorem liftR_permMat_prod {G R : Type*} [Fintype G] [DecidableEq G] [Fintype R] [DecidableEq R]
    (σ : Equiv.Perm G) :
    (liftR (permMat σ) : Matrix (G × R) (G × R) ℂ) =
      permMat (Equiv.prodCongr σ (Equiv.refl R)) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [liftR, permMat, Matrix.of_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, Prod.mk.injEq]
  by_cases h : p2 = q2 <;> simp [h]

theorem query_mul_regEW (ι : A → A' × W') (f' : A' → ZMod 2) :
    (liftR (bitOracle f') : Matrix ((A' × ZMod 2) × W') _ ℂ) * regEW ι =
      regEW ι * liftR (bitOracle fun a => f' (ι a).1) := by
  rw [bitOracle_eq_permMat, bitOracle_eq_permMat, liftR_permMat_prod, liftR_permMat_prod, regEW,
    permMat_mul_basisEmb, basisEmb_mul_permMat]
  congr 1

/-- Move a circuit along an injection into the addresses of a new oracle and an extra register:
every gate acts as before on the image of the registers and as the identity elsewhere, and every
query is a query to the new oracle on the address register only. -/
noncomputable def OCirc.transportW (ι : A → A' × W') : OCirc A Unit → OCirc A' W'
  | .gate G => .gate (isoExt (regEW ι) G)
  | .query => .query
  | .seq c₁ c₂ => .seq (OCirc.transportW ι c₁) (OCirc.transportW ι c₂)

theorem transportW_queries (ι : A → A' × W') (C : OCirc A Unit) :
    (C.transportW ι).queries = C.queries := by
  induction C with
  | gate G => rfl
  | query => rfl
  | seq c₁ c₂ ih₁ ih₂ => simp only [OCirc.transportW, OCirc.queries, ih₁, ih₂]

theorem transportW_isUnitary {ι : A → A' × W'} (hι : Function.Injective ι) {C : OCirc A Unit}
    (hC : C.IsUnitary) : (C.transportW ι).IsUnitary := by
  induction C with
  | gate G => exact isoExt_mem_unitaryGroup (regEW_isometry hι) hC
  | query => trivial
  | seq c₁ c₂ ih₁ ih₂ => exact ⟨ih₁ hC.1, ih₂ hC.2⟩

/-- **The transported circuit on the image**: `C'[f'] E = E C[f' ∘ fst ∘ ι]`. -/
theorem transportW_eval {ι : A → A' × W'} (hι : Function.Injective ι) (f' : A' → ZMod 2)
    (C : OCirc A Unit) :
    (C.transportW ι).eval f' * regEW ι = regEW ι * C.eval fun a => f' (ι a).1 := by
  induction C with
  | gate G => exact isoExt_mul (regEW_isometry hι) G
  | query => exact query_mul_regEW ι f'
  | seq c₁ c₂ ih₁ ih₂ =>
    show (OCirc.transportW ι c₂).eval f' * (OCirc.transportW ι c₁).eval f' * regEW ι =
      regEW ι * (c₂.eval (fun a => f' (ι a).1) * c₁.eval fun a => f' (ι a).1)
    rw [Matrix.mul_assoc, ih₁, ← Matrix.mul_assoc, ih₂, Matrix.mul_assoc]

variable {N : ℕ} {Wk Wk' : Type} [Fintype Wk] [DecidableEq Wk] [Fintype Wk'] [DecidableEq Wk']

/-- **The clean guarantee moves to the transported circuit.** Let `C` be an oracle circuit on `A`
whose register splits by `eR` into the data register `Fin N` and a workspace `Wk` with clean state
`w₀`, and let `ι : A → A' × W'` be injective. For every splitting of the larger register with
`|A'| · 2 · |W'| = N |Wk'|` and `|Wk| ≤ |Wk'|` there are a splitting `eR'` and a clean state `w₀'`
such that, whenever `C[f' ∘ fst ∘ ι]` maps the data with clean workspace to `(U ψ) ⊗ |w₀⟩` within
`ε` in operator norm, the transported circuit `C'[f']` maps it to `(U ψ) ⊗ |w₀'⟩` within `ε`. -/
theorem transportW_clean {ι : A → A' × W'} (hι : Function.Injective ι) (C : OCirc A Unit)
    (eR : (A × ZMod 2) × Unit ≃ Fin N × Wk) (w₀ : Wk)
    (hcard : Fintype.card ((A' × ZMod 2) × W') = N * Fintype.card Wk')
    (hWk : Fintype.card Wk ≤ Fintype.card Wk') :
    ∃ (eR' : (A' × ZMod 2) × W' ≃ Fin N × Wk') (w₀' : Wk'),
      ∀ (f' : A' → ZMod 2) (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ),
        ‖(C.eval fun a => f' (ι a).1).submatrix eR.symm eR.symm * basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * U‖ ≤ ε →
        ‖((C.transportW ι).eval f').submatrix eR'.symm eR'.symm * basisEmb (fun u => (u, w₀')) -
            basisEmb (fun u => (u, w₀')) * U‖ ≤ ε := by
  classical
  obtain ⟨ιW, hιW⟩ : ∃ ιW : Wk → Wk', Function.Injective ιW := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hWk
    exact ⟨e, e.injective⟩
  have hk : Function.Injective (fun x => Prod.map id ιW (eR x)) := by
    intro x x' h
    apply eR.injective
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext h1 (hιW h2)
  have hcard' : Fintype.card ((A' × ZMod 2) × W') = Fintype.card (Fin N × Wk') := by
    rw [hcard, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨eR', heR'⟩ := exists_equiv_extend (regMapW_injective hι) hk hcard'
  refine ⟨eR', ιW w₀, fun f' U ε h => ?_⟩
  have hin : ∀ u : Fin N, eR'.symm (u, ιW w₀) = regMapW ι (eR.symm (u, w₀)) := by
    intro u
    rw [Equiv.symm_apply_eq, heR', Equiv.apply_symm_apply]
    rfl
  have hBinj : Function.Injective (Prod.map (id : Fin N → Fin N) ιW) := by
    intro x x' hx
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
    exact Prod.ext h1 (hιW h2)
  have hEB : basisEmb (fun u : Fin N => (u, ιW w₀)) =
      basisEmb (Prod.map id ιW) * basisEmb (fun u : Fin N => (u, w₀)) := by
    rw [← basisEmb_comp]; rfl
  have key : ((C.transportW ι).eval f').submatrix eR'.symm eR'.symm *
      basisEmb (fun u => (u, ιW w₀)) = basisEmb (Prod.map id ιW) *
        ((C.eval fun a => f' (ι a).1).submatrix eR.symm eR.symm * basisEmb fun u => (u, w₀)) := by
    set E' := basisEmb (fun u : Fin N => (u, ιW w₀)) with hE'
    set E := basisEmb (fun u : Fin N => (u, w₀)) with hE
    have h1 : (basisEmb eR')ᴴ * E' = regEW ι * ((basisEmb eR)ᴴ * E) := by
      rw [basisEmb_equiv_conjTranspose, basisEmb_equiv_conjTranspose, hE', hE, ← basisEmb_comp,
        ← basisEmb_comp, regEW, ← basisEmb_comp]
      congr 1
      funext u
      exact hin u
    have h2 : basisEmb eR' * regEW ι = basisEmb (Prod.map id ιW) * basisEmb eR := by
      rw [regEW, ← basisEmb_comp, ← basisEmb_comp]
      congr 1
      funext x
      exact heR' x
    calc ((C.transportW ι).eval f').submatrix eR'.symm eR'.symm * E'
        = basisEmb eR' * (C.transportW ι).eval f' * ((basisEmb eR')ᴴ * E') := by
          rw [submatrix_equiv_eq, Matrix.mul_assoc]
      _ = basisEmb eR' * ((C.transportW ι).eval f' * regEW ι) * ((basisEmb eR)ᴴ * E) := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = (basisEmb eR' * regEW ι) * (C.eval fun a => f' (ι a).1) * ((basisEmb eR)ᴴ * E) := by
          rw [transportW_eval hι f' C]; simp only [Matrix.mul_assoc]
      _ = basisEmb (Prod.map id ιW) *
            (basisEmb eR * (C.eval fun a => f' (ι a).1) * (basisEmb eR)ᴴ * E) := by
          rw [h2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← submatrix_equiv_eq]
  rw [key, hEB, Matrix.mul_assoc (basisEmb (Prod.map id ιW)), ← Matrix.mul_sub]
  exact norm_mul_le_of_norm_le_one (norm_le_one_of_isometry (basisEmb_isometry hBinj)) h

end TransportW

/-! ### The cleaned top of the recursion, for any evaluator -/

section TopClean

variable {J L K₁ K₂ : ℕ}

/-- **The clean isometry of the top of the recursion, for any evaluator** ("attenuate the
full circuit by `1/2` with two Hadamard ancillas and amplify once"): the compiled circuit `C` on
the addresses `(word buffer, tag, data register, register, two ancillas)`, with `3(26 J + 106)`
queries, which with the tagged oracle of the words `W o t (encR r)` maps the data with clean
workspace to `(U ψ) ⊗ |w₀⟩` within `2√2 α` in operator norm, for every unitary `U` and every output
`o` with `good U o`. The words do not depend on the ancillas. -/
theorem topCleanG_of_levelSpecG {N w : ℕ} {α : ℝ} {Tr : Type}
    {good : Matrix (Fin N) (Fin N) ℂ → Tr → Prop} {cR : ℕ}
    {W : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + K₂) → ZMod 2}
    (h : LevelSpecG J L K₁ K₂ J N α w Tr good cR W) [NeZero N] :
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (encR : R ≃ Fin cR) (Wk : Type)
      (_ : Fintype Wk) (_ : DecidableEq Wk) (w₀ : Wk)
      (eR : (CAddr (Fin (J + 1) × Fin 8) (K₁ + K₂) ((Fin N × R) × (Bool × Bool)) × ZMod 2) ×
        Unit ≃ Fin N × Wk)
      (C : OCirc (CAddr (Fin (J + 1) × Fin 8) (K₁ + K₂) ((Fin N × R) × (Bool × Bool))) Unit),
      Fintype.card R ≤ 2 ^ w ∧ C.IsUnitary ∧ C.queries = 3 * (26 * J + 106) ∧
      ∀ U : unitaryGroup (Fin N) ℂ, ∀ o : Tr, good U o →
        ‖(C.eval (tagOracle fun t y => W o t (encR y.1.2))).submatrix eR.symm eR.symm *
            basisEmb (fun u => (u, w₀)) -
          basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin N) (Fin N) ℂ)‖ ≤
          2 * Real.sqrt 2 * α := by
  obtain ⟨R, iR, jR, r₀, encR, c, hcR, hcU, hcq, hcb⟩ := topW_of_levelSpecG h
  set ιD : Matrix (Fin N × R) (Fin N) ℂ := basisEmb fun u => (u, r₀) with hιD
  have hιD1 : ιDᴴ * ιD = 1 := basisEmb_isometry fun u u' h => by simpa using h
  set ι' : Matrix ((Fin N × R) × (Bool × Bool)) (Fin N) ℂ := withAncillas ιD with hι'
  have hι'1 : ι'ᴴ * ι' = 1 := withAncillas_isometry hιD1
  set u2 : WCirc (Fin (J + 1) × Fin 8) (K₁ + K₂) ((Fin N × R) × (Bool × Bool)) :=
    .seq (.lift (Equiv.prodComm _ _) c) (.gate (Matrix.kronecker 1 had2)) with hu2
  set cl : WCirc (Fin (J + 1) × Fin 8) (K₁ + K₂) ((Fin N × R) × (Bool × Bool)) :=
    ampC u2 (1 - (2 : ℂ) • (ι' * ι'ᴴ)) (-(1 - (2 : ℂ) • (ι' * ι'ᴴ))) with hcl
  have hu2U : u2.IsUnitary := ⟨WCirc.isUnitary_lift _ hcU,
    Matrix.kronecker_mem_unitary (Submonoid.one_mem _) had2_mem_unitaryGroup⟩
  have hclU : cl.IsUnitary := isUnitary_ampC hu2U hι'1 hι'1
  refine ⟨R, iR, jR, encR,
    (((Fin (K₁ + K₂) → ZMod 2) × (Option (Fin (J + 1) × Fin 8) × (R × (Bool × Bool)))) × ZMod 2) ×
      Unit,
    inferInstance, inferInstance,
    (((0, (none, (r₀, (false, false)))), 0), ()), regSplit2 _ _ _ _ _, compile cl,
    hcR, isUnitary_compile hclU, ?_, fun U o ho => ?_⟩
  · simp [hcl, queries_ampC, hu2, hcq]
  obtain ⟨G, hGdef⟩ : ∃ G, G = fun t (y : Fin N × R) => W o t (encR y.2) := ⟨_, rfl⟩
  have hG := hcb U o ho
  rw [← hGdef] at hG
  set G2 : Fin (J + 1) × Fin 8 → (Fin N × R) × (Bool × Bool) → Fin (K₁ + K₂) → ZMod 2 :=
    fun t y => G t y.1 with hG2
  have hG2' : (fun t (y : (Fin N × R) × (Bool × Bool)) => W o t (encR y.1.2)) = G2 := by
    rw [hG2, hGdef]
  rw [hG2']
  -- the semantics of the cleaned circuit
  have hlift : (WCirc.lift (Equiv.prodComm (Fin N × R) (Bool × Bool)) c).evalW G2 =
      Matrix.kronecker (c.evalW G) 1 := by
    rw [WCirc.evalW_lift, ← ctrl_submatrix_prodComm]
    rfl
  have hu2e : u2.evalW G2 = Matrix.kronecker (c.evalW G) had2 := by
    simp only [hu2, WCirc.evalW]
    rw [hlift]
    have hk := (Matrix.mul_kronecker_mul (1 : Matrix (Fin N × R) (Fin N × R) ℂ) (c.evalW G) had2
      (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)).symm
    rw [Matrix.one_mul, Matrix.mul_one] at hk
    exact hk
  have hcle : cl.evalW G2 = oaaRound (Matrix.kronecker (c.evalW G) had2) ι' ι' := by
    rw [hcl, evalW_ampC, hu2e]
  have hCm := WCirc.evalW_mem_unitaryGroup G hcU
  have hblock : ιDᴴ * c.evalW G * ιD = Matrix.of fun u' u => c.evalW G (u', r₀) (u, r₀) := by
    rw [hιD, basisEmb_compress]
  have hclean := clean_isometry_error (α := α) hCm hιD1 hιD1 U.2 (by rw [hblock]; exact hG)
  -- the compiled circuit on the clean input
  have hemb : (basisEmb fun u : Fin N => (regSplit2 (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N) R
      (Bool × Bool)).symm (u, ((((0 : Fin (K₁ + K₂) → ZMod 2),
        ((none : Option (Fin (J + 1) × Fin 8)), (r₀, (false, false)))), (0 : ZMod 2)), ()))) =
      cleanEmb (T := Fin (J + 1) × Fin 8) (K := K₁ + K₂) * ι' := by
    rw [hι', hιD, withAncillas_basisEmb, cleanEmb, basisEmb_mul_basisEmb]
    rfl
  have hcc := compile_correct G2 cl
  set eR2 := regSplit2 (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N) R (Bool × Bool) with heR2
  set Cm := (compile cl).eval (tagOracle G2) with hCmdef
  set E : Matrix (CReg (Fin (J + 1) × Fin 8) (K₁ + K₂) ((Fin N × R) × (Bool × Bool))) (Fin N) ℂ :=
    cleanEmb * ι' with hE
  rw [submatrix_mul_basisEmb, basisEmb_mul_eq_submatrix eR2.symm, hemb]
  have e : (Cm * E).submatrix eR2.symm id - (E * (U : Matrix (Fin N) (Fin N) ℂ)).submatrix
      eR2.symm id = (cleanEmb (T := Fin (J + 1) × Fin 8) (K := K₁ + K₂) *
        (cl.evalW G2 * ι' - ι' * (U : Matrix (Fin N) (Fin N) ℂ))).submatrix eR2.symm id := by
    rw [hE, ← Matrix.mul_assoc, hcc, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    ext a b; simp
  rw [e, hcle]
  refine (norm_submatrix_le _ (Equiv.injective _) Function.injective_id).trans ?_
  exact norm_mul_le_of_norm_le_one (norm_le_one_of_isometry (basisEmb_isometry cleanPt_injective))
    hclean

end TopClean

/-! ### Binary addresses for the cleaned circuit -/

section AddrClean

variable {J K N cR : ℕ} {R : Type}

/-- The address map of the cleaned circuit: the address of the word circuit without the two
ancillas goes to its binary address (`addrMap`), and the two ancillas go to the extra register. -/
def addrMapC (encR : R ≃ Fin cR)
    (a : CAddr (Fin (J + 1) × Fin 8) K ((Fin N × R) × (Bool × Bool))) :
    (Fin (K + addrW J N cR) → ZMod 2) × (Bool × Bool) :=
  (addrMap encR (a.1, (a.2.1, a.2.2.1)), a.2.2.2)

theorem addrMapC_injective (encR : R ≃ Fin cR) :
    Function.Injective (addrMapC (J := J) (K := K) (N := N) encR) := by
  rintro ⟨m, o, y, b⟩ ⟨m', o', y', b'⟩ h
  simp only [addrMapC, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e := addrMap_injective encR h1
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  rw [h2]

/-- **On the image of the address map, the binary oracle is the tagged oracle of the cleaned
circuit**: the words do not depend on the ancillas. -/
theorem oracleN_addrMapC (Wd : Fin (J + 1) × Fin 8 → ℕ → Fin K → ZMod 2) (encR : R ≃ Fin cR)
    (a : CAddr (Fin (J + 1) × Fin 8) K ((Fin N × R) × (Bool × Bool))) :
    oracleN J K N cR Wd (addrMapC encR a).1 = tagOracle (fun t y => Wd t (encR y.1.2)) a := by
  rw [addrMapC, oracleN_addrMap]
  obtain ⟨m, o, y, b⟩ := a
  cases o <;> rfl

end AddrClean

/-! ### The cleaned top of the recursion on binary addresses -/

section TopBitClean

variable {J L K₁ K₂ : ℕ}

/-- **The clean isometry of the top of the recursion on binary addresses, for any evaluator**: one
oracle circuit on `(K₁ + K₂ + addrW)`-bit addresses with two extra qubits and `3(26 J + 106)`
queries which with the binary oracle `oracleN` of the words `W o` maps the data with clean
workspace to `(U ψ) ⊗ |w₀⟩` within `2√2 α` in operator norm, for every unitary `U` and every output
`o` with `good U o`. The data register is `Fin (2^m)`, the workspace the remaining
`K₁ + K₂ + addrW + 3 - m` qubits. -/
theorem topBitClean_of_levelSpecG {m w : ℕ} {α : ℝ} {Tr : Type}
    {good : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ → Tr → Prop} {cR : ℕ}
    {W : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + K₂) → ZMod 2}
    (h : LevelSpecG J L K₁ K₂ J (2 ^ m) α w Tr good cR W)
    (hm : m ≤ K₁ + K₂ + addrW J (2 ^ m) cR + 3) :
    ∃ (w₀ : Fin (2 ^ (K₁ + K₂ + addrW J (2 ^ m) cR + 3 - m)))
      (eR : ((Fin (K₁ + K₂ + addrW J (2 ^ m) cR) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ m) × Fin (2 ^ (K₁ + K₂ + addrW J (2 ^ m) cR + 3 - m)))
      (C : OCirc (Fin (K₁ + K₂ + addrW J (2 ^ m) cR) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries = 3 * (26 * J + 106) ∧ cR ≤ 2 ^ w ∧
      ∀ U : unitaryGroup (Fin (2 ^ m)) ℂ, ∀ o : Tr, good U o →
        ‖(C.eval (oracleN J (K₁ + K₂) (2 ^ m) cR (W o))).submatrix eR.symm eR.symm *
            basisEmb (fun u => (u, w₀)) -
          basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)‖ ≤
          2 * Real.sqrt 2 * α := by
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  obtain ⟨R, iR, jR, encR, Wk, iW, jW, w₀, eR, C, hcR, hCU, hCq, hC⟩ :=
    topCleanG_of_levelSpecG h
  set Wa := addrW J (2 ^ m) cR with hWa
  have hι := addrMapC_injective (J := J) (K := K₁ + K₂) (N := 2 ^ m) encR
  have hA : Fintype.card
      (CAddr (Fin (J + 1) × Fin 8) (K₁ + K₂) ((Fin (2 ^ m) × R) × (Bool × Bool))) ≤
      2 ^ (K₁ + K₂ + Wa) * 4 := by
    have e := Fintype.card_le_of_injective _ hι
    have e2 : Fintype.card ((Fin (K₁ + K₂ + Wa) → ZMod 2) × (Bool × Bool)) =
        2 ^ (K₁ + K₂ + Wa) * 4 := by
      rw [Fintype.card_prod, card_word, Fintype.card_prod, Fintype.card_bool]
    exact e.trans e2.le
  have hpow : 2 ^ (K₁ + K₂ + Wa + 3) = 2 ^ m * 2 ^ (K₁ + K₂ + Wa + 3 - m) := by
    rw [← pow_add]; congr 1; omega
  have hcard : Fintype.card (((Fin (K₁ + K₂ + Wa) → ZMod 2) × ZMod 2) × (Bool × Bool)) =
      2 ^ m * Fintype.card (Fin (2 ^ (K₁ + K₂ + Wa + 3 - m))) := by
    rw [Fintype.card_prod, Fintype.card_prod, card_word, ZMod.card, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, ← hpow, pow_add]
    ring
  have hWk : Fintype.card Wk ≤ Fintype.card (Fin (2 ^ (K₁ + K₂ + Wa + 3 - m))) := by
    have e := card_reg_eq eR
    rw [Fintype.card_fin]
    have hle : 2 ^ m * Fintype.card Wk ≤ 2 ^ m * 2 ^ (K₁ + K₂ + Wa + 3 - m) := by
      rw [← e, ← hpow]
      calc _ ≤ 2 ^ (K₁ + K₂ + Wa) * 4 * 2 := Nat.mul_le_mul_right _ hA
        _ = 2 ^ (K₁ + K₂ + Wa + 3) := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hle (by positivity)
  obtain ⟨eR', w₀', hT⟩ := transportW_clean hι C eR w₀ hcard hWk
  refine ⟨w₀', eR', C.transportW (addrMapC encR), transportW_isUnitary hι hCU,
    by rw [transportW_queries]; exact hCq, ?_, fun U o ho => hT _ _ _ ?_⟩
  · have e := Fintype.card_congr encR
    rw [Fintype.card_fin] at e
    omega
  · have hf : (fun a => oracleN J (K₁ + K₂) (2 ^ m) cR (W o) (addrMapC encR a).1) =
        tagOracle fun t y => W o t (encR y.1.2) :=
      funext fun a => oracleN_addrMapC (W o) encR a
    rw [hf]
    exact hC U o ho

end TopBitClean

/-! ### The main theorem with the executable oracle bit and clean workspace -/

section Main

/-- **Equal-register synthesis with the executable oracle bit and clean workspace.** For every `n` and `p`
there is one oracle circuit `C` on `Prm.width n p`-bit binary addresses with two extra qubits
(fixed gates, at most `3 (4680 n + 106)` Boolean queries, all of them to the address register,
`width + 3 ≤ 464500 (n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)` qubits), a splitting of its register into the
data register `Fin (2^n)` and the workspace, and a clean workspace state `w₀`, such that for
**every** unitary `U` on `n` qubits and **every** input matrix `Uin` of dyadic entries
`(a + b i)/2^{800(n+p+1)}` within `2^{-800(n+p+1)}` of those of `U`, with the oracle
`Prm.oracleBit n p Uin`:

* the circuit maps `ψ ⊗ |w₀⟩` to `(U ψ) ⊗ |w₀⟩` within `2^{-p}` in operator norm, and
* the joint channel on data and workspace, `ρ ↦ V ρ V†` for the isometry `V = C (· ⊗ |w₀⟩)`, is
  within diamond norm `2^{-p}` of `ρ ↦ (U ρ U†) ⊗ |w₀⟩⟨w₀|`.

The clean guarantee comes from the compressed-block estimate of the cleaning construction
(`topCleanG_of_levelSpecG`), not from the discarded-workspace channel of `oracle_synthesis_bit`. -/
theorem oracle_synthesis_bit_clean (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.width n p + 3 - n)))
      (eR : ((Fin (Prm.width n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.width n p + 3 - n)))
      (C : OCirc (Fin (Prm.width n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.width n p + 3 ≤ 464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hchain := levelSpecG_chain (J := Prm.J n) (L := Prm.L n p) (K₁ := Prm.K₁ n p)
    (K₂ := Prm.K₂ n p) (d₀ := Prm.d₀ n) (s := Prm.s n) h.hd0 h.hd0' (Nmax := 2 ^ n) h.hDmax
    (P := Prm.P n p) (M := Prm.M n p) (Q := Prm.Q n p) (B := Prm.B n p) (KM := Prm.KM n p) h.hP
    h.hNP h.hLP h.hM h.hL1 h.hLM h.hη hν h.hK h.hK' h.hrec h.hMK h.hδ
    (by have := h.hδτ; have : 0 ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 * Prm.τ₀ n p :=
      mul_nonneg (by positivity) h.hτ₀; linarith) h.hQ h.hBB (Prm.J n) le_rfl
  have hJ' := (hchain.mono h.hacc le_rfl).reindex (Prm.topEquiv n).symm
  have hnK : n ≤ Prm.K₁ n p := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) h.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  have hm : n ≤ Prm.K₁ n p + Prm.K₂ n p + addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 3 := by
    omega
  obtain ⟨w₀, eR, C, hCU, hCq, hcR, hC⟩ := topBitClean_of_levelSpecG hJ' hm
  have hW : addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) ≤
      Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n + Prm.w n p := by
    have e1 := addrW_le (J := Prm.J n) (m := n) hcR
    rw [Nat.mul_comm (Prm.J n + 1) 8] at e1
    exact e1
  have hwidth : Prm.width n p + 3 ≤
      464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) := by
    have e := h.hwidth
    show Prm.K₁ n p + Prm.K₂ n p + addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 3 ≤ _
    omega
  refine ⟨w₀, eR, C, hCU, hCq.le.trans (by have := h.hJ; omega), hwidth, fun U Uin hU' => ?_⟩
  have hf : ‖(C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
        basisEmb (fun u => (u, w₀)) -
      basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ (p + 1) / 8) :=
    hC U (Prm.qEval n p (Prm.inQC n p Uin)) (qEval_goodTop n p U (Prm.inQC n p Uin) hU')
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
  have hα : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [pow_succ]; nlinarith
  have hs2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinj : Function.Injective fun u : Fin (2 ^ n) => (u, w₀) := fun u u' h => by
    simpa using h
  refine ⟨hf.trans ?_, ?_⟩
  · calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ (p + 1) / 8) = Real.sqrt 2 / 8 * (1 / 2) ^ p := by
          rw [pow_succ]; ring
      _ ≤ 1 * (1 / 2) ^ p := by gcongr; linarith
      _ = (1 / 2) ^ p := one_mul _
  · have hV1 : ‖(C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
        basisEmb (fun u => (u, w₀))‖ ≤ 1 :=
      norm_le_one_of_isometry (isometry_mul_basisEmb (WCirc.submatrix_equiv_mem_unitaryGroup
        (OCirc.eval_mem_unitaryGroup _ hCU) eR.symm) hinj)
    have hV2 : ‖basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ 1 :=
      norm_mul_le_of_norm_le_one (norm_le_one_of_isometry (basisEmb_isometry hinj))
        (norm_le_one_of_mem_unitaryGroup U.2)
    exact global_cleaning_channel hV1 hV2 hp0 hf hα

/-- **The rounded input works with clean workspace**: for every unitary `U`, the circuit of
`oracle_synthesis_bit_clean` with the oracle bit of the entrywise rounding of `U` to the grid
`2^{-800(n+p+1)}(ℤ + ℤ i)` has both clean guarantees. -/
theorem oracle_synthesis_bit_clean_round (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.width n p + 3 - n)))
      (eR : ((Fin (Prm.width n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.width n p + 3 - n)))
      (C : OCirc (Fin (Prm.width n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
        ‖(C.eval (Prm.oracleBit n p fun i j =>
              DyC.round ((U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j))).submatrix
              eR.symm eR.symm * basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBit n p fun i j =>
              DyC.round ((U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j))).submatrix
              eR.symm eR.symm * basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, _, hC⟩ := oracle_synthesis_bit_clean n p
  exact ⟨w₀, eR, C, hCU, hCq, fun U => hC U _ fun i j => DyC.norm_round_sub _⟩

end Main

end LinearQuerySynthesis
