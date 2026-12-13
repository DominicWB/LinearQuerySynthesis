/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Construction
import LinearQuerySynthesis.ScalarReduction
import Mathlib.NumberTheory.Bertrand

/-!
# Equal-register synthesis: one target-independent oracle circuit `C_{n,p}`

* `topW_of_levelSpec`: the top level of the recursion as a word circuit, with the data register
  `Fin N` exchanged into the index register (and back); its words `G U'` are computed from a
  supplied matrix `U'`, and its block on the data register is within `α` of `U` for every unitary
  `U` and every `U'` with `‖U' - U‖ ≤ τ`.
* `top_of_levelSpec`: compiled to an oracle circuit with one Boolean query per lookup; its
  channel, with the workspace discarded, is within diamond norm `4α` of `U`, with the tagged
  Boolean oracle `F U'` of the words of `U'`.
* `topClean_of_levelSpec`: the clean isometry: two Hadamard ancillas attenuate the
  circuit by `1/2`, one round of amplification, compiled; isometry error `2√2 α`.
* `schedule` lemmas and `levelSpec_top`: the dimension schedule `N = 2^n ↦ d - ⌊d/128⌋` reaches
  `d < 256` after `J ≤ 180 n` stages; with the stage parameters (and `256` in place of
  `128`), the top level has error `α₀ ≤ ε/8`, `ε = 2^{-(p+1)}`, and input tolerance
  `2^{-799(n+p+1)}` (`τ₀ 16^{-J}`).
* `entry_tol`: entries supplied to `800(n+p+1)` bits give operator-norm error `2^{-799(n+p+1)}`.
* **`oracle_synthesis`** (equal-register construction, query, width, accuracy and precision part): for every `n`
  and `p` there is **one** oracle circuit `C` on a finite address set `A`, with unitary gates and
  at most `4680 n + 106` Boolean queries, and a map `F` from supplied matrices to Boolean functions
  `A → ZMod 2`, such that for **every** unitary `U` on `n` qubits and every `U'` whose entries are
  within `2^{-800(n+p+1)}` of those of `U`, the channel of `C[F U']` (clean workspace in,
  workspace discarded) is within diamond norm `2^{-p}` of `ρ ↦ U ρ U†`, for every finite reference
  system. `oracle_synthesis_exact` is the case `U' = U`; `oracle_synthesis_diamond` states the
  bound with `Channels.diamondNorm`.
* **`oracle_synthesis_clean`**: with at most `3(4680 n + 106)` queries, the clean isometry
  `ψ ↦ (Uψ) ⊗ |w₀⟩` to operator error `2^{-p}`, and diamond error `2^{-p}` on data and workspace
  together.

The circuit is chosen before the target: only the oracle depends on the supplied entries `U'`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

section Helpers

theorem mul_basisEmb_apply {Z Y X : Type*} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]
    (A : Matrix Z Y ℂ) (e : X → Y) (p : Z) (x : X) : (A * basisEmb e) p x = A p (e x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e x)]
  · simp [basisEmb]
  · intro b _ hb; simp [basisEmb, hb]
  · simp

theorem mul_permMat_apply {S Z : Type*} [Fintype S] [DecidableEq S] (σ : Equiv.Perm S)
    (W : Matrix Z S ℂ) (p : Z) (q : S) : (W * permMat σ) p q = W p (σ q) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ q)]
  · simp [permMat]
  · intro b _ hb; simp [permMat, hb]
  · simp

/-- Compiled circuits act on the clean buffer, tag and response exactly as the word circuits. -/
theorem compile_entry {T : Type*} [Fintype T] [DecidableEq T] {K : ℕ} {Y : Type*} [Fintype Y]
    [DecidableEq Y] (G : T → Y → Fin K → ZMod 2) (c : WCirc T K Y) (y' y : Y) :
    ((compile c).eval (tagOracle G) : Matrix (CReg T K Y) (CReg T K Y) ℂ) (cleanPt y')
      (cleanPt y) = c.evalW G y' y := by
  have h : (cleanEmb (T := T) (K := K) (Y := Y))ᴴ * ((compile c).eval (tagOracle G) * cleanEmb) =
      (cleanEmb (T := T) (K := K) (Y := Y))ᴴ * (cleanEmb * c.evalW G) := by
    rw [compile_correct]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cleanEmb, basisEmb_isometry cleanPt_injective,
    Matrix.one_mul, basisEmb_compress] at h
  exact congrFun (congrFun h y') y

/-- The data register and the workspace of a compiled register. -/
def regSplit (T : Type*) (K : ℕ) (X R : Type*) :
    CReg T K (X × R) ≃ X × ((((Fin K → ZMod 2) × (Option T × R)) × ZMod 2) × Unit) where
  toFun p := (p.1.1.2.2.1, (((p.1.1.1, (p.1.1.2.1, p.1.1.2.2.2)), p.1.2), ()))
  invFun q := (((q.2.1.1.1, (q.2.1.1.2.1, (q.1, q.2.1.1.2.2))), q.2.1.2), ())
  left_inv _ := rfl
  right_inv _ := rfl

theorem LevelSpec.mono {J L K₁ K₂ i d w : ℕ} {α α' τ τ' : ℝ}
    (h : LevelSpec J L K₁ K₂ i d α w τ) (hα : α ≤ α') (hτ : τ' ≤ τ) :
    LevelSpec J L K₁ K₂ i d α' w τ' := by
  obtain ⟨V, R, RW, iV, jV, nV, eV, iR, jR, iW, jW, idxEq, rw₀, a₀, c, wd, h0, h1, h2, h3, h4,
    h5⟩ := h
  exact ⟨V, R, RW, iV, jV, nV, eV, iR, jR, iW, jW, idxEq, rw₀, a₀, c, wd, h0, h1, h2, h3, h4,
    fun U hU U' hU' => (h5 U hU U' (hU'.trans hτ)).trans hα⟩

/-- The compiled register `(word buffer, tag, register, response)` fits in `K + a + y + 1` bits. -/
theorem card_creg_le {T : Type*} [Fintype T] [DecidableEq T] {K : ℕ} {Y : Type*} [Fintype Y]
    [DecidableEq Y] {a y : ℕ} (hT : Fintype.card T + 1 ≤ 2 ^ a) (hY : Fintype.card Y ≤ 2 ^ y) :
    Fintype.card (CReg T K Y) ≤ 2 ^ (K + a + y + 1) := by
  have h : Fintype.card (CReg T K Y) = 2 ^ K * ((Fintype.card T + 1) * Fintype.card Y) * 2 := by
    rw [Fintype.card_congr' rfl]
    simp only [CReg, CAddr, Fintype.card_prod, Fintype.card_option, card_word, Fintype.card_unit,
      ZMod.card, mul_one]
  rw [h]
  calc 2 ^ K * ((Fintype.card T + 1) * Fintype.card Y) * 2 ≤ 2 ^ K * (2 ^ a * 2 ^ y) * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hT hY))
    _ = 2 ^ (K + a + y + 1) := by rw [pow_succ, pow_add, pow_add]; ring

theorem card_tags_le (J : ℕ) :
    Fintype.card (Fin (J + 1) × Fin 8) + 1 ≤ 2 ^ Nat.clog 2 (8 * (J + 1) + 1) := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (8 * (J + 1) + 1)
  simp only [Fintype.card_prod, Fintype.card_fin]
  linarith

/-- The data register and the workspace of a compiled register with two ancillas. -/
def regSplit2 (T : Type*) (K : ℕ) (X R S : Type*) :
    CReg T K ((X × R) × S) ≃ X × ((((Fin K → ZMod 2) × (Option T × (R × S))) × ZMod 2) × Unit) where
  toFun p := (p.1.1.2.2.1.1, (((p.1.1.1, (p.1.1.2.1, (p.1.1.2.2.1.2, p.1.1.2.2.2))), p.1.2), ()))
  invFun q := (((q.2.1.1.1, (q.2.1.1.2.1, ((q.1, q.2.1.1.2.2.1), q.2.1.1.2.2.2))), q.2.1.2), ())
  left_inv _ := rfl
  right_inv _ := rfl

theorem basisEmb_mul_basisEmb {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [DecidableEq Z] (e : Y → Z) (e' : X → Y) :
    basisEmb e * basisEmb e' = basisEmb (fun x => e (e' x)) := by
  ext z x; rw [mul_basisEmb_apply]; simp [basisEmb]

theorem withAncillas_basisEmb {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (e : X → Y) :
    withAncillas (basisEmb e) = basisEmb fun x => (e x, (false, false)) := by
  ext ⟨y, c⟩ x
  simp only [withAncillas, basisEmb, Matrix.of_apply, Prod.mk.injEq]
  by_cases h1 : c = (false, false) <;> by_cases h2 : y = e x <;> simp [h1, h2]

theorem ctrl_submatrix_prodComm {Y S : Type*} [Fintype Y] [DecidableEq Y] [Fintype S]
    [DecidableEq S] (C : Matrix Y Y ℂ) :
    (ctrl fun _ : S => C).submatrix (Equiv.prodComm Y S) (Equiv.prodComm Y S) =
      Matrix.kronecker C 1 := by
  ext ⟨y, a⟩ ⟨y', a'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, ctrl_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : a = a' <;> simp [h]

theorem isometry_mul_basisEmb {Z X : Type*} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    {A : Matrix Z Z ℂ} (hA : A ∈ unitaryGroup Z ℂ) {f : X → Z} (hf : Function.Injective f) :
    (A * basisEmb f)ᴴ * (A * basisEmb f) = 1 := by
  have hAA : Aᴴ * A = 1 := by simpa [star_eq_conjTranspose] using hA.1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hAA, Matrix.one_mul]
  exact basisEmb_isometry hf

theorem submatrix_mul_basisEmb {Z W X : Type*} [Fintype Z] [DecidableEq Z] [Fintype W]
    [DecidableEq W] [Fintype X] [DecidableEq X] (A : Matrix Z Z ℂ) (e : W ≃ Z) (f : X → W) :
    A.submatrix e e * basisEmb f = (A * basisEmb fun x => e (f x)).submatrix e id := by
  ext p x
  rw [mul_basisEmb_apply]
  simp only [Matrix.submatrix_apply, id]
  rw [mul_basisEmb_apply]

theorem basisEmb_mul_eq_submatrix {Z W X : Type*} [Fintype X] [DecidableEq X] [DecidableEq Z]
    [DecidableEq W] (e : W ≃ Z) (f : X → W) (B : Matrix X X ℂ) :
    basisEmb f * B = (basisEmb (fun x => e (f x)) * B).submatrix e id := by
  ext p x
  simp only [Matrix.submatrix_apply, id, Matrix.mul_apply, basisEmb, Matrix.of_apply,
    e.injective.eq_iff]

end Helpers

section Top

/-- **The top of the recursion as a word circuit** (Appendix E): from the level-`J` circuit on
dimension `N`, one word circuit on `Fin N × R` (the data register `Fin N`, exchanged into the index
register and back, and the register `R` of the level-`J` circuit with clean state `r₀`) with
`26 J + 106` lookups and words `G U'` computed from a supplied matrix `U'`, whose block on the data
register is within `α` of `U` for every unitary `U` and every `U'` with `‖U' - U‖ ≤ τ`. -/
theorem topW_of_levelSpec {J L K₁ K₂ N w : ℕ} [NeZero N] {α τ : ℝ}
    (h : LevelSpec J L K₁ K₂ J N α w τ) :
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (r₀ : R)
      (c : WCirc (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N × R))
      (G : Matrix (Fin N) (Fin N) ℂ → Fin (J + 1) × Fin 8 → Fin N × R → Fin (K₁ + K₂) → ZMod 2),
      Fintype.card R ≤ 2 ^ w ∧ c.IsUnitary ∧ c.queries = 26 * J + 106 ∧
      ∀ U : unitaryGroup (Fin N) ℂ, ∀ U' : Matrix (Fin N) (Fin N) ℂ,
        ‖U' - (U : Matrix (Fin N) (Fin N) ℂ)‖ ≤ τ →
          ‖(Matrix.of fun u' u => c.evalW (G U') (u', r₀) (u, r₀)) -
            (U : Matrix (Fin N) (Fin N) ℂ)‖ ≤ α := by
  obtain ⟨V, R, RW, iV, jV, nV, eV, iR, jR, iW, jW, idxEq, rw₀, a₀, c, wd, hcard, hcR, hcU, hcT, hcq,
    hcb⟩ := h
  set eqN : Fin N ≃ V := (Fintype.equivFinOfCardEq hcard).symm with heqN
  obtain ⟨code, hcode⟩ : ∃ code : Fin N ↪ V ⊕ Fin L, ∀ u, code u = Sum.inl (eqN u) :=
    ⟨⟨fun u => Sum.inl (eqN u), fun u u' h => eqN.injective (Sum.inl_injective h)⟩, fun _ => rfl⟩
  set eS : Fin N × R ≃ (Fin N × (V ⊕ Fin L)) × RW :=
    (Equiv.prodCongr (Equiv.refl _) idxEq).trans (Equiv.prodAssoc _ _ _).symm with heS
  set swT : Equiv.Perm (Fin N × R) :=
    eS.trans ((Equiv.prodCongr (decEquiv code) (Equiv.refl RW)).trans eS.symm) with hswT
  set topC : WCirc (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N × R) :=
    .seq (.gate (permMat swT)) (.seq (.lift (Equiv.refl _) c) (.gate (permMat swT))) with htopC
  set cleanR : R := idxEq.symm (Sum.inl (eqN 0), rw₀) with hcleanR
  have hsw : ∀ u u'' : Fin N, swT (u, idxEq.symm (Sum.inl (eqN u''), rw₀)) =
      (u'', idxEq.symm (Sum.inl (eqN u), rw₀)) := by
    intro u u''
    have h2 : decEquiv code (u, code u'') = (u'', code u) := decEquiv_code code u u''
    rw [hcode, hcode] at h2
    simp [hswT, heS, h2]
  have hinv : ∀ u : Fin N, swT⁻¹ (u, cleanR) = (0, idxEq.symm (Sum.inl (eqN u), rw₀)) := by
    intro u
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hsw]
  refine ⟨R, iR, jR, cleanR, topC,
    fun Us t y => wd (Us.submatrix eqN.symm eqN.symm) t y.2, hcR,
    ⟨permMat_mem_unitaryGroup _, WCirc.isUnitary_lift _ hcU, permMat_mem_unitaryGroup _⟩,
    by simp [htopC, hcq], fun U Us hUs => ?_⟩
  beta_reduce
  set U' : Matrix V V ℂ := (U : Matrix (Fin N) (Fin N) ℂ).submatrix eqN.symm eqN.symm with hU'
  set Uw : Matrix V V ℂ := Us.submatrix eqN.symm eqN.symm with hUw
  have hU'm : U' ∈ unitaryGroup V ℂ := WCirc.submatrix_equiv_mem_unitaryGroup U.2 eqN.symm
  have hUwe : ‖Uw - U'‖ ≤ τ := by
    have e : Uw - U' = (Us - (U : Matrix (Fin N) (Fin N) ℂ)).submatrix eqN.symm eqN.symm := by
      ext a b; simp [hUw, hU']
    rw [e]
    exact (norm_submatrix_le _ eqN.symm.injective eqN.symm.injective).trans hUs
  have hb := hcb U' hU'm Uw hUwe
  have hev : topC.evalW (fun t y => wd Uw t y.2) =
      permMat swT * (ctrl fun _ : Fin N => c.evalW (wd Uw)) * permMat swT := by
    simp only [htopC, WCirc.evalW, WCirc.evalW_lift]
    rfl
  have hK : (Matrix.of fun u' u => topC.evalW (fun t y => wd Uw t y.2) (u', cleanR) (u, cleanR)) =
      (Matrix.of fun a a' => c.evalW (wd Uw) (idxEq.symm (Sum.inl a, rw₀))
        (idxEq.symm (Sum.inl a', rw₀))).submatrix eqN eqN := by
    ext u' u
    simp only [Matrix.of_apply, Matrix.submatrix_apply]
    rw [hev, mul_permMat_apply, permMat_mul_apply, hinv, hcleanR, hsw, ctrl_apply,
      ite_eq_left rfl]
  rw [hK]
  have hUe : (U : Matrix (Fin N) (Fin N) ℂ) = U'.submatrix eqN eqN := by
    rw [hU']; ext a b; simp
  rw [hUe]
  generalize (Matrix.of fun a a' => c.evalW (wd Uw) (idxEq.symm (Sum.inl a, rw₀))
    (idxEq.symm (Sum.inl a', rw₀))) = X at hb ⊢
  have e : X.submatrix eqN eqN - U'.submatrix eqN eqN = (X - U').submatrix eqN eqN := by
    ext a b; simp
  rw [e]
  exact (norm_submatrix_le _ eqN.injective eqN.injective).trans hb

/-- **The top of the recursion, compiled** (Appendix E and the Model): from the level-`J` circuit
on dimension `N`, one oracle circuit `C` with `26 J + 106` queries and a map `F` from supplied
matrices to Boolean oracles, such that the channel of `C[F U']` is within diamond norm `4α` of `U`
for every unitary `U` and every `U'` with `‖U' - U‖ ≤ τ`. -/
theorem top_of_levelSpec {J L K₁ K₂ N w : ℕ} [NeZero N] {α τ : ℝ}
    (h : LevelSpec J L K₁ K₂ J N α w τ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin N × Wk) (C : OCirc A Unit)
      (F : Matrix (Fin N) (Fin N) ℂ → A → ZMod 2),
      C.IsUnitary ∧ C.queries = 26 * J + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (K₁ + K₂ + Nat.clog 2 (8 * (J + 1) + 1) + (Nat.clog 2 N + w) + 1) ∧
      ∀ U : unitaryGroup (Fin N) ℂ, ∀ U' : Matrix (Fin N) (Fin N) ℂ,
        ‖U' - (U : Matrix (Fin N) (Fin N) ℂ)‖ ≤ τ →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F U')).submatrix eR.symm eR.symm * basisEmb fun u => (u, w₀))
          (U : Matrix (Fin N) (Fin N) ℂ) (4 * α) := by
  obtain ⟨R, iR, jR, r₀, c, GU, hcR, hcU, hcq, hcb⟩ := topW_of_levelSpec h
  have hY : Fintype.card (Fin N × R) ≤ 2 ^ (Nat.clog 2 N + w) := by
    rw [Fintype.card_prod, Fintype.card_fin, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) N) hcR
  refine ⟨CAddr (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N × R),
    (((Fin (K₁ + K₂) → ZMod 2) × (Option (Fin (J + 1) × Fin 8) × R)) × ZMod 2) × Unit,
    inferInstance, inferInstance, inferInstance, inferInstance, (((0, (none, r₀)), 0), ()),
    regSplit _ _ _ _, compile c, fun U' => tagOracle (GU U'), isUnitary_compile hcU, by simp [hcq],
    card_creg_le (card_tags_le J) hY, fun U U' hU' => ?_⟩
  beta_reduce
  obtain ⟨G, hGdef⟩ : ∃ G, G = GU U' := ⟨_, rfl⟩
  have hG := hcb U U' hU'
  rw [← hGdef] at hG ⊢
  have hsub := WCirc.submatrix_equiv_mem_unitaryGroup
    (OCirc.eval_mem_unitaryGroup (tagOracle G) (isUnitary_compile hcU))
    (regSplit (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N) R).symm
  refine channel_error_le_four_mul _ (isometry_mul_basisEmb hsub fun u u' h => by simpa using h)
    ((((0 : Fin (K₁ + K₂) → ZMod 2), ((none : Option (Fin (J + 1) × Fin 8)), r₀)), (0 : ZMod 2)),
      ()) U ?_
  have hK : Channels.workspaceKraus (((compile c).eval (tagOracle G)).submatrix
      (regSplit _ _ _ _).symm (regSplit _ _ _ _).symm * basisEmb fun u : Fin N =>
        (u, ((((0 : Fin (K₁ + K₂) → ZMod 2), ((none : Option (Fin (J + 1) × Fin 8)), r₀)),
          (0 : ZMod 2)), ()))) ((((0 : Fin (K₁ + K₂) → ZMod 2),
            ((none : Option (Fin (J + 1) × Fin 8)), r₀)), (0 : ZMod 2)), ()) =
      Matrix.of fun u' u => c.evalW G (u', r₀) (u, r₀) := by
    ext u' u
    simp only [Channels.workspaceKraus, Matrix.of_apply, Matrix.submatrix_apply,
      mul_basisEmb_apply]
    have e1 : (regSplit (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N) R).symm
        (u', ((((0 : Fin (K₁ + K₂) → ZMod 2), ((none : Option (Fin (J + 1) × Fin 8)), r₀)),
          (0 : ZMod 2)), ())) = cleanPt (u', r₀) := rfl
    have e2 : (regSplit (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N) R).symm
        (u, ((((0 : Fin (K₁ + K₂) → ZMod 2), ((none : Option (Fin (J + 1) × Fin 8)), r₀)),
          (0 : ZMod 2)), ())) = cleanPt (u, r₀) := rfl
    rw [e1, e2, compile_entry]
  rw [hK]
  exact hG

/-- **The clean isometry, compiled** ("attenuate the full circuit by `1/2` with two
Hadamard ancillas and amplify once"): one oracle circuit with `3(26 J + 106)` queries mapping the
data with clean workspace to `(Uψ) ⊗ |w₀⟩` within `2√2 α` in operator norm, for every unitary `U`. -/
theorem topClean_of_levelSpec {J L K₁ K₂ N w : ℕ} [NeZero N] {α τ : ℝ}
    (h : LevelSpec J L K₁ K₂ J N α w τ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin N × Wk) (C : OCirc A Unit)
      (F : Matrix (Fin N) (Fin N) ℂ → A → ZMod 2),
      C.IsUnitary ∧ C.queries = 3 * (26 * J + 106) ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (K₁ + K₂ + Nat.clog 2 (8 * (J + 1) + 1) + (Nat.clog 2 N + w + 2) + 1) ∧
      ∀ U : unitaryGroup (Fin N) ℂ, ∀ U' : Matrix (Fin N) (Fin N) ℂ,
        ‖U' - (U : Matrix (Fin N) (Fin N) ℂ)‖ ≤ τ →
        ‖(C.eval (F U')).submatrix eR.symm eR.symm * basisEmb (fun u => (u, w₀)) -
          basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin N) (Fin N) ℂ)‖ ≤
          2 * Real.sqrt 2 * α := by
  obtain ⟨R, iR, jR, r₀, c, GU, hcR, hcU, hcq, hcb⟩ := topW_of_levelSpec h
  have hY : Fintype.card ((Fin N × R) × (Bool × Bool)) ≤ 2 ^ (Nat.clog 2 N + w + 2) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) N) hcR) (by norm_num)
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
  refine ⟨CAddr (Fin (J + 1) × Fin 8) (K₁ + K₂) ((Fin N × R) × (Bool × Bool)),
    (((Fin (K₁ + K₂) → ZMod 2) × (Option (Fin (J + 1) × Fin 8) × (R × (Bool × Bool)))) × ZMod 2) ×
      Unit,
    inferInstance, inferInstance, inferInstance, inferInstance,
    (((0, (none, (r₀, (false, false)))), 0), ()), regSplit2 _ _ _ _ _, compile cl,
    fun U' => tagOracle (fun t y => GU U' t y.1),
    isUnitary_compile hclU, ?_, card_creg_le (card_tags_le J) hY, fun U U' hU' => ?_⟩
  · simp [hcl, queries_ampC, hu2, hcq]
  beta_reduce
  obtain ⟨G, hGdef⟩ : ∃ G, G = GU U' := ⟨_, rfl⟩
  have hG := hcb U U' hU'
  rw [← hGdef] at hG ⊢
  set G2 : Fin (J + 1) × Fin 8 → (Fin N × R) × (Bool × Bool) → Fin (K₁ + K₂) → ZMod 2 :=
    fun t y => G t y.1 with hG2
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

end Top

section Schedule

theorem scheduleNext_of_le {d : ℕ} (h : 256 ≤ d) : scheduleNext d = d - d / 128 := ite_eq_left h

theorem scheduleNext_le (d : ℕ) : scheduleNext d ≤ d := by
  unfold scheduleNext; split_ifs <;> omega

theorem one_le_scheduleNext {d : ℕ} (hd : 1 ≤ d) : 1 ≤ scheduleNext d := by
  unfold scheduleNext
  split_ifs with h
  · have := Nat.div_le_self d 128
    have : d / 128 < d := Nat.div_lt_self (by omega) (by norm_num)
    omega
  · exact hd

theorem schedule_iter_le (N k : ℕ) : scheduleNext^[k] N ≤ N := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact (scheduleNext_le _).trans ih

theorem one_le_schedule_iter {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : 1 ≤ scheduleNext^[k] N := by
  induction k with
  | zero => simpa using hN
  | succ k ih => rw [Function.iterate_succ_apply']; exact one_le_scheduleNext ih

end Schedule

section Main

/-- `ℓ = 1 + p + ⌈log₂(n + 1)⌉`, the length parameter of the width bound of the equal-register construction. -/
def ellN (n p : ℕ) : ℕ := 1 + p + Nat.clog 2 (n + 1)

theorem one_le_clog_succ {x : ℕ} (hx : 1 ≤ x) : 1 ≤ Nat.clog 2 (x + 1) := by
  by_contra h
  push Not at h
  have h0 : Nat.clog 2 (x + 1) = 0 := by omega
  have := Nat.le_pow_clog (by norm_num : 1 < 2) (x + 1)
  rw [h0, pow_zero] at this
  omega

theorem pow_half_le_inv {c x : ℕ} (h : x ≤ 2 ^ c) (hx : 0 < x) :
    ((1 : ℝ) / 2) ^ c ≤ 1 / x := by
  rw [_root_.one_div_pow, one_div_le_one_div (by positivity) (by exact_mod_cast hx)]
  exact_mod_cast h

theorem eta_lower {p J cJ : ℕ} (hcJ2 : J + 1 ≤ 2 ^ cJ) :
    ((1 : ℝ) / 2) ^ (p + 9 + cJ) ≤ (1 / 2) ^ (p + 1) / (256 * (J + 1)) := by
  have h2 : ((1 : ℝ) / 2) ^ cJ ≤ 1 / ((J : ℝ) + 1) := by
    have := pow_half_le_inv hcJ2 (by omega)
    push_cast at this; exact this
  rw [show p + 9 + cJ = (p + 1) + (8 + cJ) by ring, pow_add _ (p + 1) (8 + cJ), pow_add _ 8 cJ]
  have h8 : ((1 : ℝ) / 2) ^ 8 = 1 / 256 := by norm_num
  rw [h8]
  have hJ0 : (0 : ℝ) < J + 1 := by positivity
  calc ((1 : ℝ) / 2) ^ (p + 1) * (1 / 256 * (1 / 2) ^ cJ)
      ≤ (1 / 2) ^ (p + 1) * (1 / 256 * (1 / ((J : ℝ) + 1))) := by gcongr
    _ = (1 / 2) ^ (p + 1) / (256 * (J + 1)) := by field_simp

theorem delta_lower {η a : ℝ} {cL E : ℕ} (hη : 0 < η) (ha : 0 ≤ a) (hcL : a + 8 ≤ 2 ^ cL)
    (h16 : (16 : ℝ) ≤ 2 ^ cL) (hE : ((1 : ℝ) / 2) ^ E ≤ η) :
    ((1 : ℝ) / 2) ^ (cL + E) ≤ min (η / 16) (8 * η / (a + 1)) := by
  have hc2 : (0 : ℝ) < 2 ^ cL := by positivity
  have hδ' : η / 2 ^ cL ≤ min (η / 16) (8 * η / (a + 1)) := by
    refine le_min ?_ ?_
    · exact div_le_div_of_nonneg_left hη.le (by norm_num) h16
    · rw [div_le_div_iff₀ hc2 (by linarith)]; nlinarith
  calc ((1 : ℝ) / 2) ^ (cL + E) = (1 / 2) ^ E * (1 / 2 ^ cL) := by
        rw [pow_add, _root_.one_div_pow (2 : ℝ) cL, mul_comm]
    _ ≤ η * (1 / 2 ^ cL) := by gcongr
    _ = η / 2 ^ cL := by ring
    _ ≤ _ := hδ'

theorem inv_le_two_pow {δ : ℝ} {D : ℕ} (hδ : 0 < δ) (hD : ((1 : ℝ) / 2) ^ D ≤ δ) :
    1 / δ ≤ (2 : ℝ) ^ D := by
  rw [div_le_iff₀ hδ]
  have h : (2 : ℝ) ^ D * (1 / 2) ^ D = 1 := by rw [← mul_pow]; norm_num
  calc (1 : ℝ) = 2 ^ D * (1 / 2) ^ D := h.symm
    _ ≤ 2 ^ D * δ := by gcongr

theorem ceil_Q_le {δ : ℝ} {K₁ D : ℕ} (hδ : 0 < δ) (hD : ((1 : ℝ) / 2) ^ D ≤ δ) :
    ⌈8 * (2 ^ K₁ : ℝ) / δ ^ 2⌉₊ + 1 + 1 ≤ 2 ^ (K₁ + 2 * D + 4) := by
  have hx : 0 ≤ 8 * (2 ^ K₁ : ℝ) / δ ^ 2 := by positivity
  have h1 : (⌈8 * (2 ^ K₁ : ℝ) / δ ^ 2⌉₊ : ℝ) < 8 * (2 ^ K₁ : ℝ) / δ ^ 2 + 1 :=
    Nat.ceil_lt_add_one hx
  have hinv := inv_le_two_pow hδ hD
  have h3 : 1 / δ ^ 2 ≤ ((2 : ℝ) ^ D) ^ 2 := by
    rw [← _root_.one_div_pow]; exact pow_le_pow_left₀ (by positivity) hinv 2
  have h2 : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ 2 ^ (K₁ + 2 * D + 3) := by
    calc 8 * (2 ^ K₁ : ℝ) / δ ^ 2 = 8 * 2 ^ K₁ * (1 / δ ^ 2) := by ring
      _ ≤ 8 * 2 ^ K₁ * ((2 : ℝ) ^ D) ^ 2 := by gcongr
      _ = 2 ^ (K₁ + 2 * D + 3) := by ring
  have h4 : (8 : ℝ) ≤ 2 ^ (K₁ + 2 * D + 3) := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (K₁ + 2 * D + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h5 : ((⌈8 * (2 ^ K₁ : ℝ) / δ ^ 2⌉₊ + 1 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K₁ + 2 * D + 4) := by
    push_cast
    have : (2 : ℝ) ^ (K₁ + 2 * D + 4) = 2 * 2 ^ (K₁ + 2 * D + 3) := by ring
    rw [this]; linarith
  exact_mod_cast h5

theorem ceil_B_le {δ : ℝ} {D : ℕ} (hδ : 0 < δ) (hD : ((1 : ℝ) / 2) ^ D ≤ δ) :
    ⌈2 * Real.pi / δ⌉₊ + 1 ≤ 2 ^ (D + 4) := by
  have hx : 0 ≤ 2 * Real.pi / δ := by positivity
  have h1 : (⌈2 * Real.pi / δ⌉₊ : ℝ) < 2 * Real.pi / δ + 1 := Nat.ceil_lt_add_one hx
  have hinv := inv_le_two_pow hδ hD
  have hpi := Real.pi_lt_d2
  have hD0 : (0 : ℝ) < 2 ^ D := by positivity
  have h2 : 2 * Real.pi / δ ≤ 7 * (2 : ℝ) ^ D := by
    calc 2 * Real.pi / δ = 2 * Real.pi * (1 / δ) := by ring
      _ ≤ 2 * Real.pi * 2 ^ D := by gcongr
      _ ≤ 7 * 2 ^ D := by nlinarith [Real.pi_pos]
  have h3 : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have h5 : ((⌈2 * Real.pi / δ⌉₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D + 4) := by
    push_cast
    have : (2 : ℝ) ^ (D + 4) = 16 * 2 ^ D := by ring
    rw [this]; linarith
  exact_mod_cast h5

theorem K1_bound {L N n lam : ℕ} (hN : N = 2 ^ n) (hN1 : 1 ≤ N) (hL2 : L + 1 ≤ 2 ^ (lam + 4)) :
    Nat.clog 2 (2 * (L + 1) * N + L) ≤ n + lam + 6 := by
  refine Nat.clog_le_of_le_pow ?_
  have h1 : L ≤ (L + 1) * N := le_trans (Nat.le_succ L) (Nat.le_mul_of_pos_right _ hN1)
  calc 2 * (L + 1) * N + L ≤ 4 * ((L + 1) * N) := by linarith
    _ ≤ 4 * (2 ^ (lam + 4) * 2 ^ n) := by
        rw [hN]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL2)
    _ = 2 ^ (n + lam + 6) := by ring

theorem KM_bound {L N n lam P : ℕ} (hN : N = 2 ^ n) (hN1 : 1 ≤ N) (hL2 : L + 1 ≤ 2 ^ (lam + 4))
    (hPle : P ≤ 2 * (N + L)) : Nat.clog 2 (L * P + 1) ≤ n + 2 * lam + 9 := by
  refine Nat.clog_le_of_le_pow ?_
  have h1 : N + L ≤ (L + 1) * N := by nlinarith
  have h3 : L * P ≤ L * (2 * (N + L)) := Nat.mul_le_mul_left _ hPle
  have h4 : L * (2 * (N + L)) ≤ 2 * (L * ((L + 1) * N)) := by
    rw [show L * (2 * (N + L)) = 2 * (L * (N + L)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
  have h5 : 2 * (L * ((L + 1) * N)) + 1 ≤ 2 * ((L + 1) * (L + 1) * N) := by nlinarith
  calc L * P + 1 ≤ 2 * ((L + 1) * (L + 1) * N) := by omega
    _ ≤ 2 * (2 ^ (lam + 4) * 2 ^ (lam + 4) * 2 ^ n) := by
        rw [hN]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hL2 hL2))
    _ = 2 ^ (n + 2 * lam + 9) := by ring

/-- The input tolerance of the terminal: `2(L+1)² 2^{-(D + 2λ + 13)} ≤ 2^{-D}/16` when
`L + 1 ≤ 2^{λ+4}`. -/
theorem tol_bound {L lam D : ℕ} (hL2 : L + 1 ≤ 2 ^ (lam + 4)) :
    2 * ((L : ℝ) + 1) ^ 2 * (1 / 2) ^ (D + 2 * lam + 13) ≤ (1 / 2) ^ D / 16 := by
  have h1 : ((L : ℝ) + 1) ≤ 2 ^ (lam + 4) := by exact_mod_cast hL2
  have h2 : ((L : ℝ) + 1) ^ 2 ≤ (2 ^ (lam + 4)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (2 : ℝ) * (2 ^ (lam + 4)) ^ 2 = 2 ^ (2 * lam + 9) := by ring
  have h4 : ((2 : ℝ)) ^ (2 * lam + 9) * (1 / 2) ^ (2 * lam + 9) = 1 := by
    rw [← mul_pow]; norm_num
  calc 2 * ((L : ℝ) + 1) ^ 2 * (1 / 2) ^ (D + 2 * lam + 13)
      ≤ 2 * (2 ^ (lam + 4)) ^ 2 * (1 / 2) ^ (D + 2 * lam + 13) := by gcongr
    _ = (2 ^ (2 * lam + 9) * (1 / 2) ^ (2 * lam + 9)) * ((1 / 2) ^ D * (1 / 2) ^ 4) := by
        rw [h3, show D + 2 * lam + 13 = (2 * lam + 9) + (D + 4) by ring, pow_add, pow_add]; ring
    _ = (1 / 2) ^ D / 16 := by rw [h4]; norm_num; ring

/-- Entries supplied to `b = 800(n+p+1)` bits give operator-norm error `2^{-799(n+p+1)}`. -/
theorem entry_tol {n p : ℕ} {X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : ∀ i j, ‖X i j‖ ≤ (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    ‖X‖ ≤ (1 / 2 : ℝ) ^ (799 * (n + p + 1)) := by
  refine (norm_le_card_mul_of_entry_le (by positivity) h).trans ?_
  push_cast
  rw [show 800 * (n + p + 1) = 799 * (n + p + 1) + n + (p + 1) by ring, pow_add, pow_add]
  have h1 : ((2 : ℝ) ^ n) * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  have h2 : ((1 : ℝ) / 2) ^ (p + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : (0 : ℝ) ≤ (1 / 2) ^ (799 * (n + p + 1)) := by positivity
  -- keep the small power opaque, so that `ring` does not expand it
  generalize (1 / 2 : ℝ) ^ (799 * (n + p + 1)) = t at h3 ⊢
  calc (2 : ℝ) ^ n * (t * (1 / 2) ^ n * (1 / 2) ^ (p + 1))
      = t * ((2 ^ n * (1 / 2) ^ n) * (1 / 2) ^ (p + 1)) := by ring
    _ ≤ t * (1 * 1) := by rw [h1]; gcongr
    _ = _ := by ring

theorem acc_arith {a δ η h : ℝ} {J : ℕ} (hη : 0 < η) (hδL : a * δ ≤ 16 * η) (hh : h ≤ η) :
    a * δ + J * (16 * (h + η)) ≤ 32 * ((J : ℝ) + 1) * η := by
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  nlinarith

/-- The width arithmetic, in units of `X = ℓ (n + λ)`. -/
theorem width_arith {n ℓ lam cL J L K₁ K₂ KM D KJ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hlam1 : 1 ≤ lam) (hJ : J ≤ 180 * n)
    (hK₁ : K₁ ≤ n + lam + 6) (hKM : KM ≤ n + 2 * lam + 9) (hL : L ≤ ℓ + 8)
    (hD : D ≤ cL + ℓ + 16) (hK₂ : K₂ ≤ 2 * K₁ + 5 * D + 12) (hKJ : KJ ≤ ℓ + 11) :
    K₁ + K₂ + KJ + (n + (4 * K₁ + 2 * K₂ + 1 + J * (6 * K₁ + 4 * K₂ + 1 + KM * (L + 1)))) + 3 ≤
      (150000 + 3700 * cL) * ((n + 1) * ℓ * (n + lam)) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ℓ * (n + lam) := ⟨_, rfl⟩
  have hXn : n + lam ≤ X := hX ▸ Nat.le_mul_of_pos_left _ hℓ1
  have hXl : ℓ ≤ X := hX ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hX1 : 1 ≤ X := by omega
  have hcLX : cL ≤ cL * X := Nat.le_mul_of_pos_right _ hX1
  have hK₁X : K₁ ≤ 8 * X := by omega
  have hDX : D ≤ cL * X + 17 * X := by omega
  have hK₂X : K₂ ≤ 113 * X + 5 * (cL * X) := by omega
  have hKML : KM * (L + 1) ≤ 120 * X := by
    calc KM * (L + 1) ≤ (12 * (n + lam)) * (10 * ℓ) := Nat.mul_le_mul (by omega) (by omega)
      _ = 120 * X := by rw [hX]; ring
  have hwS : 6 * K₁ + 4 * K₂ + 1 + KM * (L + 1) ≤ 621 * X + 20 * (cL * X) := by omega
  have hJw : J * (6 * K₁ + 4 * K₂ + 1 + KM * (L + 1)) ≤
      180 * n * (621 * X + 20 * (cL * X)) := Nat.mul_le_mul hJ hwS
  have e : (n + 1) * ℓ * (n + lam) = (n + 1) * X := by rw [hX]; ring
  rw [e]
  have hKJX : KJ ≤ 12 * X := by omega
  have hnX : n ≤ X := by omega
  have e2 : (150000 + 3700 * cL) * ((n + 1) * X) =
      150000 * (n * X) + 150000 * X + 3700 * (n * (cL * X)) + 3700 * (cL * X) := by ring
  have e3 : 180 * n * (621 * X + 20 * (cL * X)) = 111780 * (n * X) + 3600 * (n * (cL * X)) := by
    ring
  rw [e2]
  rw [e3] at hJw
  omega

/-- **The parameters, the recursion and the width** (with `256` in place of `128`,
and the dyadic input precision): for every `n` and `p`, along the dimension schedule from
`N = 2^n` with `J ≤ 180 n` stages, the level-`J` circuit of `levelSpec_chain` has error
`α₀ ≤ ε/8` for `ε = 2^{-(p+1)}` and input tolerance `2^{-799(n+p+1)}`, and the word buffer, the
tags, the data and the registers of all levels fit in `464500 (n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)`
bits, `ℓ = 1 + p + ⌈log₂(n+1)⌉`. -/
theorem levelSpec_top (n p : ℕ) : ∃ J L K₁ K₂ w : ℕ, J ≤ 180 * n ∧
    K₁ + K₂ + Nat.clog 2 (8 * (J + 1) + 1) + (n + w) + 3 ≤
      464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) ∧
    LevelSpec J L K₁ K₂ J (2 ^ n) ((1 / 2 : ℝ) ^ (p + 1) / 8) w
      ((1 / 2 : ℝ) ^ (799 * (n + p + 1))) := by
  -- the constant of the terminal amplification: `L_{26} + 8 ≤ 2^85`
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  obtain ⟨cL, hcL⟩ : ∃ cL : ℕ, cL = 85 := ⟨_, rfl⟩
  have hcL2 : ampLip 26 + 8 ≤ (2 : ℝ) ^ cL := hcL ▸ ampLip_26_le
  have hcL16 : (16 : ℝ) ≤ 2 ^ cL := by rw [hcL]; norm_num
  -- the dimension schedule
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ n := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_two_pow
  have : NeZero N := ⟨by omega⟩
  have hex : ∃ k, scheduleNext^[k] N < 256 := ⟨180 * n, hN ▸ schedule_reaches n⟩
  classical
  obtain ⟨J, hJdef⟩ : ∃ J, J = Nat.find hex := ⟨_, rfl⟩
  have hJ180 : J ≤ 180 * n := hJdef ▸ Nat.find_min' hex (hN ▸ schedule_reaches n)
  have hJspec : scheduleNext^[J] N < 256 := hJdef ▸ Nat.find_spec hex
  have hJmin : ∀ m < J, 256 ≤ scheduleNext^[m] N := fun m hm => by
    have := Nat.find_min hex (hJdef ▸ hm); omega
  obtain ⟨cJ, hcJ⟩ : ∃ cJ : ℕ, cJ = Nat.clog 2 (J + 1) := ⟨_, rfl⟩
  have hcJ2 : J + 1 ≤ 2 ^ cJ := hcJ ▸ Nat.le_pow_clog (by norm_num) _
  -- the length parameters `ℓ`, `λ` and `L`
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = ellN n p := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ, lam = Nat.clog 2 (ℓ + 1) := ⟨_, rfl⟩
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ, ellN]; omega
  have hlam1 : 1 ≤ lam := hlam ▸ one_le_clog_succ hℓ1
  have hlam2 : ℓ + 1 ≤ 2 ^ lam := hlam ▸ Nat.le_pow_clog (by norm_num) _
  have hcn : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) _
  have hpl : p + Nat.clog 2 (n + 1) + 1 = ℓ := by rw [hℓ, ellN]; ring
  have hcJb : cJ ≤ 8 + Nat.clog 2 (n + 1) := by
    rw [hcJ]
    refine Nat.clog_le_of_le_pow ?_
    rw [pow_add]
    calc J + 1 ≤ 256 * (n + 1) := by omega
      _ ≤ 2 ^ 8 * 2 ^ Nat.clog 2 (n + 1) := by
          rw [show (2 : ℕ) ^ 8 = 256 by norm_num]; exact Nat.mul_le_mul_left _ hcn
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = (p + 10 + cJ) / 2 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by omega
  have hLb : L ≤ ℓ + 8 := by omega
  have hL2 : L + 1 ≤ 2 ^ (lam + 4) := by
    have e : 2 ^ (lam + 4) = 16 * 2 ^ lam := by ring
    rw [e]; omega
  -- the precision parameters
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 / 2 : ℝ) ^ (p + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := by rw [hε]; exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / (256 * (J + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hη1 : η ≤ 1 := by
    rw [hηdef, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 256 * (J + 1) := by have := (Nat.cast_nonneg J : (0 : ℝ) ≤ J); linarith
    linarith
  have hηb : ((1 : ℝ) / 2) ^ (p + 9 + cJ) ≤ η := by rw [hηdef, hε]; exact eta_lower hcJ2
  obtain ⟨P, hP, hPgt, hPle⟩ := Nat.exists_prime_lt_and_le_two_mul (N + L) (by omega)
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = L * P + 1 := ⟨_, rfl⟩
  have : NeZero M := ⟨by omega⟩
  obtain ⟨KM, hKMdef⟩ : ∃ KM : ℕ, KM = Nat.clog 2 M := ⟨_, rfl⟩
  have hMK : M ≤ 2 ^ KM := hKMdef ▸ Nat.le_pow_clog (by norm_num) _
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, K₁ = Nat.clog 2 (2 * (L + 1) * N + L) := ⟨_, rfl⟩
  have hK₁le : 2 * (L + 1) * N + L ≤ 2 ^ K₁ := hK₁ ▸ Nat.le_pow_clog (by norm_num) _
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (η / 16) (8 * η / (ampLip 26 + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min (by positivity) (by positivity)
  have hδη : δ ≤ η / 16 := hδdef ▸ min_le_left _ _
  have hδL : ampLip 26 * δ ≤ 8 * η := by
    have h1 : δ ≤ 8 * η / (ampLip 26 + 1) := hδdef ▸ min_le_right _ _
    have h2 : ampLip 26 * δ ≤ (ampLip 26 + 1) * δ := by nlinarith
    calc ampLip 26 * δ ≤ (ampLip 26 + 1) * δ := h2
      _ ≤ (ampLip 26 + 1) * (8 * η / (ampLip 26 + 1)) := by gcongr
      _ = 8 * η := by field_simp
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = cL + (p + 9 + cJ) := ⟨_, rfl⟩
  have hδD : ((1 : ℝ) / 2) ^ D ≤ δ := by
    rw [hDdef, hδdef]; exact delta_lower hη hL0 hcL2 hcL16 hηb
  -- the input tolerance of the terminal, `τ₀ = 2^{-(D + 2λ + 13)}`
  obtain ⟨τ₀, hτ₀def⟩ : ∃ τ₀ : ℝ, τ₀ = (1 / 2 : ℝ) ^ (D + 2 * lam + 13) := ⟨_, rfl⟩
  have hτ₀ : 0 ≤ τ₀ := by rw [hτ₀def]; positivity
  have hτ1 : τ₀ ≤ 1 / 16 := by
    rw [hτ₀def]
    calc ((1 : ℝ) / 2) ^ (D + 2 * lam + 13) ≤ (1 / 2) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 16 := by norm_num
  have hτL : 2 * ((L : ℝ) + 1) ^ 2 * τ₀ ≤ δ / 16 := by
    rw [hτ₀def]
    exact (tol_bound hL2).trans (by linarith)
  have hτδ : τ₀ / 2 ≤ δ := by
    have : τ₀ ≤ (1 / 2 : ℝ) ^ D := by
      rw [hτ₀def]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ, Q = ⌈8 * (2 ^ K₁ : ℝ) / δ ^ 2⌉₊ + 1 := ⟨_, rfl⟩
  have : NeZero Q := ⟨by omega⟩
  have hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q := by
    rw [hQdef]; push_cast; linarith [Nat.le_ceil (8 * (2 ^ K₁ : ℝ) / δ ^ 2)]
  have hQb : Q + 1 ≤ 2 ^ (K₁ + 2 * D + 4) := by rw [hQdef]; exact ceil_Q_le hδ hδD
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = ⌈2 * Real.pi / δ⌉₊ + 1 := ⟨_, rfl⟩
  have : NeZero B := ⟨by omega⟩
  have hBB : 2 * Real.pi / δ ≤ B := by
    rw [hBdef]; push_cast; linarith [Nat.le_ceil (2 * Real.pi / δ)]
  have hBb : B ≤ 2 ^ (D + 4) := by rw [hBdef]; exact ceil_B_le hδ hδD
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℕ, K₂ = Nat.clog 2 ((Q + 1) * (Q + 1) * B) := ⟨_, rfl⟩
  have hrec : (Q + 1) * (Q + 1) * B ≤ 2 ^ K₂ := hK₂ ▸ Nat.le_pow_clog (by norm_num) _
  -- the recursion along the schedule
  have hchain := levelSpec_chain (J := J) (L := L) (K₁ := K₁) (K₂ := K₂)
    (D := fun i => scheduleNext^[J - i] N) (Nmax := N)
    (by simpa using one_le_schedule_iter hN1 J) (by simpa using hJspec)
    (fun i hi => by
      have hm := hJmin (J - (i + 1)) (by omega)
      have e : J - i = J - (i + 1) + 1 := by omega
      simp only [e, Function.iterate_succ_apply']
      refine ⟨hm, ?_⟩
      rw [scheduleNext_of_le hm]
      have := Nat.div_le_self (scheduleNext^[J - (i + 1)] N) 128
      omega)
    (fun i _ => schedule_iter_le N _) (P := P) (M := M) (Q := Q) (B := B) (KM := KM) hP
    (by omega) (by omega)
    (by rw [hMdef]; have := Nat.mul_le_mul_left L (Nat.sub_le P 1); omega) hL1
    (by rw [hMdef]; have := hP.two_le; nlinarith) hη hδ hτ₀ hτ1
    (hτL.trans (by linarith)) (by linarith)
    (le_trans (Nat.le_add_right _ _) hK₁le)
    (by have : N ≤ 2 * (L + 1) * N := Nat.le_mul_of_pos_left N (by omega); omega) hrec hMK
    hQ hBB J le_rfl
  simp only [Nat.sub_self, Function.iterate_zero, id_eq] at hchain
  -- the accuracy budget
  have hhalf : ((1 : ℝ) / 2) ^ (2 * L) ≤ η :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans hηb
  have hacc : ampLip 26 * (δ + τ₀ / 2) + J * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)) ≤ ε / 8 := by
    have e : ε / 8 = 32 * ((J : ℝ) + 1) * η := by
      rw [hηdef]; field_simp; ring
    rw [e]
    have hδL' : ampLip 26 * (δ + τ₀ / 2) ≤ 16 * η := by
      have := mul_le_mul_of_nonneg_left hτδ hL0
      nlinarith
    exact acc_arith hη hδL' hhalf
  -- the input tolerance of the top level
  have hlamℓ : lam ≤ ℓ := hlam ▸ Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have hcnn : Nat.clog 2 (n + 1) ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have htol : (1 / 2 : ℝ) ^ (799 * (n + p + 1)) ≤ τ₀ * (1 / 16) ^ J := by
    have e : τ₀ * (1 / 16 : ℝ) ^ J = (1 / 2) ^ (D + 2 * lam + 13 + 4 * J) := by
      rw [hτ₀def, pow_add _ (D + 2 * lam + 13) (4 * J), pow_mul]; norm_num
    rw [e]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  -- the widths
  have hK₁b : K₁ ≤ n + lam + 6 := by rw [hK₁]; exact K1_bound hN hN1 hL2
  have hKMb : KM ≤ n + 2 * lam + 9 := by rw [hKMdef, hMdef]; exact KM_bound hN hN1 hL2 hPle
  have hDb : D ≤ cL + ℓ + 16 := by omega
  have hK₂b : K₂ ≤ 2 * K₁ + 5 * D + 12 := by
    rw [hK₂]
    refine Nat.clog_le_of_le_pow ?_
    calc (Q + 1) * (Q + 1) * B ≤ 2 ^ (K₁ + 2 * D + 4) * 2 ^ (K₁ + 2 * D + 4) * 2 ^ (D + 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul hQb hQb) hBb
      _ = 2 ^ (2 * K₁ + 5 * D + 12) := by ring
  have hKJb : Nat.clog 2 (8 * (J + 1) + 1) ≤ ℓ + 11 := by
    have h1 : Nat.clog 2 (8 * (J + 1) + 1) ≤ cJ + 4 := by
      refine Nat.clog_le_of_le_pow ?_
      have e : 2 ^ (cJ + 4) = 16 * 2 ^ cJ := by ring
      rw [e]; omega
    omega
  refine ⟨J, L, K₁, K₂, 4 * K₁ + 2 * K₂ + 1 + J * (6 * K₁ + 4 * K₂ + 1 + KM * (L + 1)), hJ180,
    ?_, ?_⟩
  · rw [← hℓ, ← hlam, show (464500 : ℕ) = 150000 + 3700 * cL by rw [hcL]]
    exact width_arith hℓ1 hlam1 hJ180 hK₁b hKMb hLb hDb hK₂b hKJb
  · subst hN
    rw [← hε]
    exact hchain.mono hacc htol

/-- **Equal-register synthesis** (queries, width, accuracy and input precision, for the target-independent
circuit `C_{n,p}`). For every `n` and `p` there is one oracle circuit `C` on a finite address set
`A`, whose gates are fixed unitaries and which makes at most `4680 n + 106` Boolean queries
`O_f |a, b⟩ = |a, b ⊕ f(a)⟩`, whose register and addresses fit in
`464500 (n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)` bits (`ℓ = 1 + p + ⌈log₂(n+1)⌉`), together with a splitting of
its register into the `n`-qubit data register and a workspace with a clean state `w₀`, and a map
`F` from supplied matrices to Boolean functions `A → ZMod 2` (the tagged oracle of the words), such
that for **every** unitary `U` on `n` qubits and **every** matrix `U'` whose entries are within
`2^{-800(n+p+1)}` of those of `U` (each entry supplied to `800(n+p+1)` certified bits), the channel
`ρ ↦ Tr_W (C[F U'] (ρ ⊗ |w₀⟩⟨w₀|) C[F U']†)` is within diamond norm `2^{-p}` of `ρ ↦ U ρ U†`, for
every finite reference system.

The circuit `C` is chosen before `U`, and the oracle depends only on the supplied entries `U'`.
The number of queries is exactly `26 J + 106`, where `J ≤ 180 n` is the number of stages of the
dimension schedule. -/
theorem oracle_synthesis (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      Fintype.card A ≤ 2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (∀ i j, ‖U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F U')).submatrix eR.symm eR.symm * basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨J, L, K₁, K₂, w, hJ, hw, h⟩ := levelSpec_top n p
  have hle : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 4 := by
    rw [pow_succ]
    have : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
    nlinarith
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ :=
    top_of_levelSpec (h.mono hle le_rfl)
  rw [Nat.clog_pow 2 n (by norm_num)] at hCw
  have hreg : Fintype.card ((A × ZMod 2) × Unit) ≤
      2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) :=
    hCw.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, by omega, hreg, ?_, fun U U' hU' => ?_⟩
  · refine le_trans ?_ hreg
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_unit]
    omega
  have hf := hC U U' (entry_tol fun i j => by rw [Matrix.sub_apply]; exact hU' i j)
  have e : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e] at hf
  exact hf

/-- **Equal-register synthesis with exact entries**: the same circuit, and for every unitary `U` the oracle
`f_U = F U` of the exact entries. -/
theorem oracle_synthesis_exact (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      Fintype.card A ≤ 2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∃ f : A → ZMod 2,
        Channels.HasDiscardedWorkspaceError
          ((C.eval f).submatrix eR.symm eR.symm * basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hCA, hC⟩ := oracle_synthesis n p
  exact ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, hCU, hCq, hCw, hCA, fun U =>
    ⟨F U, hC U U fun i j => by rw [sub_self, norm_zero]; positivity⟩⟩

/-- **Equal-register synthesis, in diamond norm**: the same circuit, with
`‖Tr_W (C[F U'] · C[F U']†) - U · U†‖_⋄ ≤ 2^{-p}` for the diamond norm `Channels.diamondNorm`
(the supremum over all finite reference systems of the induced trace norms), for every unitary `U`
and every `U'` with entries within `2^{-800(n+p+1)}` of those of `U`. -/
theorem oracle_synthesis_diamond (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (∀ i j, ‖U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        Channels.diamondNorm (Channels.discardChannel
            ((C.eval (F U')).submatrix eR.symm eR.symm * basisEmb fun u => (u, w₀)) -
          Channels.conjMap (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, -, hC⟩ := oracle_synthesis n p
  exact ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, fun U U' hU' =>
    Channels.diamondNorm_le_ofReal (by positivity) (hC U U' hU')⟩

/-- **Equal-register synthesis, the clean isometry and the joint channel**: for every `n`
and `p` there is one oracle circuit `C` with at most `3(4680 n + 106)` queries and register in
`464500 (n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)` bits and a map `F` from supplied matrices to oracles such
that for every unitary `U` and every `U'` with entries within `2^{-800(n+p+1)}` of those of `U`,
the isometry `ψ ↦ C[F U'] (ψ ⊗ |w₀⟩)` is within `2^{-p}` of `ψ ↦ (Uψ) ⊗ |w₀⟩` in operator norm,
and its channel on data and workspace together is within diamond norm `2^{-p}` of
`ρ ↦ (U ⊗ |w₀⟩) ρ (U ⊗ |w₀⟩)†`. -/
theorem oracle_synthesis_clean (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (∀ i j, ‖U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        ‖(C.eval (F U')).submatrix eR.symm eR.symm * basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (F U')).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨J, L, K₁, K₂, w, hJ, hw, h⟩ := levelSpec_top n p
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ := topClean_of_levelSpec h
  rw [Nat.clog_pow 2 n (by norm_num)] at hCw
  refine ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, by omega,
    hCw.trans (Nat.pow_le_pow_right (by norm_num) (by omega)), fun U U' hU' => ?_⟩
  have hf := hC U U' (entry_tol fun i j => by rw [Matrix.sub_apply]; exact hU' i j)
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
  · have hV1 : ‖(C.eval (F U')).submatrix eR.symm eR.symm * basisEmb (fun u => (u, w₀))‖ ≤ 1 :=
      norm_le_one_of_isometry (isometry_mul_basisEmb (WCirc.submatrix_equiv_mem_unitaryGroup
        (OCirc.eval_mem_unitaryGroup (F U') hCU) eR.symm) hinj)
    have hV2 : ‖basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ 1 :=
      norm_mul_le_of_norm_le_one (norm_le_one_of_isometry (basisEmb_isometry hinj))
        (norm_le_one_of_mem_unitaryGroup U.2)
    exact global_cleaning_channel hV1 hV2 hp0 hf hα

end Main

end LinearQuerySynthesis
