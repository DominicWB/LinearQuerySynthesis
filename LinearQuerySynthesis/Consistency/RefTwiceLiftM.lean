/-
`Elem.Impl.sub` and `Elem.WImpl.liftPart` lift an elementary circuit on the wires `ι: WZ ↪ W` of a
part. The ideal preparation of the phase reference is not an elementary circuit, so the hybrid
argument needs the same statements for matrices:

* `liftM ι M`: the matrix `M` on the wires `ι`, the identity on the other wires; `liftM_mul`,
  `liftM_conjTranspose`, `liftM_mem_unitaryGroup`, `liftM_eval` (a relabelled circuit),
  `liftM_apply`, `liftM_trans`, `liftM_localOn`.
* `Impl.subM`: `Elem.Impl.sub` for matrices.
* `VImpl.liftPart`: `Elem.WImpl.liftPart` for implementations on the ideal reference.
* `opOff_liftQ`: operations lifted from the register and a smaller pool are off the reference.
-/
import LinearQuerySynthesis.Consistency.ReferenceTwice
import LinearQuerySynthesis.Refined.StgW5

/-! # Appendix H.2: matrices on a part of the wires, for the hybrid argument -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RefTwice

open Matrix SLC Elem

/-! ### Matrices on a part of the wires -/

section LiftM

variable {W WZ : Type*} [DecidableEq W] [Fintype W] [DecidableEq WZ] [Fintype WZ]

open Classical in
/-- The basis states of the wires as those of the part `ι` and of the other wires. -/
noncomputable def splitSt (ι : WZ ↪ W) : St W ≃ St WZ × St (Comp ι) :=
  (stMap (compEquiv ι)).trans (sumSt WZ (Comp ι))

open Classical in
/-- **A matrix on the wires of a part**: `M` on the wires `ι`, the identity on the others. -/
noncomputable def liftM (ι : WZ ↪ W) (M : Matrix (St WZ) (St WZ) ℂ) : Matrix (St W) (St W) ℂ :=
  (M ⊗ₖ (1 : Matrix (St (Comp ι)) (St (Comp ι)) ℂ)).submatrix (splitSt ι) (splitSt ι)

theorem liftM_mul (ι : WZ ↪ W) (M N : Matrix (St WZ) (St WZ) ℂ) :
    liftM ι (M * N) = liftM ι M * liftM ι N := by
  classical
  rw [liftM, liftM, liftM, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem liftM_one (ι : WZ ↪ W) : liftM ι (1 : Matrix (St WZ) (St WZ) ℂ) = 1 := by
  classical
  rw [liftM, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem liftM_conjTranspose (ι : WZ ↪ W) (M : Matrix (St WZ) (St WZ) ℂ) :
    liftM ι Mᴴ = (liftM ι M)ᴴ := by
  classical
  rw [liftM, liftM, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

theorem liftM_mem_unitaryGroup (ι : WZ ↪ W) {M : Matrix (St WZ) (St WZ) ℂ}
    (hM : M ∈ unitaryGroup (St WZ) ℂ) : liftM ι M ∈ unitaryGroup (St W) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← liftM_conjTranspose, ← liftM_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hM, liftM_one]

/-- **A relabelled circuit is the lift of its matrix.** -/
theorem liftM_eval (ι : WZ ↪ W) (c : ECirc WZ) : (c.map ι).eval = liftM ι c.eval := by
  classical
  have e : c.map ι = (c.map (Sum.inl : WZ → WZ ⊕ Comp ι)).map (compEquiv ι) := by
    rw [ECirc.map_map]
    rfl
  rw [e, ECirc.eval_map_equiv, ECirc.eval_map_inl, liftM, Matrix.submatrix_submatrix]
  rfl

/-- The entries of a lifted matrix. -/
theorem liftM_apply (ι : WZ ↪ W) (M : Matrix (St WZ) (St WZ) ℂ) (x y : St W) :
    liftM ι M x y = if ∀ w, w ∉ Set.range ι → x w = y w then M (x ∘ ι) (y ∘ ι) else 0 := by
  classical
  have h1 : ∀ z : St W, (splitSt ι z).1 = z ∘ ι := fun z => rfl
  have h2 : ∀ z : St W, (splitSt ι z).2 = fun w : Comp ι => z w.1 := fun z => rfl
  rw [liftM, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, h1, h1, h2, h2]
  by_cases h : ∀ w, w ∉ Set.range ι → x w = y w
  · rw [ite_eq_left h, ite_eq_left (funext fun w : Comp ι => h w.1 w.2), mul_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h fun w hw => congrFun h' ⟨w, hw⟩), mul_zero]

/-- **Lifting twice is lifting along the composite.** -/
theorem liftM_trans {WY : Type*} [DecidableEq WY] [Fintype WY] (ι₁ : WY ↪ WZ) (ι₂ : WZ ↪ W)
    (M : Matrix (St WY) (St WY) ℂ) : liftM ι₂ (liftM ι₁ M) = liftM (ι₁.trans ι₂) M := by
  ext x y
  rw [liftM_apply, liftM_apply, liftM_apply]
  by_cases h : ∀ w, w ∉ Set.range (ι₁.trans ι₂) → x w = y w
  · have h2 : ∀ w, w ∉ Set.range ι₂ → x w = y w := fun w hw =>
      h w (fun ⟨v, hv⟩ => hw ⟨ι₁ v, hv⟩)
    have h1 : ∀ v, v ∉ Set.range ι₁ → (x ∘ ι₂) v = (y ∘ ι₂) v := fun v hv =>
      h (ι₂ v) (fun ⟨u, hu⟩ => hv ⟨u, ι₂.injective hu⟩)
    rw [ite_eq_left h, ite_eq_left h2, ite_eq_left h1]
    rfl
  · rw [ite_eq_right h]
    by_cases h2 : ∀ w, w ∉ Set.range ι₂ → x w = y w
    · rw [ite_eq_left h2, ite_eq_right]
      intro h1
      refine h fun w hw => ?_
      by_cases hw2 : w ∈ Set.range ι₂
      · obtain ⟨v, rfl⟩ := hw2
        exact h1 v (fun ⟨u, hu⟩ => hw ⟨u, by rw [← hu]; rfl⟩)
      · exact h2 w hw2
    · rw [ite_eq_right h2]

/-- **A lifted matrix acts on the wires of the part.** -/
theorem liftM_localOn (ι : WZ ↪ W) (M : Matrix (St WZ) (St WZ) ℂ) :
    RefC.LocalOn (fun w => w ∈ Set.range ι) (liftM ι M) := by
  refine ⟨fun x y ⟨w, hw, hne⟩ => ?_, fun x y x' y' h1 h2 h3 h4 => ?_⟩
  · rw [liftM_apply, ite_eq_right (fun h => hne (h w hw))]
  · rw [liftM_apply, liftM_apply, ite_eq_left h3, ite_eq_left h4]
    have e1 : x ∘ ι = x' ∘ ι := funext fun v => h1 (ι v) ⟨v, rfl⟩
    have e2 : y ∘ ι = y' ∘ ι := funext fun v => h2 (ι v) ⟨v, rfl⟩
    rw [e1, e2]

variable {Y Z S : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype S]
  [DecidableEq S]

/-- **A matrix on the wires of a part implements the gate on the part** (`Elem.Impl.sub` for a
matrix in place of an elementary circuit). -/
theorem Impl.subM (e : Y ≃ Z × S) (ι : WZ ↪ W) {EZ : Enc Z WZ} {E : Enc Y W} (z₀ : Z) (s₀ : S)
    (h1 : ∀ y w, E.enc y (ι w) = EZ.enc (e y).1 w)
    (h2 : ∀ y y', (e y).2 = (e y').2 → ∀ w, w ∉ Set.range ι → E.enc y w = E.enc y' w)
    {M : Matrix (St WZ) (St WZ) ℂ} {G : Matrix Z Z ℂ} {ε : ℝ} (h : Impl EZ M G ε) :
    Impl E (liftM ι M) ((G ⊗ₖ (1 : Matrix S S ℂ)).submatrix e e) ε := by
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
  have h1' := Impl.prod_left e ES h
  refine Impl.congr_enc (fun y => (hE y).symm) ?_
  unfold Impl at h1' ⊢
  have hl : liftM ι M = ((M ⊗ₖ (1 : Matrix (St (Comp ι)) (St (Comp ι)) ℂ)).submatrix
      (sumSt WZ (Comp ι)) (sumSt WZ (Comp ι))).submatrix (stMap (compEquiv ι))
        (stMap (compEquiv ι)) := by
    rw [liftM, Matrix.submatrix_submatrix]
    rfl
  rw [hl, Enc.relabel_emb, Matrix.submatrix_mul_equiv,
    ← Matrix.submatrix_id_id ((G ⊗ₖ (1 : Matrix S S ℂ)).submatrix e e),
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, ← submatrix_sub']
  exact (norm_submatrix_le _ (stMap (compEquiv ι)).injective (fun _ _ h => h)).trans h1'

end LiftM

/-! ### Lifting an implementation on the ideal reference to a part -/

section LiftPart

variable {T : Type*} {K : ℕ} {Y S' Y' : Type*} [Fintype Y] [DecidableEq Y] [Fintype S']
  [DecidableEq S'] [Fintype Y'] [DecidableEq Y'] {W WZ : Type*} [DecidableEq W] [Fintype W]
  [DecidableEq WZ] [Fintype WZ]

/-- **An implementation on the ideal reference, on a part, implements the lifted circuit** with
the lifted ideal preparation (`Elem.WImpl.liftPart` for `VImpl`). -/
theorem VImpl.liftPart (e : Y ≃ S' × Y') (ι : WZ ↪ W) {EZ : Enc Y' WZ} {E : Enc Y W} (z₀ : Y')
    (s₀ : S') (h1 : ∀ y w, E.enc y (ι w) = EZ.enc (e y).2 w)
    (h2 : ∀ y y', (e y).1 = (e y').1 → ∀ w, w ∉ Set.range ι → E.enc y w = E.enc y' w)
    {SZ : WZ → Prop} {SW : W → Prop} (hS : ∀ w, SW (ι w) → SZ w)
    {VZ : Matrix (St WZ) (St WZ) ℂ} {eZ : List (EOp T K WZ)} {c : WCirc T K Y'} {ε : ℝ}
    (h : VImpl SZ VZ EZ eZ c ε) :
    VImpl SW (liftM ι VZ) E (eZ.map (EOp.map ι)) (WCirc.lift e c) ε := by
  induction h with
  | @gate c G ε h =>
    rw [← EOps.ofCirc_map]
    show VImpl SW (liftM ι VZ) E _ (.gate ((ctrl fun _ : S' => G).submatrix e e)) ε
    refine VImpl.gate ?_
    rw [ctrl_const_submatrix, ← liftM_conjTranspose, liftM_eval, ← liftM_mul, ← liftM_mul]
    exact Impl.subM (e.trans (Equiv.prodComm S' Y')) ι z₀ s₀ (fun y w => h1 y w)
      (fun y y' hyy w hw => h2 y y' hyy w hw) h
  | look h hS' => exact VImpl.look (LensEnc.liftPart e ι h1 h2 h) (fun k hk => hS' k (hS _ hk))
  | seq h₁ h₂ ih₁ ih₂ =>
    rw [List.map_append]
    exact VImpl.seq ih₁ ih₂

end LiftPart

/-! ### Operations off the reference -/

section Off

variable {W P Q : Type*} [Fintype W] [DecidableEq W] [Fintype P] [DecidableEq P] [Fintype Q]
  [DecidableEq Q]

/-- The wires of the last summand: the reference and its workspace. -/
def qaS (W P Q : Type*) : W ⊕ (P ⊕ Q) → Prop := fun w => ∃ q, w = .inr (.inr q)

/-- **Operations lifted from the register and a smaller pool are off the last summand.** -/
theorem opOff_liftQ {T : Type*} {K : ℕ} (l : List (EOp T K (W ⊕ P))) :
    ∀ o ∈ RS.liftQ (Q := Q) l, OpOff (qaS W P Q) o := by
  intro o ho
  obtain ⟨o', -, rfl⟩ := List.mem_map.1 ho
  have hv : ∀ v : W ⊕ P, ¬ qaS W P Q (RS.poolInl v) := by
    rintro v ⟨q, hq⟩
    rcases v with v | v
    · change (Sum.inl v : W ⊕ (P ⊕ Q)) = _ at hq
      exact Sum.inl_ne_inr hq
    · change (Sum.inr (Sum.inl v) : W ⊕ (P ⊕ Q)) = _ at hq
      simp at hq
  cases o' with
  | g e =>
    intro w hw hP
    obtain ⟨v, -, rfl⟩ := (RefC.EG.wires_map RS.poolInl e w).1 hw
    exact hv v hP
  | look t tgt =>
    intro k hP
    exact hv (tgt k) hP

end Off

end RefTwice

end Refined

end LinearQuerySynthesis
