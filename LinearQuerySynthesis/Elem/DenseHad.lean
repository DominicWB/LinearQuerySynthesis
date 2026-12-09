/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.DensePhase
import LinearQuerySynthesis.Elem.WireGates

/-!
# One-qubit gates on the offset and the flag of Corollary D.2, the Hadamards, the lookups

* `offE`, `offW`, **`offC_impl`**: one-qubit words on the `q` offset wires implement the product
  of their matrices on the bits of the offset, the rest of the register untouched;
  `ctrl_off_kron`: an uncontrolled gate on the offset in this form.
* `bz`, `flagE`, `flagW`, **`flagC_impl`**, `ctrl_flag_kron`: the same for the flag.
* **`hadG_impl`**: the first gate of `prepG`, `q` Hadamards on the offset, exactly.
* `tgtL`, `tgtP`, **`lensL_enc`**, **`lensP_enc`**: the targets of the two lookups are stored
  literally on the label, padding and record wires.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix

variable (D e : ℕ) [NeZero D]

open _root_.LinearQuerySynthesis.Dense

/-- The control part of the register of Corollary D.2. -/
abbrev DCtl := PCtl (Fin D) (K₁ D) (K₂ D e + Kx D e)

/-! ### The offset -/

section Off

/-- The register as the bits of the offset and the rest. -/
def offE : RegG D e ≃ (Fin (q D e) → ZMod 2) × (DCtl D e × Bool) where
  toFun y := ((wordEquiv (q D e)).symm y.2.1, (y.1, y.2.2))
  invFun z := (z.2.1, (wordEquiv (q D e) z.1, z.2.2))
  left_inv y := by simp
  right_inv z := by simp

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The offset wires. -/
def offW : Fin (q D e) ↪ DgW D e ⊕ P :=
  ⟨fun j => Sum.inl (Sum.inr (Sum.inl j)), fun a b h => by simpa using h⟩

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem offW_apply (j : Fin (q D e)) : offW D e (P := P) j = Sum.inl (Sum.inr (Sum.inl j)) := rfl

variable {D e}

omit [DecidableEq P] in
theorem dg_flagE (y : RegG D e) (j : Fin 1) :
    (dgEnc D e P).enc y (Sum.inl (Sum.inr (Sum.inr j))) = boolLeaf.E.enc y.2.2 j := rfl

omit [DecidableEq P] in
/-- The wires other than the offset depend only on the control part and the flag. -/
theorem dg_off_rest {y y' : RegG D e} (h1 : y.1 = y'.1) (h2 : y.2.2 = y'.2.2)
    (w : DgW D e ⊕ P) (hw : ∀ j, w ≠ Sum.inl (Sum.inr (Sum.inl j))) :
    (dgEnc D e P).enc y w = (dgEnc D e P).enc y' w := by
  rcases w with (((j | j | j | j) | (j | j)) | p)
  · rw [dg_tgt, dg_tgt, h1]
  · rw [dg_lab, dg_lab, h1]
  · rw [dg_rec, dg_rec, h1]
  · rw [dg_pad, dg_pad, h1]
  · exact absurd rfl (hw j)
  · rw [dg_flagE, dg_flagE, h2]
  · rw [dg_pool, dg_pool]

variable (D e) in
/-- A point of the rest. -/
def offS₀ : DCtl D e × Bool := ((0, (0, (0, 0))), false)

/-- **One-qubit words on the offset wires** implement the product of their matrices on the bits
of the offset, exactly. -/
theorem offC_impl (ws : Fin (q D e) → List OG) :
    Impl (dgEnc D e P) ((onWs ws).map (offW D e)).eval
      ((tpow (fun j => owEval (ws j)) ⊗ₖ (1 : Matrix (DCtl D e × Bool) (DCtl D e × Bool) ℂ)).submatrix
        (offE D e) (offE D e)) 0 := by
  refine Impl.sub (offE D e) (offW D e) (EZ := idEnc (Fin (q D e))) 0 (offS₀ D e)
    (fun y j => ?_) (fun y y' h w hw => ?_) (Impl.idEnc_of_eq (eval_onWs ws))
  · rw [offW_apply, dg_off]
    show natBits (q D e) y.2.1.val j = (wordEquiv (q D e)).symm y.2.1 j
    rw [natBits, Fin.ofNat_val_eq_self]
  · have h' := Prod.ext_iff.1 h
    refine dg_off_rest h'.1 h'.2 w fun j e => hw ⟨j, e.symm⟩

omit [NeZero D] in
/-- **An uncontrolled gate on the offset**, in the bits. -/
theorem ctrl_off_kron (F : Matrix (Fin (Qn D e)) (Fin (Qn D e)) ℂ) :
    ctrl (fun _ : DCtl D e => F ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      ((F.submatrix (wordEquiv (q D e)) (wordEquiv (q D e))) ⊗ₖ
        (1 : Matrix (DCtl D e × Bool) (DCtl D e × Bool) ℂ)).submatrix (offE D e) (offE D e) := by
  ext ⟨c, v, f⟩ ⟨c', v', f'⟩
  simp only [ctrl_apply, kroneckerMap_apply, one_apply, submatrix_apply, offE, Equiv.coe_fn_mk,
    Equiv.apply_symm_apply, Prod.mk.injEq]
  by_cases h1 : c = c' <;> by_cases h2 : f = f' <;> simp [h1, h2]

/-- **The `q` Hadamards on the offset of `prepG`, exactly.** -/
theorem hadG_impl :
    Impl (dgEnc D e P) ((onWs (fun _ : Fin (q D e) => [OG.H])).map (offW D e)).eval
      (ctrl fun _ : DCtl D e => hadAt (q D e) (q D e) ⊗ₖ (1 : Matrix Bool Bool ℂ)) 0 := by
  rw [ctrl_off_kron, hadAt_tpow]
  have : (fun j : Fin (q D e) => if (j : ℕ) < q D e then matH else 1) =
      fun _ => owEval [OG.H] := funext fun j => by
    rw [ite_eq_left j.2]; simp [owEval, OG.mat]
  rw [this]
  exact offC_impl _

end Off

/-! ### The flag -/

section Flag

/-- The flag as a bit. -/
def bz : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := z = 1
  left_inv b := by cases b <;> decide
  right_inv z := by rcases zmod_two_cases z with h | h <;> subst h <;> decide

/-- The register as the flag and the rest. -/
def flagE : RegG D e ≃ (Fin 1 → ZMod 2) × (DCtl D e × Fin (Qn D e)) where
  toFun y := (fun _ => bz y.2.2, (y.1, y.2.1))
  invFun z := (z.2.1, (z.2.2, bz.symm (z.1 0)))
  left_inv y := by simp
  right_inv z := by
    obtain ⟨u, c, v⟩ := z
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq, and_true]
    funext j
    rw [Fin.fin_one_eq_zero j]

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The flag wire. -/
def flagW : Fin 1 ↪ DgW D e ⊕ P :=
  ⟨fun j => Sum.inl (Sum.inr (Sum.inr j)), fun a b h => by simpa using h⟩

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem flagW_apply (j : Fin 1) : flagW D e (P := P) j = Sum.inl (Sum.inr (Sum.inr j)) := rfl

variable {D e}

omit [DecidableEq P] in
theorem dg_flag_bz (y : RegG D e) (j : Fin 1) :
    (dgEnc D e P).enc y (Sum.inl (Sum.inr (Sum.inr j))) = bz y.2.2 := by
  rw [Fin.fin_one_eq_zero j]
  apply ZMod.val_injective
  rw [dg_flag]
  cases y.2.2 <;> rfl

omit [DecidableEq P] in
/-- The wires other than the flag depend only on the control part and the offset. -/
theorem dg_flag_rest {y y' : RegG D e} (h1 : y.1 = y'.1) (h2 : y.2.1 = y'.2.1)
    (w : DgW D e ⊕ P) (hw : ∀ j, w ≠ Sum.inl (Sum.inr (Sum.inr j))) :
    (dgEnc D e P).enc y w = (dgEnc D e P).enc y' w := by
  rcases w with (((j | j | j | j) | (j | j)) | p)
  · rw [dg_tgt, dg_tgt, h1]
  · rw [dg_lab, dg_lab, h1]
  · rw [dg_rec, dg_rec, h1]
  · rw [dg_pad, dg_pad, h1]
  · rw [dg_off, dg_off, h2]
  · exact absurd rfl (hw j)
  · rw [dg_pool, dg_pool]

variable (D e) in
/-- A point of the rest. -/
def flagS₀ : DCtl D e × Fin (Qn D e) := ((0, (0, (0, 0))), 0)

/-- **A one-qubit word on the flag wire** implements its matrix on the flag, exactly. -/
theorem flagC_impl (w : List OG) :
    Impl (dgEnc D e P) ((onWs (fun _ : Fin 1 => w)).map (flagW D e)).eval
      ((tpow (fun _ : Fin 1 => owEval w) ⊗ₖ
        (1 : Matrix (DCtl D e × Fin (Qn D e)) (DCtl D e × Fin (Qn D e)) ℂ)).submatrix
        (flagE D e) (flagE D e)) 0 := by
  refine Impl.sub (flagE D e) (flagW D e) (EZ := idEnc (Fin 1)) 0 (flagS₀ D e)
    (fun y j => ?_) (fun y y' h w hw => ?_) (Impl.idEnc_of_eq (eval_onWs _))
  · rw [flagW_apply, dg_flag_bz]; rfl
  · have h' := Prod.ext_iff.1 h
    refine dg_flag_rest h'.1 h'.2 w fun j e => hw ⟨j, e.symm⟩

omit [NeZero D] in
/-- **An uncontrolled gate on the flag**, in the bit. -/
theorem ctrl_flag_kron (g : Matrix (ZMod 2) (ZMod 2) ℂ) :
    ctrl (fun _ : DCtl D e => (1 : Matrix (Fin (Qn D e)) (Fin (Qn D e)) ℂ) ⊗ₖ g.submatrix bz bz) =
      ((tpow fun _ : Fin 1 => g) ⊗ₖ
        (1 : Matrix (DCtl D e × Fin (Qn D e)) (DCtl D e × Fin (Qn D e)) ℂ)).submatrix
        (flagE D e) (flagE D e) := by
  ext ⟨c, v, f⟩ ⟨c', v', f'⟩
  simp only [ctrl_apply, kroneckerMap_apply, one_apply, submatrix_apply, flagE, Equiv.coe_fn_mk,
    Prod.mk.injEq, tpow_apply, Fin.prod_univ_one]
  by_cases h1 : c = c' <;> by_cases h2 : v = v' <;> simp [h1, h2]

end Flag

/-! ### The lookups -/

section Looks

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The target wires of the first lookup: the label word, then the record word. -/
def tgtLF (i : Fin (K₁ D + (K₂ D e + Kx D e))) : DgW D e ⊕ P :=
  if h : (i : ℕ) < K₁ D then Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨i, h⟩)))
  else Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨i - K₁ D, by omega⟩))))

/-- The target wires of the second lookup: the padding word, then the record word. -/
def tgtPF (i : Fin (K₁ D + (K₂ D e + Kx D e))) : DgW D e ⊕ P :=
  if h : (i : ℕ) < K₁ D then Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨i, h⟩))))
  else Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨i - K₁ D, by omega⟩))))

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem tgtLF_inj : Function.Injective (tgtLF D e (P := P)) := by
  intro i i' h
  have := i.2; have := i'.2
  unfold tgtLF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem tgtPF_inj : Function.Injective (tgtPF D e (P := P)) := by
  intro i i' h
  have := i.2; have := i'.2
  unfold tgtPF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- The target of the first lookup. -/
def tgtL : Fin (K₁ D + (K₂ D e + Kx D e)) ↪ DgW D e ⊕ P := ⟨tgtLF D e, tgtLF_inj D e⟩

/-- The target of the second lookup. -/
def tgtP : Fin (K₁ D + (K₂ D e + Kx D e)) ↪ DgW D e ⊕ P := ⟨tgtPF D e, tgtPF_inj D e⟩

variable {D e}

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem tgtL_castAdd (j : Fin (K₁ D)) :
    tgtL D e (P := P) (Fin.castAdd _ j) = Sum.inl (Sum.inl (Sum.inr (Sum.inl j))) := by
  show tgtLF D e _ = _
  rw [tgtLF, dite_eq_left (by simp)]; rfl

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem tgtL_natAdd (j : Fin (K₂ D e + Kx D e)) :
    tgtL D e (P := P) (Fin.natAdd _ j) = Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))) := by
  show tgtLF D e _ = _
  rw [tgtLF, dite_eq_right (by simp)]; congr 5; ext; simp

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem tgtP_castAdd (j : Fin (K₁ D)) :
    tgtP D e (P := P) (Fin.castAdd _ j) = Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr j)))) := by
  show tgtPF D e _ = _
  rw [tgtPF, dite_eq_left (by simp)]; rfl

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem tgtP_natAdd (j : Fin (K₂ D e + Kx D e)) :
    tgtP D e (P := P) (Fin.natAdd _ j) = Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))) := by
  show tgtPF D e _ = _
  rw [tgtPF, dite_eq_right (by simp)]; congr 5; ext; simp

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem fin_add_cases {a b : ℕ} (i : Fin (a + b)) :
    (∃ j : Fin a, i = Fin.castAdd b j) ∨ ∃ j : Fin b, i = Fin.natAdd a j := by
  by_cases h : (i : ℕ) < a
  · exact Or.inl ⟨⟨i, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i - a, by omega⟩, Fin.ext (by simp; omega)⟩

/-- **The first lookup's target is stored literally** on the label and record wires. -/
theorem lensL_enc :
    LensEnc (dgEnc D e P)
      (lensLRg (Tg := Fin D) (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e)) (tgtL D e) where
  get_enc y := by
    funext i
    rw [wireLens_get]
    rcases fin_add_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [tgtL_castAdd, dg_lab]
      show _ = Fin.append y.1.2.1 y.1.2.2.1 (Fin.castAdd _ j)
      rw [Fin.append_left]
    · rw [tgtL_natAdd, dg_rec]
      show _ = Fin.append y.1.2.1 y.1.2.2.1 (Fin.natAdd _ j)
      rw [Fin.append_right]
  enc_set y v := by
    funext w
    by_cases hw : ∃ i, tgtL D e (P := P) i = w
    · obtain ⟨i, rfl⟩ := hw
      rw [wireLens_set_tgt]
      rcases fin_add_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [tgtL_castAdd, dg_lab]; rfl
      · rw [tgtL_natAdd, dg_rec]; rfl
    · simp only [not_exists] at hw
      rw [wireLens_set_of_not hw]
      rcases w with (((j | j | j | j) | (j | j)) | p)
      · rw [dg_tgt, dg_tgt]; rfl
      · exact absurd (tgtL_castAdd j) (hw _)
      · exact absurd (tgtL_natAdd j) (hw _)
      · rw [dg_pad, dg_pad]; rfl
      · rw [dg_off, dg_off]; rfl
      · rw [dg_flagE, dg_flagE]; rfl
      · rw [dg_pool, dg_pool]

/-- **The second lookup's target is stored literally** on the padding and record wires. -/
theorem lensP_enc :
    LensEnc (dgEnc D e P)
      (lensPRg (Tg := Fin D) (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e)) (tgtP D e) where
  get_enc y := by
    funext i
    rw [wireLens_get]
    rcases fin_add_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [tgtP_castAdd, dg_pad]
      show _ = Fin.append y.1.2.2.2 y.1.2.2.1 (Fin.castAdd _ j)
      rw [Fin.append_left]
    · rw [tgtP_natAdd, dg_rec]
      show _ = Fin.append y.1.2.2.2 y.1.2.2.1 (Fin.natAdd _ j)
      rw [Fin.append_right]
  enc_set y v := by
    funext w
    by_cases hw : ∃ i, tgtP D e (P := P) i = w
    · obtain ⟨i, rfl⟩ := hw
      rw [wireLens_set_tgt]
      rcases fin_add_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [tgtP_castAdd, dg_pad]; rfl
      · rw [tgtP_natAdd, dg_rec]; rfl
    · simp only [not_exists] at hw
      rw [wireLens_set_of_not hw]
      rcases w with (((j | j | j | j) | (j | j)) | p)
      · rw [dg_tgt, dg_tgt]; rfl
      · rw [dg_lab, dg_lab]; rfl
      · exact absurd (tgtP_natAdd j) (hw _)
      · exact absurd (tgtP_castAdd j) (hw _)
      · rw [dg_off, dg_off]; rfl
      · rw [dg_flagE, dg_flagE]; rfl
      · rw [dg_pool, dg_pool]

end Looks

end Elem

end LinearQuerySynthesis
