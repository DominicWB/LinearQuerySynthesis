/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.DenseU3
import LinearQuerySynthesis.PrepF

/-!
# Gate-level interval preparations in elementary gates: the register

The gates of `prepCircG` for general parameters, on the register `GReg Tg K₁ (K₂ + (Kh + b)) (2^q)`
in binary with a pool of clean wires; the logical target is stored by any numbered encoding `NT`.
The proofs follow the files of Corollary D.2 (`Elem/DenseGates.lean`, `Elem/DenseHad.lean`), whose
parameters are functions of `D` and `e`; here they are the fields of `PPar`.

* `PPar` (label bits `K₁`, offset bits `q`, record bits `K₂`, width bits `Kh`, residue bits `b`,
  phase bits `bB`), `PRg`, `PCt`, `PW`, `pReg`, `pEnc`, the wires of each part.
* `pOffE`, `pOffW`, **`pOffC_impl`**, **`pHad_impl`**: one-qubit words on the offset, the `q`
  Hadamards, exactly.
* `pFlagE`, `pFlagW`, **`pFlagC_impl`**, `pCtrl_flag_kron`: the same for the flag.
* `pTgtL`, `pTgtP`, **`pLensL_enc`**, **`pLensP_enc`**: the targets of the two lookups are stored
  literally on the label, padding and record wires.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix

/-! ### The parameters and the register -/

/-- **The parameters of a gate-level interval preparation**: label bits `K₁`, offset bits `q`,
record bits `K₂`, width bits `Kh`, residue bits `b`, phase bits `bB` (`B = 2^{bB}`). -/
structure PPar where
  K₁ : ℕ
  q : ℕ
  K₂ : ℕ
  Kh : ℕ
  b : ℕ
  bB : ℕ

namespace PPar

variable (pp : PPar)

/-- The record word: the record, then the gate fields. -/
abbrev KW : ℕ := pp.K₂ + (pp.Kh + pp.b)

/-- The number of offsets. -/
abbrev Qn : ℕ := 2 ^ pp.q

/-- The phase denominator. -/
abbrev Bn : ℕ := 2 ^ pp.bB

end PPar

/-- The register of a preparation with parameters `pp`. -/
abbrev PRg (Tg : Type*) (pp : PPar) := GReg Tg pp.K₁ pp.KW pp.Qn

/-- Its control part. -/
abbrev PCt (Tg : Type*) (pp : PPar) := PCtl Tg pp.K₁ pp.KW

/-- **The wires of the register**: the logical target, the label, record and padding words; the
offset and the flag. -/
abbrev PW (WT : Type*) (pp : PPar) :=
  (WT ⊕ (Fin pp.K₁ ⊕ (Fin pp.KW ⊕ Fin pp.K₁))) ⊕ (Fin pp.q ⊕ Fin 1)

variable {Tg WT : Type*} [Fintype Tg] [DecidableEq Tg] [Fintype WT] [DecidableEq WT]

/-- **The register in binary**, the logical target by `NT`. -/
def pReg (NT : NumEnc Tg WT) (pp : PPar) : NumEnc (PRg Tg pp) (PW WT pp) :=
  NumEnc.prod
    (NumEnc.prod NT
      (NumEnc.prod (wordLeaf pp.K₁) (NumEnc.prod (wordLeaf pp.KW) (wordLeaf pp.K₁))))
    (NumEnc.prod (NumEnc.leaf (Fin pp.Qn) pp.q le_rfl (Nat.two_pow_pos _)) boolLeaf)

/-- The register with a pool `P` of clean wires. -/
abbrev pEnc (NT : NumEnc Tg WT) (pp : PPar) (P : Type*) [Fintype P] := ((pReg NT pp).addClean P).E

section Reg

variable {NT : NumEnc Tg WT} {pp : PPar} {P : Type*} [Fintype P] [DecidableEq P]

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
theorem pg_tag (y : PRg Tg pp) (j : WT) :
    (pEnc NT pp P).enc y (Sum.inl (Sum.inl (Sum.inl j))) = NT.E.enc y.1.1 j := rfl

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
theorem pg_lab (y : PRg Tg pp) (j : Fin pp.K₁) :
    (pEnc NT pp P).enc y (Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))) = y.1.2.1 j := by
  show (wordLeaf pp.K₁).E.enc y.1.2.1 j = _
  rw [wordLeaf_enc]

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
theorem pg_rec (y : PRg Tg pp) (j : Fin pp.KW) :
    (pEnc NT pp P).enc y (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl j))))) = y.1.2.2.1 j := by
  show (wordLeaf pp.KW).E.enc y.1.2.2.1 j = _
  rw [wordLeaf_enc]

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
theorem pg_pad (y : PRg Tg pp) (j : Fin pp.K₁) :
    (pEnc NT pp P).enc y (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr j))))) = y.1.2.2.2 j := by
  show (wordLeaf pp.K₁).E.enc y.1.2.2.2 j = _
  rw [wordLeaf_enc]

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
theorem pg_off (y : PRg Tg pp) (j : Fin pp.q) :
    (pEnc NT pp P).enc y (Sum.inl (Sum.inr (Sum.inl j))) = natBits pp.q y.2.1.val j := rfl

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
theorem pg_flag (y : PRg Tg pp) :
    ((pEnc NT pp P).enc y (Sum.inl (Sum.inr (Sum.inr 0)))).val = y.2.2.toNat :=
  boolLeaf_val y.2.2

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
theorem pg_pool (y : PRg Tg pp) (p : P) : (pEnc NT pp P).enc y (Sum.inr p) = 0 := rfl

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
theorem pg_flagE (y : PRg Tg pp) (j : Fin 1) :
    (pEnc NT pp P).enc y (Sum.inl (Sum.inr (Sum.inr j))) = boolLeaf.E.enc y.2.2 j := rfl

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
theorem pg_flag_bz (y : PRg Tg pp) (j : Fin 1) :
    (pEnc NT pp P).enc y (Sum.inl (Sum.inr (Sum.inr j))) = bz y.2.2 := by
  rw [Fin.fin_one_eq_zero j]
  apply ZMod.val_injective
  rw [pg_flag]
  cases y.2.2 <;> rfl

end Reg

/-! ### The offset -/

section Off

variable (Tg) (pp : PPar)

/-- The register as the bits of the offset and the rest. -/
def pOffE : PRg Tg pp ≃ (Fin pp.q → ZMod 2) × (PCt Tg pp × Bool) where
  toFun y := ((wordEquiv pp.q).symm y.2.1, (y.1, y.2.2))
  invFun z := (z.2.1, (wordEquiv pp.q z.1, z.2.2))
  left_inv y := by simp
  right_inv z := by simp

variable (WT) {P : Type*} [Fintype P] [DecidableEq P]

/-- The offset wires. -/
def pOffW : Fin pp.q ↪ PW WT pp ⊕ P :=
  ⟨fun j => Sum.inl (Sum.inr (Sum.inl j)), fun a b h => by simpa using h⟩

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pOffW_apply (j : Fin pp.q) : pOffW WT pp (P := P) j = Sum.inl (Sum.inr (Sum.inl j)) :=
  rfl

variable {Tg WT pp} {NT : NumEnc Tg WT}

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
/-- The wires other than the offset depend only on the control part and the flag. -/
theorem pg_off_rest {y y' : PRg Tg pp} (h1 : y.1 = y'.1) (h2 : y.2.2 = y'.2.2)
    (w : PW WT pp ⊕ P) (hw : ∀ j, w ≠ Sum.inl (Sum.inr (Sum.inl j))) :
    (pEnc NT pp P).enc y w = (pEnc NT pp P).enc y' w := by
  rcases w with (((j | j | j | j) | (j | j)) | p)
  · rw [pg_tag, pg_tag, h1]
  · rw [pg_lab, pg_lab, h1]
  · rw [pg_rec, pg_rec, h1]
  · rw [pg_pad, pg_pad, h1]
  · exact absurd rfl (hw j)
  · rw [pg_flagE, pg_flagE, h2]
  · rw [pg_pool, pg_pool]

/-- **One-qubit words on the offset wires** implement the product of their matrices on the bits
of the offset, exactly. -/
theorem pOffC_impl [Nonempty Tg] (ws : Fin pp.q → List OG) :
    Impl (pEnc NT pp P) ((onWs ws).map (pOffW WT pp)).eval
      ((tpow (fun j => owEval (ws j)) ⊗ₖ
        (1 : Matrix (PCt Tg pp × Bool) (PCt Tg pp × Bool) ℂ)).submatrix (pOffE Tg pp) (pOffE Tg pp))
      0 := by
  refine Impl.sub (pOffE Tg pp) (pOffW WT pp) (EZ := idEnc (Fin pp.q)) 0 (Classical.arbitrary _)
    (fun y j => ?_) (fun y y' h w hw => ?_) (Impl.idEnc_of_eq (eval_onWs ws))
  · rw [pOffW_apply, pg_off]
    show natBits pp.q y.2.1.val j = (wordEquiv pp.q).symm y.2.1 j
    rw [natBits, Fin.ofNat_val_eq_self]
  · have h' := Prod.ext_iff.1 h
    exact pg_off_rest h'.1 h'.2 w fun j e => hw ⟨j, e.symm⟩

omit [Fintype Tg] in
/-- **An uncontrolled gate on the offset**, in the bits. -/
theorem pCtrl_off_kron (F : Matrix (Fin pp.Qn) (Fin pp.Qn) ℂ) :
    ctrl (fun _ : PCt Tg pp => F ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      ((F.submatrix (wordEquiv pp.q) (wordEquiv pp.q)) ⊗ₖ
        (1 : Matrix (PCt Tg pp × Bool) (PCt Tg pp × Bool) ℂ)).submatrix (pOffE Tg pp)
          (pOffE Tg pp) := by
  ext ⟨c, v, f⟩ ⟨c', v', f'⟩
  simp only [ctrl_apply, kroneckerMap_apply, one_apply, submatrix_apply, pOffE, Equiv.coe_fn_mk,
    Equiv.apply_symm_apply, Prod.mk.injEq]
  by_cases h1 : c = c' <;> by_cases h2 : f = f' <;> simp [h1, h2]

/-- **The `q` Hadamards on the offset, exactly.** -/
theorem pHad_impl [Nonempty Tg] :
    Impl (pEnc NT pp P) ((onWs (fun _ : Fin pp.q => [OG.H])).map (pOffW WT pp)).eval
      (ctrl fun _ : PCt Tg pp => hadF pp.q) 0 := by
  rw [hadF, pCtrl_off_kron, hadAt_tpow]
  have : (fun j : Fin pp.q => if (j : ℕ) < pp.q then matH else 1) =
      fun _ => owEval [OG.H] := funext fun j => by
    rw [ite_eq_left j.2]; simp [owEval, OG.mat]
  rw [this]
  exact pOffC_impl _

end Off

/-! ### The flag -/

section Flag

variable (Tg) (pp : PPar)

/-- The register as the flag and the rest. -/
def pFlagE : PRg Tg pp ≃ (Fin 1 → ZMod 2) × (PCt Tg pp × Fin pp.Qn) where
  toFun y := (fun _ => bz y.2.2, (y.1, y.2.1))
  invFun z := (z.2.1, (z.2.2, bz.symm (z.1 0)))
  left_inv y := by simp
  right_inv z := by
    obtain ⟨u, c, v⟩ := z
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq, and_true]
    funext j
    rw [Fin.fin_one_eq_zero j]

variable (WT) {P : Type*} [Fintype P] [DecidableEq P]

/-- The flag wire. -/
def pFlagW : Fin 1 ↪ PW WT pp ⊕ P :=
  ⟨fun j => Sum.inl (Sum.inr (Sum.inr j)), fun a b h => by simpa using h⟩

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pFlagW_apply (j : Fin 1) : pFlagW WT pp (P := P) j = Sum.inl (Sum.inr (Sum.inr j)) :=
  rfl

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pFlagW_zero : pFlagW WT pp (P := P) 0 = Sum.inl (Sum.inr (Sum.inr 0)) := rfl

variable {Tg WT pp} {NT : NumEnc Tg WT}

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
/-- The wires other than the flag depend only on the control part and the offset. -/
theorem pg_flag_rest {y y' : PRg Tg pp} (h1 : y.1 = y'.1) (h2 : y.2.1 = y'.2.1)
    (w : PW WT pp ⊕ P) (hw : ∀ j, w ≠ Sum.inl (Sum.inr (Sum.inr j))) :
    (pEnc NT pp P).enc y w = (pEnc NT pp P).enc y' w := by
  rcases w with (((j | j | j | j) | (j | j)) | p)
  · rw [pg_tag, pg_tag, h1]
  · rw [pg_lab, pg_lab, h1]
  · rw [pg_rec, pg_rec, h1]
  · rw [pg_pad, pg_pad, h1]
  · rw [pg_off, pg_off, h2]
  · exact absurd rfl (hw j)
  · rw [pg_pool, pg_pool]

/-- **A one-qubit word on the flag wire** implements its matrix on the flag, exactly. -/
theorem pFlagC_impl [Nonempty Tg] (w : List OG) :
    Impl (pEnc NT pp P) ((onWs (fun _ : Fin 1 => w)).map (pFlagW WT pp)).eval
      ((tpow (fun _ : Fin 1 => owEval w) ⊗ₖ
        (1 : Matrix (PCt Tg pp × Fin pp.Qn) (PCt Tg pp × Fin pp.Qn) ℂ)).submatrix
        (pFlagE Tg pp) (pFlagE Tg pp)) 0 := by
  refine Impl.sub (pFlagE Tg pp) (pFlagW WT pp) (EZ := idEnc (Fin 1)) 0 (Classical.arbitrary _)
    (fun y j => ?_) (fun y y' h w hw => ?_) (Impl.idEnc_of_eq (eval_onWs _))
  · rw [pFlagW_apply, pg_flag_bz]; rfl
  · have h' := Prod.ext_iff.1 h
    exact pg_flag_rest h'.1 h'.2 w fun j e => hw ⟨j, e.symm⟩

omit [Fintype Tg] in
/-- **An uncontrolled gate on the flag**, in the bit. -/
theorem pCtrl_flag_kron (g : Matrix (ZMod 2) (ZMod 2) ℂ) :
    ctrl (fun _ : PCt Tg pp => (1 : Matrix (Fin pp.Qn) (Fin pp.Qn) ℂ) ⊗ₖ g.submatrix bz bz) =
      ((tpow fun _ : Fin 1 => g) ⊗ₖ
        (1 : Matrix (PCt Tg pp × Fin pp.Qn) (PCt Tg pp × Fin pp.Qn) ℂ)).submatrix
        (pFlagE Tg pp) (pFlagE Tg pp) := by
  ext ⟨c, v, f⟩ ⟨c', v', f'⟩
  simp only [ctrl_apply, kroneckerMap_apply, one_apply, submatrix_apply, pFlagE, Equiv.coe_fn_mk,
    Prod.mk.injEq, tpow_apply, Fin.prod_univ_one]
  by_cases h1 : c = c' <;> by_cases h2 : v = v' <;> simp [h1, h2]

end Flag

/-! ### The lookups -/

section Looks

variable (WT) (pp : PPar) {P : Type*} [Fintype P] [DecidableEq P]

/-- The target wires of the first lookup: the label word, then the record word. -/
def pTgtLF (i : Fin (pp.K₁ + pp.KW)) : PW WT pp ⊕ P :=
  if h : (i : ℕ) < pp.K₁ then Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨i, h⟩)))
  else Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨i - pp.K₁, by omega⟩))))

/-- The target wires of the second lookup: the padding word, then the record word. -/
def pTgtPF (i : Fin (pp.K₁ + pp.KW)) : PW WT pp ⊕ P :=
  if h : (i : ℕ) < pp.K₁ then Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨i, h⟩))))
  else Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨i - pp.K₁, by omega⟩))))

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pTgtLF_inj : Function.Injective (pTgtLF WT pp (P := P)) := by
  intro i i' h
  have := i.2; have := i'.2
  unfold pTgtLF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pTgtPF_inj : Function.Injective (pTgtPF WT pp (P := P)) := by
  intro i i' h
  have := i.2; have := i'.2
  unfold pTgtPF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- The target of the first lookup. -/
def pTgtL : Fin (pp.K₁ + pp.KW) ↪ PW WT pp ⊕ P := ⟨pTgtLF WT pp, pTgtLF_inj WT pp⟩

/-- The target of the second lookup. -/
def pTgtP : Fin (pp.K₁ + pp.KW) ↪ PW WT pp ⊕ P := ⟨pTgtPF WT pp, pTgtPF_inj WT pp⟩

variable {WT pp}

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pTgtL_castAdd (j : Fin pp.K₁) :
    pTgtL WT pp (P := P) (Fin.castAdd _ j) = Sum.inl (Sum.inl (Sum.inr (Sum.inl j))) := by
  show pTgtLF WT pp _ = _
  rw [pTgtLF, dite_eq_left (by simp)]; rfl

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pTgtL_natAdd (j : Fin pp.KW) :
    pTgtL WT pp (P := P) (Fin.natAdd _ j) =
      Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))) := by
  show pTgtLF WT pp _ = _
  rw [pTgtLF, dite_eq_right (by simp)]; congr 5; ext; simp

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pTgtP_castAdd (j : Fin pp.K₁) :
    pTgtP WT pp (P := P) (Fin.castAdd _ j) = Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr j)))) := by
  show pTgtPF WT pp _ = _
  rw [pTgtPF, dite_eq_left (by simp)]; rfl

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pTgtP_natAdd (j : Fin pp.KW) :
    pTgtP WT pp (P := P) (Fin.natAdd _ j) =
      Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))) := by
  show pTgtPF WT pp _ = _
  rw [pTgtPF, dite_eq_right (by simp)]; congr 5; ext; simp

variable {NT : NumEnc Tg WT}

omit [Fintype Tg] [DecidableEq Tg] in
/-- **The first lookup's target is stored literally** on the label and record wires. -/
theorem pLensL_enc :
    LensEnc (pEnc NT pp P) (lensLRg (Tg := Tg) (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn))
      (pTgtL WT pp) where
  get_enc y := by
    funext i
    rw [wireLens_get]
    rcases fin_add_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [pTgtL_castAdd, pg_lab]
      show _ = Fin.append y.1.2.1 y.1.2.2.1 (Fin.castAdd _ j)
      rw [Fin.append_left]
    · rw [pTgtL_natAdd, pg_rec]
      show _ = Fin.append y.1.2.1 y.1.2.2.1 (Fin.natAdd _ j)
      rw [Fin.append_right]
  enc_set y v := by
    funext w
    by_cases hw : ∃ i, pTgtL WT pp (P := P) i = w
    · obtain ⟨i, rfl⟩ := hw
      rw [wireLens_set_tgt]
      rcases fin_add_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [pTgtL_castAdd, pg_lab]; rfl
      · rw [pTgtL_natAdd, pg_rec]; rfl
    · simp only [not_exists] at hw
      rw [wireLens_set_of_not hw]
      rcases w with (((j | j | j | j) | (j | j)) | p)
      · rw [pg_tag, pg_tag]; rfl
      · exact absurd (pTgtL_castAdd j) (hw _)
      · exact absurd (pTgtL_natAdd j) (hw _)
      · rw [pg_pad, pg_pad]; rfl
      · rw [pg_off, pg_off]; rfl
      · rw [pg_flagE, pg_flagE]; rfl
      · rw [pg_pool, pg_pool]

omit [Fintype Tg] [DecidableEq Tg] in
/-- **The second lookup's target is stored literally** on the padding and record wires. -/
theorem pLensP_enc :
    LensEnc (pEnc NT pp P) (lensPRg (Tg := Tg) (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn))
      (pTgtP WT pp) where
  get_enc y := by
    funext i
    rw [wireLens_get]
    rcases fin_add_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [pTgtP_castAdd, pg_pad]
      show _ = Fin.append y.1.2.2.2 y.1.2.2.1 (Fin.castAdd _ j)
      rw [Fin.append_left]
    · rw [pTgtP_natAdd, pg_rec]
      show _ = Fin.append y.1.2.2.2 y.1.2.2.1 (Fin.natAdd _ j)
      rw [Fin.append_right]
  enc_set y v := by
    funext w
    by_cases hw : ∃ i, pTgtP WT pp (P := P) i = w
    · obtain ⟨i, rfl⟩ := hw
      rw [wireLens_set_tgt]
      rcases fin_add_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [pTgtP_castAdd, pg_pad]; rfl
      · rw [pTgtP_natAdd, pg_rec]; rfl
    · simp only [not_exists] at hw
      rw [wireLens_set_of_not hw]
      rcases w with (((j | j | j | j) | (j | j)) | p)
      · rw [pg_tag, pg_tag]; rfl
      · rw [pg_lab, pg_lab]; rfl
      · exact absurd (pTgtP_natAdd j) (hw _)
      · exact absurd (pTgtP_castAdd j) (hw _)
      · rw [pg_off, pg_off]; rfl
      · rw [pg_flagE, pg_flagE]; rfl
      · rw [pg_pool, pg_pool]

end Looks

end Elem

end LinearQuerySynthesis
