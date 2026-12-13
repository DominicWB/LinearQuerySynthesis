/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.PrAsm
import LinearQuerySynthesis.Refined.IvCoef

/-!
# The interval preparation with coefficient rotations in elementary gates: the shared gates

The preparation `PrepX.stdPrepS (IvC.famX …)` acts on `XReg Tg K₁ K_W Q (FW r)`: the register of
the flagged preparation of the equal-register construction, whose flag bit is the target of the coefficient gadget, and
the gadget's workspace (the uniform register and the failure bit). `xgE` splits the register that
way. The Hadamards on the offset, the two lookups, the subtraction of the left end and the exchange
act on the flagged preparation register alone and leave the workspace untouched; their elementary circuits
are those of `Elem/Pr*.lean`, with the workspace on further wires.

* `WS r`, `xgE`: the gadget workspace and the split of the register.
* `WSW r`, `wsNE r`: the workspace in binary (the branch bit, the integer, the failure bit).
* `XW WT pp P r`, `xEnc`: the wires (the equal-register wires with the pool, then the workspace) and the
  encoding of the register.
* `impl_lift`: a circuit on the equal-register wires implements its gate with the identity on the
  workspace; `LensEnc.prod_left'`: a lens on the left factor is stored on the same wires.
* **`xHad_impl`**, **`xLensL_enc`**, **`xLensP_enc`**, **`xSub_impl`**, **`xDec_impl`**: the
  Hadamards, the lookup targets, the subtraction and the exchange of `stdPrepS`, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Refined

namespace PrepG

open Matrix SLC Elem PrepX

/-! ### The split of the register -/

section Split

variable {Tg : Type*} {K₁ K₂ Q r : ℕ}

/-- The gadget workspace of a flag register: the uniform register and the failure bit. -/
abbrev WS (r : ℕ) := Gadget.Unif r × Fin 2

/-- **The register with a flag register, split**: the register of the equal-register construction (the flag register's
target as its flag bit) and the gadget workspace. -/
def xgE : XReg Tg K₁ K₂ Q (IvC.FW r) ≃ GReg Tg K₁ K₂ Q × WS r where
  toFun z := ((z.1, (z.2.1, z.2.2.2.2)), (z.2.2.1, z.2.2.2.1))
  invFun p := (p.1.1, (p.1.2.1, (p.2.1, (p.2.2, p.1.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The workspace wires: the branch bit and the `r` bits of the integer; the failure bit. -/
abbrev WSW (r : ℕ) := (Fin 1 ⊕ Fin r) ⊕ Fin 1

/-- **The workspace in binary.** -/
def wsNE (r : ℕ) : NumEnc (WS r) (WSW r) :=
  NumEnc.prod (NumEnc.prod (NumEnc.leaf (Fin 2) 1 (by decide) (by decide))
    (NumEnc.leaf (Fin (2 ^ r)) r le_rfl (Nat.two_pow_pos r)))
    (NumEnc.leaf (Fin 2) 1 (by decide) (by decide))

end Split

section Enc

variable {Tg WT : Type*} [Fintype Tg] [DecidableEq Tg] [Fintype WT] [DecidableEq WT]
  {pp : PPar} {P : Type*} [Fintype P] [DecidableEq P] {r : ℕ}

/-- **The wires of a preparation with a flag register**: the wires and pool of the equal-register construction, then
the gadget workspace. -/
abbrev XW (WT : Type*) (pp : PPar) (P : Type*) (r : ℕ) := (PW WT pp ⊕ P) ⊕ WSW r

/-- **The encoding of the register**, the logical target by `NT`, the pool clean. -/
def xEnc (NT : NumEnc Tg WT) (pp : PPar) (P : Type*) [Fintype P] (r : ℕ) :
    Enc (XReg Tg pp.K₁ pp.KW pp.Qn (IvC.FW r)) (XW WT pp P r) :=
  Enc.prod xgE (pEnc NT pp P) (wsNE r).E

/-- **A circuit on the equal-register wires** implements its gate with the identity on the workspace. -/
theorem impl_lift {NT : NumEnc Tg WT} (c : ECirc (PW WT pp ⊕ P))
    {G : Matrix (GReg Tg pp.K₁ pp.KW pp.Qn) (GReg Tg pp.K₁ pp.KW pp.Qn) ℂ} {ε : ℝ}
    (h : Impl (pEnc NT pp P) c.eval G ε) :
    Impl (xEnc NT pp P r) (c.map (Sum.inl : PW WT pp ⊕ P → XW WT pp P r)).eval
      ((G ⊗ₖ (1 : Matrix (WS r) (WS r) ℂ)).submatrix xgE xgE) ε := by
  rw [ECirc.eval_map_inl]
  exact Impl.prod_left xgE (wsNE r).E h

end Enc

/-! ### Gates with the identity on the workspace -/

section Kron

variable {Y S B : Type*} [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S] [Fintype B]
  [DecidableEq B]

/-- A permutation with the identity on the right factor, through an equivalence. -/
theorem permMat_kron_submatrix (e : Y ≃ S × B) (σ : Equiv.Perm S) :
    (permMat σ ⊗ₖ (1 : Matrix B B ℂ)).submatrix e e =
      permMat (e.trans ((Equiv.prodCongr σ (Equiv.refl B)).trans e.symm)) := by
  ext y y'
  simp only [permMat, submatrix_apply, kroneckerMap_apply, Matrix.of_apply, one_apply,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Equiv.eq_symm_apply]
  by_cases h1 : (e y).1 = σ (e y').1 <;> by_cases h2 : (e y).2 = (e y').2 <;>
    simp [h1, h2, Prod.ext_iff]

theorem one_kron_submatrix (e : Y ≃ S × B) :
    ((1 : Matrix S S ℂ) ⊗ₖ (1 : Matrix B B ℂ)).submatrix e e = 1 := by
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

end Kron

section Lens

variable {Y S Y' A B : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  [Fintype A] [Fintype B] {K : ℕ}

/-- **A lens on the left factor is stored on the same wires**, given how the lens on `Y` reads and
writes the left factor. -/
theorem LensEnc.prod_left' (e : Y ≃ S × Y') {ES : Enc S A} (EY : Enc Y' B) {L : BitLens S K}
    {tgt : Fin K ↪ A} (h : LensEnc ES L tgt) (L' : BitLens Y K)
    (hget : ∀ y, L'.get y = L.get (e y).1)
    (hset : ∀ y v, e (L'.set y v) = (L.set (e y).1 v, (e y).2)) :
    LensEnc (Enc.prod e ES EY) L' (tgt.trans ⟨Sum.inl, Sum.inl_injective⟩) where
  get_enc y := by
    funext k
    rw [wireLens_get, hget, ← h.get_enc, wireLens_get]
    rfl
  enc_set y v := by
    funext w
    simp only [Enc.prod]
    rw [hset]
    rcases w with a | b
    · show ES.enc (L.set (e y).1 v) a = (wireLens (tgt.trans ⟨Sum.inl, Sum.inl_injective⟩)).set
        ((sumSt A B).symm (ES.enc (e y).1, EY.enc (e y).2)) v (Sum.inl a)
      rw [h.enc_set]
      by_cases ha : ∃ k, tgt k = a
      · obtain ⟨k, rfl⟩ := ha
        rw [wireLens_set_tgt]
        exact (wireLens_set_tgt (tgt.trans ⟨Sum.inl, Sum.inl_injective⟩) _ v k).symm
      · simp only [not_exists] at ha
        rw [wireLens_set_of_not ha, wireLens_set_of_not
          (fun k hk => ha k (Sum.inl_injective hk))]
        rfl
    · show EY.enc (e y).2 b = (wireLens (tgt.trans ⟨Sum.inl, Sum.inl_injective⟩)).set
        ((sumSt A B).symm (ES.enc (e y).1, EY.enc (e y).2)) v (Sum.inr b)
      rw [wireLens_set_of_not (fun k hk => by cases hk)]
      rfl

end Lens

section Gates

variable {Tg WT : Type*} [Fintype Tg] [DecidableEq Tg] [Nonempty Tg] [Fintype WT]
  [DecidableEq WT] {pp : PPar} {P : Type*} [Fintype P] [DecidableEq P] {r : ℕ}
  {NT : NumEnc Tg WT}

/-- The Hadamards on the offset, with the identity on the flag register. -/
theorem ctrl_hadW_eq :
    (ctrl fun _ : PCtl Tg pp.K₁ pp.KW => IvC.hadW pp.q r) =
      ((ctrl fun _ : PCt Tg pp => hadF pp.q) ⊗ₖ (1 : Matrix (WS r) (WS r) ℂ)).submatrix
        xgE xgE := by
  ext ⟨c, v, u, f, t⟩ ⟨c', v', u', f', t'⟩
  simp only [ctrl_apply, IvC.hadW, hadF, kroneckerMap_apply, one_apply, submatrix_apply, xgE,
    Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases h1 : c = c' <;> by_cases h2 : u = u' <;> by_cases h3 : f = f' <;>
    by_cases h4 : t = t' <;> simp [h1, h2, h3, h4]

/-- **The Hadamards on the offset**, exactly. -/
theorem xHad_impl :
    Impl (xEnc NT pp P r)
      (((onWs (fun _ : Fin pp.q => [OG.H])).map (pOffW WT pp)).map
        (Sum.inl : PW WT pp ⊕ P → XW WT pp P r)).eval
      (ctrl fun _ : PCtl Tg pp.K₁ pp.KW => IvC.hadW pp.q r) 0 := by
  rw [ctrl_hadW_eq]
  exact impl_lift _ pHad_impl

/-- **The first lookup's target** is stored literally on the label and record wires. -/
theorem xLensL_enc :
    LensEnc (xEnc NT pp P r) (lensLRx (Tg := Tg) (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn)
      (F := IvC.FW r)) ((pTgtL WT pp).trans ⟨Sum.inl, Sum.inl_injective⟩) :=
  LensEnc.prod_left' xgE (wsNE r).E pLensL_enc _ (fun _ => rfl) (fun _ _ => rfl)

/-- **The second lookup's target** is stored literally on the padding and record wires. -/
theorem xLensP_enc :
    LensEnc (xEnc NT pp P r) (lensPRx (Tg := Tg) (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn)
      (F := IvC.FW r)) ((pTgtP WT pp).trans ⟨Sum.inl, Sum.inl_injective⟩) :=
  LensEnc.prod_left' xgE (wsNE r).E pLensP_enc _ (fun _ => rfl) (fun _ _ => rfl)

/-- The subtraction, with the identity on the workspace. -/
theorem subPermx_eq :
    permMat (subPermx (Tg := Tg) (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn) (F := IvC.FW r)
      (pLF pp)) =
      (permMat (subPermg (Tg := Tg) (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn) (pLF pp)) ⊗ₖ
        (1 : Matrix (WS r) (WS r) ℂ)).submatrix xgE xgE := by
  rw [permMat_kron_submatrix]
  congr 1

/-- **The subtraction of the left end**, exactly. -/
theorem xSub_impl (hp : pp.OK) (pa : PSubA pp ↪ P) :
    Impl (xEnc NT pp P r) ((pSubC pp WT pa).map (Sum.inl : PW WT pp ⊕ P → XW WT pp P r)).eval
      (permMat (subPermx (Tg := Tg) (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn) (F := IvC.FW r)
        (pLF pp))) 0 := by
  rw [subPermx_eq]
  exact impl_lift _ (pSub_impl pa hp)

/-- The exchange, with the identity on the workspace. -/
theorem decGatex_eq_kron (code : Tg → (Fin pp.K₁ → ZMod 2)) :
    decGatex (K₂ := pp.KW) (Q := pp.Qn) (F := IvC.FW r) code =
      (decGateg (K₂ := pp.KW) (Q := pp.Qn) code ⊗ₖ
        (1 : Matrix (WS r) (WS r) ℂ)).submatrix xgE xgE := by
  by_cases h : Function.Injective code
  · rw [decGatex_eq code h, decGateg_eq code h, permMat_kron_submatrix]
    congr 1
  · classical
    rw [decGatex, dite_eq_right h, decGateg, dite_eq_right h, one_kron_submatrix]

/-- **An exact exchange circuit** of the equal-register construction is an exact exchange circuit here. -/
theorem xDec_impl {code : Tg → (Fin pp.K₁ → ZMod 2)} {ex : ECirc (PW WT pp ⊕ P)}
    (hex : Impl (pEnc NT pp P) ex.eval (decGateg (K₂ := pp.KW) (Q := pp.Qn) code) 0) :
    Impl (xEnc NT pp P r) (ex.map (Sum.inl : PW WT pp ⊕ P → XW WT pp P r)).eval
      (decGatex (K₂ := pp.KW) (Q := pp.Qn) (F := IvC.FW r) code) 0 := by
  rw [decGatex_eq_kron]
  exact impl_lift _ hex

end Gates

end PrepG

end Refined

end LinearQuerySynthesis
