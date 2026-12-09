/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.StgAsm
import LinearQuerySynthesis.TerminalCircuitF

/-!
# The terminal in elementary gates: the register and the preparation

The terminal register `TRegF d L K₁ KW Q` on wires: the index (`Fin d ⊕ Fin L`, its number in
binary on `K₁` wires), the tag of the preparation (output index and failure flag, on the wires of
the mixed exchange with an empty middle block), the attenuation flag, the flagged scratch; a pool.

* `Enc.comapE`, **`Impl.comapE`**, `NumEnc.comap`: encodings and implementations along an
  equivalence of the register.
* `gregEquiv`, `decFun_comap`, **`decGateg_comap`**: the label exchange along an equivalence of the
  targets.
* `σTag`, `tagNT`, **`tagEx_impl`**: the tag `Fin d × Bool` as `(Fin d × Unit) × Bool`; the mixed
  exchange implements its label exchange exactly.
* `TOK`, `twNE`, `tNE`, `tE`: the terminal encoding; the wire lemmas `tg_*`.
* `ιT`, **`trm_prep_wimpl`**: the flagged column preparation of the terminal in elementary gates.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### Encodings along equivalences -/

section ComapDef

/-- **An encoding pulled back along an equivalence of the registers.** -/
def Enc.comapE {Y Y' W : Type*} (E : Enc Y W) (σ : Y' ≃ Y) : Enc Y' W where
  enc y := E.enc (σ y)
  dec x := σ.symm (E.dec x)
  dec_enc y := by simp [E.dec_enc]

/-- **A numbered encoding pulled back along an equivalence.** -/
def NumEnc.comap {Y Y' W : Type*} [Fintype W] (N : NumEnc Y W) (σ : Y' ≃ Y) : NumEnc Y' W where
  E := N.E.comapE σ
  card := N.card
  num := σ.trans N.num
  coeff := N.coeff
  num_eq y := N.num_eq (σ y)

end ComapDef

section Comap

variable {W : Type*} [DecidableEq W] [Fintype W] {Y Y' : Type*} [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

omit [DecidableEq W] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] in
theorem Enc.comapE_emb (E : Enc Y W) (σ : Y' ≃ Y) :
    (E.comapE σ).emb = E.emb.submatrix id σ := rfl

/-- **An implementation along an equivalence of the registers.** -/
theorem Impl.comapE {E : Enc Y W} {M : Matrix (St W) (St W) ℂ} {G : Matrix Y Y ℂ} {ε : ℝ}
    (h : Impl E M G ε) (σ : Y' ≃ Y) : Impl (E.comapE σ) M (G.submatrix σ σ) ε := by
  unfold Impl at h ⊢
  have e1 : M * (E.comapE σ).emb = (M * E.emb).submatrix id σ := by
    rw [Enc.comapE_emb]; ext x y; simp [Matrix.mul_apply]
  have e2 : (E.comapE σ).emb * G.submatrix σ σ = (E.emb * G).submatrix id σ := by
    rw [Enc.comapE_emb]; exact Matrix.submatrix_mul_equiv _ _ _ σ _
  rw [e1, e2, ← submatrix_sub']
  exact (norm_submatrix_le _ Function.injective_id σ.injective).trans h

end Comap

/-! ### The label exchange along an equivalence of the targets -/

section DecT

variable {Tg Tg' : Type*} [Fintype Tg] [DecidableEq Tg] [Fintype Tg'] [DecidableEq Tg']
  {K₁ K₂ Q : ℕ}

/-- The registers of the preparation along an equivalence of the targets. -/
def gregEquiv (σT : Tg' ≃ Tg) : GReg Tg' K₁ K₂ Q ≃ GReg Tg K₁ K₂ Q :=
  Equiv.prodCongr (Equiv.prodCongr σT (Equiv.refl _)) (Equiv.refl _)

omit [Fintype Tg] [DecidableEq Tg] [Fintype Tg'] [DecidableEq Tg'] in
theorem decFun_comap {Lb : Type*} (σT : Tg' ≃ Tg) (code : Tg → Lb)
    (hc : Function.Injective code) (hc' : Function.Injective (code ∘ σT)) (t : Tg') (lb : Lb) :
    decFun ⟨code ∘ σT, hc'⟩ (t, lb) =
      (σT.symm (decFun ⟨code, hc⟩ (σT t, lb)).1, (decFun ⟨code, hc⟩ (σT t, lb)).2) := by
  classical
  unfold decFun
  by_cases h : ∃ s, code s = lb
  · have h' : ∃ s, (⟨code ∘ σT, hc'⟩ : Tg' ↪ Lb) s = (t, lb).2 := by
      obtain ⟨s, hs⟩ := h
      exact ⟨σT.symm s, by simpa using hs⟩
    have h'' : ∃ s, (⟨code, hc⟩ : Tg ↪ Lb) s = (σT t, lb).2 := h
    rw [dite_eq_left h', dite_eq_left h'']
    have e1 := h'.choose_spec
    have e2 := h''.choose_spec
    simp only [Function.Embedding.coeFn_mk, Function.comp_apply] at e1 e2
    have : σT h'.choose = h''.choose := hc (e1.trans e2.symm)
    ext
    · simp only
      rw [← this, Equiv.symm_apply_apply]
    · rfl
  · have h' : ¬ ∃ s, (⟨code ∘ σT, hc'⟩ : Tg' ↪ Lb) s = (t, lb).2 := by
      rintro ⟨s, hs⟩; exact h ⟨σT s, hs⟩
    have h'' : ¬ ∃ s, (⟨code, hc⟩ : Tg ↪ Lb) s = (σT t, lb).2 := h
    rw [dite_eq_right h', dite_eq_right h'']
    simp

/-- **The label exchange along an equivalence of the targets.** -/
theorem decGateg_comap (σT : Tg' ≃ Tg) (code : Tg → Fin K₁ → ZMod 2)
    (hc : Function.Injective code) :
    decGateg (K₂ := K₂) (Q := Q) (code ∘ σT) =
      (decGateg (K₂ := K₂) (Q := Q) code).submatrix (gregEquiv σT) (gregEquiv σT) := by
  have hc' : Function.Injective (code ∘ σT) := hc.comp σT.injective
  rw [decGateg_eq _ hc', decGateg_eq _ hc, permMat_submatrix]
  congr 1
  refine Equiv.ext fun z => ?_
  obtain ⟨⟨t, lb, r⟩, o⟩ := z
  show (((decFun ⟨code ∘ σT, hc'⟩ (t, lb)).1, ((decFun ⟨code ∘ σT, hc'⟩ (t, lb)).2, r)), o) =
    ((σT.symm (decFun ⟨code, hc⟩ (σT t, lb)).1, ((decFun ⟨code, hc⟩ (σT t, lb)).2, r)), o)
  rw [decFun_comap σT code hc hc' t lb]

end DecT

/-! ### The tag of the terminal -/

section Tag

variable (pp : PPar) (d : ℕ)

/-- The tag of the terminal as a mixed target with a one-point middle part. -/
def σTag : Fin d × Bool ≃ (Fin d × Unit) × Bool :=
  Equiv.prodCongr (Equiv.prodPUnit (Fin d)).symm (Equiv.refl _)

theorem enum_σTag (t : Fin d × Bool) : (Enum.equiv (σTag d t) : ℕ) = (Enum.equiv t : ℕ) := by
  obtain ⟨j, f⟩ := t
  show (Enum.equiv (((j, ()), f) : (Fin d × Unit) × Bool) : ℕ) =
    (Enum.equiv ((j, f) : Fin d × Bool) : ℕ)
  rw [Enum.equiv_prod_val, Enum.equiv_prod_val, Enum.equiv_prod_val]
  have h0 : ((Enum.equiv () : Fin (Enum.card Unit)) : ℕ) = 0 :=
    Nat.lt_one_iff.1 (Enum.equiv ()).2
  rw [h0, Enum.card_unit]
  ring

theorem enumCode_σTag (K : ℕ) :
    enumCode (Fin d × Bool) K = enumCode ((Fin d × Unit) × Bool) K ∘ σTag d := by
  funext t
  simp only [enumCode, Function.comp_apply, enum_σTag]

variable {pp d}

theorem card_unit_le : Enum.card Unit ≤ 2 ^ 0 := le_of_eq rfl

theorem card_unit_pos : 0 < Enum.card Unit := Nat.one_pos

variable (pp d) in
/-- **The tag encoding of the terminal**: the output index in binary on `K₁` wires, an empty block,
the failure flag. -/
def tagNT (hX : Enum.card (Fin d) ≤ 2 ^ pp.K₁) (hXp : 0 < Enum.card (Fin d)) :
    NumEnc (Fin d × Bool) (MixW pp.K₁ 0) :=
  (mixNT (X := Fin d) (Y := Unit) (mX := pp.K₁) (mY := 0) hX hXp card_unit_le
    card_unit_pos).comap (σTag d)

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- **The label exchange of the terminal tag**, by the mixed exchange, exactly. -/
theorem tagEx_impl (hX : Enum.card (Fin d) ≤ 2 ^ pp.K₁) (hXp : 0 < Enum.card (Fin d))
    (hD : Enum.card ((Fin d × Unit) × Bool) ≤ 2 ^ pp.K₁) (pa : PMixA pp pp.K₁ 0 ↪ P) :
    Impl (pEnc (tagNT pp d hX hXp) pp P)
      (ECirc.eval (pMixC pp pp.K₁ 0 (Enum.card Unit) (Enum.card ((Fin d × Unit) × Bool)) pa))
      (decGateg (K₂ := pp.KW) (Q := pp.Qn) (enumCode (Fin d × Bool) pp.K₁)) 0 := by
  have h := (pMix_impl pa hX hXp card_unit_le card_unit_pos le_rfl (Nat.zero_le _) hD).comapE
    (gregEquiv (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn) (σTag d))
  rw [← decGateg_comap (σTag d) _ (enumCode_injective hD), ← enumCode_σTag] at h
  exact Impl.congr_enc (fun y => rfl) h

end Tag

/-! ### The terminal register -/

section Reg

variable (pp : PPar) (d L : ℕ)

/-- **The conditions of the terminal encoding**: the tag and the index in binary on `K₁` wires. -/
structure TOK : Prop where
  hT : 2 * d ≤ 2 ^ pp.K₁
  hI : d + L ≤ 2 ^ pp.K₁

/-- The work wires of the terminal: the tag, the attenuation flag, the scratch. -/
abbrev TWk := (MixW pp.K₁ 0 ⊕ Fin 1) ⊕ SW pp

/-- The wires of the terminal: the index, the work. -/
abbrev TWr := Fin pp.K₁ ⊕ TWk pp

/-- The wires of the terminal with a pool. -/
abbrev TWp (PT : Type*) := TWr pp ⊕ PT

/-- The terminal register at the parameters. -/
abbrev TRg := TRegF d L pp.K₁ pp.KW pp.Qn

variable {pp d L} [NeZero d]

omit [NeZero d] in
theorem TOK.hX (h : TOK pp d L) : Enum.card (Fin d) ≤ 2 ^ pp.K₁ := by
  have := h.hT; show d ≤ _; omega

theorem TOK.hXp (_h : TOK pp d L) : 0 < Enum.card (Fin d) := NeZero.pos d

omit [NeZero d] in
theorem TOK.hD (h : TOK pp d L) : Enum.card ((Fin d × Unit) × Bool) ≤ 2 ^ pp.K₁ := by
  have := h.hT
  show d * 1 * 2 ≤ _
  omega

omit [NeZero d] in
theorem TOK.hIdx (h : TOK pp d L) : Enum.card (Fin d ⊕ Fin L) ≤ 2 ^ pp.K₁ := h.hI

theorem TOK.hIp (_h : TOK pp d L) : 0 < Enum.card (Fin d ⊕ Fin L) := by
  have := NeZero.pos d; show 0 < d + L; omega

/-- The tag encoding of the terminal. -/
abbrev tTag (h : TOK pp d L) := tagNT pp d h.hX h.hXp

/-- **The encoding of the terminal work**: the tag, the attenuation flag, the scratch. -/
def twNE (h : TOK pp d L) : NumEnc (TWF d pp.K₁ pp.KW pp.Qn) (TWk pp) :=
  NumEnc.prod (NumEnc.prod (tTag h) boolLeaf) (scrNE pp)

/-- **The encoding of the terminal register**: the index number in binary, the work. -/
def tNE (h : TOK pp d L) : NumEnc (TRg pp d L) (TWr pp) :=
  NumEnc.prod (NumEnc.leaf (Fin d ⊕ Fin L) pp.K₁ h.hIdx h.hIp) (twNE h)

/-- The terminal encoding with a clean pool. -/
abbrev tE (h : TOK pp d L) (PT : Type*) [Fintype PT] := ((tNE h).addClean PT).E

variable (h : TOK pp d L) {PT : Type*} [Fintype PT] [DecidableEq PT]

omit [DecidableEq PT] in
theorem tg_idx (y : TRg pp d L) (j : Fin pp.K₁) :
    (tE h PT).enc y (Sum.inl (Sum.inl j)) = natBits pp.K₁ (Enum.equiv y.1) j := rfl

omit [DecidableEq PT] in
theorem tg_tag (y : TRg pp d L) (m : MixW pp.K₁ 0) :
    (tE h PT).enc y (Sum.inl (Sum.inr (Sum.inl (Sum.inl m)))) = (tTag h).E.enc y.2.1.1 m := rfl

omit [DecidableEq PT] in
theorem tg_out (y : TRg pp d L) (j : Fin pp.K₁) :
    (tE h PT).enc y (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))))) =
      natBits pp.K₁ y.2.1.1.1 j := rfl

omit [DecidableEq PT] in
theorem tg_fail (y : TRg pp d L) (j : Fin 1) :
    (tE h PT).enc y (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr j))))) =
      boolLeaf.E.enc y.2.1.1.2 j := rfl

omit [DecidableEq PT] in
theorem tg_att (y : TRg pp d L) (j : Fin 1) :
    (tE h PT).enc y (Sum.inl (Sum.inr (Sum.inl (Sum.inr j)))) = boolLeaf.E.enc y.2.1.2 j := rfl

omit [DecidableEq PT] in
theorem tg_scr (y : TRg pp d L) (w : SW pp) :
    (tE h PT).enc y (Sum.inl (Sum.inr (Sum.inr w))) = (scrNE pp).E.enc y.2.2 w := rfl

omit [DecidableEq PT] in
theorem tg_pool (y : TRg pp d L) (p : PT) : (tE h PT).enc y (Sum.inr p) = 0 := rfl

omit [DecidableEq PT] in
theorem tg_work (y : TRg pp d L) (w : TWk pp) :
    (tE h PT).enc y (Sum.inl (Sum.inr w)) = (twNE h).E.enc y.2 w := rfl

theorem twNE_zero : (twNE h).E.enc tw₀F = 0 := by
  funext w
  rcases w with (((((j | j) | j) | j) | w))
  · show natBits pp.K₁ 0 j = 0
    rw [natBits_zero_word]; rfl
  · exact Fin.elim0 j
  · show boolLeaf.E.enc false j = 0
    exact boolLeaf_false j
  · show boolLeaf.E.enc false j = 0
    exact boolLeaf_false j
  · show (scrNE pp).E.enc scr₀F w = 0
    rw [scrNE_zero]; rfl

/-- **The work is clean exactly when its wires are**. -/
theorem twNE_eq_zero_iff (z : TWF d pp.K₁ pp.KW pp.Qn) :
    (∀ w, (twNE h).E.enc z w = 0) ↔ z = tw₀F := by
  constructor
  · intro hz
    apply (twNE h).E.enc_injective
    rw [twNE_zero]
    funext w; exact hz w
  · rintro rfl w
    rw [twNE_zero]; rfl

end Reg

/-! ### The preparation -/

section Prep

variable (pp : PPar) (PT : Type*)

/-- The wires of the preparation's sub-register in the terminal wires: the tag, the scratch
words, the offset and flag; the pool. -/
def ιTF : PW (MixW pp.K₁ 0) pp ⊕ PT → TWp pp PT
  | Sum.inl (Sum.inl (Sum.inl m)) => Sum.inl (Sum.inr (Sum.inl (Sum.inl m)))
  | Sum.inl (Sum.inl (Sum.inr w)) => Sum.inl (Sum.inr (Sum.inr (Sum.inl w)))
  | Sum.inl (Sum.inr o) => Sum.inl (Sum.inr (Sum.inr (Sum.inr o)))
  | Sum.inr p => Sum.inr p

theorem ιTF_inj : Function.Injective (ιTF pp PT) := by
  rintro (((m | w) | o) | p) (((m' | w') | o') | p') e <;>
    simp only [ιTF, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e <;> rw [e]

/-- The wires of the preparation's sub-register. -/
def ιT : PW (MixW pp.K₁ 0) pp ⊕ PT ↪ TWp pp PT := ⟨ιTF pp PT, ιTF_inj pp PT⟩

variable {pp PT} {d L : ℕ} [NeZero d] (h : TOK pp d L) [Fintype PT] [DecidableEq PT]

omit [DecidableEq PT] in
theorem trm_prep_h1 (y : TRg pp d L) (w : PW (MixW pp.K₁ 0) pp ⊕ PT) :
    (tE h PT).enc y (ιT pp PT w) = (pEnc (tTag h) pp PT).enc (eTF y).2 w := by
  rcases w with (((m | w) | o) | p) <;> rfl

omit [DecidableEq PT] in
theorem trm_prep_h2 (y y' : TRg pp d L) (hyy : (eTF y).1 = (eTF y').1) (w : TWp pp PT)
    (hw : w ∉ Set.range (ιT pp PT)) : (tE h PT).enc y w = (tE h PT).enc y' w := by
  simp only [eTF, Equiv.coe_fn_mk, Prod.mk.injEq] at hyy
  obtain ⟨h1, h2⟩ := hyy
  rcases w with ((i | (((m | a) | (s | o)))) | p)
  · rw [tg_idx, tg_idx, h1]
  · exact absurd ⟨Sum.inl (Sum.inl (Sum.inl m)), rfl⟩ hw
  · rw [tg_att, tg_att, h2]
  · exact absurd ⟨Sum.inl (Sum.inl (Sum.inr s)), rfl⟩ hw
  · exact absurd ⟨Sum.inl (Sum.inr o), rfl⟩ hw
  · exact absurd ⟨Sum.inr p, rfl⟩ hw

theorem codeT_eq (d K : ℕ) [NeZero d] : codeT (d := d) (K₁ := K) = enumCode (Fin d × Bool) K := by
  refine zcode_eq_enumCode ?_
  rw [Enum.equiv_prod_val]
  rfl

/-- **The flagged column preparation of the terminal in elementary gates**, within the error of
the preparation. -/
theorem trm_prep_wimpl (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) (pc : PCore pp ↪ PT)
    (pa : PMixA pp pp.K₁ 0 ↪ PT) {T : Type*} (t₁ t₂ : T) :
    WImpl (tE h PT)
      ((pOps pp (MixW pp.K₁ 0) wd pc
        (pMixC pp pp.K₁ 0 (Enum.card Unit) (Enum.card ((Fin d × Unit) × Bool)) pa) t₁ t₂).map
          (EOp.map (ιT pp PT)))
      (WCirc.lift (eTF (d := d) (L := L))
        (stdPrepF (pp.famE hp hKh hb) (enumCode (Fin d × Bool) pp.K₁) t₁ t₂))
      (pErrS pp η) :=
  WImpl.liftPart eTF (ιT pp PT) (Classical.arbitrary _) (Classical.arbitrary _)
    (trm_prep_h1 h) (trm_prep_h2 h)
    (pOps_wimpl hp hKh hb hwd pc (tagEx_impl h.hX h.hXp h.hD pa) t₁ t₂)

end Prep

end Elem

end LinearQuerySynthesis
