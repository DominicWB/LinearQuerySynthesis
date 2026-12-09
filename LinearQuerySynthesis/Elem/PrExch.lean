/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.PrU3

/-!
# Gate-level interval preparations in elementary gates: the label exchange, binary tags

The last gate of `prepCircG`, the exchange `decGateg code` of the logical target with the label
word, for a logical target stored as the binary number of its enumeration (`NumEnc.leaf`) and the
binary code `enumCode`. The codes of the construction are `zcode` shifted at a clean label of
number `0` (`zcode_eq_enumCode`), so they are `enumCode`.

* `zcode_eq_enumCode`, **`decFun_enumCode`**: the exchange for the binary code.
* `pDecRC`, **`pDecR_impl`**: the exchange program `decProg K₁ (card Tg)` on the target and label
  wires, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The binary code -/

section Codes

variable {α : Type*} [Enum α] {K : ℕ}

/-- **A code shifted at a label of number `0` is the binary code.** -/
theorem zcode_eq_enumCode {a₀ : α} (h : (Enum.equiv a₀ : ℕ) = 0) :
    zcode α K a₀ = enumCode α K := by
  funext a j
  simp only [zcode, enumCode, Pi.add_apply, h, natBits_zero_word, Pi.zero_apply, add_zero]

/-- **The exchange with the binary code**: a word codes a label exactly when its number is below
the number of labels. -/
theorem decFun_enumCode (hD : Enum.card α ≤ 2 ^ K) (t : α) (w : Fin K → ZMod 2) :
    decFun ⟨enumCode α K, enumCode_injective hD⟩ (t, w) =
      if h : bitsNat w < Enum.card α then (Enum.equiv.symm ⟨bitsNat w, h⟩, enumCode α K t)
      else (t, w) := by
  classical
  unfold decFun
  by_cases h : bitsNat w < Enum.card α
  · have hex : ∃ t', (⟨enumCode α K, enumCode_injective hD⟩ : α ↪ _) t' = (t, w).2 :=
      ⟨Enum.equiv.symm ⟨bitsNat w, h⟩, by
        show natBits K (Enum.equiv (Enum.equiv.symm ⟨bitsNat w, h⟩) : ℕ) = w
        rw [Equiv.apply_symm_apply]; exact natBits_bitsNat w⟩
    rw [dite_eq_left hex, dite_eq_left h]
    have hch := hex.choose_spec
    have : hex.choose = Enum.equiv.symm ⟨bitsNat w, h⟩ :=
      enumCode_injective hD (hch.trans (by
        show w = natBits K (Enum.equiv (Enum.equiv.symm ⟨bitsNat w, h⟩) : ℕ)
        rw [Equiv.apply_symm_apply]; exact (natBits_bitsNat w).symm))
    rw [this]; rfl
  · have hex : ¬ ∃ t', (⟨enumCode α K, enumCode_injective hD⟩ : α ↪ _) t' = (t, w).2 := by
      rintro ⟨t', ht'⟩
      apply h
      have e : w = natBits K (Enum.equiv t' : ℕ) := ht'.symm
      rw [e, bitsNat_natBits ((Enum.equiv t').2.trans_le hD)]
      exact (Enum.equiv t').2
    rw [dite_eq_right hex, dite_eq_right h]

end Codes

/-! ### The exchange for binary tags -/

section DecR

variable (pp : PPar)

/-- The width of the exchange program. -/
abbrev pDecWd : ℕ := pp.K₁ + 4

/-- The number of work wires of the exchange. -/
def pDecG : ℕ := 2 + 6 * pDecWd pp ^ 2 * (6 * pp.K₁ + 13)

theorem pDecG_pos : 0 < pDecG pp := by unfold pDecG; omega

/-- The ancillas of the exchange: copies, padding, work. -/
abbrev PDecA := Fin (pp.K₁ + pp.K₁) ⊕ ((Fin (pp.K₁ + pp.K₁) × Fin (pDecWd pp - 1)) ⊕ Fin (pDecG pp))

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The bits read and written: the target, then the label word. -/
def pDecInF (q : Fin (pp.K₁ + pp.K₁)) : PW (Fin pp.K₁) pp ⊕ P :=
  if h : (q : ℕ) < pp.K₁ then Sum.inl (Sum.inl (Sum.inl ⟨q, h⟩))
  else Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨q - pp.K₁, by omega⟩)))

omit [DecidableEq P] [Fintype P] in
theorem pDecInF_inj : Function.Injective (pDecInF pp (P := P)) := by
  intro q q' h
  have := q.2
  have := q'.2
  unfold pDecInF at h
  split_ifs at h <;> simp at h <;> ext <;> omega

/-- The bits read and written. -/
def pDecIn : Fin (pp.K₁ + pp.K₁) ↪ PW (Fin pp.K₁) pp ⊕ P := ⟨pDecInF pp, pDecInF_inj pp⟩

variable (D : ℕ) (pa : PDecA pp ↪ P)

/-- **The exchange circuit** for `D` labels. -/
def pDecRC : RCirc (PW (Fin pp.K₁) pp ⊕ P) :=
  wordPermRC (pDecWd pp) (pDecIn pp)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, pDecG_pos pp⟩)))) (decProg pp.K₁ D) (decProg pp.K₁ D)
    (decO pp.K₁) (decO pp.K₁)

/-- The exchange in elementary gates. -/
def pDecC : ECirc (PW (Fin pp.K₁) pp ⊕ P) := RCirc.lower (pDecRC pp D pa)

variable {pp D}

omit [Fintype P] [DecidableEq P] in
theorem pDecIn_lo {q : Fin (pp.K₁ + pp.K₁)} (h : (q : ℕ) < pp.K₁) :
    pDecIn pp (P := P) q = Sum.inl (Sum.inl (Sum.inl ⟨q, h⟩)) := by
  show pDecInF pp q = _
  rw [pDecInF, dite_eq_left h]

omit [Fintype P] [DecidableEq P] in
theorem pDecIn_hi {q : Fin (pp.K₁ + pp.K₁)} (h : ¬ (q : ℕ) < pp.K₁) :
    pDecIn pp (P := P) q = Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨q - pp.K₁, by omega⟩))) := by
  show pDecInF pp q = _
  rw [pDecInF, dite_eq_right h]

variable {Tg : Type*} [Fintype Tg] [DecidableEq Tg] [Enum Tg] (hc : Enum.card Tg ≤ 2 ^ pp.K₁)
  (hpos : 0 < Enum.card Tg)

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
/-- The values of the exchanged bits. -/
theorem pDec_bits (y : PRg Tg pp) (u : ℕ) (hu : u < pp.K₁ + pp.K₁) :
    bitsZ (fun i => (pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P).enc y (pDecIn pp i)) u =
      if h : u < pp.K₁ then ((natBits pp.K₁ (Enum.equiv y.1.1 : ℕ) ⟨u, h⟩).val : ℤ)
      else ((natBits pp.K₁ (bitsNat y.1.2.1) ⟨u - pp.K₁, by omega⟩).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  by_cases h : u < pp.K₁
  · rw [dite_eq_left h]
    show (((pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P).enc y (pDecIn pp ⟨u, hu⟩)).val : ℤ) = _
    rw [pDecIn_lo (show ((⟨u, hu⟩ : Fin _) : ℕ) < pp.K₁ from h)]
    rfl
  · rw [dite_eq_right h]
    show (((pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P).enc y (pDecIn pp ⟨u, hu⟩)).val : ℤ) = _
    rw [pDecIn_hi (show ¬ ((⟨u, hu⟩ : Fin _) : ℕ) < pp.K₁ from h), pg_lab, natBits_bitsNat]

omit [Fintype Tg] [DecidableEq Tg] in
/-- The exchange on the register. -/
theorem pDecPermg_apply (y : PRg Tg pp) :
    decPermg (K₂ := pp.KW) (Q := pp.Qn) ⟨enumCode Tg pp.K₁, enumCode_injective hc⟩ y =
      ((if h : bitsNat y.1.2.1 < Enum.card Tg then Enum.equiv.symm ⟨bitsNat y.1.2.1, h⟩
          else y.1.1,
        (if bitsNat y.1.2.1 < Enum.card Tg then enumCode Tg pp.K₁ y.1.1 else y.1.2.1, y.1.2.2)),
        y.2) := by
  show decPermFung _ y = _
  rw [decPermFung, decFun_enumCode hc]
  by_cases h : bitsNat y.1.2.1 < Enum.card Tg
  · rw [dite_eq_left h, dite_eq_left h, ite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, ite_eq_right h]

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
/-- **The exchange program computes the bits of the exchanged register.** -/
theorem pDecBits (y : PRg Tg pp) :
    ProgBits (pDecWd pp) (decProg pp.K₁ (Enum.card Tg)) (decO pp.K₁)
      (fun i => (pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P).enc y (pDecIn pp i))
      (fun i => (pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P).enc
        (decPermg (K₂ := pp.KW) (Q := pp.Qn) ⟨enumCode Tg pp.K₁, enumCode_injective hc⟩ y)
        (pDecIn pp i)) := by
  set b := fun i => (pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P).enc y (pDecIn pp i) with hb
  have ht : (Enum.equiv y.1.1 : ℕ) < 2 ^ pp.K₁ := (Enum.equiv y.1.1).2.trans_le hc
  have hw := bitsNat_lt y.1.2.1
  obtain ⟨hLets, h3, h4⟩ := decProg_spec hc ht hw (bitsZ_bounds b)
    (fun j => by
      rw [zero_add, pDec_bits hc hpos y j (by have := j.2; omega), dite_eq_left j.2])
    (fun j => by
      rw [pDec_bits hc hpos y (pp.K₁ + j) (by have := j.2; omega),
        dite_eq_right (show ¬ pp.K₁ + (j : ℕ) < pp.K₁ by omega)]
      congr 3; ext; simp)
  have hlen : (decProg pp.K₁ (Enum.card Tg)).length = 5 := rfl
  refine ⟨hLets, fun q => ?_⟩
  have hq := q.2
  rw [pDecPermg_apply hc]
  by_cases h1 : (q : ℕ) < pp.K₁
  · have hO : decO pp.K₁ q = (pp.K₁ + pp.K₁ + 3, (q : ℕ)) := by rw [decO, ite_eq_left h1]
    rw [hO, h3]
    refine ⟨by rw [hlen]; omega, by unfold pDecWd; omega, by positivity, ?_⟩
    rw [Int.toNat_natCast]
    show _ = ((pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P).enc _ (pDecIn pp q)).val
    rw [pDecIn_lo h1, pg_tag, NumEnc.leaf_enc, natBits_apply]
    by_cases hcw : bitsNat y.1.2.1 < Enum.card Tg
    · simp only [hcw, ite_true, dite_true, Equiv.apply_symm_apply]
      rw [Nat.mod_eq_of_lt hw]
    · simp only [hcw, ite_false, dite_false]
      rw [Nat.mod_eq_of_lt ht]
  · have hO : decO pp.K₁ q = (pp.K₁ + pp.K₁ + 4, (q : ℕ) - pp.K₁) := by
      rw [decO, ite_eq_right h1]
    rw [hO, h4]
    refine ⟨by rw [hlen]; omega, by unfold pDecWd; omega, by positivity, ?_⟩
    rw [Int.toNat_natCast]
    show _ = ((pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P).enc _ (pDecIn pp q)).val
    rw [pDecIn_hi h1, pg_lab]
    by_cases hcw : bitsNat y.1.2.1 < Enum.card Tg
    · simp only [hcw, ite_true]
      rw [enumCode, natBits_apply, Nat.mod_eq_of_lt ht]
    · simp only [hcw, ite_false]
      conv_rhs => rw [← natBits_bitsNat y.1.2.1]
      rw [natBits_apply, Nat.mod_eq_of_lt hw]

omit [Fintype Tg] [DecidableEq Tg] in
theorem pDecPermg_invol (y : PRg Tg pp) :
    decPermg (K₂ := pp.KW) (Q := pp.Qn) ⟨enumCode Tg pp.K₁, enumCode_injective hc⟩
      (decPermg (K₂ := pp.KW) (Q := pp.Qn) ⟨enumCode Tg pp.K₁, enumCode_injective hc⟩
        y) = y :=
  decPermFung_invol _ y

/-- **The label exchange with the binary code, for a binary target, exactly.** -/
theorem pDecR_impl :
    Impl (pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P) (ECirc.eval (pDecC pp (Enum.card Tg) pa))
      (decGateg (K₂ := pp.KW) (Q := pp.Qn) (enumCode Tg pp.K₁)) 0 := by
  rw [decGateg_eq (enumCode Tg pp.K₁) (enumCode_injective hc)]
  have hl : ∀ q, ∃ g, pDecIn pp (P := P) q = Sum.inl g := fun q => by
    by_cases h1 : (q : ℕ) < pp.K₁
    · exact ⟨_, pDecIn_lo h1⟩
    · exact ⟨_, pDecIn_hi h1⟩
  have hinj : Function.Injective (Sum.elim (pDecIn pp (P := P))
      (Sum.elim (⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩ :
        Fin (pp.K₁ + pp.K₁) ↪ PW (Fin pp.K₁) pp ⊕ P)
        (Sum.elim (fun p => (Sum.inr (pa (Sum.inr (Sum.inl p))) : PW (Fin pp.K₁) pp ⊕ P))
          (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(pDecIn pp).injective h]
    all_goals first
      | (obtain ⟨g, hg⟩ := hl i; rw [hg] at h; exact absurd h (by simp))
      | (obtain ⟨g, hg⟩ := hl i'; rw [hg] at h; exact absurd h (by simp))
      | (have := pa.injective (Sum.inr_injective h); simp at this; try rw [this])
  have hG : 2 + 6 * pDecWd pp ^ 2 * letsSize (decProg pp.K₁ (Enum.card Tg)) ≤ pDecG pp := by
    rw [letsSize_decProg]; rfl
  unfold pDecC pDecRC
  refine Impl.of_wordPerm (by unfold pDecWd; omega) hinj (decProg_ok _ _) (decProg_ok _ _) hG hG
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun y w hw => ?_)
    (fun y => pDecBits hc hpos y) (fun y => ?_)
  · rw [pDecPermg_apply hc]
    rcases w with (((j | j | j | j) | (j | j)) | p)
    · exact absurd (pDecIn_lo (P := P) (q := ⟨j, by omega⟩) j.2) (hw _)
    · refine absurd ?_ (hw ⟨pp.K₁ + j, by omega⟩)
      rw [pDecIn_hi (by simp)]
      congr 4; ext; simp
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · have := pDecBits (P := P) hc hpos (decPermg (K₂ := pp.KW) (Q := pp.Qn)
      ⟨enumCode Tg pp.K₁, enumCode_injective hc⟩ y)
    rwa [pDecPermg_invol hc y] at this

end DecR

end Elem

end LinearQuerySynthesis
