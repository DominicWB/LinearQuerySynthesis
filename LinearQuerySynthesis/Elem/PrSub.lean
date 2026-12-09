/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.PrReg

/-!
# Gate-level interval preparations in elementary gates: the offset subtraction

The subtraction `O ↦ O - l mod Q` of `prepCircG` for general parameters, as in
`Elem/DenseSub.lean` (the let-program `subProg` and its specification are reused).

* `PPar.OK`: the conditions on the parameters used by the gates (the record codes fit in `K₂`
  bits, `q ≤ K₂`, `q < 2^{Kh}`).
* `pLF`, `pl₀`, `pSubC`, **`pSub_impl`**: the offset subtraction, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-- **The conditions on the parameters**: the record codes fit in `K₂` bits, `q ≤ K₂`, and the
widths `0, …, q` fit in `Kh` bits. -/
structure PPar.OK (pp : PPar) : Prop where
  hrec : (pp.Qn + 1) * (pp.Qn + 1) * pp.Bn ≤ 2 ^ pp.K₂
  qK : pp.q ≤ pp.K₂
  qKh : pp.q < 2 ^ pp.Kh

theorem PPar.OK.bBK {pp : PPar} (hp : pp.OK) : pp.bB ≤ pp.K₂ := by
  have h1 : pp.Bn ≤ 2 ^ pp.K₂ := (Nat.le_mul_of_pos_left _ (by positivity)).trans hp.hrec
  by_contra h
  have : 2 ^ pp.K₂ < 2 ^ pp.bB := Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact absurd h1 (by simp only [PPar.Bn]; omega)

section SubGate

variable (pp : PPar)

/-- The left end of the record word. -/
noncomputable abbrev pLF (w : Fin pp.KW → ZMod 2) : ℕ := lFld pp.K₂ pp.Qn pp.Bn (splitL w)

/-- The default left end. -/
noncomputable abbrev pl₀ : ℕ := lFld pp.K₂ pp.Qn pp.Bn (natBits pp.K₂ (2 ^ pp.K₂ - 1))

/-- The width of the offset update program. -/
abbrev pSubWd : ℕ := 3 * pp.K₂ + 4

/-- The number of work wires of the offset update. -/
def pSubG : ℕ := 2 + 6 * pSubWd pp ^ 2 * (3 * pp.K₂ + 3 * pp.q + 30)

theorem pSubG_pos : 0 < pSubG pp := by unfold pSubG; omega

/-- The ancillas of the offset update. -/
abbrev PSubA := Fin (pp.K₂ + pp.q) ⊕ ((Fin (pp.K₂ + pp.q) × Fin (pSubWd pp - 1)) ⊕ Fin (pSubG pp))

variable (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P]

/-- The bits read and written: the record part of the record word, then the offset. -/
def pSubInF (j : Fin (pp.K₂ + pp.q)) : PW WT pp ⊕ P :=
  if h : (j : ℕ) < pp.K₂ then
    Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.castAdd (pp.Kh + pp.b) ⟨j, h⟩)))))
  else Sum.inl (Sum.inr (Sum.inl ⟨j - pp.K₂, by omega⟩))

omit [DecidableEq P] [Fintype P] [Fintype WT] [DecidableEq WT] in
theorem pSubInF_inj : Function.Injective (pSubInF pp WT (P := P)) := by
  intro j j' h
  have := j.2
  have := j'.2
  unfold pSubInF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- The bits read and written. -/
def pSubIn : Fin (pp.K₂ + pp.q) ↪ PW WT pp ⊕ P := ⟨pSubInF pp WT, pSubInF_inj pp WT⟩

variable (pa : PSubA pp ↪ P)

/-- **The offset subtraction circuit.** -/
noncomputable def pSubRC : RCirc (PW WT pp ⊕ P) :=
  wordPermRC (pSubWd pp) (pSubIn pp WT)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, pSubG_pos pp⟩))))
    (subProg pp.K₂ pp.q ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) ((pp.Qn + 1) * pp.Bn) (pl₀ pp) true)
    (subProg pp.K₂ pp.q ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) ((pp.Qn + 1) * pp.Bn) (pl₀ pp) false)
    (subO pp.K₂ pp.q) (subO pp.K₂ pp.q)

/-- The offset subtraction in elementary gates. -/
noncomputable def pSubC : ECirc (PW WT pp ⊕ P) := RCirc.lower (pSubRC pp WT pa)

variable {pp WT}

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pSubIn_lo {j : Fin (pp.K₂ + pp.q)} (h : (j : ℕ) < pp.K₂) :
    pSubIn pp WT (P := P) j =
      Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.castAdd (pp.Kh + pp.b) ⟨j, h⟩))))) := by
  show pSubInF pp WT j = _
  rw [pSubInF, dite_eq_left h]

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pSubIn_hi {j : Fin (pp.K₂ + pp.q)} (h : ¬ (j : ℕ) < pp.K₂) :
    pSubIn pp WT (P := P) j = Sum.inl (Sum.inr (Sum.inl ⟨j - pp.K₂, by omega⟩)) := by
  show pSubInF pp WT j = _
  rw [pSubInF, dite_eq_right h]

variable {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
theorem pSub_bits (y : PRg Tg pp) (u : ℕ) (hu : u < pp.K₂ + pp.q) :
    bitsZ (fun i => (pEnc NT pp P).enc y (pSubIn pp WT i)) u =
      if h : u < pp.K₂ then ((natBits pp.K₂ (bitsNat (splitL y.1.2.2.1)) ⟨u, h⟩).val : ℤ)
      else ((natBits pp.q y.2.1.val ⟨u - pp.K₂, by omega⟩).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  by_cases h : u < pp.K₂
  · rw [dite_eq_left h]
    show (((pEnc NT pp P).enc y (pSubIn pp WT ⟨u, hu⟩)).val : ℤ) = _
    rw [pSubIn_lo (show ((⟨u, hu⟩ : Fin _) : ℕ) < pp.K₂ from h), pg_rec, natBits_bitsNat]
    rfl
  · rw [dite_eq_right h]
    show (((pEnc NT pp P).enc y (pSubIn pp WT ⟨u, hu⟩)).val : ℤ) = _
    rw [pSubIn_hi (show ¬ ((⟨u, hu⟩ : Fin _) : ℕ) < pp.K₂ from h)]
    rfl

theorem pm_le_N : (pp.Qn + 1) * pp.Bn ≤ (pp.Qn + 1) * (pp.Qn + 1) * pp.Bn := by
  rw [mul_comm (pp.Qn + 1) (pp.Qn + 1), mul_assoc]
  exact Nat.le_mul_of_pos_left _ (by omega)

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
/-- **The offset update program computes the bits of an updated register**: of `y'` with the
record and flag of `y` and the offset `O - L mod Q` (forward) or `O + L mod Q` (inverse). -/
theorem pSubBits (hp : pp.OK) (fwd : Bool) (y y' : PRg Tg pp) (h1 : y'.1 = y.1)
    (hoff : (y'.2.1 : ℕ) = (if fwd then y.2.1.val + pp.Qn - pLF pp y.1.2.2.1
      else y.2.1.val + pLF pp y.1.2.2.1) % pp.Qn) :
    ProgBits (pSubWd pp)
      (subProg pp.K₂ pp.q ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) ((pp.Qn + 1) * pp.Bn) (pl₀ pp) fwd)
      (subO pp.K₂ pp.q)
      (fun i => (pEnc NT pp P).enc y (pSubIn pp WT i))
      (fun i => (pEnc NT pp P).enc y' (pSubIn pp WT i)) := by
  set b := fun i => (pEnc NT pp P).enc y (pSubIn pp WT i) with hb
  set R := bitsNat (splitL y.1.2.2.1) with hR
  have hRlt : R < 2 ^ pp.K₂ := bitsNat_lt (splitL y.1.2.2.1)
  have hQn : pp.Qn = 2 ^ pp.q := rfl
  have hO := y.2.1.2
  have hrec := hp.hrec
  have hLF : pLF pp y.1.2.2.1 = if R < (pp.Qn + 1) * (pp.Qn + 1) * pp.Bn
      then R / ((pp.Qn + 1) * pp.Bn) else pl₀ pp := lFld_eq hrec _
  obtain ⟨hLets, h5⟩ := subProg_spec fwd hrec (by positivity) (pm_le_N.trans hrec) hp.qK
    (lFld_le (Q := pp.Qn) (B := pp.Bn) _) hRlt hO
    (fun hRN => by
      have : R / ((pp.Qn + 1) * pp.Bn) < pp.Qn + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc R < (pp.Qn + 1) * (pp.Qn + 1) * pp.Bn := hRN
          _ = (pp.Qn + 1) * ((pp.Qn + 1) * pp.Bn) := by ring
      omega)
    (bitsZ_bounds b)
    (fun j => by rw [zero_add, pSub_bits y j (by have := j.2; omega), dite_eq_left j.2])
    (fun j => by
      rw [pSub_bits y (pp.K₂ + j) (by have := j.2; omega),
        dite_eq_right (show ¬ pp.K₂ + (j : ℕ) < pp.K₂ by omega)]
      congr 3; ext; simp)
  have hlen : (subProg pp.K₂ pp.q ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn)
      ((pp.Qn + 1) * pp.Bn) (pl₀ pp) fwd).length = 6 := rfl
  refine ⟨hLets, fun j => ?_⟩
  have hj := j.2
  by_cases h : (j : ℕ) < pp.K₂
  · have hO' : subO pp.K₂ pp.q j = ((j : ℕ), 0) := by rw [subO, ite_eq_left h]
    rw [hO']
    have hv := letsEval_lt (subProg pp.K₂ pp.q ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn)
      ((pp.Qn + 1) * pp.Bn) (pl₀ pp) fwd) (bitsZ b) (pp.K₂ + pp.q)
      (show (j : ℕ) < pp.K₂ + pp.q from hj)
    rw [hv, pSub_bits y j hj, dite_eq_left h]
    refine ⟨by rw [hlen]; omega, by unfold pSubWd; omega, by positivity, ?_⟩
    rw [Int.toNat_natCast, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    show _ = ((pEnc NT pp P).enc y' (pSubIn pp WT j)).val
    rw [pSubIn_lo h, pg_rec, h1, natBits_bitsNat]
    rfl
  · have hO' : subO pp.K₂ pp.q j = (pp.K₂ + pp.q + 5, (j : ℕ) - pp.K₂) := by
      rw [subO, ite_eq_right h]
    rw [hO', h5]
    have hL : (if R < (pp.Qn + 1) * (pp.Qn + 1) * pp.Bn then R / ((pp.Qn + 1) * pp.Bn)
        else pl₀ pp) ≤ pp.Qn := by rw [← hLF]; exact lFld_le _
    have hval : (if fwd then (y.2.1.val : ℤ) - ((if R < (pp.Qn + 1) * (pp.Qn + 1) * pp.Bn then
        R / ((pp.Qn + 1) * pp.Bn) else pl₀ pp : ℕ) : ℤ) + 2 ^ pp.q
        else (y.2.1.val : ℤ) + ((if R < (pp.Qn + 1) * (pp.Qn + 1) * pp.Bn then
        R / ((pp.Qn + 1) * pp.Bn) else pl₀ pp : ℕ) : ℤ)) =
        ((if fwd then y.2.1.val + pp.Qn - pLF pp y.1.2.2.1
          else y.2.1.val + pLF pp y.1.2.2.1 : ℕ) : ℤ) := by
      rw [hLF]
      cases fwd
      · simp
      · simp only [ite_true]
        rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hval]
    refine ⟨by rw [hlen]; omega, by unfold pSubWd; have := hp.qK; omega, by positivity, ?_⟩
    rw [Int.toNat_natCast]
    show _ = ((pEnc NT pp P).enc y' (pSubIn pp WT j)).val
    rw [pSubIn_hi h, pg_off, natBits_apply, Nat.mod_eq_of_lt y'.2.1.2, hoff,
      bit_mod_pow _ (show (j : ℕ) - pp.K₂ < pp.q by omega)]

omit [Fintype Tg] [DecidableEq Tg] in
theorem pSubPermg_off (y : PRg Tg pp) :
    ((subPermg (Tg := Tg) (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn) (pLF pp) y).2.1 : ℕ) =
      (y.2.1.val + pp.Qn - pLF pp y.1.2.2.1) % pp.Qn := by
  show ((y.2.1 - Fin.ofNat pp.Qn (pLF pp y.1.2.2.1) : Fin pp.Qn) : ℕ) = _
  have hL : pLF pp y.1.2.2.1 ≤ pp.Qn := lFld_le _
  obtain ⟨L, hLd⟩ : ∃ L, L = pLF pp y.1.2.2.1 := ⟨_, rfl⟩
  rw [← hLd] at hL ⊢
  rw [Fin.sub_def]
  simp only [Fin.val_ofNat]
  rcases Nat.lt_or_ge L pp.Qn with h | h
  · rw [Nat.mod_eq_of_lt h]
    congr 1; omega
  · have he : L = pp.Qn := le_antisymm hL h
    rw [he, Nat.mod_self, Nat.sub_zero, Nat.add_sub_cancel, Nat.add_mod_left]

/-- **The offset subtraction of `prepCircG`, exactly.** -/
theorem pSub_impl (hp : pp.OK) : Impl (pEnc NT pp P) (ECirc.eval (pSubC pp WT pa))
    (permMat (subPermg (Tg := Tg) (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn) (pLF pp))) 0 := by
  have hl : ∀ j, ∃ g, pSubIn pp WT (P := P) j = Sum.inl g := fun j => by
    by_cases h1 : (j : ℕ) < pp.K₂
    · exact ⟨_, pSubIn_lo h1⟩
    · exact ⟨_, pSubIn_hi h1⟩
  have hinj : Function.Injective (Sum.elim (pSubIn pp WT (P := P))
      (Sum.elim (⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩ :
        Fin (pp.K₂ + pp.q) ↪ PW WT pp ⊕ P)
        (Sum.elim (fun p => (Sum.inr (pa (Sum.inr (Sum.inl p))) : PW WT pp ⊕ P))
          (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(pSubIn pp WT).injective h]
    all_goals first
      | (obtain ⟨g, hg⟩ := hl i; rw [hg] at h; exact absurd h (by simp))
      | (obtain ⟨g, hg⟩ := hl i'; rw [hg] at h; exact absurd h (by simp))
      | (have := pa.injective (Sum.inr_injective h); simp at this; try rw [this])
  have hG : ∀ fwd : Bool, 2 + 6 * pSubWd pp ^ 2 * letsSize (subProg pp.K₂ pp.q
      ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) ((pp.Qn + 1) * pp.Bn) (pl₀ pp) fwd) ≤ pSubG pp :=
    fun fwd => by
      have := letsSize_subProg pp.K₂ pp.q ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn)
        ((pp.Qn + 1) * pp.Bn) (pl₀ pp) fwd
      unfold pSubG
      have h6 : 6 * pSubWd pp ^ 2 * letsSize (subProg pp.K₂ pp.q
          ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) ((pp.Qn + 1) * pp.Bn) (pl₀ pp) fwd) ≤
          6 * pSubWd pp ^ 2 * (3 * pp.K₂ + 3 * pp.q + 30) := Nat.mul_le_mul_left _ this
      omega
  unfold pSubC pSubRC
  refine Impl.of_wordPerm (by unfold pSubWd; omega) hinj (subProg_ok _ _ _ _ _ _)
    (subProg_ok _ _ _ _ _ _) (hG true) (hG false) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun y w hw => ?_) (fun y => pSubBits hp true y _ rfl (pSubPermg_off y))
    (fun y => ?_)
  · rcases w with (((j | j | j | j) | (j | j)) | p)
    · rfl
    · rfl
    · rfl
    · rfl
    · refine absurd ?_ (hw ⟨pp.K₂ + j, by omega⟩)
      rw [pSubIn_hi (by simp)]
      congr 3; ext; simp
    · rfl
    · rfl
  · refine pSubBits hp false _ y rfl ?_
    have h2 : (subPermg (Tg := Tg) (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn) (pLF pp) y).1 =
      y.1 := rfl
    simp only [ite_false, Bool.false_eq_true]
    rw [h2]
    show y.2.1.val = ((y.2.1 - Fin.ofNat pp.Qn (pLF pp y.1.2.2.1) : Fin pp.Qn).val +
      pLF pp y.1.2.2.1) % pp.Qn
    have h3 := congrArg Fin.val (sub_add_cancel y.2.1 (Fin.ofNat pp.Qn (pLF pp y.1.2.2.1)))
    rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod] at h3
    exact h3.symm

end SubGate

end Elem

end LinearQuerySynthesis
