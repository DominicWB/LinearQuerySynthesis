/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.PrUAlg

/-!
# Gate-level interval preparations in elementary gates: the Hadamards on the low bits

For general parameters, as in `Elem/DenseU.lean` (the mask-flip block `xorEs` is reused).

* **`pXor_impl`**: the mask flip `pXorY` of the offset bits below the width, exactly.
* **`pHh_impl`**: the Hadamards on the low bits `pGHh` (`V^{†⊗q}`, the mask flip, `V^{⊗q}`),
  exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section XorGate

variable (pp : PPar)

/-- The width of the mask-flip block. -/
abbrev pXWd : ℕ := pp.Kh + 3

/-- The number of work wires of the mask flip. -/
def pXG : ℕ := 2 + 6 * pXWd pp ^ 2 * (pp.q * (6 * pp.Kh + 17))

theorem pXG_pos : 0 < pXG pp := by unfold pXG; omega

/-- The ancillas of the mask flip: copies, padding, work. -/
abbrev PXorA := Fin (pp.Kh + pp.q) ⊕ ((Fin (pp.Kh + pp.q) × Fin (pXWd pp - 1)) ⊕ Fin (pXG pp))

variable (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P]

/-- The width bits of the gate fields, then the offset. -/
def pXInF (i : Fin (pp.Kh + pp.q)) : PW WT pp ⊕ P :=
  if h : (i : ℕ) < pp.Kh then
    Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.natAdd pp.K₂ (Fin.castAdd pp.b ⟨i, h⟩))))))
  else Sum.inl (Sum.inr (Sum.inl ⟨i - pp.Kh, by omega⟩))

omit [DecidableEq P] [Fintype P] [Fintype WT] [DecidableEq WT] in
theorem pXInF_inj : Function.Injective (pXInF pp WT (P := P)) := by
  intro i i' h
  have := i.2
  have := i'.2
  unfold pXInF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- The bits read and written by the mask flip. -/
def pXIn : Fin (pp.Kh + pp.q) ↪ PW WT pp ⊕ P := ⟨pXInF pp WT, pXInF_inj pp WT⟩

variable (pa : PXorA pp ↪ P)

/-- **The mask flip circuit.** -/
noncomputable def pXorRC : RCirc (PW WT pp ⊕ P) :=
  wordPermRC (pXWd pp) (pXIn pp WT)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, pXG_pos pp⟩))))
    (xorEs pp.Kh pp.q) (xorEs pp.Kh pp.q) (xorO pp.Kh pp.q) (xorO pp.Kh pp.q)

/-- The mask flip in elementary gates. -/
noncomputable def pXorC : ECirc (PW WT pp ⊕ P) := RCirc.lower (pXorRC pp WT pa)

variable {pp WT}

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pXIn_lo {i : Fin (pp.Kh + pp.q)} (h : (i : ℕ) < pp.Kh) :
    pXIn pp WT (P := P) i = Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl
      (Fin.natAdd pp.K₂ (Fin.castAdd pp.b ⟨i, h⟩)))))) := by
  show pXInF pp WT i = _
  rw [pXInF, dite_eq_left h]

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pXIn_hi {i : Fin (pp.Kh + pp.q)} (h : ¬ (i : ℕ) < pp.Kh) :
    pXIn pp WT (P := P) i = Sum.inl (Sum.inr (Sum.inl ⟨i - pp.Kh, by omega⟩)) := by
  show pXInF pp WT i = _
  rw [pXInF, dite_eq_right h]

variable {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

omit [DecidableEq WT] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
theorem pX_bits (y : PRg Tg pp) (u : ℕ) (hu : u < pp.Kh + pp.q) :
    bitsZ (fun i => (pEnc NT pp P).enc y (pXIn pp WT i)) u =
      if h : u < pp.Kh then ((natBits pp.Kh (pHW Tg pp y.1) ⟨u, h⟩).val : ℤ)
      else ((natBits pp.q y.2.1.val ⟨u - pp.Kh, by omega⟩).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  by_cases h : u < pp.Kh
  · rw [dite_eq_left h]
    show (((pEnc NT pp P).enc y (pXIn pp WT ⟨u, hu⟩)).val : ℤ) = _
    rw [pXIn_lo (show ((⟨u, hu⟩ : Fin _) : ℕ) < pp.Kh from h), pg_rec, pHW, hFldG,
      natBits_bitsNat]
    rfl
  · rw [dite_eq_right h]
    show (((pEnc NT pp P).enc y (pXIn pp WT ⟨u, hu⟩)).val : ℤ) = _
    rw [pXIn_hi (show ¬ ((⟨u, hu⟩ : Fin _) : ℕ) < pp.Kh from h)]
    rfl

omit [Fintype Tg] [DecidableEq Tg] in
theorem pHW_lt (c : PCt Tg pp) : pHW Tg pp c < 2 ^ pp.Kh := bitsNat_lt _

omit [Fintype Tg] [DecidableEq Tg] in
/-- The offset bits of the flipped register. -/
theorem pXorY_off_bits (y : PRg Tg pp) (j : Fin pp.q) :
    natBits pp.q (pXorY Tg pp y).2.1.val j =
      natBits pp.q y.2.1.val j + maskW pp.q (pHW Tg pp y.1) j := by
  have e1 : ∀ v : Fin (2 ^ pp.q), natBits pp.q v.val = (wordEquiv pp.q).symm v := fun v => by
    rw [natBits, Fin.ofNat_val_eq_self]
  rw [e1, e1]
  show (wordEquiv pp.q).symm (wordEquiv pp.q _) j = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [DecidableEq WT] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
/-- **The mask-flip block computes the bits of the flipped register.** -/
theorem pXBits (hp : pp.OK) (y : PRg Tg pp) :
    ProgBits (pXWd pp) (xorEs pp.Kh pp.q) (xorO pp.Kh pp.q)
      (fun i => (pEnc NT pp P).enc y (pXIn pp WT i))
      (fun i => (pEnc NT pp P).enc (pXorY Tg pp y) (pXIn pp WT i)) := by
  set b := fun i => (pEnc NT pp P).enc y (pXIn pp WT i) with hb
  obtain ⟨hLets, h2⟩ := xorEs_spec hp.qKh (pHW_lt y.1) (bitsZ_bounds b)
    (fun j => by rw [zero_add, pX_bits y j (by have := j.2; omega), dite_eq_left j.2])
  have hlen : (xorEs pp.Kh pp.q).length = pp.q := by simp [xorEs]
  refine ⟨hLets, fun i => ?_⟩
  have hi := i.2
  by_cases h : (i : ℕ) < pp.Kh
  · have hO : xorO pp.Kh pp.q i = ((i : ℕ), 0) := by rw [xorO, ite_eq_left h]
    rw [hO]
    have hv := letsEval_lt (xorEs pp.Kh pp.q) (bitsZ b) (pp.Kh + pp.q)
      (show (i : ℕ) < pp.Kh + pp.q from hi)
    rw [hv, pX_bits y i hi, dite_eq_left h]
    refine ⟨by rw [hlen]; omega, by unfold pXWd; omega, by positivity, ?_⟩
    rw [Int.toNat_natCast, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    show _ = ((pEnc NT pp P).enc (pXorY Tg pp y) (pXIn pp WT i)).val
    rw [pXIn_lo h, pg_rec]
    show _ = ((y.1.2.2.1 (Fin.natAdd pp.K₂ (Fin.castAdd pp.b ⟨i, h⟩))).val)
    rw [pHW, hFldG, natBits_bitsNat]
    rfl
  · have hO : xorO pp.Kh pp.q i = (pp.Kh + pp.q + ((i : ℕ) - pp.Kh), 0) := by
      rw [xorO, ite_eq_right h]
    rw [hO]
    have hj : (i : ℕ) - pp.Kh < pp.q := by omega
    have hv := h2 ⟨(i : ℕ) - pp.Kh, hj⟩
    simp only at hv
    rw [hv]
    have hvb : bitsZ b (pp.Kh + ((i : ℕ) - pp.Kh)) =
        ((natBits pp.q y.2.1.val ⟨(i : ℕ) - pp.Kh, hj⟩).val : ℤ) := by
      rw [pX_bits y _ (by omega), dite_eq_right (by omega)]
      congr 3; ext; simp
    rw [hvb]
    have hz := zmod_two_cases (natBits pp.q y.2.1.val ⟨(i : ℕ) - pp.Kh, hj⟩)
    show _ ∧ _ ∧ _ ∧ _ = ((pEnc NT pp P).enc (pXorY Tg pp y) (pXIn pp WT i)).val
    rw [pXIn_hi h, pg_off, pXorY_off_bits, maskW]
    refine ⟨by rw [hlen]; omega, by unfold pXWd; omega, ?_, ?_⟩
    · rcases hz with hz | hz <;> rw [hz] <;> split_ifs <;> decide
    · rcases hz with hz | hz <;> rw [hz] <;> split_ifs <;> dsimp only <;> decide

omit [Fintype Tg] [DecidableEq Tg] in
theorem pXorY_invol (y : PRg Tg pp) : pXorY Tg pp (pXorY Tg pp y) = y := (pXorY Tg pp).left_inv y

/-- **The mask flip of the offset bits below the width, exactly.** -/
theorem pXor_impl (hp : pp.OK) :
    Impl (pEnc NT pp P) (ECirc.eval (pXorC pp WT pa)) (permMat (pXorY Tg pp)) 0 := by
  have hl : ∀ i, ∃ g, pXIn pp WT (P := P) i = Sum.inl g := fun i => by
    by_cases h1 : (i : ℕ) < pp.Kh
    · exact ⟨_, pXIn_lo h1⟩
    · exact ⟨_, pXIn_hi h1⟩
  have hinj : Function.Injective (Sum.elim (pXIn pp WT (P := P))
      (Sum.elim (⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩ :
        Fin (pp.Kh + pp.q) ↪ PW WT pp ⊕ P)
        (Sum.elim (fun p => (Sum.inr (pa (Sum.inr (Sum.inl p))) : PW WT pp ⊕ P))
          (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(pXIn pp WT).injective h]
    all_goals first
      | (obtain ⟨g, hg⟩ := hl i; rw [hg] at h; exact absurd h (by simp))
      | (obtain ⟨g, hg⟩ := hl i'; rw [hg] at h; exact absurd h (by simp))
      | (have := pa.injective (Sum.inr_injective h); simp at this; try rw [this])
  have hG : 2 + 6 * pXWd pp ^ 2 * letsSize (xorEs pp.Kh pp.q) ≤ pXG pp := by
    rw [letsSize_xorEs]; rfl
  unfold pXorC pXorRC
  refine Impl.of_wordPerm (by unfold pXWd; omega) hinj (xorEs_blk _ _).letsOK
    (xorEs_blk _ _).letsOK hG hG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun y w hw => ?_) (fun y => pXBits hp y) (fun y => ?_)
  · rcases w with (((j | j | j | j) | (j | j)) | p)
    · rfl
    · rfl
    · rfl
    · rfl
    · refine absurd ?_ (hw ⟨pp.Kh + j, by omega⟩)
      rw [pXIn_hi (by simp)]
      congr 3; ext; simp
    · rfl
    · rfl
  · have := pXBits (P := P) (NT := NT) hp (pXorY Tg pp y)
    rwa [pXorY_invol] at this

end XorGate

/-! ### The Hadamards on the low bits -/

section HhGate

variable {pp : PPar} {WT : Type*} [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
  [DecidableEq P] {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

theorem pKron_off_mem {A : Matrix (Fin pp.q → ZMod 2) (Fin pp.q → ZMod 2) ℂ}
    (hA : A ∈ unitaryGroup _ ℂ) :
    (A ⊗ₖ (1 : Matrix (PCt Tg pp × Bool) (PCt Tg pp × Bool) ℂ)).submatrix (pOffE Tg pp)
      (pOffE Tg pp) ∈ unitaryGroup _ ℂ :=
  WCirc.submatrix_equiv_mem_unitaryGroup (kronecker_mem_unitary hA (Submonoid.one_mem _)) _

theorem pKron_flag_mem {A : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ}
    (hA : A ∈ unitaryGroup _ ℂ) :
    (A ⊗ₖ (1 : Matrix (PCt Tg pp × Fin pp.Qn) (PCt Tg pp × Fin pp.Qn) ℂ)).submatrix
      (pFlagE Tg pp) (pFlagE Tg pp) ∈ unitaryGroup _ ℂ :=
  WCirc.submatrix_equiv_mem_unitaryGroup (kronecker_mem_unitary hA (Submonoid.one_mem _)) _

variable (pa : PXorA pp ↪ P)

variable (pp WT) in
/-- **The Hadamards on the low bits in elementary gates**: `V†` on every offset wire, the mask
flip, `V` on every offset wire. -/
noncomputable def pHhC : ECirc (PW WT pp ⊕ P) :=
  (onWs (fun _ : Fin pp.q => owAdj vWord)).map (pOffW WT pp) ++ pXorC pp WT pa ++
    (onWs (fun _ : Fin pp.q => vWord)).map (pOffW WT pp)

/-- **The Hadamards on the low `h` bits, controlled by the width, exactly.** -/
theorem pHh_impl [Nonempty Tg] (hp : pp.OK) :
    Impl (pEnc NT pp P) (pHhC pp WT pa).eval (pGHh Tg pp) 0 := by
  have h1 := pOffC_impl (NT := NT) (P := P) (fun _ : Fin pp.q => owAdj vWord)
  have h2 := pXor_impl (NT := NT) pa hp
  have h3 := pOffC_impl (NT := NT) (P := P) (fun _ : Fin pp.q => vWord)
  have h12 := Impl.append h1 h2 (norm_le_one_of_mem_unitaryGroup (pKron_off_mem (tpow_word_mem _)))
  have h123 := Impl.append h12 h3 (norm_le_one_of_mem_unitaryGroup (Submonoid.mul_mem _
    (permMat_mem_unitaryGroup _) (pKron_off_mem (tpow_word_mem _))))
  unfold pHhC
  rw [pGHh_eq, Matrix.mul_assoc]
  exact h123.mono (by norm_num)

end HhGate

end Elem

end LinearQuerySynthesis
