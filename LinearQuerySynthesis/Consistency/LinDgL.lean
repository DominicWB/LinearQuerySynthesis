import LinearQuerySynthesis.Consistency.LinDgLProg

/-! # Corollary D.2: the flag rotation of the preparation with a linear number of wires -/

/-!
`Elem.dgC` (`Elem/DenseU2.lean`) computes the controls `[V < d̃] m_i` of the flag rotation with the
bit-input compiler (`2 + 6 (3 K₂ + 4)² (3 K₂ + 3 q + b + 40)` work wires). Here the same diagonal
`Elem.GDg` is implemented by two nested compute-act-uncompute gadgets of the word-input compiler
`Refined.LX.lwordActC`, both from multiplication-free programs (`LinDgLProg`):

* the outer gadget reads two words of `K₂` data bits (the record number `R`; the offset `V` padded
  with `K₂ - q` clean filler wires) and computes the bit `f = [V < d̃]` with `dgLProg`;
* the inner gadget reads one word of `1 + b` data bits (the bit `f`, then the residue bits `m_i` of
  the record word) and computes the controls `[f] m_i` with `selLProg`;
* between them, the controlled rotations of `Elem.dgC` (`ctwsC`, one per residue bit).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC Refined LX

open _root_.LinearQuerySynthesis.Dense

section DgLGate

variable (D e : ℕ) [NeZero D]

/-- The width of the length program. -/
abbrev dLWd : ℕ := K₂ D e + 3

/-- The number of work wires of the length program: `2 + 108 (K₂ + 3)`. -/
def dLG : ℕ := 2 + 108 * (K₂ D e + 3)

/-- The width of the selection program. -/
abbrev sLWd : ℕ := 1 + bF e + 1

/-- The number of work wires of the selection program: `2 + 4 (b + 2)`. -/
def sLG : ℕ := 2 + 4 * (1 + bF e + 1)

/-- **The ancillas of the linear flag rotation**: the filler wires of the offset word, the
comparison bit, the padding and work wires of the length program, the controls, the padding and
work wires of the selection program. -/
abbrev DgLA := Fin (K₂ D e - q D e) ⊕ (Fin 1 ⊕ ((Fin 2 × Fin (dLWd D e - K₂ D e)) ⊕ (Fin (dLG D e) ⊕
  (Fin (bF e) ⊕ ((Fin 1 × Fin (sLWd e - (1 + bF e))) ⊕ Fin (sLG e))))))

omit [NeZero D] in
theorem card_DgLA : Fintype.card (DgLA D e) =
    (K₂ D e - q D e) + 1 + 6 + dLG D e + bF e + 1 + sLG e := by
  simp [DgLA]
  omega

omit [NeZero D] in
/-- **At most `130 K₂` ancillas**, `K₂ = 2⌈log₂ D⌉ + 5e + 22`. -/
theorem card_DgLA_le : Fintype.card (DgLA D e) ≤ 130 * K₂ D e := by
  rw [card_DgLA]
  have h := K₂_ge D e
  unfold dLG sLG
  omega

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The residue bits of the record word. -/
def dgLRes : Fin (bF e) ↪ DgW D e ⊕ P :=
  ⟨fun i => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl
      (Fin.natAdd (K₂ D e) (Fin.natAdd (Kh D e) i)))))),
    fun a b h => by simpa [Fin.ext_iff] using h⟩

variable (pa : DgLA D e ↪ P)

/-- The data bits of the two input words of the length program: the record part (word `0`); the
offset and `K₂ - q` clean filler wires (word `1`). -/
def dgLInF (i : Fin (2 * K₂ D e)) : DgW D e ⊕ P :=
  if h : (i : ℕ) < K₂ D e then
    Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.castAdd (Kx D e) ⟨i, h⟩)))))
  else if h' : (i : ℕ) - K₂ D e < q D e then Sum.inl (Sum.inr (Sum.inl ⟨i - K₂ D e, h'⟩))
  else Sum.inr (pa (Sum.inl ⟨i - K₂ D e - q D e, by have := i.2; omega⟩))

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem dgLInF_inj : Function.Injective (dgLInF D e pa) := by
  intro i i' h
  have := i.2
  have := i'.2
  unfold dgLInF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- The data bits of the length program. -/
def dgLIn : Fin (2 * K₂ D e) ↪ DgW D e ⊕ P := ⟨dgLInF D e pa, dgLInF_inj D e pa⟩

/-- The comparison bit. -/
def dgLFl : Fin 1 ↪ DgW D e ⊕ P :=
  ⟨fun j => Sum.inr (pa (Sum.inr (Sum.inl j))), fun a b h => by simpa using h⟩

/-- The padding wires of the length program. -/
def dgLOPad (p : Fin 2 × Fin (dLWd D e - K₂ D e)) : DgW D e ⊕ P :=
  Sum.inr (pa (Sum.inr (Sum.inr (Sum.inl p))))

/-- The work wires of the length program. -/
def dgLOWork (g : Fin (dLG D e)) : DgW D e ⊕ P :=
  Sum.inr (pa (Sum.inr (Sum.inr (Sum.inr (Sum.inl g)))))

/-- The control wires. -/
def dgLCtl : Fin (bF e) ↪ DgW D e ⊕ P :=
  ⟨fun j => Sum.inr (pa (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))),
    fun a b h => by simpa using h⟩

/-- The padding wire of the selection program. -/
def dgLIPad (p : Fin 1 × Fin (sLWd e - (1 + bF e))) : DgW D e ⊕ P :=
  Sum.inr (pa (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))

/-- The work wires of the selection program. -/
def dgLIWork (g : Fin (sLG e)) : DgW D e ⊕ P :=
  Sum.inr (pa (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr g)))))))

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem dgLFl_ne_res (i : Fin 1) (j : Fin (bF e)) : dgLFl D e pa i ≠ dgLRes D e j := by
  simp [dgLFl, dgLRes]

/-- The data bits of the selection program: the comparison bit, then the residue bits. -/
def dgLSIn : Fin (1 * (1 + bF e)) ↪ DgW D e ⊕ P :=
  lappEmb1 (dgLFl D e pa) (dgLRes D e) (dgLFl_ne_res D e pa)

/-- The length program of Corollary D.2. -/
noncomputable abbrev dgLP : List LE :=
  dgLProg (K₂ D e) (q D e) (bP e) ((Qn D e + 1) * (Qn D e + 1) * Bn e) (dd₀ D e)

/-- The controlled rotations: on control `i`, `R_z(2π 2^i/2^b)` on the flag (as in
`Elem.dgList`). -/
noncomputable def dgLList : List ((DgW D e ⊕ P) × (DgW D e ⊕ P) × ℝ) :=
  List.ofFn fun i : Fin (bF e) =>
    (dgLCtl D e pa i, flagW D e (P := P) 0, 2 * Real.pi * 2 ^ (i : ℕ) / 2 ^ bF e / 2)

/-- The inner gadget: the controls `[f] m_i`, the controlled rotations, uncompute. -/
noncomputable def dgLSC (wd : ℝ → List OG) : ECirc (DgW D e ⊕ P) :=
  lwordActC (sLWd e) (1 + bF e) (n := 1) (dgLSIn D e pa) (dgLCtl D e pa) (dgLIPad D e pa)
    (dgLIWork D e pa) (dgLFl D e pa 0) selLProg (fun i : Fin (bF e) => (3, (i : ℕ)))
    (ctwsC wd (dgLList D e pa))

/-- **The diagonal of the flag rotation with a linear number of wires**: the bit `[V < d̃]`, the
inner gadget, uncompute. -/
noncomputable def dgLC (wd : ℝ → List OG) : ECirc (DgW D e ⊕ P) :=
  lwordActC (dLWd D e) (K₂ D e) (n := 2) (dgLIn D e pa) (dgLFl D e pa) (dgLOPad D e pa)
    (dgLOWork D e pa) (dgLFl D e pa 0) (dgLP D e) (fun _ : Fin 1 => (17, 0)) (dgLSC D e pa wd)

variable {D e}

/-! ### The input words -/

omit [DecidableEq P] in
theorem dgL_word0 (y : RegG D e) :
    wordsZ (fun i => (dgEnc D e P).enc y (dgLIn D e pa i)) 0 =
      (bitsNat (splitL y.1.2.2.1) : ℤ) := by
  rw [wordsZ, dite_eq_left (by norm_num)]
  congr 2
  funext j
  have hj := j.2
  show (dgEnc D e P).enc y (dgLInF D e pa _) = _
  rw [dgLInF, dite_eq_left (by simp)]
  rw [dg_rec]
  exact congrArg _ (Fin.ext (by simp))

omit [DecidableEq P] in
theorem dgL_word1 (y : RegG D e) :
    wordsZ (fun i => (dgEnc D e P).enc y (dgLIn D e pa i)) 1 = ((y.2.1 : ℕ) : ℤ) := by
  rw [wordsZ, dite_eq_left (by norm_num)]
  have hV : (y.2.1 : ℕ) < 2 ^ q D e := y.2.1.2
  have hqK : q D e ≤ K₂ D e := q_le_K₂
  have hVK : (y.2.1 : ℕ) < 2 ^ K₂ D e :=
    lt_of_lt_of_le hV (Nat.pow_le_pow_right (by norm_num) hqK)
  have e1 : (fun j : Fin (K₂ D e) =>
      (dgEnc D e P).enc y (dgLIn D e pa ⟨j + K₂ D e * 1, flat_lt (by norm_num) j.2⟩)) =
      natBits (K₂ D e) (y.2.1 : ℕ) := by
    funext j
    have hj := j.2
    apply ZMod.val_injective
    rw [natBits_apply, bit_mod_pow _ hj]
    show ((dgEnc D e P).enc y (dgLInF D e pa _)).val = _
    rw [dgLInF, dite_eq_right (by simp)]
    by_cases hjq : (j : ℕ) < q D e
    · rw [dite_eq_left (by simp; omega)]
      rw [dg_off, natBits_apply]
      simp only [Nat.mul_one, Nat.add_sub_cancel]
      rw [bit_mod_pow _ hjq]
    · rw [dite_eq_right (by simp; omega), dg_pool]
      have : (y.2.1 : ℕ) / 2 ^ (j : ℕ) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hV (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [this]; rfl
  rw [e1, bitsNat_natBits hVK]

/-! ### The comparison bit -/

/-- The comparison bit `[V < d̃]`. -/
noncomputable def dgLf (y : RegG D e) : ZMod 2 := if (y.2.1 : ℕ) < dW D e y.1 then 1 else 0

omit [DecidableEq P] in
/-- **The length program computes the comparison bit.** -/
theorem dgLBits (y : RegG D e) :
    LProgBits (dLWd D e) (dgLP D e) (fun _ : Fin 1 => (17, 0))
      (fun i => (dgEnc D e P).enc y (dgLIn D e pa i)) (fun _ => dgLf y) := by
  have hrec := rec_fits D e
  have hd₀ : dd₀ D e ≤ 2 ^ q D e :=
    Nat.lt_succ_iff.1 (recDec (K₂ D e) (Qn D e) (Bn e) (natBits (K₂ D e) (2 ^ K₂ D e - 1))).2.1.2
  have hN : (Qn D e + 1) * (Qn D e + 1) * Bn e = (2 ^ q D e + 1) ^ 2 * 2 ^ bP e := by
    show (2 ^ q D e + 1) * (2 ^ q D e + 1) * 2 ^ bP e = _
    ring
  obtain ⟨hLets, h17⟩ := dgLProg_spec (K := K₂ D e) (q := q D e) (b := bP e)
    (d₀ := dd₀ D e) hN hrec (bitsNat_lt (splitL y.1.2.2.1)) y.2.1.2 hd₀ (dgL_word0 pa y)
    (dgL_word1 pa y)
  refine ⟨hLets, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [dgLProg_length]
    omega
  · show (0 : ℕ) < K₂ D e + 3
    omega
  · dsimp only
    rw [h17]; split_ifs <;> norm_num
  · dsimp only
    rw [h17, dgLf, dW_eq]
    show _ = (if (y.2.1 : ℕ) < (if bitsNat (splitL y.1.2.2.1) < (2 ^ q D e + 1) *
      (2 ^ q D e + 1) * 2 ^ bP e then bitsNat (splitL y.1.2.2.1) / 2 ^ bP e % (2 ^ q D e + 1)
      else dd₀ D e) then (1 : ZMod 2) else 0).val
    split_ifs <;> simp [ZMod.val_one]

/-! ### The controls -/

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem dgLSIn_word (x : St (DgW D e ⊕ P)) :
    wordsZ (fun i => x (dgLSIn D e pa i)) 0 =
      ((bitsNat (fun i => x (dgLFl D e pa i)) + 2 ^ 1 * bitsNat (fun j => x (dgLRes D e j)) : ℕ) :
        ℤ) :=
  wordsZ_lappEmb1 (ιz := dgLFl D e pa) (ιb := dgLRes D e) (hzb := dgLFl_ne_res D e pa) x

theorem bitsNat_one (c : ZMod 2) : bitsNat (fun _ : Fin 1 => c) = c.val := by
  rw [bitsNat_eq_sum]; simp

omit [NeZero D] [Fintype P] [DecidableEq P] in
/-- **The selection program computes the controls** from the comparison bit and the residue. -/
theorem dgLSBits {x : St (DgW D e ⊕ P)} (y : RegG D e) (hf : ∀ i, x (dgLFl D e pa i) = dgLf y)
    (hm : ∀ j, x (dgLRes D e j) = y.1.2.2.1 (Fin.natAdd (K₂ D e) (Fin.natAdd (Kh D e) j))) :
    LProgBits (sLWd e) selLProg (fun i : Fin (bF e) => (3, (i : ℕ)))
      (fun i => x (dgLSIn D e pa i)) (dgCv y) := by
  have hw := dgLSIn_word pa x
  have e1 : bitsNat (fun i => x (dgLFl D e pa i)) = (dgLf y).val := by
    rw [show (fun i => x (dgLFl D e pa i)) = fun _ => dgLf y from funext hf, bitsNat_one]
  have e2 : bitsNat (fun j => x (dgLRes D e j)) = mW D e y.1 := by
    rw [show (fun j => x (dgLRes D e j)) = fun j =>
      y.1.2.2.1 (Fin.natAdd (K₂ D e) (Fin.natAdd (Kh D e) j)) from funext hm, mW_eq]
  rw [e1, e2, pow_one] at hw
  have hfv : (dgLf y).val ≤ 1 := Nat.lt_succ_iff.1 (ZMod.val_lt (dgLf y))
  obtain ⟨hLets, h3⟩ := selLProg_spec (c := bF e) (m := mW D e y.1) hfv
    (by rw [mW_eq]; exact bitsNat_lt _) hw
  refine ⟨hLets, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · dsimp only
    simp [selLProg]
  · show (i : ℕ) < 1 + bF e + 1
    omega
  · dsimp only
    rw [h3]; positivity
  dsimp only
  rw [h3, Int.toNat_natCast]
  unfold dgCv dgLf
  by_cases h : (y.2.1 : ℕ) < dW D e y.1
  · rw [ite_eq_left h, ite_eq_left h, ZMod.val_one, ite_eq_left rfl, mW_eq]
    have := natBits_apply (bF e)
      (bitsNat fun i : Fin (bF e) => y.1.2.2.1 (Fin.natAdd (K₂ D e) (Fin.natAdd (Kh D e) i))) i
    rw [natBits_bitsNat, bit_mod_pow _ i.2] at this
    exact this.symm
  · rw [ite_eq_right h, ite_eq_right h, ZMod.val_zero, ite_eq_right (by norm_num)]
    simp

/-! ### The gate -/

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem dgLIn_ne_pool (i : Fin (2 * K₂ D e)) (a : DgLA D e) (ha : ∀ k, a ≠ Sum.inl k) :
    dgLIn D e pa i ≠ Sum.inr (pa a) := by
  show dgLInF D e pa i ≠ _
  unfold dgLInF
  split_ifs
  · simp
  · simp
  · intro h
    have := pa.injective (Sum.inr_injective h)
    exact ha _ this.symm

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem dgLSIn_ne_pool (i : Fin (1 * (1 + bF e))) (a : DgLA D e) (ha : ∀ k, a ≠ Sum.inr (Sum.inl k)) :
    dgLSIn D e pa i ≠ Sum.inr (pa a) := by
  by_cases h : (i : ℕ) < 1
  · rw [dgLSIn, lappEmb1_lo _ _ _ h]
    intro h'
    have := pa.injective (Sum.inr_injective h')
    exact ha _ this.symm
  · rw [dgLSIn, lappEmb1_hi _ _ _ h]
    simp [dgLRes]

/-- **The diagonal of the flag rotation of `prepG` with a linear number of wires**: the matrix and
error of `Elem.dgG_impl`, within `2 b η` for rotation words within `η`. -/
theorem dgLG_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (dgEnc D e P) (ECirc.eval (dgLC D e pa wd)) (GDg D e) (2 * η * bF e) := by
  -- the outer gadget
  have hinj : Function.Injective (Sum.elim (dgLIn D e pa)
      (Sum.elim (dgLOPad D e pa) (dgLOWork D e pa))) := by
    rintro (i | p | g) (i' | p' | g') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, dgLOPad, dgLOWork] at h
    · rw [(dgLIn D e pa).injective h]
    · exact absurd h (dgLIn_ne_pool pa _ _ (by simp))
    · exact absurd h (dgLIn_ne_pool pa _ _ (by simp))
    · exact absurd h.symm (dgLIn_ne_pool pa _ _ (by simp))
    · have := pa.injective (Sum.inr_injective h); simp at this; rw [this]
    · have := pa.injective (Sum.inr_injective h); simp at this
    · exact absurd h.symm (dgLIn_ne_pool pa _ _ (by simp))
    · have := pa.injective (Sum.inr_injective h); simp at this
    · have := pa.injective (Sum.inr_injective h); simp at this; rw [this]
  have hout : ∀ a j, Sum.elim (dgLIn D e pa) (Sum.elim (dgLOPad D e pa) (dgLOWork D e pa)) a ≠
      dgLFl D e pa j := by
    rintro (i | p | g) j h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, dgLOPad, dgLOWork, dgLFl] at h
    · exact dgLIn_ne_pool pa _ _ (by simp) h
    · have := pa.injective (Sum.inr_injective h); simp at this
    · have := pa.injective (Sum.inr_injective h); simp at this
  have hG : 2 + lletsCost (dLWd D e) (dgLP D e) ≤ dLG D e := by
    have := lletsCost_dgLProg_le (K₂ D e) (q D e) (bP e) ((Qn D e + 1) * (Qn D e + 1) * Bn e)
      (dd₀ D e)
    unfold dLG
    exact Nat.add_le_add_left this 2
  have hK : K₂ D e < dLWd D e := by unfold dLWd; omega
  obtain ⟨E1, hE1⟩ : ∃ E1 : Enc (RegG D e) (DgW D e ⊕ P), ∀ y,
      E1.enc y = (wireLens (dgLFl D e pa)).set ((dgEnc D e P).enc y) (fun _ => dgLf y) :=
    ⟨(dgEnc D e P).mapSt (RCirc.perm (lwordBenRC (dLWd D e) (K₂ D e) (n := 2) (dgLIn D e pa)
      (dgLFl D e pa) (dgLOPad D e pa) (dgLOWork D e pa) (dgLFl D e pa 0) (dgLP D e)
      (fun _ : Fin 1 => (17, 0)))),
      fun y => by
        show RCirc.perm _ _ = _
        rw [lwordBenRC_spec hK hinj hout (dgLProg_ok _ _ _ _ _) hG (fun p => rfl) (fun g => rfl)
          (dgLBits pa y)]
        congr 1; funext j
        show (dgEnc D e P).enc y (Sum.inr _) + _ = _
        rw [dg_pool, zero_add]⟩
  have hE1o : ∀ y w, (∀ k, dgLFl D e pa k ≠ w) → E1.enc y w = (dgEnc D e P).enc y w :=
    fun y w hw => by rw [hE1, wireLens_set_of_not hw]
  have hE1f : ∀ y k, E1.enc y (dgLFl D e pa k) = dgLf y := fun y k => by
    rw [hE1, wireLens_set_tgt]
  -- the inner gadget
  have hpi : ∀ (a : DgLA D e) q, (∀ k, a ≠ Sum.inr (Sum.inl k)) →
      (Sum.inr (pa a) : DgW D e ⊕ P) ≠ dgLSIn D e pa q :=
    fun a q ha h => dgLSIn_ne_pool pa q a ha h.symm
  have hinj' : Function.Injective (Sum.elim (dgLSIn D e pa)
      (Sum.elim (dgLIPad D e pa) (dgLIWork D e pa))) := by
    rintro (i | p | g) (i' | p' | g') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, dgLIPad, dgLIWork] at h
    · rw [(dgLSIn D e pa).injective h]
    · exact absurd h.symm (hpi _ _ (by simp))
    · exact absurd h.symm (hpi _ _ (by simp))
    · exact absurd h (hpi _ _ (by simp))
    · have := pa.injective (Sum.inr_injective h); simp at this; rw [this]
    · have := pa.injective (Sum.inr_injective h); simp at this
    · exact absurd h (hpi _ _ (by simp))
    · have := pa.injective (Sum.inr_injective h); simp at this
    · have := pa.injective (Sum.inr_injective h); simp at this; rw [this]
  have hout' : ∀ a j, Sum.elim (dgLSIn D e pa) (Sum.elim (dgLIPad D e pa) (dgLIWork D e pa)) a ≠
      dgLCtl D e pa j := by
    rintro (i | p | g) j h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, dgLIPad, dgLIWork, dgLCtl] at h
    · exact hpi _ _ (by simp) h.symm
    · have := pa.injective (Sum.inr_injective h); simp at this
    · have := pa.injective (Sum.inr_injective h); simp at this
  have hG' : 2 + lletsCost (sLWd e) selLProg ≤ sLG e := by
    rw [lletsCost_selLProg]; unfold sLG sLWd; omega
  have hK' : 1 + bF e < sLWd e := by unfold sLWd; omega
  have hflpad : ∀ p k, dgLFl D e pa k ≠ dgLIPad D e pa p := fun p k h => by
    have := pa.injective (Sum.inr_injective h); simp at this
  have hflwork : ∀ g k, dgLFl D e pa k ≠ dgLIWork D e pa g := fun g k h => by
    have := pa.injective (Sum.inr_injective h); simp at this
  have hflctl : ∀ j k, dgLFl D e pa k ≠ dgLCtl D e pa j := fun j k h => by
    have := pa.injective (Sum.inr_injective h); simp at this
  have hpad' : ∀ y p, E1.enc y (dgLIPad D e pa p) = 0 := fun y p => by
    rw [hE1o y _ (hflpad p)]; rfl
  have hwork' : ∀ y g, E1.enc y (dgLIWork D e pa g) = 0 := fun y g => by
    rw [hE1o y _ (hflwork g)]; rfl
  have hout0' : ∀ y j, E1.enc y (dgLCtl D e pa j) = 0 := fun y j => by
    rw [hE1o y _ (hflctl j)]; rfl
  have hres : ∀ y j, E1.enc y (dgLRes D e j) =
      y.1.2.2.1 (Fin.natAdd (K₂ D e) (Fin.natAdd (Kh D e) j)) := fun y j => by
    rw [hE1o y _ (fun k => dgLFl_ne_res D e pa k j)]
    exact dg_rec y _
  have hP' : ∀ y, LProgBits (sLWd e) selLProg (fun i : Fin (bF e) => (3, (i : ℕ)))
      (fun i => E1.enc y (dgLSIn D e pa i)) (dgCv y) :=
    fun y => dgLSBits pa y (hE1f y) (hres y)
  obtain ⟨E2, hE2⟩ : ∃ E2 : Enc (RegG D e) (DgW D e ⊕ P), ∀ y,
      E2.enc y = (wireLens (dgLCtl D e pa)).set (E1.enc y) (dgCv y) :=
    ⟨E1.mapSt (RCirc.perm (lwordBenRC (sLWd e) (1 + bF e) (n := 1) (dgLSIn D e pa)
      (dgLCtl D e pa) (dgLIPad D e pa) (dgLIWork D e pa) (dgLFl D e pa 0) selLProg
      (fun i : Fin (bF e) => (3, (i : ℕ))))),
      fun y => by
        show RCirc.perm _ _ = _
        rw [lwordBenRC_spec hK' hinj' hout' selLProg_ok hG' (hpad' y) (hwork' y) (hP' y)]
        congr 1; funext j
        rw [hout0', zero_add]⟩
  -- the rotations
  have hl : ∀ p ∈ dgLList D e pa, p.1 ≠ p.2.1 := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    simp [dgLCtl, flagW_zero]
  have hdiag := Impl.of_diag (E := E2) (ctwsC_err hwd (dgLList D e pa) hl)
  have hlen : ((dgLList D e pa).length : ℝ) = bF e := by simp [dgLList]
  rw [hlen] at hdiag
  have hM2 : Impl E2 (ctwsC wd (dgLList D e pa)).eval (GDg D e) (2 * η * bF e) := by
    unfold GDg
    convert hdiag using 2
    funext y
    have hE2o : ∀ j, E2.enc y (dgLCtl D e pa j) = dgCv y j := fun j => by
      rw [hE2, wireLens_set_tgt]
    have hE2f : E2.enc y (flagW D e (P := P) 0) = bz y.2.2 := by
      rw [hE2, wireLens_set_of_not, hE1o, flagW_zero, dg_flag_bz]
      · intro k h
        rw [flagW_zero] at h
        simp [dgLFl] at h
      · intro j h
        rw [flagW_zero] at h
        simp [dgLCtl] at h
    rw [crzD, dgLList, List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp_apply, hE2o, hE2f]
    unfold dgCv
    by_cases h : (y.2.1 : ℕ) < dW D e y.1
    · simp only [h, ite_true]
      rw [αW, mW_eq, rz_bits]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 2
      ring
    · simp only [h, ite_false, ite_true, Finset.prod_const_one]
  have hM1 : Impl E1 (dgLSC D e pa wd).eval (GDg D e) (2 * η * bF e) :=
    Impl.of_lwordAct hK' hinj' hout' selLProg_ok hG' hpad' hwork' hout0' dgCv hP' hE2 hM2
  exact Impl.of_lwordAct hK hinj hout (dgLProg_ok _ _ _ _ _) hG (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun y _ => dgLf y) (fun y => dgLBits pa y) hE1 hM1

omit [NeZero D] in
/-- **The gates of the linear flag rotation**: at most `20000 K₂ (L + 1)` for rotation words of
length at most `L`. -/
theorem length_dgLC_le {wd : ℝ → List OG} {L : ℕ} (hL : ∀ β, (wd β).length ≤ L) :
    (dgLC D e pa wd).length ≤ 20000 * K₂ D e * (L + 1) := by
  have h1 := length_lwordActC_le (dLWd D e) (K₂ D e) (n := 2) (dgLIn D e pa) (dgLFl D e pa)
    (dgLOPad D e pa) (dgLOWork D e pa) (dgLFl D e pa 0) (dgLP D e) (fun _ : Fin 1 => (17, 0))
    (dgLSC D e pa wd)
  have hc : lletsCost (dLWd D e) (dgLP D e) ≤ 108 * (K₂ D e + 3) :=
    lletsCost_dgLProg_le _ _ _ _ _
  have h2 := length_lwordActC_le (sLWd e) (1 + bF e) (n := 1) (dgLSIn D e pa) (dgLCtl D e pa)
    (dgLIPad D e pa) (dgLIWork D e pa) (dgLFl D e pa 0) selLProg
    (fun i : Fin (bF e) => (3, (i : ℕ))) (ctwsC wd (dgLList D e pa))
  rw [lletsCost_selLProg] at h2
  have h3 := length_ctwsC_le wd hL (dgLList D e pa)
  have hl : (dgLList D e pa).length = bF e := by simp [dgLList]
  rw [hl] at h3
  have hk := K₂_ge D e
  obtain ⟨X, hX⟩ : ∃ X, K₂ D e * (L + 1) = X := ⟨_, rfl⟩
  have hb : bF e * (2 * L + 2) ≤ 2 * X := by
    rw [← hX]
    have : bF e * (2 * L + 2) ≤ K₂ D e * (2 * L + 2) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hKX : K₂ D e ≤ X := by rw [← hX]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hE : 20000 * K₂ D e * (L + 1) = 20000 * X := by rw [← hX]; ring
  have hw : sLWd e = 1 + bF e + 1 := rfl
  unfold dgLC dgLSC
  unfold dgLSC at h1
  rw [hE]
  omega

/-! ### The controlled flag rotation -/

/-- **The controlled flag rotation with a linear number of wires**: `(S H)†` on the flag, the
diagonal, `S H` on the flag (as `Elem.crC`). -/
noncomputable def crLC (wd : ℝ → List OG) : ECirc (DgW D e ⊕ P) :=
  (onWs (fun _ : Fin 1 => owAdj wWord)).map (flagW D e) ++ dgLC D e pa wd ++
    (onWs (fun _ : Fin 1 => wWord)).map (flagW D e)

/-- **The controlled flag rotation of `U` with a linear number of wires**: the statement of
`Elem.crG_impl`, within `2 b η`. -/
theorem crLG_impl {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (dgEnc D e P) (crLC pa wd).eval (GCr D e) (2 * η * bF e) := by
  have h1 := flagC_impl (D := D) (e := e) (P := P) (owAdj wWord)
  have h2 := dgLG_impl pa hwd
  have h3 := flagC_impl (D := D) (e := e) (P := P) wWord
  have h12 := Impl.append h1 h2
    (norm_le_one_of_mem_unitaryGroup (kron_flag_mem (tpow_word_mem _)))
  have h123 := Impl.append h12 h3 (norm_le_one_of_mem_unitaryGroup (Submonoid.mul_mem _ GDg_mem
    (kron_flag_mem (tpow_word_mem _))))
  unfold crLC
  rw [GCr_eq, Matrix.mul_assoc]
  exact h123.mono (le_of_eq (by ring))

omit [NeZero D] in
theorem length_crLC_le {wd : ℝ → List OG} {L : ℕ} (hL : ∀ β, (wd β).length ≤ L) :
    (crLC pa wd).length ≤ 21000 * K₂ D e * (L + 1) := by
  unfold crLC
  have h1 := length_onWs_map (flagW D e (P := P)) (owAdj wWord)
  have h2 := length_onWs_map (flagW D e (P := P)) wWord
  have h3 := length_dgLC_le pa hL
  rw [length_owAdj] at h1
  have hw : wWord.length = 3 := rfl
  rw [hw] at h1 h2
  have h4 : 20000 * K₂ D e * (L + 1) + 6 ≤ 21000 * K₂ D e * (L + 1) := by
    have hk := (K₂_ge D e).1
    have : 6 ≤ 1000 * K₂ D e * (L + 1) := by
      have : 1 ≤ L + 1 := by omega
      nlinarith
    nlinarith
  simp only [List.length_append]
  omega

end DgLGate

/-!  ### In the form `LinGate` -/

section Lin

variable {D e : ℕ} [NeZero D]

/-- **Monotonicity of `LinGate`** in the gate budget and the ancilla constant. -/
theorem linGate_mono {G : Matrix (RegG D e) (RegG D e) ℂ} {ε : ℝ} {len len' C C' : ℕ}
    (h : LinGate D e G ε len C) (hl : len ≤ len') (hC : C ≤ C') : LinGate D e G ε len' C' := by
  obtain ⟨A, hA, hc, hP⟩ := h
  refine ⟨A, hA, hc.trans (Nat.mul_le_mul_right _ hC), fun P _ _ pa => ?_⟩
  obtain ⟨c, hcl, hi⟩ := hP P pa
  exact ⟨c, hcl.trans hl, hi⟩

/-- **The diagonal of the flag rotation of `prepG` with at most `130 K₂` ancillas and
`20000 K₂ (L + 1)` gates** (the matrix and error of `Elem.dgG_impl`), in any pool of clean wires
that holds the ancillas. -/
theorem dgLG_lin_sharp {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {L : ℕ}
    (hL : ∀ β, (wd β).length ≤ L) :
    LinGate D e (GDg D e) (2 * η * bF e) (20000 * K₂ D e * (L + 1)) 130 :=
  ⟨DgLA D e, inferInstance, card_DgLA_le D e, fun _ _ _ pa =>
    ⟨dgLC D e pa wd, length_dgLC_le pa hL, dgLG_impl pa hwd⟩⟩

/-- Auxiliary specification `dgLG_lin`. -/
theorem dgLG_lin {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {L : ℕ}
    (hL : ∀ β, (wd β).length ≤ L) :
    LinGate D e (GDg D e) (2 * η * bF e) (300000 * K₂ D e * (L + 1)) 300 :=
  linGate_mono (dgLG_lin_sharp hwd hL)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) (by norm_num)

/-- **The controlled flag rotation of `U` with at most `130 K₂` ancillas and
`21000 K₂ (L + 1)` gates** (the statement of `Elem.crG_impl`), in any pool of clean wires that holds
the ancillas. -/
theorem crLG_lin {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {L : ℕ}
    (hL : ∀ β, (wd β).length ≤ L) :
    LinGate D e (GCr D e) (2 * η * bF e) (21000 * K₂ D e * (L + 1)) 130 :=
  ⟨DgLA D e, inferInstance, card_DgLA_le D e, fun _ _ _ pa =>
    ⟨crLC pa wd, length_crLC_le pa hL, crLG_impl pa hwd⟩⟩

end Lin

end Elem

end LinearQuerySynthesis
