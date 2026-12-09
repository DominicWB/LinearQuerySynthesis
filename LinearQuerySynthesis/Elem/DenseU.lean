/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.DenseUAlg

/-!
# The interval unitary of Corollary D.2 in elementary gates, part 1: the Hadamards on the low bits

* `ltE`, `xorE`, `xorEs`, **`xorEs_spec`**: the block flipping bit `j` of the offset when
  `j < h`, `h` the number of the width bits.
* **`xorG_impl`**: the mask flip `xorY` of the offset bits below the width, exactly.
* **`hhG_impl`**: the Hadamards on the low bits `GHh` (`V^{†⊗q}`, the mask flip, `V^{⊗q}`),
  exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The mask-flip block -/

section XorProg

/-- `[j < H]` for the number `H` of the `Kh` bits on the variables `0, …, Kh - 1`. -/
def ltE (Kh j : ℕ) : WExp := .sub (.cst 0) (.sar (.sub (.cst (j : ℤ)) (binExp Kh 0)) Kh)

/-- Bit `j` of the offset (variable `Kh + j`), flipped when `j < H`. -/
def xorE (Kh j : ℕ) : WExp :=
  .sub (.add (.var (Kh + j)) (ltE Kh j)) (.mul (.cst 2) (.mul (.var (Kh + j)) (ltE Kh j)))

/-- **The mask-flip block.** -/
def xorEs (Kh q : ℕ) : List WExp := List.ofFn fun j : Fin q => xorE Kh j

/-- The outputs: the width bits unchanged, then the flipped offset bits. -/
def xorO (Kh q : ℕ) (i : Fin (Kh + q)) : ℕ × ℕ :=
  if (i : ℕ) < Kh then ((i : ℕ), 0) else (Kh + q + ((i : ℕ) - Kh), 0)

theorem ltE_varsLt {Kh t : ℕ} (j : ℕ) (h : Kh ≤ t) : (ltE Kh j).VarsLt t :=
  ⟨trivial, trivial, binExp_varsLt (by omega)⟩

theorem xorEs_blk (Kh q : ℕ) : BlkOK (xorEs Kh q) (Kh + q) := by
  intro e he
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he
  have hj := j.2
  exact ⟨⟨show Kh + (j : ℕ) < Kh + q by omega, ltE_varsLt _ (by omega)⟩, trivial,
    show Kh + (j : ℕ) < Kh + q by omega, ltE_varsLt _ (by omega)⟩

theorem letsSize_xorEs (Kh q : ℕ) : letsSize (xorEs Kh q) = q * (6 * Kh + 17) := by
  simp only [letsSize, xorEs, List.map_ofFn, List.sum_ofFn, Function.comp_def, xorE, ltE,
    WExp.size, binExp_size, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **The mask-flip block is in range and flips bit `j` when `j < H`.** -/
theorem xorEs_spec {Kh q H : ℕ} (hq : q < 2 ^ Kh) (hH : H < 2 ^ Kh) {v : ℕ → ℤ}
    (h01 : ∀ j, 0 ≤ v j ∧ v j ≤ 1) (hHb : ∀ j : Fin Kh, v (0 + j) = ((natBits Kh H j).val : ℤ)) :
    LetsIn (Kh + 3) (xorEs Kh q) v (Kh + q) ∧ ∀ j : Fin q,
      letsEval (xorEs Kh q) v (Kh + q) (Kh + q + j) =
        v (Kh + j) + (if (j : ℕ) < H then 1 else 0) -
          2 * (v (Kh + j) * (if (j : ℕ) < H then 1 else 0)) := by
  have hblk := xorEs_blk Kh q
  have hbe : (binExp Kh 0).eval v = H := binExp_eval hH hHb
  have hp : (0 : ℤ) < 2 ^ Kh := by positivity
  have hHz : (H : ℤ) < 2 ^ Kh := by exact_mod_cast hH
  have hqz : (q : ℤ) < 2 ^ Kh := by exact_mod_cast hq
  have hdc : ∀ j : Fin q, (((j : ℕ) : ℤ) - H) / 2 ^ Kh = if (j : ℕ) < H then -1 else 0 := by
    intro j
    have hj : ((j : ℕ) : ℤ) < q := by exact_mod_cast j.2
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hlt : ∀ j : Fin q, (ltE Kh j).eval v = if (j : ℕ) < H then 1 else 0 := by
    intro j
    show 0 - (((j : ℕ) : ℤ) - (binExp Kh 0).eval v) / 2 ^ Kh = _
    rw [hbe, hdc j]
    split_ifs <;> simp
  have ba : (binExp Kh 0).AllIn (Kh + 3) v := binExp_allIn (by omega) hH h01 hHb
  refine ⟨LetsIn_block _ _ _ _ hblk fun e he => ?_, fun j => ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he
    have hj : ((j : ℕ) : ℤ) < q := by exact_mod_cast j.2
    have hv := h01 (Kh + j)
    simp only [xorE, ltE, WExp.AllIn, WExp.eval, inRange_ph_iff, ba, hbe, true_and]
    rw [hdc j]
    split_ifs <;> omega
  · rw [letsEval_block _ _ _ hblk, bEnv_at _ _ _ (j : ℕ) (by simp [xorEs])]
    simp only [xorEs, List.getElem_ofFn]
    show v (Kh + j) + (ltE Kh j).eval v - 2 * (v (Kh + j) * (ltE Kh j).eval v) = _
    rw [hlt j]

end XorProg

/-! ### The mask flip of Corollary D.2 -/

section XorGate

variable (D e : ℕ) [NeZero D]

open _root_.LinearQuerySynthesis.Dense

/-- The width of the mask-flip block. -/
abbrev xWd : ℕ := Kh D e + 3

/-- The number of work wires of the mask flip. -/
def xG : ℕ := 2 + 6 * xWd D e ^ 2 * (q D e * (6 * Kh D e + 17))

omit [NeZero D] in
theorem xG_pos : 0 < xG D e := by unfold xG; omega

/-- The ancillas of the mask flip: copies, padding, work. -/
abbrev XorA := Fin (Kh D e + q D e) ⊕ ((Fin (Kh D e + q D e) × Fin (xWd D e - 1)) ⊕ Fin (xG D e))

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The width bits of the gate fields, then the offset. -/
def xInF (i : Fin (Kh D e + q D e)) : DgW D e ⊕ P :=
  if h : (i : ℕ) < Kh D e then
    Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.natAdd (K₂ D e) (Fin.castAdd (bF e) ⟨i, h⟩))))))
  else Sum.inl (Sum.inr (Sum.inl ⟨i - Kh D e, by omega⟩))

omit [DecidableEq P] [Fintype P] [NeZero D] in
theorem xInF_inj : Function.Injective (xInF D e (P := P)) := by
  intro i i' h
  have := i.2
  have := i'.2
  unfold xInF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- The bits read and written by the mask flip. -/
def xIn : Fin (Kh D e + q D e) ↪ DgW D e ⊕ P := ⟨xInF D e, xInF_inj D e⟩

variable (pa : XorA D e ↪ P)

/-- **The mask flip circuit.** -/
noncomputable def xorRC : RCirc (DgW D e ⊕ P) :=
  wordPermRC (xWd D e) (xIn D e)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, xG_pos D e⟩))))
    (xorEs (Kh D e) (q D e)) (xorEs (Kh D e) (q D e)) (xorO (Kh D e) (q D e))
    (xorO (Kh D e) (q D e))

/-- The mask flip in elementary gates. -/
noncomputable def xorC : ECirc (DgW D e ⊕ P) := RCirc.lower (xorRC D e pa)

variable {D e}

omit [Fintype P] [DecidableEq P] [NeZero D] in
theorem xIn_lo {i : Fin (Kh D e + q D e)} (h : (i : ℕ) < Kh D e) :
    xIn D e (P := P) i = Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl
      (Fin.natAdd (K₂ D e) (Fin.castAdd (bF e) ⟨i, h⟩)))))) := by
  show xInF D e i = _
  rw [xInF, dite_eq_left h]

omit [Fintype P] [DecidableEq P] [NeZero D] in
theorem xIn_hi {i : Fin (Kh D e + q D e)} (h : ¬ (i : ℕ) < Kh D e) :
    xIn D e (P := P) i = Sum.inl (Sum.inr (Sum.inl ⟨i - Kh D e, by omega⟩)) := by
  show xInF D e i = _
  rw [xInF, dite_eq_right h]

omit [DecidableEq P] in
theorem x_bits (y : RegG D e) (u : ℕ) (hu : u < Kh D e + q D e) :
    bitsZ (fun i => (dgEnc D e P).enc y (xIn D e i)) u =
      if h : u < Kh D e then ((natBits (Kh D e) (hW D e y.1) ⟨u, h⟩).val : ℤ)
      else ((natBits (q D e) y.2.1.val ⟨u - Kh D e, by omega⟩).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  by_cases h : u < Kh D e
  · rw [dite_eq_left h]
    show (((dgEnc D e P).enc y (xIn D e ⟨u, hu⟩)).val : ℤ) = _
    rw [xIn_lo (show ((⟨u, hu⟩ : Fin _) : ℕ) < Kh D e from h), dg_rec, hW, hFldG,
      natBits_bitsNat]
    rfl
  · rw [dite_eq_right h]
    show (((dgEnc D e P).enc y (xIn D e ⟨u, hu⟩)).val : ℤ) = _
    rw [xIn_hi (show ¬ ((⟨u, hu⟩ : Fin _) : ℕ) < Kh D e from h)]
    rfl

omit [NeZero D] in
theorem q_lt_two_pow_Kh : q D e < 2 ^ Kh D e := by
  have := Nat.le_pow_clog (by norm_num : 1 < 2) (q D e + 1)
  unfold Kh; omega

omit [NeZero D] in
theorem hW_lt (c : DCtl D e) : hW D e c < 2 ^ Kh D e := bitsNat_lt _

omit [NeZero D] in
/-- The offset bits of the flipped register. -/
theorem xorY_off_bits (y : RegG D e) (j : Fin (q D e)) :
    natBits (q D e) (xorY D e y).2.1.val j =
      natBits (q D e) y.2.1.val j + maskW (q D e) (hW D e y.1) j := by
  have e1 : ∀ v : Fin (2 ^ q D e), natBits (q D e) v.val = (wordEquiv (q D e)).symm v := fun v => by
    rw [natBits, Fin.ofNat_val_eq_self]
  rw [e1, e1]
  show (wordEquiv (q D e)).symm (wordEquiv (q D e) _) j = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [DecidableEq P] in
/-- **The mask-flip block computes the bits of the flipped register.** -/
theorem xBits (y : RegG D e) :
    ProgBits (xWd D e) (xorEs (Kh D e) (q D e)) (xorO (Kh D e) (q D e))
      (fun i => (dgEnc D e P).enc y (xIn D e i))
      (fun i => (dgEnc D e P).enc (xorY D e y) (xIn D e i)) := by
  set b := fun i => (dgEnc D e P).enc y (xIn D e i) with hb
  obtain ⟨hLets, h2⟩ := xorEs_spec (q_lt_two_pow_Kh (D := D) (e := e)) (hW_lt y.1) (bitsZ_bounds b)
    (fun j => by rw [zero_add, x_bits y j (by have := j.2; omega), dite_eq_left j.2])
  have hlen : (xorEs (Kh D e) (q D e)).length = q D e := by simp [xorEs]
  refine ⟨hLets, fun i => ?_⟩
  have hi := i.2
  by_cases h : (i : ℕ) < Kh D e
  · have hO : xorO (Kh D e) (q D e) i = ((i : ℕ), 0) := by rw [xorO, ite_eq_left h]
    rw [hO]
    have hv := letsEval_lt (xorEs (Kh D e) (q D e)) (bitsZ b) (Kh D e + q D e)
      (show (i : ℕ) < Kh D e + q D e from hi)
    rw [hv, x_bits y i hi, dite_eq_left h]
    refine ⟨by rw [hlen]; omega, by unfold xWd; omega, by positivity, ?_⟩
    rw [Int.toNat_natCast, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    show _ = ((dgEnc D e P).enc (xorY D e y) (xIn D e i)).val
    rw [xIn_lo h, dg_rec]
    show _ = ((y.1.2.2.1 (Fin.natAdd (K₂ D e) (Fin.castAdd (bF e) ⟨i, h⟩))).val)
    rw [hW, hFldG, natBits_bitsNat]
    rfl
  · have hO : xorO (Kh D e) (q D e) i = (Kh D e + q D e + ((i : ℕ) - Kh D e), 0) := by
      rw [xorO, ite_eq_right h]
    rw [hO]
    have hj : (i : ℕ) - Kh D e < q D e := by omega
    have hv := h2 ⟨(i : ℕ) - Kh D e, hj⟩
    simp only at hv
    rw [hv]
    have hvb : bitsZ b (Kh D e + ((i : ℕ) - Kh D e)) =
        ((natBits (q D e) y.2.1.val ⟨(i : ℕ) - Kh D e, hj⟩).val : ℤ) := by
      rw [x_bits y _ (by omega), dite_eq_right (by omega)]
      congr 3; ext; simp
    rw [hvb]
    have hz := zmod_two_cases (natBits (q D e) y.2.1.val ⟨(i : ℕ) - Kh D e, hj⟩)
    show _ ∧ _ ∧ _ ∧ _ = ((dgEnc D e P).enc (xorY D e y) (xIn D e i)).val
    rw [xIn_hi h, dg_off, xorY_off_bits, maskW]
    refine ⟨by rw [hlen]; omega, by unfold xWd; omega, ?_, ?_⟩
    · rcases hz with hz | hz <;> rw [hz] <;> split_ifs <;> decide
    · rcases hz with hz | hz <;> rw [hz] <;> split_ifs <;> dsimp only <;> decide

omit [NeZero D] in
theorem xorY_invol (y : RegG D e) : xorY D e (xorY D e y) = y := (xorY D e).left_inv y

/-- **The mask flip of the offset bits below the width, exactly.** -/
theorem xorG_impl : Impl (dgEnc D e P) (ECirc.eval (xorC D e pa)) (permMat (xorY D e)) 0 := by
  have hl : ∀ i, ∃ g, xIn D e (P := P) i = Sum.inl g := fun i => by
    by_cases h1 : (i : ℕ) < Kh D e
    · exact ⟨_, xIn_lo h1⟩
    · exact ⟨_, xIn_hi h1⟩
  have hinj : Function.Injective (Sum.elim (xIn D e (P := P))
      (Sum.elim (⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩ :
        Fin (Kh D e + q D e) ↪ DgW D e ⊕ P)
        (Sum.elim (fun p => (Sum.inr (pa (Sum.inr (Sum.inl p))) : DgW D e ⊕ P))
          (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(xIn D e).injective h]
    all_goals first
      | (obtain ⟨g, hg⟩ := hl i; rw [hg] at h; exact absurd h (by simp))
      | (obtain ⟨g, hg⟩ := hl i'; rw [hg] at h; exact absurd h (by simp))
      | (have := pa.injective (Sum.inr_injective h); simp at this; try rw [this])
  have hG : 2 + 6 * xWd D e ^ 2 * letsSize (xorEs (Kh D e) (q D e)) ≤ xG D e := by
    rw [letsSize_xorEs]; rfl
  unfold xorC xorRC
  refine Impl.of_wordPerm (by unfold xWd; omega) hinj (xorEs_blk _ _).letsOK
    (xorEs_blk _ _).letsOK hG hG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun y w hw => ?_) (fun y => xBits y) (fun y => ?_)
  · rcases w with (((j | j | j | j) | (j | j)) | p)
    · rfl
    · rfl
    · rfl
    · rfl
    · refine absurd ?_ (hw ⟨Kh D e + j, by omega⟩)
      rw [xIn_hi (by simp)]
      congr 3; ext; simp
    · rfl
    · rfl
  · have := xBits (P := P) (xorY D e y)
    rwa [xorY_invol] at this

end XorGate

/-! ### The Hadamards on the low bits of Corollary D.2 -/

section HhGate

variable {D e : ℕ} [NeZero D]

open _root_.LinearQuerySynthesis.Dense

variable {P : Type*} [Fintype P] [DecidableEq P]

omit [NeZero D] in
theorem kron_off_mem {A : Matrix (Fin (q D e) → ZMod 2) (Fin (q D e) → ZMod 2) ℂ}
    (hA : A ∈ unitaryGroup _ ℂ) :
    (A ⊗ₖ (1 : Matrix (DCtl D e × Bool) (DCtl D e × Bool) ℂ)).submatrix (offE D e) (offE D e) ∈
      unitaryGroup _ ℂ :=
  WCirc.submatrix_equiv_mem_unitaryGroup (kronecker_mem_unitary hA (Submonoid.one_mem _)) _

omit [NeZero D] in
theorem kron_flag_mem {A : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ}
    (hA : A ∈ unitaryGroup _ ℂ) :
    (A ⊗ₖ (1 : Matrix (DCtl D e × Fin (Qn D e)) (DCtl D e × Fin (Qn D e)) ℂ)).submatrix
      (flagE D e) (flagE D e) ∈ unitaryGroup _ ℂ :=
  WCirc.submatrix_equiv_mem_unitaryGroup (kronecker_mem_unitary hA (Submonoid.one_mem _)) _

theorem tpow_word_mem {k : ℕ} (w : List OG) : tpow (fun _ : Fin k => owEval w) ∈ unitaryGroup _ ℂ :=
  tpow_mem_unitaryGroup fun _ => owEval_mem_unitaryGroup w

variable (pa : XorA D e ↪ P)

/-- **The Hadamards on the low bits in elementary gates**: `V†` on every offset wire, the mask
flip, `V` on every offset wire. -/
noncomputable def hhC : ECirc (DgW D e ⊕ P) :=
  (onWs (fun _ : Fin (q D e) => owAdj vWord)).map (offW D e) ++ xorC D e pa ++
    (onWs (fun _ : Fin (q D e) => vWord)).map (offW D e)

/-- **The Hadamards on the low `h` bits, controlled by the width, exactly.** -/
theorem hhG_impl : Impl (dgEnc D e P) (hhC pa).eval (GHh D e) 0 := by
  have h1 := offC_impl (D := D) (e := e) (P := P) (fun _ : Fin (q D e) => owAdj vWord)
  have h2 := xorG_impl (D := D) (e := e) pa
  have h3 := offC_impl (D := D) (e := e) (P := P) (fun _ : Fin (q D e) => vWord)
  have h12 := Impl.append h1 h2 (norm_le_one_of_mem_unitaryGroup (kron_off_mem (tpow_word_mem _)))
  have h123 := Impl.append h12 h3 (norm_le_one_of_mem_unitaryGroup (Submonoid.mul_mem _
    (permMat_mem_unitaryGroup _) (kron_off_mem (tpow_word_mem _))))
  unfold hhC
  rw [GHh_eq, Matrix.mul_assoc]
  exact h123.mono (by norm_num)

end HhGate

end Elem

end LinearQuerySynthesis
