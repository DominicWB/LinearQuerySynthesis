/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.CostPr
import LinearQuerySynthesis.Refined.LinHhP
import LinearQuerySynthesis.Refined.LinAct

/-!
# The Hadamards on the low bits with a linear number of gates

The circuit of `Elem/PrU.lean` (`V^{†⊗q}`, the mask flip, `V^{⊗q}`) with the mask flip of
`LinHhP.lean` on one-bit words: at most `8 q + 19 (8 lXG + 5 (Kh + q))` gates, with
`lXG = 5 + 48 · 2^Kh + 78 q`.

* `lpXor_impl`: the mask flip `pXorY`, exactly;
* **`lpHh_impl`**: the Hadamards on the low bits `pGHh`, exactly;
* `length_lpHhC_le`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Refined

namespace LHh

open Matrix SLC Elem LX

section XorGate

variable (pp : PPar)

/-- The work wires of the linear mask flip. -/
def lXG : ℕ := 5 + 48 * 2 ^ pp.Kh + 78 * pp.q

theorem lXG_pos : 0 < lXG pp := by unfold lXG; omega

/-- The ancillas of the linear mask flip: copies, padding, work. -/
abbrev LXorA := Fin ((pp.Kh + pp.q) * 1) ⊕ ((Fin (pp.Kh + pp.q) × Fin (3 - 1)) ⊕ Fin (lXG pp))

variable (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P]

/-- The width bits of the gate fields, then the offset bits, as one-bit words. -/
def lpXIn : Fin ((pp.Kh + pp.q) * 1) ↪ PW WT pp ⊕ P :=
  ⟨fun d => pXIn pp WT ⟨d, by have := d.2; omega⟩, fun a b h => by
    have := (pXIn pp WT).injective h
    ext; simpa using congrArg Fin.val this⟩

variable (pa : LXorA pp ↪ P)

/-- **The linear mask-flip circuit.** -/
noncomputable def lpXorRC : RCirc (PW WT pp ⊕ P) :=
  lwordPermRC 3 1 (lpXIn pp WT)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, lXG_pos pp⟩))))
    (lxorProg pp.Kh pp.q) (lxorProg pp.Kh pp.q) (lxorO pp.Kh pp.q) (lxorO pp.Kh pp.q)

/-- The linear mask flip in elementary gates. -/
noncomputable def lpXorC : ECirc (PW WT pp ⊕ P) := RCirc.lower (lpXorRC pp WT pa)

variable {pp WT}

theorem wordsZ_bit1 {n : ℕ} (b : Fin (n * 1) → ZMod 2) {u : ℕ} (hu : u < n) :
    wordsZ b u = ((b ⟨u, by omega⟩).val : ℤ) := by
  rw [wordsZ, dite_eq_left hu, bitsNat_eq_sum, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, mul_one, Nat.cast_inj]
  congr 2
  ext
  simp

theorem isBit_val (z : ZMod 2) : IsBit (z.val : ℤ) := by
  have := ZMod.val_lt z
  unfold IsBit
  omega

variable {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

omit [DecidableEq WT] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
theorem lpX_words (y : PRg Tg pp) (u : ℕ) (hu : u < pp.Kh + pp.q) :
    wordsZ (fun i => (pEnc NT pp P).enc y (lpXIn pp WT i)) u =
      if h : u < pp.Kh then ((natBits pp.Kh (pHW Tg pp y.1) ⟨u, h⟩).val : ℤ)
      else ((natBits pp.q y.2.1.val ⟨u - pp.Kh, by omega⟩).val : ℤ) := by
  rw [wordsZ_bit1 _ hu]
  have := pX_bits (NT := NT) (WT := WT) (P := P) y u hu
  rw [bitsZ, dite_eq_left hu] at this
  exact this

omit [Fintype WT] [DecidableEq WT] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
theorem lpXIn_lo {i : Fin ((pp.Kh + pp.q) * 1)} (h : (i : ℕ) < pp.Kh) :
    lpXIn pp WT (P := P) i = Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl
      (Fin.natAdd pp.K₂ (Fin.castAdd pp.b ⟨i, h⟩)))))) :=
  pXIn_lo (i := ⟨i, _⟩) h

omit [Fintype WT] [DecidableEq WT] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
theorem lpXIn_hi {i : Fin ((pp.Kh + pp.q) * 1)} (h : ¬ (i : ℕ) < pp.Kh) :
    lpXIn pp WT (P := P) i = Sum.inl (Sum.inr (Sum.inl ⟨i - pp.Kh, by have := i.2; omega⟩)) :=
  pXIn_hi (i := ⟨i, _⟩) h

omit [DecidableEq WT] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
/-- **The linear mask-flip program computes the bits of the flipped register.** -/
theorem lpXBits (hp : pp.OK) (y : PRg Tg pp) :
    LProgBits 3 (lxorProg pp.Kh pp.q) (lxorO pp.Kh pp.q)
      (fun i => (pEnc NT pp P).enc y (lpXIn pp WT i))
      (fun i => (pEnc NT pp P).enc (pXorY Tg pp y) (lpXIn pp WT i)) := by
  have hw := lpX_words (NT := NT) (WT := WT) (P := P) y
  obtain ⟨b, hb⟩ : ∃ b, (fun i => (pEnc NT pp P).enc y (lpXIn pp WT i)) = b := ⟨_, rfl⟩
  rw [hb] at hw ⊢
  have hh := pHW_lt (pp := pp) y.1
  obtain ⟨s1, s2, s3⟩ := lxorProg_spec (v := wordsZ b) hp.qKh.le hh
    (fun i hi => by
      rw [hw _ (by omega), dite_eq_left hi, natBits_apply, Nat.mod_eq_of_lt hh])
    (fun j hj => by
      rw [hw _ (by omega), dite_eq_right (by omega)]
      exact isBit_val _)
  have hlen := lxorProg_length pp.Kh pp.q
  refine ⟨s1, fun i => ?_⟩
  have hi := i.2
  by_cases h : (i : ℕ) < pp.Kh
  · have hO : lxorO pp.Kh pp.q i = ((i : ℕ), 0) := by rw [lxorO, ite_eq_left h]
    rw [hO]
    dsimp only
    rw [s2 _ (by omega), hw _ (by omega), dite_eq_left h]
    refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
    rw [Int.toNat_natCast, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    show _ = ((pEnc NT pp P).enc (pXorY Tg pp y) (lpXIn pp WT i)).val
    rw [lpXIn_lo h, pg_rec]
    show _ = ((y.1.2.2.1 (Fin.natAdd pp.K₂ (Fin.castAdd pp.b ⟨i, h⟩))).val)
    rw [pHW, hFldG, natBits_bitsNat]
    rfl
  · have hj : (i : ℕ) - pp.Kh < pp.q := by omega
    have hO : lxorO pp.Kh pp.q i =
        (pp.Kh + pp.q + (2 ^ (pp.Kh + 1) - 1) + ((i : ℕ) - pp.Kh), 0) := by
      rw [lxorO, ite_eq_right h]
    rw [hO]
    dsimp only
    rw [s3 _ hj, hw _ (by omega), dite_eq_right (by omega)]
    have hz := zmod_two_cases (natBits pp.q y.2.1.val ⟨pp.Kh + ((i : ℕ) - pp.Kh) - pp.Kh,
      by omega⟩)
    have e : (natBits pp.q y.2.1.val ⟨pp.Kh + ((i : ℕ) - pp.Kh) - pp.Kh, by omega⟩) =
        natBits pp.q y.2.1.val ⟨(i : ℕ) - pp.Kh, hj⟩ := by congr 1; ext; simp
    rw [e] at hz ⊢
    refine ⟨by rw [hlen]; omega, by omega, ?_, ?_⟩
    · rcases hz with hz | hz <;> rw [hz] <;> split_ifs <;> decide
    · show _ = ((pEnc NT pp P).enc (pXorY Tg pp y) (lpXIn pp WT i)).val
      rw [lpXIn_hi h, pg_off, pXorY_off_bits, maskW]
      rcases hz with hz | hz <;> rw [hz] <;> split_ifs <;> decide

/-- **The linear mask flip of the offset bits below the width, exactly.** -/
theorem lpXor_impl (hp : pp.OK) :
    Impl (pEnc NT pp P) (ECirc.eval (lpXorC pp WT pa)) (permMat (pXorY Tg pp)) 0 := by
  have hl : ∀ i, ∃ g, lpXIn pp WT (P := P) i = Sum.inl g := fun i => by
    by_cases h1 : (i : ℕ) < pp.Kh
    · exact ⟨_, lpXIn_lo h1⟩
    · exact ⟨_, lpXIn_hi h1⟩
  have hinj : Function.Injective (Sum.elim (lpXIn pp WT (P := P))
      (Sum.elim (⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩ :
        Fin ((pp.Kh + pp.q) * 1) ↪ PW WT pp ⊕ P)
        (Sum.elim (fun p => (Sum.inr (pa (Sum.inr (Sum.inl p))) : PW WT pp ⊕ P))
          (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(lpXIn pp WT).injective h]
    all_goals first
      | (obtain ⟨g, hg⟩ := hl i; rw [hg] at h; exact absurd h (by simp))
      | (obtain ⟨g, hg⟩ := hl i'; rw [hg] at h; exact absurd h (by simp))
      | (have := pa.injective (Sum.inr_injective h); simp at this; try rw [this])
  have hG : 2 + lletsCost 3 (lxorProg pp.Kh pp.q) ≤ lXG pp := by
    have := lletsCost_lxorProg 3 pp.Kh pp.q
    unfold lXG
    omega
  unfold lpXorC lpXorRC
  refine Impl.of_lwordPerm (by norm_num) hinj (lxorProg_ok hp.qKh.le) (lxorProg_ok hp.qKh.le) hG
    hG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun y w hw => ?_)
    (fun y => lpXBits hp y) (fun y => ?_)
  · rcases w with (((j | j | j | j) | (j | j)) | p)
    · rfl
    · rfl
    · rfl
    · rfl
    · refine absurd ?_ (hw ⟨pp.Kh + j, by omega⟩)
      rw [lpXIn_hi (by simp)]
      congr 3; ext; simp
    · rfl
    · rfl
  · have := lpXBits (P := P) (NT := NT) (WT := WT) hp (pXorY Tg pp y)
    rwa [pXorY_invol] at this

end XorGate

/-! ### The Hadamards on the low bits -/

section HhGate

variable {pp : PPar} {WT : Type*} [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
  [DecidableEq P] {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

variable (pa : LXorA pp ↪ P)

variable (pp WT) in
/-- **The Hadamards on the low bits with the linear mask flip**: `V†` on every offset wire, the
mask flip, `V` on every offset wire. -/
noncomputable def lpHhC : ECirc (PW WT pp ⊕ P) :=
  (onWs (fun _ : Fin pp.q => owAdj vWord)).map (pOffW WT pp) ++ lpXorC pp WT pa ++
    (onWs (fun _ : Fin pp.q => vWord)).map (pOffW WT pp)

/-- **The Hadamards on the low `h` bits, controlled by the width, exactly.** -/
theorem lpHh_impl [Nonempty Tg] (hp : pp.OK) :
    Impl (pEnc NT pp P) (lpHhC pp WT pa).eval (pGHh Tg pp) 0 := by
  have h1 := pOffC_impl (NT := NT) (P := P) (fun _ : Fin pp.q => owAdj vWord)
  have h2 := lpXor_impl (NT := NT) pa hp
  have h3 := pOffC_impl (NT := NT) (P := P) (fun _ : Fin pp.q => vWord)
  have h12 := Impl.append h1 h2 (norm_le_one_of_mem_unitaryGroup (pKron_off_mem (tpow_word_mem _)))
  have h123 := Impl.append h12 h3 (norm_le_one_of_mem_unitaryGroup (Submonoid.mul_mem _
    (permMat_mem_unitaryGroup _) (pKron_off_mem (tpow_word_mem _))))
  unfold lpHhC
  rw [pGHh_eq, Matrix.mul_assoc]
  exact h123.mono (by norm_num)

variable (pp WT) in
theorem length_lpXorC_le :
    (lpXorC pp WT pa).length ≤ 19 * (8 * lXG pp + 5 * ((pp.Kh + pp.q) * 1)) := by
  have hG : 2 + lletsCost 3 (lxorProg pp.Kh pp.q) ≤ lXG pp := by
    have := lletsCost_lxorProg 3 pp.Kh pp.q
    unfold lXG
    omega
  exact length_lowerLPerm_le _ _ _ _ _ _ _ _ _ _ _ hG hG

variable (pp WT) in
theorem length_lpHhC_le :
    (lpHhC pp WT pa).length ≤ 8 * pp.q + 19 * (8 * lXG pp + 5 * ((pp.Kh + pp.q) * 1)) := by
  unfold lpHhC
  have h1 := length_onWs_map (pOffW WT pp (P := P)) (owAdj vWord)
  have h2 := length_onWs_map (pOffW WT pp (P := P)) vWord
  have h3 := length_lpXorC_le pp WT pa
  simp only [List.length_append]
  rw [length_owAdj] at h1
  have hv : vWord.length = 4 := rfl
  rw [hv] at h1 h2
  omega

end HhGate

end LHh

end Refined

end LinearQuerySynthesis
