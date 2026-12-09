/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.PrSub

/-!
# Gate-level interval preparations in elementary gates: the binary phase

The phase gate of `prepCircG` for general parameters, as in `Elem/DensePhase.lean` (the residue
program `phProg` and `binPhase_bits` are reused): compute the residue bits, one phase gadget per
bit, uncompute.

* `pk₀`, `pPhC`, `pPhK`, `pKFld_eq_phK`, **`pPh_impl`**: within `2 bB η` for rotation words within
  `η`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section PhGate

variable (pp : PPar)

/-- The default phase residue of a word that is no code. -/
noncomputable abbrev pk₀ : ℕ :=
  ((recDec pp.K₂ pp.Qn pp.Bn (natBits pp.K₂ (2 ^ pp.K₂ - 1))).2.2 : ℕ)

/-- The width of the residue program. -/
abbrev pPhWd : ℕ := pp.K₂ + 3

/-- The number of work wires of the residue program. -/
def pPhG : ℕ := 2 + 6 * pPhWd pp ^ 2 * (3 * pp.K₂ + 11)

/-- The ancillas of the phase gate: the residue bits, padding, work, the gadget ancilla. -/
abbrev PPhA := Fin pp.bB ⊕ ((Fin pp.K₂ × Fin (pPhWd pp - 1)) ⊕ (Fin (pPhG pp) ⊕ Unit))

variable (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P]

/-- The bits read: the record part of the record word. -/
def pPhIn : Fin pp.K₂ ↪ PW WT pp ⊕ P :=
  ⟨fun j => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.castAdd (pp.Kh + pp.b) j))))),
    fun a b h => by simpa [Fin.ext_iff] using h⟩

variable (pa : PPhA pp ↪ P)

/-- The residue bits. -/
def pPhOut : Fin pp.bB ↪ PW WT pp ⊕ P :=
  ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pPhOut_apply (j : Fin pp.bB) : pPhOut pp WT pa j = Sum.inr (pa (Sum.inl j)) := rfl

/-- The padding wires. -/
def pPhPad (p : Fin pp.K₂ × Fin (pPhWd pp - 1)) : PW WT pp ⊕ P := Sum.inr (pa (Sum.inr (Sum.inl p)))

/-- The work wires. -/
def pPhWork (g : Fin (pPhG pp)) : PW WT pp ⊕ P := Sum.inr (pa (Sum.inr (Sum.inr (Sum.inl g))))

/-- The gadget ancilla. -/
def pPhAnc : PW WT pp ⊕ P := Sum.inr (pa (Sum.inr (Sum.inr (Sum.inr ()))))

/-- The outputs: the low `bB` bits of variable `K₂ + 2`. -/
def pPhO (j : Fin pp.bB) : ℕ × ℕ := (pp.K₂ + 2, (j : ℕ))

/-- The phase gadgets: on residue bit `j`, the phase `e^{2πi 2^j/B}`. -/
noncomputable def pPhList : List ((PW WT pp ⊕ P) × (PW WT pp ⊕ P) × ℝ) :=
  List.ofFn fun j : Fin pp.bB =>
    (pPhOut pp WT pa j, pPhAnc pp WT pa, -(2 * Real.pi * 2 ^ (j : ℕ) / 2 ^ pp.bB))

/-- **The phase gate in elementary gates**, with rotation words `wd`. -/
noncomputable def pPhC (wd : ℝ → List OG) : ECirc (PW WT pp ⊕ P) :=
  wordActC (pPhWd pp) (pPhIn pp WT) (pPhOut pp WT pa) (pPhPad pp WT pa) (pPhWork pp WT pa)
    (pPhAnc pp WT pa) (phProg pp.K₂ ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) (pk₀ pp)) (pPhO pp)
    (ctwsC wd (pPhList pp WT pa))

variable {pp WT}

variable {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
theorem pPh_bits (y : PRg Tg pp) (u : ℕ) (hu : u < pp.K₂) :
    bitsZ (fun i => (pEnc NT pp P).enc y (pPhIn pp WT i)) u =
      ((natBits pp.K₂ (bitsNat (splitL y.1.2.2.1)) ⟨u, hu⟩).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  show (((pEnc NT pp P).enc y (pPhIn pp WT ⟨u, hu⟩)).val : ℤ) = _
  show (((pEnc NT pp P).enc y
    (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.castAdd (pp.Kh + pp.b) ⟨u, hu⟩))))))).val :
      ℤ) = _
  rw [pg_rec, natBits_bitsNat]
  rfl

/-- The residue computed for the register: the number of the record word if it is a code, else
the default. -/
noncomputable def pPhK (y : PRg Tg pp) : ℕ :=
  if bitsNat (splitL y.1.2.2.1) < (pp.Qn + 1) * (pp.Qn + 1) * pp.Bn then
    bitsNat (splitL y.1.2.2.1) else pk₀ pp

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
/-- **The residue program computes the residue bits.** -/
theorem pPhBits (hp : pp.OK) (y : PRg Tg pp) :
    ProgBits (pPhWd pp) (phProg pp.K₂ ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) (pk₀ pp))
      (pPhO pp) (fun i => (pEnc NT pp P).enc y (pPhIn pp WT i)) (natBits pp.bB (pPhK y)) := by
  set b := fun i => (pEnc NT pp P).enc y (pPhIn pp WT i) with hb
  have hrec := hp.hrec
  have hB : pp.Bn ≤ 2 ^ pp.K₂ := (Nat.le_mul_of_pos_left _ (by positivity)).trans hrec
  have hk₀ : pk₀ pp < 2 ^ pp.K₂ := lt_of_lt_of_le (recDec _ _ _ _).2.2.2 hB
  obtain ⟨hLets, h2⟩ := phProg_spec hrec hk₀ (bitsNat_lt (splitL y.1.2.2.1)) (bitsZ_bounds b)
    (fun j => by rw [zero_add, pPh_bits y j j.2])
  have hlen : (phProg pp.K₂ ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) (pk₀ pp)).length = 3 := rfl
  refine ⟨hLets, fun j => ?_⟩
  have hj := j.2
  have hbK : pp.bB ≤ pp.K₂ := hp.bBK
  simp only [pPhO]
  rw [h2, hlen]
  refine ⟨by omega, by unfold pPhWd; omega, by positivity, ?_⟩
  rw [Int.toNat_natCast, natBits_apply, bit_mod_pow _ hj]
  rfl

omit [Fintype Tg] [DecidableEq Tg] in
/-- The phase residue of every record word: the residue of `pPhK`. -/
theorem pKFld_eq_phK (hp : pp.OK) (y : PRg Tg pp) :
    kFld pp.K₂ pp.Qn pp.Bn (splitL y.1.2.2.1) = ((pPhK y % pp.Bn : ℕ) : ℤ) := by
  have hrec := hp.hrec
  unfold kFld pPhK
  split_ifs with h
  · rw [(recDec_code hrec _ h).2.2]
  · have hb : ¬ bitsNat (natBits pp.K₂ (2 ^ pp.K₂ - 1)) <
        (pp.Qn + 1) * (pp.Qn + 1) * pp.Bn := by
      rw [bitsNat_natBits (by have := Nat.one_le_two_pow (n := pp.K₂); omega)]
      have := bitsNat_lt (splitL y.1.2.2.1)
      omega
    rw [recDec_noncode h hb, Nat.mod_eq_of_lt (recDec _ _ _ _).2.2.2]

/-- **The phase gate of `prepCircG`**: for rotation words within `η`, within `2 bB η`. -/
theorem pPh_impl (hp : pp.OK) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (pEnc NT pp P) (ECirc.eval (pPhC pp WT pa wd))
      (ctrl fun c : PCt Tg pp =>
        binPhase pp.Bn (kFld pp.K₂ pp.Qn pp.Bn (splitL c.2.2.1)) •
          (1 : Matrix (Fin pp.Qn × Bool) (Fin pp.Qn × Bool) ℂ))
      (2 * η * pp.bB) := by
  have hinj : Function.Injective (Sum.elim (pPhIn pp WT (P := P))
      (Sum.elim (pPhPad pp WT pa) (pPhWork pp WT pa))) := by
    rintro (i | i | i) (i' | i' | i') h
    · rw [(pPhIn pp WT).injective h]
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, pPhPad, pPhWork, pPhIn] at h
    all_goals first | (simp at h; done) | (simp at h; rw [h])
  have hout : ∀ a j, Sum.elim (pPhIn pp WT (P := P)) (Sum.elim (pPhPad pp WT pa) (pPhWork pp WT pa))
      a ≠ pPhOut pp WT pa j := by
    rintro (i | i | i) j h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, pPhPad, pPhWork, pPhIn, pPhOut_apply] at h <;>
      simp at h
  have hG : 2 + 6 * pPhWd pp ^ 2 *
      letsSize (phProg pp.K₂ ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) (pk₀ pp)) ≤ pPhG pp := by
    rw [letsSize_phProg]; rfl
  -- the encoding with the residue bits
  obtain ⟨E', hE'⟩ : ∃ E' : Enc (PRg Tg pp) (PW WT pp ⊕ P), ∀ y,
      E'.enc y = (wireLens (pPhOut pp WT pa)).set ((pEnc NT pp P).enc y)
        (natBits pp.bB (pPhK y)) :=
    ⟨(pEnc NT pp P).mapSt (RCirc.perm (wordBenRC (pPhWd pp) (pPhIn pp WT) (pPhOut pp WT pa)
      (pPhPad pp WT pa) (pPhWork pp WT pa) (pPhAnc pp WT pa)
      (phProg pp.K₂ ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) (pk₀ pp)) (pPhO pp))),
      fun y => by
        show RCirc.perm _ _ = _
        rw [wordBenRC_spec (by unfold pPhWd; omega) hinj hout (phProg_ok _ _ _) hG
          (fun p => rfl) (fun g => rfl) (pPhBits hp y)]
        congr 1; funext j; rw [pPhOut_apply, pg_pool, zero_add]⟩
  have hl : ∀ p ∈ pPhList pp WT pa, p.1 ≠ p.2.1 := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    simp only [pPhOut_apply, pPhAnc, ne_eq, Sum.inr.injEq]
    intro h
    have := pa.injective h
    simp at this
  have hdiag := Impl.of_diag (E := E') (ctwsC_err hwd (pPhList pp WT pa) hl)
  rw [ctrl_smul_one_eq_diagonal]
  refine (Impl.of_wordAct (by unfold pPhWd; omega) hinj hout (phProg_ok _ _ _) hG
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun y => natBits pp.bB (pPhK y))
    (fun y => pPhBits hp y) hE' ?_)
  have hlen : ((pPhList pp WT pa).length : ℝ) = pp.bB := by simp [pPhList]
  rw [hlen] at hdiag
  convert hdiag using 2
  funext y
  rw [pKFld_eq_phK hp, PPar.Bn, binPhase_bits, crzD, pPhList, List.map_ofFn, List.prod_ofFn,
    natBits_mod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  have hE'o : E'.enc y (pPhOut pp WT pa j) = natBits pp.bB (pPhK y) j := by
    rw [hE', wireLens_set_tgt]
  have hE'a : E'.enc y (pPhAnc pp WT pa) = 0 := by
    rw [hE', wireLens_set_of_not]
    · rfl
    · intro j' h
      simp only [pPhOut_apply, pPhAnc, Sum.inr.injEq] at h
      have := pa.injective h
      simp at this
  rw [hE'o, hE'a, rz_apply_diag]
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  simp only [h01, ite_false]
  split_ifs
  · rfl
  · congr 1
    push_cast; ring

end PhGate

end Elem

end LinearQuerySynthesis
