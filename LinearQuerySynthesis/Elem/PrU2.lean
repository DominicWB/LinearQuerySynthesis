/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.PrU

/-!
# Gate-level interval preparations in elementary gates: the flag rotation

For general parameters, as in `Elem/DenseU2.lean` (the comparison program `dgProg` and `rz_bits`
are reused).

* **`pDg_impl`**: the diagonal `pGDg` (compute the controls, a controlled twirl per bit onto the
  flag, uncompute), within `2bη`.
* **`pCr_impl`**: the controlled flag rotation `pGCr`, within `2bη`.
* **`pA_impl`**: the attenuated preparation `pGA = pGCr · pGHh`, within `2bη`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section DgGate

variable (pp : PPar)

/-- The default length of a word that is no code. -/
noncomputable abbrev pd₀ : ℕ :=
  ((recDec pp.K₂ pp.Qn pp.Bn (natBits pp.K₂ (2 ^ pp.K₂ - 1))).2.1 : ℕ)

/-- The width of the comparison program. -/
abbrev pDWd : ℕ := 3 * pp.K₂ + 4

/-- The number of work wires of the comparison program. -/
def pDG : ℕ := 2 + 6 * pDWd pp ^ 2 * (3 * pp.K₂ + 3 * pp.q + pp.b + 40)

/-- The ancillas of the flag rotation: the controls, padding, work. -/
abbrev PDgA := Fin pp.b ⊕ ((Fin (pp.K₂ + pp.b + pp.q) × Fin (pDWd pp - 1)) ⊕ Fin (pDG pp))

variable (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P]

/-- The bits read: the record, the residue, the offset. -/
def pDgInF (i : Fin (pp.K₂ + pp.b + pp.q)) : PW WT pp ⊕ P :=
  if h : (i : ℕ) < pp.K₂ then
    Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.castAdd (pp.Kh + pp.b) ⟨i, h⟩)))))
  else if h' : (i : ℕ) < pp.K₂ + pp.b then
    Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl
      (Fin.natAdd pp.K₂ (Fin.natAdd pp.Kh ⟨i - pp.K₂, by omega⟩))))))
  else Sum.inl (Sum.inr (Sum.inl ⟨i - (pp.K₂ + pp.b), by omega⟩))

omit [DecidableEq P] [Fintype P] [Fintype WT] [DecidableEq WT] in
theorem pDgInF_inj : Function.Injective (pDgInF pp WT (P := P)) := by
  intro i i' h
  have := i.2
  have := i'.2
  unfold pDgInF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- The bits read by the comparison program. -/
def pDgIn : Fin (pp.K₂ + pp.b + pp.q) ↪ PW WT pp ⊕ P := ⟨pDgInF pp WT, pDgInF_inj pp WT⟩

variable (pa : PDgA pp ↪ P)

/-- The control wires. -/
def pDgOut : Fin pp.b ↪ PW WT pp ⊕ P :=
  ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pDgOut_apply (j : Fin pp.b) : pDgOut pp WT pa j = Sum.inr (pa (Sum.inl j)) := rfl

/-- The padding wires. -/
def pDgPad (p : Fin (pp.K₂ + pp.b + pp.q) × Fin (pDWd pp - 1)) : PW WT pp ⊕ P :=
  Sum.inr (pa (Sum.inr (Sum.inl p)))

/-- The work wires. -/
def pDgWork (g : Fin (pDG pp)) : PW WT pp ⊕ P := Sum.inr (pa (Sum.inr (Sum.inr g)))

/-- The controlled rotations: on control `i`, `R_z(2π 2^i/2^b)` on the flag. -/
noncomputable def pDgList : List ((PW WT pp ⊕ P) × (PW WT pp ⊕ P) × ℝ) :=
  List.ofFn fun i : Fin pp.b =>
    (pDgOut pp WT pa i, pFlagW WT pp (P := P) 0, 2 * Real.pi * 2 ^ (i : ℕ) / 2 ^ pp.b / 2)

/-- The comparison program. -/
noncomputable abbrev pDgP : List WExp :=
  dgProg pp.K₂ pp.b pp.q ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) ((pp.Qn + 1) * pp.Bn)
    pp.bB (pp.Qn + 1) (pd₀ pp)

/-- **The diagonal of the flag rotation in elementary gates.** -/
noncomputable def pDgC (wd : ℝ → List OG) : ECirc (PW WT pp ⊕ P) :=
  wordActC (pDWd pp) (pDgIn pp WT) (pDgOut pp WT pa) (pDgPad pp WT pa) (pDgWork pp WT pa)
    (pDgWork pp WT pa ⟨0, by unfold pDG; omega⟩) (pDgP pp) (dgO pp.K₂ pp.b pp.q)
    (ctwsC wd (pDgList pp WT pa))

variable {pp WT}

variable {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

omit [Fintype Tg] [DecidableEq Tg] in
/-- The residue bits of the register. -/
theorem pMW_eq (c : PCt Tg pp) :
    pMW Tg pp c =
      bitsNat (fun i : Fin pp.b => c.2.2.1 (Fin.natAdd pp.K₂ (Fin.natAdd pp.Kh i))) :=
  rfl

omit [Fintype Tg] [DecidableEq Tg] in
/-- The length of every record word: the field of its number if it is a code, the default
otherwise. -/
theorem pDW_eq (hp : pp.OK) (c : PCt Tg pp) :
    pDW Tg pp c = if bitsNat (splitL c.2.2.1) < (pp.Qn + 1) * (pp.Qn + 1) * pp.Bn then
      bitsNat (splitL c.2.2.1) / pp.Bn % (pp.Qn + 1) else pd₀ pp := by
  have hrec := hp.hrec
  unfold pDW dFld
  split_ifs with h
  · rw [(recDec_code hrec _ h).2.1]
  · have hb : ¬ bitsNat (natBits pp.K₂ (2 ^ pp.K₂ - 1)) <
        (pp.Qn + 1) * (pp.Qn + 1) * pp.Bn := by
      rw [bitsNat_natBits (by have := Nat.one_le_two_pow (n := pp.K₂); omega)]
      have := bitsNat_lt (splitL c.2.2.1)
      omega
    rw [recDec_noncode h hb]

omit [DecidableEq WT] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
theorem pDg_bits (y : PRg Tg pp) (u : ℕ) (hu : u < pp.K₂ + pp.b + pp.q) :
    bitsZ (fun i => (pEnc NT pp P).enc y (pDgIn pp WT i)) u =
      if h : u < pp.K₂ then
        ((natBits pp.K₂ (bitsNat (splitL y.1.2.2.1)) ⟨u, h⟩).val : ℤ)
      else if h' : u < pp.K₂ + pp.b then
        ((y.1.2.2.1 (Fin.natAdd pp.K₂ (Fin.natAdd pp.Kh ⟨u - pp.K₂, by omega⟩))).val : ℤ)
      else ((natBits pp.q y.2.1.val ⟨u - (pp.K₂ + pp.b), by omega⟩).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  show (((pEnc NT pp P).enc y (pDgInF pp WT ⟨u, hu⟩)).val : ℤ) = _
  unfold pDgInF
  by_cases h : u < pp.K₂
  · simp only [h, dite_true]
    rw [pg_rec, natBits_bitsNat]
    rfl
  · by_cases h' : u < pp.K₂ + pp.b
    · simp only [h, h', dite_true, dite_false]
      rw [pg_rec]
    · simp only [h, h', dite_false]
      rfl

/-- The controls: the residue bit when the offset is below the length. -/
noncomputable def pDgCv (y : PRg Tg pp) (i : Fin pp.b) : ZMod 2 :=
  if (y.2.1 : ℕ) < pDW Tg pp y.1 then y.1.2.2.1 (Fin.natAdd pp.K₂ (Fin.natAdd pp.Kh i)) else 0

omit [DecidableEq WT] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
/-- **The comparison program computes the controls.** -/
theorem pDgBits (hp : pp.OK) (y : PRg Tg pp) :
    ProgBits (pDWd pp) (pDgP pp) (dgO pp.K₂ pp.b pp.q)
      (fun i => (pEnc NT pp P).enc y (pDgIn pp WT i)) (pDgCv y) := by
  set b := fun i => (pEnc NT pp P).enc y (pDgIn pp WT i) with hb
  have hrec := hp.hrec
  have hQn : pp.Qn = 2 ^ pp.q := rfl
  have hBn : pp.Bn = 2 ^ pp.bB := rfl
  have hq := hp.qK
  have hm : (pp.Qn + 1) * pp.Bn ≤ 2 ^ pp.K₂ := pm_le_N.trans hrec
  have hd₀ : pd₀ pp ≤ 2 ^ pp.q :=
    Nat.lt_succ_iff.1 (recDec pp.K₂ pp.Qn pp.Bn (natBits pp.K₂ (2 ^ pp.K₂ - 1))).2.1.2
  obtain ⟨hLets, h7⟩ := dgProg_spec hrec (by positivity) hm (by rw [hBn]) hq hd₀ (by omega)
    (bitsNat_lt (splitL y.1.2.2.1)) y.2.1.2 (bitsZ_bounds b)
    (fun j => by rw [zero_add, pDg_bits y j (by have := j.2; omega), dite_eq_left j.2])
    (fun j => by
      rw [pDg_bits y (pp.K₂ + pp.b + j) (by have := j.2; omega), dite_eq_right (by omega),
        dite_eq_right (by omega)]
      congr 3; ext; simp)
  refine ⟨hLets, fun i => ?_⟩
  have hi := i.2
  simp only [dgO]
  rw [h7 i, ← hBn, ← pDW_eq hp]
  have hv : bitsZ b (pp.K₂ + i) =
      ((y.1.2.2.1 (Fin.natAdd pp.K₂ (Fin.natAdd pp.Kh i))).val : ℤ) := by
    rw [pDg_bits y (pp.K₂ + i) (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    simp
  rw [hv]
  refine ⟨by rw [dgProg_len]; omega, by unfold pDWd; omega, by split_ifs <;> positivity, ?_⟩
  unfold pDgCv
  split_ifs with h
  · rw [Int.toNat_natCast, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · rfl

/-- **The diagonal of the flag rotation**, within `2bη` for rotation words within `η`. -/
theorem pDg_impl (hp : pp.OK) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (pEnc NT pp P) (ECirc.eval (pDgC pp WT pa wd)) (pGDg Tg pp) (2 * η * pp.b) := by
  have hinj : Function.Injective (Sum.elim (pDgIn pp WT (P := P))
      (Sum.elim (pDgPad pp WT pa) (pDgWork pp WT pa))) := by
    rintro (i | i | i) (i' | i' | i') h
    · rw [(pDgIn pp WT).injective h]
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, pDgPad, pDgWork, pDgIn,
      Function.Embedding.coeFn_mk, pDgInF] at h
    all_goals first | split_ifs at h | (simp at h; done) |
      (simp at h; rw [h])
  have hout : ∀ a j, Sum.elim (pDgIn pp WT (P := P)) (Sum.elim (pDgPad pp WT pa)
      (pDgWork pp WT pa)) a ≠ pDgOut pp WT pa j := by
    rintro (i | i | i) j h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, pDgPad, pDgWork, pDgIn, pDgOut_apply,
        Function.Embedding.coeFn_mk, pDgInF] at h
    · split_ifs at h
    all_goals simp at h
  have hG : 2 + 6 * pDWd pp ^ 2 * letsSize (pDgP pp) ≤ pDG pp := by
    have := letsSize_dgProg pp.K₂ pp.b pp.q ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn)
      ((pp.Qn + 1) * pp.Bn) pp.bB (pp.Qn + 1) (pd₀ pp)
    unfold pDG
    have h6 : 6 * pDWd pp ^ 2 * letsSize (pDgP pp) ≤
        6 * pDWd pp ^ 2 * (3 * pp.K₂ + 3 * pp.q + pp.b + 40) := Nat.mul_le_mul_left _ this
    omega
  -- the encoding with the controls
  obtain ⟨E', hE'⟩ : ∃ E' : Enc (PRg Tg pp) (PW WT pp ⊕ P), ∀ y,
      E'.enc y = (wireLens (pDgOut pp WT pa)).set ((pEnc NT pp P).enc y) (pDgCv y) :=
    ⟨(pEnc NT pp P).mapSt (RCirc.perm (wordBenRC (pDWd pp) (pDgIn pp WT) (pDgOut pp WT pa)
      (pDgPad pp WT pa) (pDgWork pp WT pa) (pDgWork pp WT pa ⟨0, by unfold pDG; omega⟩)
      (pDgP pp) (dgO pp.K₂ pp.b pp.q))),
      fun y => by
        show RCirc.perm _ _ = _
        rw [wordBenRC_spec (by unfold pDWd; omega) hinj hout (dgProg_ok _ _ _ _ _ _ _ _) hG
          (fun p => rfl) (fun g => rfl) (pDgBits hp y)]
        congr 1; funext j; rw [pDgOut_apply, pg_pool, zero_add]⟩
  have hl : ∀ p ∈ pDgList pp WT pa, p.1 ≠ p.2.1 := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    simp [pDgOut_apply, pFlagW_zero]
  have hdiag := Impl.of_diag (E := E') (ctwsC_err hwd (pDgList pp WT pa) hl)
  refine Impl.of_wordAct (by unfold pDWd; omega) hinj hout (dgProg_ok _ _ _ _ _ _ _ _) hG
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) pDgCv (fun y => pDgBits hp y) hE' ?_
  have hlen : ((pDgList pp WT pa).length : ℝ) = pp.b := by simp [pDgList]
  rw [hlen] at hdiag
  unfold pGDg
  convert hdiag using 2
  funext y
  have hE'o : ∀ j, E'.enc y (pDgOut pp WT pa j) = pDgCv y j := fun j => by
    rw [hE', wireLens_set_tgt]
  have hE'f : E'.enc y (pFlagW WT pp (P := P) 0) = bz y.2.2 := by
    rw [hE', wireLens_set_of_not, pFlagW_zero, pg_flag_bz]
    intro j h
    rw [pDgOut_apply, pFlagW_zero] at h
    exact absurd h (by simp)
  rw [crzD, pDgList, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply, hE'o, hE'f]
  unfold pDgCv
  by_cases h : (y.2.1 : ℕ) < pDW Tg pp y.1
  · simp only [h, ite_true]
    rw [pAW, pMW_eq, rz_bits]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    ring
  · simp only [h, ite_false, ite_true, Finset.prod_const_one]

end DgGate

/-! ### The controlled flag rotation and the attenuated preparation -/

section AGate

variable {pp : PPar} {WT : Type*} [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
  [DecidableEq P] {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

theorem pGDg_mem : pGDg Tg pp ∈ unitaryGroup _ ℂ :=
  diagonal_mem_unitaryGroup_of fun y => by
    split_ifs
    · exact star_rz_mul_self _ _
    · simp

theorem pGHh_mem : pGHh Tg pp ∈ unitaryGroup _ ℂ :=
  ctrl_mem_unitaryGroup fun _ => kronecker_mem_unitary (hadAt_mem _ _) (Submonoid.one_mem _)

theorem pGCr_mem : pGCr Tg pp ∈ unitaryGroup _ ℂ := ctrl_mem_unitaryGroup fun _ => crot_mem _ _ _

theorem pGA_mem : pGA Tg pp ∈ unitaryGroup _ ℂ :=
  ctrl_mem_unitaryGroup fun _ => adGate_mem _ _ _ _

variable (pD : PDgA pp ↪ P) (pX : PXorA pp ↪ P)

variable (pp WT) in
/-- **The controlled flag rotation in elementary gates**: `(S H)†` on the flag, the diagonal,
`S H` on the flag. -/
noncomputable def pCrC (wd : ℝ → List OG) : ECirc (PW WT pp ⊕ P) :=
  (onWs (fun _ : Fin 1 => owAdj wWord)).map (pFlagW WT pp) ++ pDgC pp WT pD wd ++
    (onWs (fun _ : Fin 1 => wWord)).map (pFlagW WT pp)

/-- **The controlled flag rotation of `U`**, within `2bη`. -/
theorem pCr_impl [Nonempty Tg] (hp : pp.OK) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (pEnc NT pp P) (pCrC pp WT pD wd).eval (pGCr Tg pp) (2 * η * pp.b) := by
  have h1 := pFlagC_impl (NT := NT) (pp := pp) (P := P) (owAdj wWord)
  have h2 := pDg_impl (NT := NT) pD hp hwd
  have h3 := pFlagC_impl (NT := NT) (pp := pp) (P := P) wWord
  have h12 := Impl.append h1 h2
    (norm_le_one_of_mem_unitaryGroup (pKron_flag_mem (tpow_word_mem _)))
  have h123 := Impl.append h12 h3 (norm_le_one_of_mem_unitaryGroup (Submonoid.mul_mem _ pGDg_mem
    (pKron_flag_mem (tpow_word_mem _))))
  unfold pCrC
  rw [pGCr_eq, Matrix.mul_assoc]
  exact h123.mono (le_of_eq (by ring))

variable (pp WT) in
/-- **The attenuated preparation `A` in elementary gates**: the Hadamards on the low bits, then
the flag rotation. -/
noncomputable def pAC (wd : ℝ → List OG) : ECirc (PW WT pp ⊕ P) :=
  pHhC pp WT pX ++ pCrC pp WT pD wd

/-- **The attenuated preparation of `U`, controlled by the record**, within `2bη`. -/
theorem pA_impl [Nonempty Tg] (hp : pp.OK) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (pEnc NT pp P) (pAC pp WT pD pX wd).eval (pGA Tg pp) (2 * η * pp.b) := by
  have h := Impl.append (pHh_impl (NT := NT) pX hp) (pCr_impl (NT := NT) pD hp hwd)
    (norm_le_one_of_mem_unitaryGroup pGHh_mem)
  rw [pGA_eq]
  exact h.mono (le_of_eq (by ring))

end AGate

end Elem

end LinearQuerySynthesis
