import LinearQuerySynthesis.Elem.PrPhase
import LinearQuerySynthesis.Elem.CostPr
import LinearQuerySynthesis.Refined.LinAct
import LinearQuerySynthesis.Consistency.LinGeneric

/-! # Corollary D.2: the linear phase gate of a preparation (core) -/

/-! ## Linear-width phase-gate core (`Elem.pPhC` and residue-program construction) -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC Refined LX

/-! ### The residue program with a word input -/

section PhLProg

/-- **The residue program with a word input and no multiplication**: input word `0` is the number
`R`; variable `1` is `[R < M]`, `2` the default `k₀`, `3` is `R` when `R < M` and `k₀` otherwise. -/
def phLProg (K M k₀ : ℕ) : List LE :=
  [.e (.sub (.cst 0) (.sar (.sub (.var 0) (.cst (M : ℤ))) K)), .e (.cst (k₀ : ℤ)), .sel 1 0 2]

theorem phLProg_ok (K M k₀ : ℕ) : LLetsOK (phLProg K M k₀) 1 := by
  refine lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_nil _)))
  all_goals simp only [LE.VarsLt, WExp.VarsLt, true_and, and_true]
  all_goals omega

theorem phLProg_mulFree (K M k₀ : ℕ) : ∀ x ∈ phLProg K M k₀, x.MulFree := by
  intro x hx
  simp only [phLProg, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp [LE.MulFree, WExp.MulFree]

theorem lletsCost_phLProg (K M k₀ W : ℕ) : lletsCost W (phLProg K M k₀) = 18 * W := by
  simp only [lletsCost, phLProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    LE.cost, wcostE]
  ring

/-- **The residue program is in range and computes `R` or `k₀`.** -/
theorem phLProg_spec {K M k₀ R : ℕ} (hM : M ≤ 2 ^ K) (hk₀ : k₀ < 2 ^ K) (hR : R < 2 ^ K)
    {v : ℕ → ℤ} (h0 : v 0 = R) :
    LLetsIn (K + 3) (phLProg K M k₀) v 1 ∧
      lletsEval (phLProg K M k₀) v 1 3 = ((if R < M then R else k₀ : ℕ) : ℤ) := by
  obtain ⟨F, hF⟩ : ∃ F, lletsEval (phLProg K M k₀) v 1 = F := ⟨_, rfl⟩
  have hok := phLProg_ok K M k₀
  have hfix : ∀ j (hj : j < 3), F (1 + j) =
      ((phLProg K M k₀)[j]'(by simp [phLProg]; omega)).eval F :=
    fun j hj => by rw [← hF]; exact lletsEval_fix _ _ _ hok j _
  have pK : (0 : ℤ) < 2 ^ K := by positivity
  have hRz : (R : ℤ) < 2 ^ K := by exact_mod_cast hR
  have hMz : (M : ℤ) ≤ 2 ^ K := by exact_mod_cast hM
  have hkz : (k₀ : ℤ) < 2 ^ K := by exact_mod_cast hk₀
  have hR0 : (0 : ℤ) ≤ R := by positivity
  have hk0 : (0 : ℤ) ≤ k₀ := by positivity
  have f0 : F 0 = R := by rw [← hF, lletsEval_lt _ _ _ (by norm_num), h0]
  have hs : ((R : ℤ) - M) / 2 ^ K = if R < M then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have f1 : F 1 = if R < M then 1 else 0 := by
    rw [hfix 0 (by omega)]
    show 0 - (F 0 - M) / 2 ^ K = _
    rw [f0, hs]; split_ifs <;> simp
  have f2 : F 2 = k₀ := by
    rw [hfix 1 (by omega)]; rfl
  have f3 : F 3 = ((if R < M then R else k₀ : ℕ) : ℤ) := by
    rw [hfix 2 (by omega)]
    show (if F 1 % 2 = 1 then F 0 else F 2) = _
    rw [f1, f0, f2]
    by_cases h : R < M <;> simp [h]
  have hin : ∀ x : ℤ, InRange (K + 3) x ↔ -(4 * 2 ^ K) ≤ x ∧ x < 4 * 2 ^ K := fun x => by
    have : (2 : ℤ) ^ (K + 3 - 1) = 4 * 2 ^ K := by
      rw [show K + 3 - 1 = K + 2 by omega, pow_add]; ring
    rw [InRange, this]
  refine ⟨?_, by rw [hF]; exact f3⟩
  refine LLetsIn_of_fix _ _ _ _ hok fun j hj => ?_
  rw [hF]
  have hj3 : j < 3 := by simpa [phLProg] using hj
  interval_cases j
  · simp only [phLProg, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, WExp.eval, hin, f0, hs]
    split_ifs <;> and_intros <;> omega
  · simp only [phLProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, hin]
    and_intros <;> omega
  · simp only [phLProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, hin, f0, f1, f2]
    split_ifs <;> and_intros <;> omega

end PhLProg

/-! ### The phase gate of a preparation with word inputs -/

section PhLGate

variable (pp : PPar)

/-- The width of the residue program. -/
abbrev pPhLWd : ℕ := pp.K₂ + 3

/-- The number of work wires of the residue program: `2 + 18 (K₂ + 3)`. -/
def pPhLG : ℕ := 2 + 18 * (pp.K₂ + 3)

/-- **The ancillas of the linear phase gate**: the residue bits, the padding of the input word,
the work wires, the gadget ancilla. -/
abbrev PPhLA := Fin pp.bB ⊕ ((Fin 1 × Fin (pPhLWd pp - pp.K₂)) ⊕ (Fin (pPhLG pp) ⊕ Unit))

/-- **`bB + 18 K₂ + 60` ancillas.** -/
theorem card_PPhLA : Fintype.card (PPhLA pp) = pp.bB + 18 * pp.K₂ + 60 := by
  simp [PPhLA, pPhLG]
  omega

variable (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P]

/-- The data bits of the input word: the record part of the record word. -/
def pPhLIn : Fin (1 * pp.K₂) ↪ PW WT pp ⊕ P :=
  ⟨fun j => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl
      (Fin.castAdd (pp.Kh + pp.b) ⟨j, by have := j.2; omega⟩))))),
    fun a b h => by simpa [Fin.ext_iff] using h⟩

variable (pa : PPhLA pp ↪ P)

/-- The residue bits. -/
def pPhLOut : Fin pp.bB ↪ PW WT pp ⊕ P :=
  ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pPhLOut_apply (j : Fin pp.bB) : pPhLOut pp WT pa j = Sum.inr (pa (Sum.inl j)) := rfl

/-- The padding wires of the input word. -/
def pPhLPad (p : Fin 1 × Fin (pPhLWd pp - pp.K₂)) : PW WT pp ⊕ P :=
  Sum.inr (pa (Sum.inr (Sum.inl p)))

/-- The work wires. -/
def pPhLWork (g : Fin (pPhLG pp)) : PW WT pp ⊕ P := Sum.inr (pa (Sum.inr (Sum.inr (Sum.inl g))))

/-- The gadget ancilla. -/
def pPhLAnc : PW WT pp ⊕ P := Sum.inr (pa (Sum.inr (Sum.inr (Sum.inr ()))))

/-- The outputs: the low `bB` bits of variable `3`. -/
def pPhLO (j : Fin pp.bB) : ℕ × ℕ := (3, (j : ℕ))

/-- The residue program of the preparation. -/
noncomputable abbrev pPhLP : List LE := phLProg pp.K₂ ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) (pk₀ pp)

/-- The phase gadgets: on residue bit `j`, the phase `e^{2πi 2^j/B}` (as in `Elem.pPhList`). -/
noncomputable def pPhLList : List ((PW WT pp ⊕ P) × (PW WT pp ⊕ P) × ℝ) :=
  List.ofFn fun j : Fin pp.bB =>
    (pPhLOut pp WT pa j, pPhLAnc pp WT pa, -(2 * Real.pi * 2 ^ (j : ℕ) / 2 ^ pp.bB))

/-- **The phase gate with a linear number of wires**, with rotation words `wd`: compute the residue
bits with `lwordActC`, one phase gadget per bit, uncompute. -/
noncomputable def pPhLC (wd : ℝ → List OG) : ECirc (PW WT pp ⊕ P) :=
  lwordActC (pPhLWd pp) pp.K₂ (n := 1) (pPhLIn pp WT) (pPhLOut pp WT pa) (pPhLPad pp WT pa)
    (pPhLWork pp WT pa) (pPhLAnc pp WT pa) (pPhLP pp) (pPhLO pp) (ctwsC wd (pPhLList pp WT pa))

variable {pp WT}

variable {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
/-- The input word is the number of the record part. -/
theorem pPhL_word (y : PRg Tg pp) :
    wordsZ (fun i => (pEnc NT pp P).enc y (pPhLIn pp WT i)) 0 = (bitsNat (splitL y.1.2.2.1) : ℤ) := by
  rw [wordsZ, dite_eq_left (by norm_num)]
  congr 2
  funext j
  show (pEnc NT pp P).enc y (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl
    (Fin.castAdd (pp.Kh + pp.b) _)))))) = _
  rw [pg_rec]
  exact congrArg _ (Fin.ext (by simp))

omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] [DecidableEq WT] in
/-- **The residue program computes the residue bits.** -/
theorem pPhLBits (hp : pp.OK) (y : PRg Tg pp) :
    LProgBits (pPhLWd pp) (pPhLP pp) (pPhLO pp)
      (fun i => (pEnc NT pp P).enc y (pPhLIn pp WT i)) (natBits pp.bB (pPhK y)) := by
  have hrec := hp.hrec
  have hB : pp.Bn ≤ 2 ^ pp.K₂ := (Nat.le_mul_of_pos_left _ (by positivity)).trans hrec
  have hk₀ : pk₀ pp < 2 ^ pp.K₂ := lt_of_lt_of_le (recDec _ _ _ _).2.2.2 hB
  obtain ⟨hLets, h3⟩ := phLProg_spec hrec hk₀ (bitsNat_lt (splitL y.1.2.2.1))
    (pPhL_word (NT := NT) (P := P) y)
  refine ⟨hLets, fun j => ?_⟩
  have hj := j.2
  have hbK : pp.bB ≤ pp.K₂ := hp.bBK
  simp only [pPhLO]
  rw [h3]
  refine ⟨by simp [pPhLP, phLProg], by unfold pPhLWd; omega, by positivity, ?_⟩
  rw [Int.toNat_natCast, natBits_apply, bit_mod_pow _ hj]
  rfl

/-- **The phase gate of a preparation with a linear number of wires**: the matrix and error of
`Elem.pPh_impl`, for rotation words within `η`, within `2 bB η`. -/
theorem pPhL_impl (hp : pp.OK) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (pEnc NT pp P) (ECirc.eval (pPhLC pp WT pa wd))
      (ctrl fun c : PCt Tg pp =>
        binPhase pp.Bn (kFld pp.K₂ pp.Qn pp.Bn (splitL c.2.2.1)) •
          (1 : Matrix (Fin pp.Qn × Bool) (Fin pp.Qn × Bool) ℂ))
      (2 * η * pp.bB) := by
  have hinj : Function.Injective (Sum.elim (pPhLIn pp WT (P := P))
      (Sum.elim (pPhLPad pp WT pa) (pPhLWork pp WT pa))) := by
    rintro (i | i | i) (i' | i' | i') h
    · rw [(pPhLIn pp WT).injective h]
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, pPhLPad, pPhLWork, pPhLIn] at h
    all_goals first | (simp at h; done) | (simp at h; rw [h])
  have hout : ∀ a j, Sum.elim (pPhLIn pp WT (P := P))
      (Sum.elim (pPhLPad pp WT pa) (pPhLWork pp WT pa)) a ≠ pPhLOut pp WT pa j := by
    rintro (i | i | i) j h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, pPhLPad, pPhLWork, pPhLIn, pPhLOut_apply] at h <;>
      simp at h
  have hG : 2 + lletsCost (pPhLWd pp) (pPhLP pp) ≤ pPhLG pp := by
    rw [lletsCost_phLProg]; unfold pPhLG pPhLWd; omega
  have hK : pp.K₂ < pPhLWd pp := by unfold pPhLWd; omega
  -- the encoding with the residue bits
  obtain ⟨E', hE'⟩ : ∃ E' : Enc (PRg Tg pp) (PW WT pp ⊕ P), ∀ y,
      E'.enc y = (wireLens (pPhLOut pp WT pa)).set ((pEnc NT pp P).enc y)
        (natBits pp.bB (pPhK y)) :=
    ⟨(pEnc NT pp P).mapSt (RCirc.perm (lwordBenRC (pPhLWd pp) pp.K₂ (n := 1) (pPhLIn pp WT)
      (pPhLOut pp WT pa) (pPhLPad pp WT pa) (pPhLWork pp WT pa) (pPhLAnc pp WT pa) (pPhLP pp)
      (pPhLO pp))),
      fun y => by
        show RCirc.perm _ _ = _
        rw [lwordBenRC_spec hK hinj hout (phLProg_ok _ _ _) hG
          (fun p => rfl) (fun g => rfl) (pPhLBits hp y)]
        congr 1; funext j; rw [pPhLOut_apply, pg_pool, zero_add]⟩
  have hl : ∀ p ∈ pPhLList pp WT pa, p.1 ≠ p.2.1 := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    simp only [pPhLOut_apply, pPhLAnc, ne_eq, Sum.inr.injEq]
    intro h
    have := pa.injective h
    simp at this
  have hdiag := Impl.of_diag (E := E') (ctwsC_err hwd (pPhLList pp WT pa) hl)
  rw [ctrl_smul_one_eq_diagonal]
  refine (Impl.of_lwordAct hK hinj hout (phLProg_ok _ _ _) hG
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun y => natBits pp.bB (pPhK y))
    (fun y => pPhLBits hp y) hE' ?_)
  have hlen : ((pPhLList pp WT pa).length : ℝ) = pp.bB := by simp [pPhLList]
  rw [hlen] at hdiag
  convert hdiag using 2
  funext y
  rw [pKFld_eq_phK hp, PPar.Bn, binPhase_bits, crzD, pPhLList, List.map_ofFn, List.prod_ofFn,
    natBits_mod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  have hE'o : E'.enc y (pPhLOut pp WT pa j) = natBits pp.bB (pPhK y) j := by
    rw [hE', wireLens_set_tgt]
  have hE'a : E'.enc y (pPhLAnc pp WT pa) = 0 := by
    rw [hE', wireLens_set_of_not]
    · rfl
    · intro j' h
      simp only [pPhLOut_apply, pPhLAnc, Sum.inr.injEq] at h
      have := pa.injective h
      simp at this
  rw [hE'o, hE'a, rz_apply_diag]
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  simp only [h01, ite_false]
  split_ifs
  · rfl
  · congr 1
    push_cast; ring

/-- **The gates of the linear phase gate**: at most
`2 (19 (4 (2 + 18 (K₂ + 3)) + bB)) + bB (2 L + 2)` for rotation words of length at most `L`. -/
theorem length_pPhLC_le {wd : ℝ → List OG} {L : ℕ} (hL : ∀ β, (wd β).length ≤ L) :
    (pPhLC pp WT pa wd).length ≤
      2 * (19 * (4 * (2 + 18 * (pp.K₂ + 3)) + pp.bB)) + pp.bB * (2 * L + 2) := by
  have hc := length_ctwsC_le wd hL (pPhLList pp WT pa)
  have hl : (pPhLList pp WT pa).length = pp.bB := by simp [pPhLList]
  rw [hl] at hc
  have h := length_lwordActC_le (pPhLWd pp) pp.K₂ (n := 1) (pPhLIn pp WT) (pPhLOut pp WT pa)
    (pPhLPad pp WT pa) (pPhLWork pp WT pa) (pPhLAnc pp WT pa) (pPhLP pp) (pPhLO pp)
    (ctwsC wd (pPhLList pp WT pa))
  rw [lletsCost_phLProg] at h
  have hw : pPhLWd pp = pp.K₂ + 3 := rfl
  unfold pPhLC
  omega

end PhLGate

end Elem

end LinearQuerySynthesis
