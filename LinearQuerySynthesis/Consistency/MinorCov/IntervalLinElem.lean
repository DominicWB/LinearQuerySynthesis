import LinearQuerySynthesis.Consistency.LinCorL
import LinearQuerySynthesis.Consistency.IntervalPrepConclusion
import LinearQuerySynthesis.Elem.PrAsm

/-!
# Lemma D.1 in elementary gates with linear qubit count and polynomial gates

Generalization of the linear-width elementary preparation (`Consistency/LinCorL.lean`) from the
dense-state parameter choice to arbitrary interval precision `q`, arbitrary label count `D ≥ 1`,
and arbitrary accuracy parameter `e` (or `0 < η ≤ 1/2`), with or without a preserved control
register.

* `pDgLG_impl` (`length_pDgLC_le`), `pNLG_impl`, `pUdLG_lin`, `pDecLG_impl` (`length_pDecLC_le`): the four gates of `prepCircG` on a general
  `PPar` register with ancilla and gate counts linear in `K₁ + K₂ + 1` (for fixed rotation word
  length `L`).
* `ppIv`: the canonical Lemma D.1 parameter record (`K₁ = ⌈log₂ D⌉`, `q`, `K₂ = 2 q + e + 6`,
  `Kh = ⌈log₂(q + 1)⌉`, `b = e + 6`, `bB = e + 4`).
* `lemma_4_1_elementary_linear`: two-query elementary circuit for arbitrary `D ≥ 1`, `q`, `e`,
  with `≤ 5000 (1 + q + ⌈log₂ D⌉ + e)` wires, `≤ 2 · 10⁷ (1 + q + ⌈log₂ D⌉ + e) (ℓ_w + 1)` gates,
  and vector error `≤ 2^{-e}` including all work wires.
* `lemma_4_1_elementary_linear_ctrl`: the full controlled isometry of Lemma D.1 for `0 < η ≤ 1/2`
  and any preserved control register `WC`: two Boolean queries, additional qubits
  `O(1 + q + log(D + 1) + log(1/η))`, elementary gates polynomial in that quantity, and
  operator-norm isometry error `≤ η`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC Refined LX

open _root_.LinearQuerySynthesis.Dense Exec

/-! ### 1. Linear flag rotation diagonal on a general `PPar` register -/

section GeneralDgL

variable (pp : PPar)

/-- Word width of the length-comparison program for general `PPar`. -/
abbrev pDLWd : ℕ := pp.K₂ + 3

/-- Work wires of the length-comparison program for general `PPar`. -/
def pDLG : ℕ := 2 + 108 * (pp.K₂ + 3)

/-- Word width of the residue-selection program for general `PPar`. -/
abbrev pSLWd : ℕ := 1 + pp.b + 1

/-- Work wires of the residue-selection program for general `PPar`. -/
def pSLG : ℕ := 2 + 4 * (1 + pp.b + 1)

/-- Ancillas of the linear flag rotation on a general `PPar` register. -/
abbrev PDgLA :=
  Fin (pp.K₂ - pp.q) ⊕ (Fin 1 ⊕ ((Fin 2 × Fin (pDLWd pp - pp.K₂)) ⊕ (Fin (pDLG pp) ⊕
    (Fin pp.b ⊕ ((Fin 1 × Fin (pSLWd pp - (1 + pp.b))) ⊕ Fin (pSLG pp))))))

theorem card_PDgLA : Fintype.card (PDgLA pp) =
    (pp.K₂ - pp.q) + 1 + 6 + pDLG pp + pp.b + 1 + pSLG pp := by
  simp [PDgLA]
  omega

theorem card_PDgLA_le (hbK : pp.b ≤ pp.K₂) :
    Fintype.card (PDgLA pp) ≤ 130 * (pp.K₂ + 4) := by
  rw [card_PDgLA]
  unfold pDLG pSLG
  omega

variable (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P]

/-- The flag-residue wires of `PW WT pp`. -/
def pDgLRes : Fin pp.b ↪ PW WT pp ⊕ P :=
  ⟨fun i => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl
      (Fin.natAdd pp.K₂ (Fin.natAdd pp.Kh i)))))),
    fun a b h => by simpa [Fin.ext_iff] using h⟩

variable (pa : PDgLA pp ↪ P)

/-- Input wires of the length program: record word (word 0), offset plus clean filler (word 1). -/
def pDgLInF (i : Fin (2 * pp.K₂)) : PW WT pp ⊕ P :=
  if h : (i : ℕ) < pp.K₂ then
    Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Fin.castAdd (pp.Kh + pp.b) ⟨i, h⟩)))))
  else if h' : (i : ℕ) - pp.K₂ < pp.q then Sum.inl (Sum.inr (Sum.inl ⟨i - pp.K₂, h'⟩))
  else Sum.inr (pa (Sum.inl ⟨i - pp.K₂ - pp.q, by have := i.2; omega⟩))

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pDgLInF_inj : Function.Injective (pDgLInF pp WT pa) := by
  intro i i' h
  have := i.2
  have := i'.2
  unfold pDgLInF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- Input-wire embedding of the length program. -/
def pDgLIn : Fin (2 * pp.K₂) ↪ PW WT pp ⊕ P := ⟨pDgLInF pp WT pa, pDgLInF_inj pp WT pa⟩

/-- Output comparison wire `[V < d̃]`. -/
def pDgLFl : Fin 1 ↪ PW WT pp ⊕ P :=
  ⟨fun j => Sum.inr (pa (Sum.inr (Sum.inl j))), fun a b h => by simpa using h⟩

/-- Padding wires of the length program. -/
def pDgLOPad (p : Fin 2 × Fin (pDLWd pp - pp.K₂)) : PW WT pp ⊕ P :=
  Sum.inr (pa (Sum.inr (Sum.inr (Sum.inl p))))

/-- Work wires of the length program. -/
def pDgLOWork (g : Fin (pDLG pp)) : PW WT pp ⊕ P :=
  Sum.inr (pa (Sum.inr (Sum.inr (Sum.inr (Sum.inl g)))))

/-- Control wires for the flag rotations. -/
def pDgLCtl : Fin pp.b ↪ PW WT pp ⊕ P :=
  ⟨fun j => Sum.inr (pa (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))),
    fun a b h => by simpa using h⟩

/-- Padding wires of the selection program. -/
def pDgLIPad (p : Fin 1 × Fin (pSLWd pp - (1 + pp.b))) : PW WT pp ⊕ P :=
  Sum.inr (pa (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))

/-- Work wires of the selection program. -/
def pDgLIWork (g : Fin (pSLG pp)) : PW WT pp ⊕ P :=
  Sum.inr (pa (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr g)))))))

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pDgLFl_ne_res (i : Fin 1) (j : Fin pp.b) : pDgLFl pp WT pa i ≠ pDgLRes pp WT j := by
  simp [pDgLFl, pDgLRes]

/-- Input wires of the selection program: comparison bit followed by residue bits. -/
def pDgLSIn : Fin (1 * (1 + pp.b)) ↪ PW WT pp ⊕ P :=
  lappEmb1 (pDgLFl pp WT pa) (pDgLRes pp WT) (pDgLFl_ne_res pp WT pa)

/-- The length program at general parameters `pp`. -/
noncomputable abbrev pDgLP : List LE :=
  dgLProg pp.K₂ pp.q pp.bB ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) (pd₀ pp)

/-- The controlled rotations on the flag qubit. -/
noncomputable def pDgLList : List ((PW WT pp ⊕ P) × (PW WT pp ⊕ P) × ℝ) :=
  List.ofFn fun i : Fin pp.b =>
    (pDgLCtl pp WT pa i, pFlagW WT pp (P := P) 0, 2 * Real.pi * 2 ^ (i : ℕ) / 2 ^ pp.b / 2)

/-- Inner compute-act-uncompute gadget for the flag rotations. -/
noncomputable def pDgLSC (wd : ℝ → List OG) : ECirc (PW WT pp ⊕ P) :=
  lwordActC (pSLWd pp) (1 + pp.b) (n := 1) (pDgLSIn pp WT pa) (pDgLCtl pp WT pa)
    (pDgLIPad pp WT pa) (pDgLIWork pp WT pa) (pDgLFl pp WT pa 0) selLProg
    (fun i : Fin pp.b => (3, (i : ℕ))) (ctwsC wd (pDgLList pp WT pa))

/-- Diagonal of the flag rotation with linear ancillas on `PW WT pp ⊕ P`. -/
noncomputable def pDgLC (wd : ℝ → List OG) : ECirc (PW WT pp ⊕ P) :=
  lwordActC (pDLWd pp) pp.K₂ (n := 2) (pDgLIn pp WT pa) (pDgLFl pp WT pa)
    (pDgLOPad pp WT pa) (pDgLOWork pp WT pa) (pDgLFl pp WT pa 0) (pDgLP pp)
    (fun _ : Fin 1 => (17, 0)) (pDgLSC pp WT pa wd)

variable {pp WT}
variable {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

omit [DecidableEq WT] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
theorem pDgL_word0 (y : PRg Tg pp) :
    wordsZ (fun i => (pEnc NT pp P).enc y (pDgLIn pp WT pa i)) 0 =
      (bitsNat (splitL y.1.2.2.1) : ℤ) := by
  rw [wordsZ, dite_eq_left (by norm_num)]
  congr 2
  funext j
  have hj := j.2
  show (pEnc NT pp P).enc y (pDgLInF pp WT pa _) = _
  rw [pDgLInF, dite_eq_left (by simp)]
  rw [pg_rec]
  exact congrArg _ (Fin.ext (by simp))

omit [DecidableEq WT] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
theorem pDgL_word1 (hp : pp.OK) (y : PRg Tg pp) :
    wordsZ (fun i => (pEnc NT pp P).enc y (pDgLIn pp WT pa i)) 1 = ((y.2.1 : ℕ) : ℤ) := by
  rw [wordsZ, dite_eq_left (by norm_num)]
  have hV : (y.2.1 : ℕ) < 2 ^ pp.q := y.2.1.2
  have hVK : (y.2.1 : ℕ) < 2 ^ pp.K₂ :=
    lt_of_lt_of_le hV (Nat.pow_le_pow_right (by norm_num) hp.qK)
  have e1 : (fun j : Fin pp.K₂ =>
      (pEnc NT pp P).enc y (pDgLIn pp WT pa ⟨j + pp.K₂ * 1, flat_lt (by norm_num) j.2⟩)) =
      natBits pp.K₂ (y.2.1 : ℕ) := by
    funext j
    have hj := j.2
    apply ZMod.val_injective
    rw [natBits_apply, bit_mod_pow _ hj]
    show ((pEnc NT pp P).enc y (pDgLInF pp WT pa _)).val = _
    rw [pDgLInF, dite_eq_right (by simp)]
    by_cases hjq : (j : ℕ) < pp.q
    · rw [dite_eq_left (by simp; omega)]
      rw [pg_off, natBits_apply]
      simp only [Nat.mul_one, Nat.add_sub_cancel]
      rw [bit_mod_pow _ hjq]
    · rw [dite_eq_right (by simp; omega), pg_pool]
      have : (y.2.1 : ℕ) / 2 ^ (j : ℕ) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hV (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [this]; rfl
  rw [e1, bitsNat_natBits hVK]

/-- The comparison bit `[V < d̃]` on `PRg Tg pp`. -/
noncomputable def pDgLf (y : PRg Tg pp) : ZMod 2 :=
  if (y.2.1 : ℕ) < pDW Tg pp y.1 then 1 else 0

omit [DecidableEq WT] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
theorem pDgLBits (hp : pp.OK) (y : PRg Tg pp) :
    LProgBits (pDLWd pp) (pDgLP pp) (fun _ : Fin 1 => (17, 0))
      (fun i => (pEnc NT pp P).enc y (pDgLIn pp WT pa i)) (fun _ => pDgLf y) := by
  have hrec := hp.hrec
  have hd₀ : pd₀ pp ≤ 2 ^ pp.q :=
    Nat.lt_succ_iff.1 (recDec pp.K₂ pp.Qn pp.Bn (natBits pp.K₂ (2 ^ pp.K₂ - 1))).2.1.2
  have hN : (pp.Qn + 1) * (pp.Qn + 1) * pp.Bn = (2 ^ pp.q + 1) ^ 2 * 2 ^ pp.bB := by
    show (2 ^ pp.q + 1) * (2 ^ pp.q + 1) * 2 ^ pp.bB = _
    ring
  obtain ⟨hLets, h17⟩ := dgLProg_spec (K := pp.K₂) (q := pp.q) (b := pp.bB)
    (d₀ := pd₀ pp) hN hrec (bitsNat_lt (splitL y.1.2.2.1)) y.2.1.2 hd₀ (pDgL_word0 (NT := NT) pa y)
    (pDgL_word1 (NT := NT) pa hp y)
  refine ⟨hLets, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [dgLProg_length]
    omega
  · show (0 : ℕ) < pp.K₂ + 3
    omega
  · dsimp only
    rw [h17]; split_ifs <;> norm_num
  · dsimp only
    rw [h17, pDgLf, pDW_eq hp]
    show _ = (if (y.2.1 : ℕ) < (if bitsNat (splitL y.1.2.2.1) < (2 ^ pp.q + 1) *
      (2 ^ pp.q + 1) * 2 ^ pp.bB then bitsNat (splitL y.1.2.2.1) / 2 ^ pp.bB % (2 ^ pp.q + 1)
      else pd₀ pp) then (1 : ZMod 2) else 0).val
    split_ifs <;> simp [ZMod.val_one]

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pDgLSIn_word (x : St (PW WT pp ⊕ P)) :
    wordsZ (fun i => x (pDgLSIn pp WT pa i)) 0 =
      ((bitsNat (fun i => x (pDgLFl pp WT pa i)) +
        2 ^ 1 * bitsNat (fun j => x (pDgLRes pp WT j)) : ℕ) : ℤ) :=
  wordsZ_lappEmb1 (ιz := pDgLFl pp WT pa) (ιb := pDgLRes pp WT) (hzb := pDgLFl_ne_res pp WT pa) x

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] [Fintype Tg] [DecidableEq Tg] in
theorem pDgLSBits {x : St (PW WT pp ⊕ P)} (y : PRg Tg pp)
    (hf : ∀ i, x (pDgLFl pp WT pa i) = pDgLf y)
    (hm : ∀ j, x (pDgLRes pp WT j) = y.1.2.2.1 (Fin.natAdd pp.K₂ (Fin.natAdd pp.Kh j))) :
    LProgBits (pSLWd pp) selLProg (fun i : Fin pp.b => (3, (i : ℕ)))
      (fun i => x (pDgLSIn pp WT pa i)) (pDgCv y) := by
  have hw := pDgLSIn_word pa x
  have e1 : bitsNat (fun i => x (pDgLFl pp WT pa i)) = (pDgLf y).val := by
    rw [show (fun i => x (pDgLFl pp WT pa i)) = fun _ => pDgLf y from funext hf, bitsNat_one]
  have e2 : bitsNat (fun j => x (pDgLRes pp WT j)) = pMW Tg pp y.1 := by
    rw [show (fun j => x (pDgLRes pp WT j)) = fun j =>
      y.1.2.2.1 (Fin.natAdd pp.K₂ (Fin.natAdd pp.Kh j)) from funext hm, pMW_eq]
  rw [e1, e2, pow_one] at hw
  have hfv : (pDgLf y).val ≤ 1 := Nat.lt_succ_iff.1 (ZMod.val_lt (pDgLf y))
  obtain ⟨hLets, h3⟩ := selLProg_spec (c := pp.b) (m := pMW Tg pp y.1) hfv
    (by rw [pMW_eq]; exact bitsNat_lt _) hw
  refine ⟨hLets, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · dsimp only; simp [selLProg]
  · show (i : ℕ) < 1 + pp.b + 1; omega
  · dsimp only; rw [h3]; positivity
  dsimp only
  rw [h3, Int.toNat_natCast]
  unfold pDgCv pDgLf
  by_cases h : (y.2.1 : ℕ) < pDW Tg pp y.1
  · rw [ite_eq_left h, ite_eq_left h, ZMod.val_one, ite_eq_left rfl, pMW_eq]
    have := natBits_apply pp.b
      (bitsNat fun i : Fin pp.b => y.1.2.2.1 (Fin.natAdd pp.K₂ (Fin.natAdd pp.Kh i))) i
    rw [natBits_bitsNat, bit_mod_pow _ i.2] at this
    exact this.symm
  · rw [ite_eq_right h, ite_eq_right h, ZMod.val_zero, ite_eq_right (by norm_num)]
    simp

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pDgLIn_ne_pool (i : Fin (2 * pp.K₂)) (a : PDgLA pp) (ha : ∀ k, a ≠ Sum.inl k) :
    pDgLIn pp WT pa i ≠ Sum.inr (pa a) := by
  show pDgLInF pp WT pa i ≠ _
  unfold pDgLInF
  split_ifs
  · simp
  · simp
  · intro h
    have := pa.injective (Sum.inr_injective h)
    exact ha _ this.symm

omit [Fintype P] [DecidableEq P] [Fintype WT] [DecidableEq WT] in
theorem pDgLSIn_ne_pool (i : Fin (1 * (1 + pp.b))) (a : PDgLA pp)
    (ha : ∀ k, a ≠ Sum.inr (Sum.inl k)) : pDgLSIn pp WT pa i ≠ Sum.inr (pa a) := by
  by_cases h : (i : ℕ) < 1
  · rw [pDgLSIn, lappEmb1_lo _ _ _ h]
    intro h'
    have := pa.injective (Sum.inr_injective h')
    exact ha _ this.symm
  · rw [pDgLSIn, lappEmb1_hi _ _ _ h]
    simp [pDgLRes]

/-- **Linear-ancilla diagonal of the flag rotation for general `PPar`**, within `2 b η`. -/
theorem pDgLG_impl (hp : pp.OK) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) :
    Impl (pEnc NT pp P) (ECirc.eval (pDgLC pp WT pa wd)) (pGDg Tg pp) (2 * η * pp.b) := by
  have hinj : Function.Injective (Sum.elim (pDgLIn pp WT pa)
      (Sum.elim (pDgLOPad pp WT pa) (pDgLOWork pp WT pa))) := by
    rintro (i | p | g) (i' | p' | g') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, pDgLOPad, pDgLOWork] at h
    · rw [(pDgLIn pp WT pa).injective h]
    · exact absurd h (pDgLIn_ne_pool pa _ _ (by simp))
    · exact absurd h (pDgLIn_ne_pool pa _ _ (by simp))
    · exact absurd h.symm (pDgLIn_ne_pool pa _ _ (by simp))
    · have := pa.injective (Sum.inr_injective h); simp at this; rw [this]
    · have := pa.injective (Sum.inr_injective h); simp at this
    · exact absurd h.symm (pDgLIn_ne_pool pa _ _ (by simp))
    · have := pa.injective (Sum.inr_injective h); simp at this
    · have := pa.injective (Sum.inr_injective h); simp at this; rw [this]
  have hout : ∀ a j, Sum.elim (pDgLIn pp WT pa)
      (Sum.elim (pDgLOPad pp WT pa) (pDgLOWork pp WT pa)) a ≠ pDgLFl pp WT pa j := by
    rintro (i | p | g) j h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, pDgLOPad, pDgLOWork, pDgLFl] at h
    · exact pDgLIn_ne_pool pa _ _ (by simp) h
    · have := pa.injective (Sum.inr_injective h); simp at this
    · have := pa.injective (Sum.inr_injective h); simp at this
  have hG : 2 + lletsCost (pDLWd pp) (pDgLP pp) ≤ pDLG pp := by
    have := lletsCost_dgLProg_le pp.K₂ pp.q pp.bB ((pp.Qn + 1) * (pp.Qn + 1) * pp.Bn) (pd₀ pp)
    unfold pDLG
    exact Nat.add_le_add_left this 2
  have hK : pp.K₂ < pDLWd pp := by unfold pDLWd; omega
  obtain ⟨E1, hE1⟩ : ∃ E1 : Enc (PRg Tg pp) (PW WT pp ⊕ P), ∀ y,
      E1.enc y = (wireLens (pDgLFl pp WT pa)).set ((pEnc NT pp P).enc y) (fun _ => pDgLf y) :=
    ⟨(pEnc NT pp P).mapSt (RCirc.perm (lwordBenRC (pDLWd pp) pp.K₂ (n := 2) (pDgLIn pp WT pa)
      (pDgLFl pp WT pa) (pDgLOPad pp WT pa) (pDgLOWork pp WT pa) (pDgLFl pp WT pa 0) (pDgLP pp)
      (fun _ : Fin 1 => (17, 0)))),
      fun y => by
        show RCirc.perm _ _ = _
        rw [lwordBenRC_spec hK hinj hout (dgLProg_ok _ _ _ _ _) hG (fun _ => rfl) (fun _ => rfl)
          (pDgLBits pa hp y)]
        congr 1; funext j
        show (pEnc NT pp P).enc y (Sum.inr _) + _ = _
        rw [pg_pool, zero_add]⟩
  have hE1o : ∀ y w, (∀ k, pDgLFl pp WT pa k ≠ w) → E1.enc y w = (pEnc NT pp P).enc y w :=
    fun y w hw => by rw [hE1, wireLens_set_of_not hw]
  have hE1f : ∀ y k, E1.enc y (pDgLFl pp WT pa k) = pDgLf y := fun y k => by
    rw [hE1, wireLens_set_tgt]
  have hpi : ∀ (a : PDgLA pp) q, (∀ k, a ≠ Sum.inr (Sum.inl k)) →
      (Sum.inr (pa a) : PW WT pp ⊕ P) ≠ pDgLSIn pp WT pa q :=
    fun a q ha h => pDgLSIn_ne_pool pa q a ha h.symm
  have hinj' : Function.Injective (Sum.elim (pDgLSIn pp WT pa)
      (Sum.elim (pDgLIPad pp WT pa) (pDgLIWork pp WT pa))) := by
    rintro (i | p | g) (i' | p' | g') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, pDgLIPad, pDgLIWork] at h
    · rw [(pDgLSIn pp WT pa).injective h]
    · exact absurd h.symm (hpi _ _ (by simp))
    · exact absurd h.symm (hpi _ _ (by simp))
    · exact absurd h (hpi _ _ (by simp))
    · have := pa.injective (Sum.inr_injective h); simp at this; rw [this]
    · have := pa.injective (Sum.inr_injective h); simp at this
    · exact absurd h (hpi _ _ (by simp))
    · have := pa.injective (Sum.inr_injective h); simp at this
    · have := pa.injective (Sum.inr_injective h); simp at this; rw [this]
  have hout' : ∀ a j, Sum.elim (pDgLSIn pp WT pa)
      (Sum.elim (pDgLIPad pp WT pa) (pDgLIWork pp WT pa)) a ≠ pDgLCtl pp WT pa j := by
    rintro (i | p | g) j h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, pDgLIPad, pDgLIWork, pDgLCtl] at h
    · exact hpi _ _ (by simp) h.symm
    · have := pa.injective (Sum.inr_injective h); simp at this
    · have := pa.injective (Sum.inr_injective h); simp at this
  have hG' : 2 + lletsCost (pSLWd pp) selLProg ≤ pSLG pp := by
    rw [lletsCost_selLProg]; unfold pSLG pSLWd; omega
  have hK' : 1 + pp.b < pSLWd pp := by unfold pSLWd; omega
  have hflpad : ∀ p k, pDgLFl pp WT pa k ≠ pDgLIPad pp WT pa p := fun p k h => by
    have := pa.injective (Sum.inr_injective h); simp at this
  have hflwork : ∀ g k, pDgLFl pp WT pa k ≠ pDgLIWork pp WT pa g := fun g k h => by
    have := pa.injective (Sum.inr_injective h); simp at this
  have hflctl : ∀ j k, pDgLFl pp WT pa k ≠ pDgLCtl pp WT pa j := fun j k h => by
    have := pa.injective (Sum.inr_injective h); simp at this
  have hpad' : ∀ y p, E1.enc y (pDgLIPad pp WT pa p) = 0 := fun y p => by
    rw [hE1o y _ (hflpad p)]; rfl
  have hwork' : ∀ y g, E1.enc y (pDgLIWork pp WT pa g) = 0 := fun y g => by
    rw [hE1o y _ (hflwork g)]; rfl
  have hout0' : ∀ y j, E1.enc y (pDgLCtl pp WT pa j) = 0 := fun y j => by
    rw [hE1o y _ (hflctl j)]; rfl
  have hres : ∀ y j, E1.enc y (pDgLRes pp WT j) =
      y.1.2.2.1 (Fin.natAdd pp.K₂ (Fin.natAdd pp.Kh j)) := fun y j => by
    rw [hE1o y _ (fun k => pDgLFl_ne_res pp WT pa k j)]
    exact pg_rec y _
  have hP' : ∀ y, LProgBits (pSLWd pp) selLProg (fun i : Fin pp.b => (3, (i : ℕ)))
      (fun i => E1.enc y (pDgLSIn pp WT pa i)) (pDgCv y) :=
    fun y => pDgLSBits pa y (hE1f y) (hres y)
  obtain ⟨E2, hE2⟩ : ∃ E2 : Enc (PRg Tg pp) (PW WT pp ⊕ P), ∀ y,
      E2.enc y = (wireLens (pDgLCtl pp WT pa)).set (E1.enc y) (pDgCv y) :=
    ⟨E1.mapSt (RCirc.perm (lwordBenRC (pSLWd pp) (1 + pp.b) (n := 1) (pDgLSIn pp WT pa)
      (pDgLCtl pp WT pa) (pDgLIPad pp WT pa) (pDgLIWork pp WT pa) (pDgLFl pp WT pa 0) selLProg
      (fun i : Fin pp.b => (3, (i : ℕ))))),
      fun y => by
        show RCirc.perm _ _ = _
        rw [lwordBenRC_spec hK' hinj' hout' selLProg_ok hG' (hpad' y) (hwork' y) (hP' y)]
        congr 1; funext j
        rw [hout0', zero_add]⟩
  have hl : ∀ p ∈ pDgLList pp WT pa, p.1 ≠ p.2.1 := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    simp [pDgLCtl, pFlagW_zero]
  have hdiag := Impl.of_diag (E := E2) (ctwsC_err hwd (pDgLList pp WT pa) hl)
  have hlen : ((pDgLList pp WT pa).length : ℝ) = pp.b := by simp [pDgLList]
  rw [hlen] at hdiag
  have hM2 : Impl E2 (ctwsC wd (pDgLList pp WT pa)).eval (pGDg Tg pp) (2 * η * pp.b) := by
    unfold pGDg
    convert hdiag using 2
    funext y
    have hE2o : ∀ j, E2.enc y (pDgLCtl pp WT pa j) = pDgCv y j := fun j => by
      rw [hE2, wireLens_set_tgt]
    have hE2f : E2.enc y (pFlagW WT pp (P := P) 0) = bz y.2.2 := by
      rw [hE2, wireLens_set_of_not, hE1o, pFlagW_zero, pg_flag_bz]
      · intro k h
        rw [pFlagW_zero] at h
        simp [pDgLFl] at h
      · intro j h
        rw [pFlagW_zero] at h
        simp [pDgLCtl] at h
    rw [crzD, pDgLList, List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp_apply, hE2o, hE2f]
    unfold pDgCv
    by_cases h : (y.2.1 : ℕ) < pDW Tg pp y.1
    · simp only [h, ite_true]
      rw [pAW, pMW_eq, rz_bits]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 2; ring
    · simp only [h, ite_false, ite_true, Finset.prod_const_one]
  have hM1 : Impl E1 (pDgLSC pp WT pa wd).eval (pGDg Tg pp) (2 * η * pp.b) :=
    Impl.of_lwordAct hK' hinj' hout' selLProg_ok hG' hpad' hwork' hout0' pDgCv hP' hE2 hM2
  exact Impl.of_lwordAct hK hinj hout (dgLProg_ok _ _ _ _ _) hG (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun y _ => pDgLf y) (fun y => pDgLBits pa hp y) hE1 hM1

theorem length_pDgLC_le (hbK : pp.b ≤ pp.K₂) {wd : ℝ → List OG} {L : ℕ}
    (hL : ∀ β, (wd β).length ≤ L) :
    (pDgLC pp WT pa wd).length ≤ 20000 * (pp.K₂ + 4) * (L + 1) := by
  have h1 := length_lwordActC_le (pDLWd pp) pp.K₂ (n := 2) (pDgLIn pp WT pa) (pDgLFl pp WT pa)
    (pDgLOPad pp WT pa) (pDgLOWork pp WT pa) (pDgLFl pp WT pa 0) (pDgLP pp)
    (fun _ : Fin 1 => (17, 0)) (pDgLSC pp WT pa wd)
  have hc : lletsCost (pDLWd pp) (pDgLP pp) ≤ 108 * (pp.K₂ + 3) :=
    lletsCost_dgLProg_le _ _ _ _ _
  have h2 := length_lwordActC_le (pSLWd pp) (1 + pp.b) (n := 1) (pDgLSIn pp WT pa)
    (pDgLCtl pp WT pa) (pDgLIPad pp WT pa) (pDgLIWork pp WT pa) (pDgLFl pp WT pa 0) selLProg
    (fun i : Fin pp.b => (3, (i : ℕ))) (ctwsC wd (pDgLList pp WT pa))
  rw [lletsCost_selLProg] at h2
  have h3 := length_ctwsC_le wd hL (pDgLList pp WT pa)
  have hl : (pDgLList pp WT pa).length = pp.b := by simp [pDgLList]
  rw [hl] at h3
  obtain ⟨X, hX⟩ : ∃ X, (pp.K₂ + 4) * (L + 1) = X := ⟨_, rfl⟩
  have hb : pp.b * (2 * L + 2) ≤ 2 * X := by
    rw [← hX]
    have : pp.b * (2 * L + 2) ≤ (pp.K₂ + 4) * (2 * L + 2) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hKX : pp.K₂ + 4 ≤ X := by rw [← hX]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hE : 20000 * (pp.K₂ + 4) * (L + 1) = 20000 * X := by rw [← hX]; ring
  have hw : pSLWd pp = 1 + pp.b + 1 := rfl
  unfold pDgLC pDgLSC
  unfold pDgLSC at h1
  rw [hE]
  omega

end GeneralDgL

/-! ### 2. Linear zero reflection `-R₀` and `ctrl U†` on a general `PPar` register -/

section GeneralUdL

variable (pp : PPar)

/-- Work wires of the linear zero reflection `-R₀` on general `PPar`. -/
def pNLG : ℕ := 2 + 13 * (pp.q + 1 + 2)

/-- Ancillas of the linear zero reflection `-R₀`. -/
abbrev PNLA := (Fin 1 × Fin (pp.q + 1 + 2 - (pp.q + 1))) ⊕ (Fin (pNLG pp) ⊕ Unit)

theorem card_PNLA : Fintype.card (PNLA pp) = 13 * pp.q + 44 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  unfold pNLG
  omega

variable (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P]

/-- Offset and flag wires as one `(q + 1)`-bit word. -/
def pNLIn1 : Fin (1 * (pp.q + 1)) ↪ PW WT pp ⊕ P :=
  ⟨fun d => pN0In pp WT ⟨d, by have := d.2; omega⟩, fun a b h => by
    have := (pN0In pp WT).injective h
    ext; simpa using congrArg Fin.val this⟩

variable (pa : PNLA pp ↪ P)

/-- The negated reflection `-R₀` with linear ancillas on `PW WT pp ⊕ P`. -/
noncomputable def pNLC : ECirc (PW WT pp ⊕ P) :=
  lwordPhaseC (pp.q + 1 + 2) (pp.q + 1) (n := 1) (pNLIn1 pp WT)
    (fun p => Sum.inr (pa (Sum.inl p))) (fun g => Sum.inr (pa (Sum.inr (Sum.inl g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ())))) (Sum.inr (pa (Sum.inr (Sum.inr ()))))
    (PrepGW.nzProg (pp.q + 1)) (1, 0)

theorem length_pNLC_le : (pNLC pp WT pa).length ≤ 1976 * pp.q + 6274 := by
  have h := length_lwordPhaseC_le (pp.q + 1 + 2) (pp.q + 1) (n := 1) (pNLIn1 pp WT (P := P))
    (fun p => Sum.inr (pa (Sum.inl p))) (fun g => Sum.inr (pa (Sum.inr (Sum.inl g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ())))) (Sum.inr (pa (Sum.inr (Sum.inr ()))))
    (PrepGW.nzProg (pp.q + 1)) (1, 0)
  rw [PrepGW.lletsCost_nzProg] at h
  exact h.trans (by omega)

variable {pp WT}
variable {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

omit [DecidableEq WT] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
theorem pNL_val (y : PRg Tg pp) (i : Fin (pp.q + 1)) :
    (pEnc NT pp P).enc y (pN0In pp WT i) =
      if h : (i : ℕ) < pp.q then natBits pp.q y.2.1.val ⟨i, h⟩ else bz y.2.2 := by
  show (pEnc NT pp P).enc y (pN0InF pp WT i) = _
  unfold pN0InF
  by_cases h : (i : ℕ) < pp.q
  · rw [dite_eq_left h, dite_eq_left h]; rfl
  · rw [dite_eq_right h, dite_eq_right h]
    exact pg_flag_bz y 0

/-- Bit of `-R₀` on `PRg Tg pp`. -/
noncomputable def pFN (y : PRg Tg pp) : ZMod 2 :=
  if y.2 = ((0 : Fin pp.Qn), false) then 0 else 1

omit [DecidableEq WT] [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
theorem pNL_progBits (y : PRg Tg pp) :
    LProgBits (pp.q + 1 + 2) (PrepGW.nzProg (pp.q + 1)) (fun _ : Fin 1 => (1, 0))
      (fun i => (pEnc NT pp P).enc y (pNLIn1 pp WT i)) (fun _ => pFN y) := by
  obtain ⟨b, hb⟩ : ∃ b, (fun i => (pEnc NT pp P).enc y (pN0In pp WT i)) = b := ⟨_, rfl⟩
  have hv' : ∀ j : Fin (pp.q + 1), b j =
      if h : (j : ℕ) < pp.q then natBits pp.q y.2.1.val ⟨j, h⟩ else bz y.2.2 :=
    fun j => by rw [← hb]; exact pNL_val y j
  have hb1 : (fun i => (pEnc NT pp P).enc y (pNLIn1 pp WT i)) =
      fun d : Fin (1 * (pp.q + 1)) => b ⟨d, by have := d.2; omega⟩ := by rw [← hb]; rfl
  rw [hb1]
  have key : (∀ j : Fin (1 * (pp.q + 1)), b ⟨j, by have := j.2; omega⟩ = 0) ↔
      y.2 = ((0 : Fin pp.Qn), false) := by
    constructor
    · intro h0
      have hoff : y.2.1 = 0 := by
        have : ∀ j : Fin pp.q, natBits pp.q y.2.1.val j = 0 := fun j => by
          have := h0 ⟨j, by have := j.2; omega⟩
          rwa [hv', dite_eq_left (by simp)] at this
        exact Fin.ext ((PrepGW.natBits_eq_zero_iff y.2.1.2).1 this)
      have ht : y.2.2 = false := by
        have := h0 ⟨pp.q, by omega⟩
        rw [hv', dite_eq_right (by simp)] at this
        exact (PrepGW.bz_eq_zero_iff _).1 this
      exact Prod.ext hoff ht
    · intro h j
      have hoff : y.2.1 = 0 := congrArg Prod.fst h
      have ht : y.2.2 = false := congrArg Prod.snd h
      rw [hv']
      split_ifs with h1
      · rw [hoff]; apply ZMod.val_injective; rw [natBits_apply]; simp
      · rw [ht]; rfl
  refine PrepGW.LProgBits_of_eq (PrepGW.nzProg_bits _) (funext fun _ => ?_)
  rw [pFN]
  by_cases hc : y.2 = ((0 : Fin pp.Qn), false)
  · rw [ite_eq_left ((PrepGW.wordsZ_one_eq_zero_iff _).2 (key.2 hc)), ite_eq_left hc]
  · rw [ite_eq_right (fun h' => hc (key.1 ((PrepGW.wordsZ_one_eq_zero_iff _).1 h'))),
      ite_eq_right hc]

/-- **Linear `-R₀` on a general `PPar` register**, exact. -/
theorem pNLG_impl [Nonempty Tg] :
    Impl (pEnc NT pp P) (ECirc.eval (pNLC pp WT pa)) (pGN Tg pp) 0 := by
  have hGN : pGN Tg pp = diagonal fun y : PRg Tg pp => sgn (pFN y) := rfl
  rw [hGN]
  have hl : ∀ i : Fin (1 * (pp.q + 1)), ∃ g, pNLIn1 pp WT (P := P) i = Sum.inl g := fun i => by
    show ∃ g, pN0InF pp WT _ = _
    unfold pN0InF
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  refine Impl.of_lwordPhase ((Classical.arbitrary Tg, (0, (0, 0))), (0, false)) (by omega) ?_ ?_
    (PrepGW.nzProg_ok _) ?_ (fun y p => pg_pool y _) (fun y g => pg_pool y _)
    (fun y => pg_pool y _) pFN (fun y => pNL_progBits y)
  · rintro (i | p | g) (i' | p' | g') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    all_goals first
      | rw [(pNLIn1 pp WT).injective h]
      | (obtain ⟨w, hw⟩ := hl i; rw [hw] at h; exact absurd h (by simp))
      | (obtain ⟨w, hw⟩ := hl i'; rw [hw] at h; exact absurd h (by simp))
      | (have := pa.injective (Sum.inr_injective h); simp at this; try rw [this])
  · rintro (i | p | g) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · obtain ⟨w, hw⟩ := hl i; rw [hw] at h; exact absurd h (by simp)
    · have := pa.injective (Sum.inr_injective h); simp at this
    · have := pa.injective (Sum.inr_injective h); simp at this
  · rw [PrepGW.lletsCost_nzProg]; unfold pNLG; omega

/-! #### Composing `pCr`, `pA`, `pU`, `pUd` on general `PPar` -/

variable (pp WT) in
/-- Controlled flag rotation from any circuit `cD` of `pGDg`. -/
noncomputable def pCrLCOf (cD : ECirc (PW WT pp ⊕ P)) : ECirc (PW WT pp ⊕ P) :=
  (onWs (fun _ : Fin 1 => owAdj wWord)).map (pFlagW WT pp) ++ cD ++
    (onWs (fun _ : Fin 1 => wWord)).map (pFlagW WT pp)

variable (pp WT) in
/-- Attenuated preparation from circuits `cH` and `cC`. -/
noncomputable def pALC (cH cC : ECirc (PW WT pp ⊕ P)) : ECirc (PW WT pp ⊕ P) := cH ++ cC

variable (pp WT) in
/-- Interval unitary `U` from circuits `cH`, `cC`, `cN`. -/
noncomputable def pULC (cH cC cN : ECirc (PW WT pp ⊕ P)) : ECirc (PW WT pp ⊕ P) :=
  pALC pp WT cH cC ++ zW (pFlagW WT pp (P := P) 0) ++ (pALC pp WT cH cC).adj ++ cN ++
    pALC pp WT cH cC ++ xW (pFlagW WT pp (P := P) 0)

theorem pCrLG_impl_of [Nonempty Tg] {cD : ECirc (PW WT pp ⊕ P)} {ε : ℝ}
    (hD : Impl (pEnc NT pp P) cD.eval (pGDg Tg pp) ε) :
    Impl (pEnc NT pp P) (pCrLCOf pp WT cD).eval (pGCr Tg pp) ε := by
  have h1 := pFlagC_impl (NT := NT) (pp := pp) (P := P) (owAdj wWord)
  have h3 := pFlagC_impl (NT := NT) (pp := pp) (P := P) wWord
  have h12 := Impl.append h1 hD
    (norm_le_one_of_mem_unitaryGroup (pKron_flag_mem (tpow_word_mem _)))
  have h123 := Impl.append h12 h3
    (norm_le_one_of_mem_unitaryGroup (Submonoid.mul_mem _ pGDg_mem
      (pKron_flag_mem (tpow_word_mem _))))
  unfold pCrLCOf
  rw [pGCr_eq, Matrix.mul_assoc]
  exact h123.mono (le_of_eq (by ring))

theorem pALG_impl {cH cC : ECirc (PW WT pp ⊕ P)} {ε : ℝ}
    (hH : Impl (pEnc NT pp P) cH.eval (pGHh Tg pp) 0)
    (hC : Impl (pEnc NT pp P) cC.eval (pGCr Tg pp) ε) :
    Impl (pEnc NT pp P) (pALC pp WT cH cC).eval (pGA Tg pp) ε := by
  have h := Impl.append hH hC (norm_le_one_of_mem_unitaryGroup pGHh_mem)
  unfold pALC
  rw [pGA_eq]
  exact h.mono (le_of_eq (by ring))

theorem pULG_impl {cH cC cN : ECirc (PW WT pp ⊕ P)} {ε : ℝ}
    (hH : Impl (pEnc NT pp P) cH.eval (pGHh Tg pp) 0)
    (hC : Impl (pEnc NT pp P) cC.eval (pGCr Tg pp) ε)
    (hN : Impl (pEnc NT pp P) cN.eval (pGN Tg pp) 0) :
    Impl (pEnc NT pp P) (pULC pp WT cH cC cN).eval
      (ctrl fun c : PCt Tg pp => pU pp c.2.2.1) (3 * ε) := by
  have hA := pALG_impl hH hC
  have hAd := Impl.adj_circ hA pGA_mem
  have hAm := norm_le_one_of_mem_unitaryGroup (pGA_mem (Tg := Tg) (pp := pp))
  have hm1 : pGR₁ Tg pp * pGA Tg pp ∈ unitaryGroup _ ℂ := Submonoid.mul_mem _ pGR₁_mem pGA_mem
  have hAs : (pGA Tg pp)ᴴ ∈ unitaryGroup _ ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem pGA_mem
  have hm2 : (pGA Tg pp)ᴴ * (pGR₁ Tg pp * pGA Tg pp) ∈ unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ hAs hm1
  have hm3 : pGN Tg pp * ((pGA Tg pp)ᴴ * (pGR₁ Tg pp * pGA Tg pp)) ∈ unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ pGN_mem hm2
  have hm4 : pGA Tg pp * (pGN Tg pp * ((pGA Tg pp)ᴴ * (pGR₁ Tg pp * pGA Tg pp))) ∈
      unitaryGroup _ ℂ := Submonoid.mul_mem _ pGA_mem hm3
  have h1 := Impl.append hA (pR1_impl (NT := NT) (pp := pp) (P := P)) hAm
  have h2 := Impl.append h1 hAd (norm_le_one_of_mem_unitaryGroup hm1)
  have h3 := Impl.append h2 hN (norm_le_one_of_mem_unitaryGroup hm2)
  have h4 := Impl.append h3 hA (norm_le_one_of_mem_unitaryGroup hm3)
  have h5 := Impl.append h4 (pXf_impl (NT := NT) (pp := pp) (P := P))
    (norm_le_one_of_mem_unitaryGroup hm4)
  have hU : ctrl (fun c : PCt Tg pp => pU pp c.2.2.1) =
      permMat (pFlipY Tg pp) *
        (pGA Tg pp * (pGN Tg pp * ((pGA Tg pp)ᴴ * (pGR₁ Tg pp * pGA Tg pp)))) := by
    rw [pCtrl_recU_eq]
    simp only [Matrix.mul_assoc]
  unfold pULC
  rw [hU]
  exact h5.mono (le_of_eq (by ring))

theorem pUdLG_impl {cH cC cN : ECirc (PW WT pp ⊕ P)} {ε : ℝ}
    (hH : Impl (pEnc NT pp P) cH.eval (pGHh Tg pp) 0)
    (hC : Impl (pEnc NT pp P) cC.eval (pGCr Tg pp) ε)
    (hN : Impl (pEnc NT pp P) cN.eval (pGN Tg pp) 0) :
    Impl (pEnc NT pp P) (pULC pp WT cH cC cN).adj.eval
      (ctrl fun c : PCt Tg pp => (pU pp c.2.2.1)ᴴ) (3 * ε) := by
  rw [← ctrl_conjTranspose]
  exact Impl.adj_circ (pULG_impl hH hC hN) (ctrl_mem_unitaryGroup fun _ => gateU_mem _ _ _ _)

omit [Fintype WT] [DecidableEq WT] [Fintype P] [DecidableEq P] in
theorem length_pCrLC_le (cD : ECirc (PW WT pp ⊕ P)) :
    (pCrLCOf pp WT cD).length ≤ cD.length + 6 := by
  unfold pCrLCOf
  have h1 := length_onWs_map (pFlagW WT pp (P := P)) (owAdj wWord)
  have h2 := length_onWs_map (pFlagW WT pp (P := P)) wWord
  rw [length_owAdj] at h1
  have hw : wWord.length = 3 := rfl
  rw [hw] at h1 h2
  simp only [List.length_append]
  omega

theorem length_pULC (cH cC cN : ECirc (PW WT pp ⊕ P)) :
    (pULC pp WT cH cC cN).length = 3 * (cH.length + cC.length) + 10 + cN.length := by
  unfold pULC pALC
  simp only [List.length_append, length_zW, length_xW]
  have ha : (cH ++ cC).adj.length = (cH ++ cC).length := ECirc.length_adj (cH ++ cC)
  rw [ha, List.length_append]
  ring

/-- **Linear `ctrl U†` on a general `PPar` register** whenever `2^{Kh} ≤ 2 (q + 1)`, `Kh ≤ q`,
`2 q ≤ K₂`, and `b ≤ K₂`: at most `320 (K₂ + 4)` ancillas and `10⁶ (K₂ + 4)(L + 1)` gates. -/
theorem pUdLG_lin {pp : PPar} {Tg WT : Type} [Fintype Tg] [DecidableEq Tg] [Nonempty Tg]
    [Fintype WT] [DecidableEq WT] (hp : pp.OK) (hKh2 : 2 ^ pp.Kh ≤ 2 * (pp.q + 1))
    (hKhq : pp.Kh ≤ pp.q) (h2q : 2 * pp.q ≤ pp.K₂) (hbK : pp.b ≤ pp.K₂)
    (NT : NumEnc Tg WT) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {L : ℕ}
    (hL : ∀ β, (wd β).length ≤ L) :
    PLinGate pp NT (ctrl fun c : PCt Tg pp => (pU pp c.2.2.1)ᴴ) (6 * η * pp.b)
      (1000000 * (pp.K₂ + 4) * (L + 1)) 320 := by
  have hDg := card_PDgLA_le pp hbK
  have hX : Fintype.card (LHh.LXorA pp) ≤ 320 * (pp.K₂ + 4) := by
    have e2 : LHh.lXG pp = 5 + 48 * 2 ^ pp.Kh + 78 * pp.q := rfl
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [e2]
    generalize 2 ^ pp.Kh = t at hKh2 ⊢
    omega
  have hN : Fintype.card (PNLA pp) ≤ 320 * (pp.K₂ + 4) := by
    rw [card_PNLA]; omega
  refine ⟨Fin (320 * (pp.K₂ + 4)), inferInstance, by simp, fun P _ _ pa => ?_⟩
  have eD : PDgLA pp ↪ Fin (320 * (pp.K₂ + 4)) := embFin (by omega)
  have eX : LHh.LXorA pp ↪ Fin (320 * (pp.K₂ + 4)) := embFin hX
  have eN : PNLA pp ↪ Fin (320 * (pp.K₂ + 4)) := embFin hN
  let cH := LHh.lpHhC pp WT (eX.trans pa)
  let cC := pCrLCOf pp WT (pDgLC pp WT (eD.trans pa) wd)
  let cN := pNLC pp WT (eN.trans pa)
  refine ⟨(pULC pp WT cH cC cN).adj, ?_, ?_⟩
  · rw [ECirc.length_adj, length_pULC]
    have h1 := LHh.length_lpHhC_le pp WT (eX.trans pa)
    have h1' : cH.length ≤ 27000 * pp.q + 15500 := by
      dsimp only [cH]
      have e1 : 8 * pp.q + 19 * (8 * LHh.lXG pp + 5 * ((pp.Kh + pp.q) * 1)) =
          8 * pp.q + 19 * (8 * (5 + 48 * 2 ^ pp.Kh + 78 * pp.q) + 5 * ((pp.Kh + pp.q) * 1)) := rfl
      rw [e1] at h1
      generalize 2 ^ pp.Kh = t at hKh2 h1
      omega
    have h2 : cC.length ≤ 20000 * (pp.K₂ + 4) * (L + 1) + 6 := by
      dsimp only [cC]
      have hcr := length_pCrLC_le (P := P) (pDgLC pp WT (eD.trans pa) wd)
      have := length_pDgLC_le (WT := WT) (eD.trans pa) hbK hL
      omega
    have h3 : cN.length ≤ 1976 * pp.q + 6274 := length_pNLC_le pp WT (eN.trans pa)
    have hK1 : pp.K₂ + 4 ≤ (pp.K₂ + 4) * (L + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
    have eA : 20000 * (pp.K₂ + 4) * (L + 1) = 20000 * ((pp.K₂ + 4) * (L + 1)) := by ring
    have eB : 1000000 * (pp.K₂ + 4) * (L + 1) = 1000000 * ((pp.K₂ + 4) * (L + 1)) := by ring
    rw [eA] at h2
    rw [eB]
    generalize (pp.K₂ + 4) * (L + 1) = M at h2 hK1 ⊢
    omega
  · have hH : Impl (pEnc NT pp P) cH.eval (pGHh Tg pp) 0 := LHh.lpHh_impl (eX.trans pa) hp
    have hC : Impl (pEnc NT pp P) cC.eval (pGCr Tg pp) (2 * η * pp.b) :=
      pCrLG_impl_of (pDgLG_impl (eD.trans pa) hp hwd)
    have hNi : Impl (pEnc NT pp P) cN.eval (pGN Tg pp) 0 := pNLG_impl (eN.trans pa)
    exact (pUdLG_impl hH hC hNi).mono (le_of_eq (by ring))

end GeneralUdL

/-! ### 3. Linear label exchange on a general `PPar` register -/

section GeneralDecL

variable (pp : PPar) {P : Type*} [Fintype P] [DecidableEq P]

/-- Target-label wires in `PW (Fin pp.K₁) pp ⊕ P`. -/
def pDecιa : Fin pp.K₁ ↪ PW (Fin pp.K₁) pp ⊕ P :=
  ⟨fun j => Sum.inl (Sum.inl (Sum.inl j)), fun a b h => by simpa using h⟩

/-- Label-word wires in `PW (Fin pp.K₁) pp ⊕ P`. -/
def pDecιc : Fin pp.K₁ ↪ PW (Fin pp.K₁) pp ⊕ P :=
  ⟨fun j => Sum.inl (Sum.inl (Sum.inr (Sum.inl j))), fun a b h => by simpa using h⟩

omit [Fintype P] [DecidableEq P] in
theorem pDecι_ne (i j : Fin pp.K₁) : pDecιa pp (P := P) i ≠ pDecιc pp j := by
  show (Sum.inl (Sum.inl (Sum.inl i)) : PW (Fin pp.K₁) pp ⊕ P) ≠
    Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))
  simp

/-- Ancilla embedding for the linear label exchange on `PW (Fin pp.K₁) pp ⊕ P`. -/
def pDecLpa (pa : LBsA pp.K₁ ↪ P) : LBsA pp.K₁ ↪ PW (Fin pp.K₁) pp ⊕ P :=
  ⟨fun a => Sum.inr (pa a), fun _ _ h => pa.injective (Sum.inr_injective h)⟩

/-- **Linear label exchange on a general `PPar` register** for `Fin D` with `D ≤ 2^{K₁}`. -/
def pDecLC (D : ℕ) (pa : LBsA pp.K₁ ↪ P) : ECirc (PW (Fin pp.K₁) pp ⊕ P) :=
  lbinSwapC D (pDecιa pp) (pDecιc pp) (pDecι_ne pp) (pDecLpa pp pa)

theorem length_pDecLC_le (D : ℕ) (pa : LBsA pp.K₁ ↪ P) :
    (pDecLC pp D pa).length ≤ lbsB pp.K₁ :=
  length_lbinSwapC_le D (pDecιa pp) (pDecιc pp) (pDecι_ne pp) (pDecLpa pp pa)

theorem card_LBsA_eq (K : ℕ) : Fintype.card (LBsA K) = 22 * K + 46 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, lbsG]
  omega

/-- **Exact implementation of `decGateg (code D)` with `22 K₁ + 46` ancillas** on `PW (Fin pp.K₁) pp`. -/
theorem pDecLG_impl {D : ℕ} [NeZero D] (hD : D ≤ 2 ^ pp.K₁) (pa : LBsA pp.K₁ ↪ P) :
    Impl (pEnc (NumEnc.leaf (Fin D) pp.K₁ hD (NeZero.pos D)) pp P)
      (ECirc.eval (pDecLC pp D pa))
      (decGateg (Tg := Fin D) (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn)
        (fun x : Fin D => natBits pp.K₁ x.val)) 0 := by
  have hinj : Function.Injective (fun x : Fin D => natBits pp.K₁ x.val) := fun a b h => by
    have := congrArg bitsNat h
    rw [bitsNat_natBits (a.2.trans_le hD), bitsNat_natBits (b.2.trans_le hD)] at this
    exact Fin.ext this
  rw [decGateg_eq _ hinj]
  unfold pDecLC
  have hdec : ∀ y : PRg (Fin D) pp,
      decPermg (K₂ := pp.KW) (Q := pp.Qn) ⟨fun x : Fin D => natBits pp.K₁ x.val, hinj⟩ y =
      (if h : bitsNat y.1.2.1 < D then (⟨bitsNat y.1.2.1, h⟩, (natBits pp.K₁ y.1.1.val, y.1.2.2))
        else y.1, y.2) := fun y => by
    show (decPermFung ⟨fun x : Fin D => natBits pp.K₁ x.val, hinj⟩ y) = _
    unfold decPermFung
    have hf := decFun_natBits hD ⟨fun x : Fin D => natBits pp.K₁ x.val, hinj⟩ (fun _ => rfl)
      y.1.1 y.1.2.1
    rw [hf]
    split_ifs <;> rfl
  refine Impl.of_lbinSwap (K := pp.K₁)
    (τ := decPermg (K₂ := pp.KW) (Q := pp.Qn) ⟨fun x : Fin D => natBits pp.K₁ x.val, hinj⟩)
    hD (fa := fun y => y.1.1.val) (fc := fun y => bitsNat y.1.2.1)
    (fun y => y.1.1.2.trans_le hD) (fun y => bitsNat_lt _)
    (fun y j => rfl) (fun y j => ?_) (fun y => ?_) (fun y => ?_) (fun a i => ?_)
    (fun y a => rfl) (fun y w hwa hwc => ?_) (fun y => decPermFung_invol _ y)
  · show (pEnc _ pp P).enc y (Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))) = _
    rw [pg_lab, natBits_bitsNat]
  · rw [hdec]
    by_cases h : bitsNat y.1.2.1 < D
    · simp only [h, dite_true, ite_true]
    · simp only [h, dite_false, ite_false]
  · rw [hdec]
    by_cases h : bitsNat y.1.2.1 < D
    · simp only [h, dite_true, ite_true]
      exact bitsNat_natBits (y.1.1.2.trans_le hD)
    · simp only [h, dite_false, ite_false]
  · constructor <;> simp [pDecLpa, pDecιa, pDecιc]
  · rw [hdec]
    rcases w with (((j | j | j | j) | (j | j)) | p)
    · exact absurd rfl (hwa j)
    · exact absurd rfl (hwc j)
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl

end GeneralDecL

/-! ### 4. Canonical Lemma D.1 parameters for general `(D, q, e)` -/

section IntervalParams

variable (D q e : ℕ)

/-- Canonical `PPar` for Lemma D.1 at arbitrary label count `D`, interval precision `q`, and
error parameter `e` (`B = 2^{e+4}`, `b_flag = e + 6`). -/
abbrev ppIv : PPar := ⟨Nat.clog 2 D, q, 2 * q + e + 6, Nat.clog 2 (q + 1), e + 6, e + 4⟩

theorem ppIv_ok : (ppIv D q e).OK where
  hrec := by
    show (2 ^ q + 1) * (2 ^ q + 1) * 2 ^ (e + 4) ≤ 2 ^ (2 * q + e + 6)
    have h1 : 2 ^ q + 1 ≤ 2 * 2 ^ q := by
      have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      omega
    have h2 : (2 ^ q + 1) * (2 ^ q + 1) ≤ 2 ^ (2 * q + 2) := by
      calc (2 ^ q + 1) * (2 ^ q + 1) ≤ (2 * 2 ^ q) * (2 * 2 ^ q) := Nat.mul_le_mul h1 h1
        _ = 2 ^ q * 2 ^ q * 2 ^ 2 := by ring
        _ = 2 ^ (q + q) * 2 ^ 2 := by rw [← pow_add]
        _ = 2 ^ (2 * q + 2) := by rw [← pow_add, ← two_mul]
    calc (2 ^ q + 1) * (2 ^ q + 1) * 2 ^ (e + 4)
        ≤ 2 ^ (2 * q + 2) * 2 ^ (e + 4) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (2 * q + e + 6) := by rw [← pow_add]; congr 1; ring
  qK := by dsimp [ppIv]; omega
  qKh := by
    show q < 2 ^ Nat.clog 2 (q + 1)
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (q + 1)
    omega

theorem ppIv_Kh_le_q : (ppIv D q e).Kh ≤ q := by
  show Nat.clog 2 (q + 1) ≤ q
  rcases q with _ | q
  · simp
  · refine Nat.clog_le_of_le_pow ?_
    induction q with
    | zero => norm_num
    | succ q ih =>
      have : 2 ^ (q + 1 + 1) = 2 * 2 ^ (q + 1) := by rw [pow_succ]; ring
      omega

theorem ppIv_two_pow_Kh_le : 2 ^ (ppIv D q e).Kh ≤ 2 * (q + 1) := by
  show 2 ^ Nat.clog 2 (q + 1) ≤ 2 * (q + 1)
  rcases q with _ | q
  · simp
  · have hpos : 0 < Nat.clog 2 (q + 1 + 1) := Nat.clog_pos (by norm_num) (by omega)
    obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 (q + 1 + 1) = k + 1 := ⟨Nat.clog 2 (q + 1 + 1) - 1, by omega⟩
    have hlt : 2 ^ k < q + 1 + 1 := by
      by_contra h
      have hge : q + 1 + 1 ≤ 2 ^ k := by omega
      have := Nat.clog_le_of_le_pow hge
      omega
    rw [hk, pow_succ]
    omega

/-- Total lookup word width `K₁ + K₂ + Kh + b` for Lemma D.1. -/
abbrev KIv : ℕ := (ppIv D q e).K₁ + (ppIv D q e).KW

/-- Shared ancilla pool for Lemma D.1: linear in `1 + q + ⌈log₂ D⌉ + e`. -/
abbrev PoolIv : Type := Fin (320 * ((ppIv D q e).K₂ + 4) + 22 * (ppIv D q e).K₁ + 46)

/-- Wires of the Lemma D.1 preparation register plus its shared ancilla pool. -/
abbrev WIv : Type := PW (Fin (ppIv D q e).K₁) (ppIv D q e) ⊕ PoolIv D q e

/-- Leaf encoding for `Fin D` on `Nat.clog 2 D` wires. -/
def ivLeaf [NeZero D] : NumEnc (Fin D) (Fin (ppIv D q e).K₁) :=
  NumEnc.leaf (Fin D) (ppIv D q e).K₁ (card_le D) (NeZero.pos D)

/-- Register encoding with the shared ancilla pool. -/
abbrev ivEnc [NeZero D] := pEnc (ivLeaf D q e) (ppIv D q e) (PoolIv D q e)

/-- Wire count of the compiled Lemma D.1 circuit: at most `5000 (1 + q + ⌈log₂ D⌉ + e)`. -/
theorem card_wiresIv_le :
    Fintype.card (CW (WIv D q e) (KIv D q e) Unit) ≤ 5000 * (1 + q + Nat.clog 2 D + e) := by
  have hKh := ppIv_Kh_le_q D q e
  dsimp only [CW, WIv, PW, PoolIv, KIv, PPar.KW, ppIv] at hKh ⊢
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Clean basis state of the compiled Lemma D.1 circuit with label `x`. -/
noncomputable def clIv [NeZero D] (x : Fin D) : St (CW (WIv D q e) (KIv D q e) Unit) :=
  ((ivEnc D q e).clean (K := KIv D q e) (A := Unit)).enc
    (gClean (K₁ := (ppIv D q e).K₁) (K₂ := (ppIv D q e).KW) (Q := (ppIv D q e).Qn) x)

theorem clIv_injective [NeZero D] : Function.Injective (clIv D q e) := fun _ _ h => by
  have := Enc.enc_injective _ h
  simpa [gClean] using this

/-! ### 5. The elementary word circuit and Boolean oracle for general `(D, q, e)` -/

/-- The elementary word circuit of Lemma D.1 on `WIv D q e`. -/
noncomputable def ivOpsL (cS cU cP cDec : ECirc (WIv D q e)) :
    List (EOp Bool (KIv D q e) (WIv D q e)) :=
  EOps.ofCirc ((onWs (fun _ : Fin q => [OG.H])).map (pOffW (Fin (ppIv D q e).K₁) (ppIv D q e))) ++
  ([EOp.look false (pTgtL (Fin (ppIv D q e).K₁) (ppIv D q e))] ++
  (EOps.ofCirc cS ++
  (EOps.ofCirc cU ++
  (EOps.ofCirc cP ++
  ([EOp.look true (pTgtP (Fin (ppIv D q e).K₁) (ppIv D q e))] ++
  EOps.ofCirc cDec)))))

theorem looks_ivOpsL (cS cU cP cDec : ECirc (WIv D q e)) :
    EOps.looks (ivOpsL D q e cS cU cP cDec) = 2 := by
  simp [ivOpsL, EOps.looks_append, EOps.looks_ofCirc, EOps.looks]

theorem gates_ivOpsL_le (cS cU cP cDec : ECirc (WIv D q e)) :
    EOps.gates (ivOpsL D q e cS cU cP cDec) ≤
      q + cS.length + cU.length + cP.length + cDec.length := by
  have hH : ((onWs (fun _ : Fin q => [OG.H])).map
      (pOffW (Fin (ppIv D q e).K₁) (ppIv D q e) (P := PoolIv D q e))).length ≤ q := by
    have := length_onWs_map (pOffW (Fin (ppIv D q e).K₁) (ppIv D q e) (P := PoolIv D q e)) [OG.H]
    simpa using this
  have hH' : ((onWs (fun _ : Fin q => [OG.H])).map
      (pOffW (Fin (Nat.clog 2 D)) (ppIv D q e) (P := PoolIv D q e))).length ≤ q := hH
  simp only [ivOpsL, EOps.gates_append, EOps.gates_ofCirc, EOps.gates]
  omega

/-- The logical word circuit of Lemma D.1 with stored-angle `pU`. -/
noncomputable def ivPrepCirc :
    WCirc Bool (KIv D q e) (PRg (Fin D) (ppIv D q e)) :=
  prepCircG (2 ^ (e + 4)) (hadAt q q ⊗ₖ (1 : Matrix Bool Bool ℂ))
    (pU (ppIv D q e)) (pLF (ppIv D q e))
    (fun w => kFld (ppIv D q e).K₂ (ppIv D q e).Qn (ppIv D q e).Bn (splitL w))
    (fun x : Fin D => natBits (ppIv D q e).K₁ x.val) false true

theorem ivPrepCirc_isUnitary : (ivPrepCirc D q e).IsUnitary :=
  prepCircG_isUnitary _ (kronecker_mem_unitary (hadAt_mem _ _) (Submonoid.one_mem _))
    (fun _ => gateU_mem _ _ _ _) _ _ _ _ _

/-- **The elementary word circuit implements `ivPrepCirc`** within `(8 e + 44) η`. -/
theorem ivOpsL_wimpl [NeZero D] {cS cU cP cDec : ECirc (WIv D q e)} {η : ℝ}
    (hS : Impl (ivEnc D q e) cS.eval (permMat (subPermg (pLF (ppIv D q e)))) 0)
    (hU : Impl (ivEnc D q e) cU.eval
      (ctrl fun c : PCt (Fin D) (ppIv D q e) => (pU (ppIv D q e) c.2.2.1)ᴴ)
      (6 * η * (ppIv D q e).b))
    (hP : Impl (ivEnc D q e) cP.eval
      (ctrl fun c : PCt (Fin D) (ppIv D q e) =>
        binPhase (ppIv D q e).Bn
            (kFld (ppIv D q e).K₂ (ppIv D q e).Qn (ppIv D q e).Bn (splitL c.2.2.1)) •
          (1 : Matrix (Fin (ppIv D q e).Qn × Bool) (Fin (ppIv D q e).Qn × Bool) ℂ))
      (2 * η * (ppIv D q e).bB))
    (hDec : Impl (ivEnc D q e) cDec.eval
      (decGateg (Tg := Fin D) (K₁ := (ppIv D q e).K₁) (K₂ := (ppIv D q e).KW)
        (Q := (ppIv D q e).Qn) (fun x : Fin D => natBits (ppIv D q e).K₁ x.val)) 0) :
    WImpl (ivEnc D q e) (ivOpsL D q e cS cU cP cDec) (ivPrepCirc D q e)
      (0 + (0 + (0 + (6 * η * (ppIv D q e).b + (2 * η * (ppIv D q e).bB + (0 + 0)))))) := by
  have : Nonempty (Fin D) := ⟨⟨0, NeZero.pos D⟩⟩
  exact .seq (.gate pHad_impl) (.seq (.look pLensL_enc) (.seq (.gate hS)
    (.seq (.gate hU) (.seq (.gate hP) (.seq (.look pLensP_enc) (.gate hDec))))))

/-- The address computation for `ecompile`: writes the 1-bit lookup tag onto the address wire. -/
def convIv (t : Bool) : RCirc (CW (WIv D q e) (KIv D q e) Unit) :=
  if t then [RG.X (auxW (KIv D q e) ())] else []

/-- The address map for `convIv`. -/
def αIv (t : Bool) (_x : St (WIv D q e)) : St Unit := fun _ => if t then 1 else 0

theorem convIv_spec (t : Bool) : ConvSpec (convIv D q e t) (αIv D q e t) := by
  intro w x
  cases t
  · show RCirc.perm [] _ = _; rw [RCirc.perm_nil]; rfl
  · show RCirc.perm [RG.X (auxW (KIv D q e) ())] _ = _
    rw [RCirc.perm_cons, RCirc.perm_nil, one_mul, RG.perm_X]
    funext v
    rcases v with v | (k | a) | u
    · rfl
    · rfl
    · simp only [auxW, Function.update_self]; rfl
    · rfl

theorem length_convIv (t : Bool) : (convIv D q e t).length ≤ 1 := by
  unfold convIv; cases t <;> simp

/-- Complete record word for label `x` from interval lengths `d` summing to `2^q`, phase integers `k`,
and flag-angle residues `m`. -/
def ivRec (d : Fin D → ℕ) (hd : ∑ x, d x = 2 ^ q) (k : Fin D → ℤ) (m : Fin D → ℕ) (x : Fin D) :
    Fin (ppIv D q e).KW → ZMod 2 :=
  let pp := ppIv D q e
  let ℓ : Fin (pp.Qn + 1) := ⟨ivLeft (Equiv.refl (Fin D)) d x, Nat.lt_succ_of_le (by
    show ivLeft (Equiv.refl (Fin D)) d x ≤ 2 ^ q
    rw [← hd]; unfold ivLeft
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    rw [← Finset.sum_image (f := d) (g := fun j : Fin x.val => Fin.castLE x.2.le j)
      (fun _ _ _ _ h => Fin.castLE_injective _ h)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _))⟩
  let dx : Fin (pp.Qn + 1) := ⟨d x, Nat.lt_succ_of_le (d_le_sum' d hd x)⟩
  let kMod : Fin pp.Bn := ⟨(k x % (pp.Bn : ℤ)).toNat, by
    have hB : (0 : ℤ) < (pp.Bn : ℤ) := by positivity
    have h0 := Int.emod_nonneg (k x) hB.ne'
    have hlt := Int.emod_lt_of_pos (k x) hB
    omega⟩
  Fin.append (recCode pp.K₂ pp.Qn pp.Bn (ℓ, dx, kMod))
    (Fin.append (natBits pp.Kh (flagH (d x))) (if d x = 0 then 0 else natBits pp.b (m x)))

/-- Logical lookup word assignment for Lemma D.1 on `PRg (Fin D) (ppIv D q e)`. -/
def ivWords (d : Fin D → ℕ) (hd : ∑ x, d x = 2 ^ q) (k : Fin D → ℤ) (m : Fin D → ℕ)
    (t : Bool) (r : PRg (Fin D) (ppIv D q e)) : Fin (KIv D q e) → ZMod 2 :=
  let pp := ppIv D q e
  let code : Fin D → Fin pp.K₁ → ZMod 2 := fun x => natBits pp.K₁ x.val
  if !t then
    let x := ivLabel (Equiv.refl (Fin D)) d hd r.2.1
    Fin.append (code x) (ivRec D q e d hd k m x)
  else
    let lb := bitsNat r.1.2.1
    if h : lb < D then Fin.append 0 (ivRec D q e d hd k m ⟨lb, h⟩) else 0

/-- Boolean oracle word function on the wires `St Unit × St (WIv D q e)`. -/
noncomputable def gIv [NeZero D] (d : Fin D → ℕ) (hd : ∑ x, d x = 2 ^ q)
    (k : Fin D → ℤ) (m : Fin D → ℕ) (p : St Unit × St (WIv D q e)) :
    Fin (KIv D q e) → ZMod 2 :=
  ivWords D q e d hd k m (decide (p.1 () = 1)) ((ivEnc D q e).dec p.2)

/-! #### Field-recovery lemmas for `ivRec` -/

theorem ivRec_fields [NeZero D] (d : Fin D → ℕ) (hd : ∑ x, d x = 2 ^ q) (k : Fin D → ℤ)
    (m : Fin D → ℕ) (hm : ∀ x, 0 < d x → m x < 2 ^ (e + 6)) (x : Fin D) :
    pLF (ppIv D q e) (ivRec D q e d hd k m x) = ivLeft (Equiv.refl (Fin D)) d x ∧
    kFld (ppIv D q e).K₂ (ppIv D q e).Qn (ppIv D q e).Bn (splitL (ivRec D q e d hd k m x)) =
      ((k x % ((2 ^ (e + 4) : ℕ) : ℤ)).toNat : ℤ) ∧
    (0 < d x → hFldG (Kh := (ppIv D q e).Kh) (b := (ppIv D q e).b)
        (splitR (ivRec D q e d hd k m x)) = flagH (d x)) ∧
    (0 < d x → dFld (ppIv D q e).K₂ (ppIv D q e).Qn (ppIv D q e).Bn
        (splitL (ivRec D q e d hd k m x)) = d x) ∧
    (0 < d x → mFldG (Kh := (ppIv D q e).Kh) (b := (ppIv D q e).b)
        (splitR (ivRec D q e d hd k m x)) = m x) := by
  have hok := (ppIv_ok D q e).hrec
  have hℓ : ivLeft (Equiv.refl (Fin D)) d x ≤ 2 ^ q := by
    rw [← hd]
    unfold ivLeft
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    rw [← Finset.sum_image (f := d) (g := fun j : Fin x.val => Fin.castLE x.2.le j)
      (fun _ _ _ _ h => Fin.castLE_injective _ h)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hdx : d x ≤ 2 ^ q := d_le_sum' d hd x
  let ρ : RecT (ppIv D q e).Qn (ppIv D q e).Bn :=
    (⟨ivLeft (Equiv.refl (Fin D)) d x, Nat.lt_succ_of_le hℓ⟩,
     ⟨d x, Nat.lt_succ_of_le hdx⟩,
     ⟨(k x % ((ppIv D q e).Bn : ℤ)).toNat, by
       have hB : (0 : ℤ) < ((ppIv D q e).Bn : ℤ) := by positivity
       have h0 := Int.emod_nonneg (k x) hB.ne'
       have hlt := Int.emod_lt_of_pos (k x) hB
       omega⟩)
  have hdec := recDec_recCode (K₂ := (ppIv D q e).K₂) (Q := (ppIv D q e).Qn)
    (B := (ppIv D q e).Bn) hok ρ
  have hL : splitL (ivRec D q e d hd k m x) =
      recCode (ppIv D q e).K₂ (ppIv D q e).Qn (ppIv D q e).Bn ρ := splitL_append _ _
  have hR : splitR (ivRec D q e d hd k m x) =
      Fin.append (natBits (ppIv D q e).Kh (flagH (d x)))
        (if d x = 0 then 0 else natBits (ppIv D q e).b (m x)) :=
    splitR_append _ _
  refine ⟨?_, ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · unfold pLF lFld; rw [hL, hdec]
  · unfold kFld; rw [hL, hdec]
  · unfold hFldG; rw [hR, splitL_append]
    have hfl : flagH (d x) ≤ q := by
      unfold flagH
      exact Nat.size_le.2 (by omega)
    exact bitsNat_natBits (lt_of_le_of_lt hfl (ppIv_ok D q e).qKh)
  · unfold dFld; rw [hL, hdec]
  · unfold mFldG; rw [hR, splitR_append]
    have hne : d x ≠ 0 := Nat.ne_of_gt hx
    simp only [hne, ↓reduceIte]
    exact bitsNat_natBits (hm x hx)

/-- On an empty interval (`d x = 0`), both the height and flag-angle fields of `ivRec` are zero,
even when `m x ≠ 0`. -/
theorem ivRec_empty_flag_zero [NeZero D] (d : Fin D → ℕ) (hd : ∑ x, d x = 2 ^ q) (k : Fin D → ℤ)
    (m : Fin D → ℕ) {x : Fin D} (hx : d x = 0) :
    splitR (ivRec D q e d hd k m x) = 0 := by
  have hR : splitR (ivRec D q e d hd k m x) =
      Fin.append (natBits (ppIv D q e).Kh (flagH (d x)))
        (if d x = 0 then 0 else natBits (ppIv D q e).b (m x)) :=
    splitR_append _ _
  rw [hR, hx, flagH_zero, natBits_zero_word]
  simp only [↓reduceIte]
  funext i
  exact Fin.addCases (fun _ => by simp) (fun _ => by simp) i

/-- Logical error bound from `lemma_4_1` instantiated on `ivPrepCirc` and `ivWords`. -/
theorem ivPrepCirc_err [NeZero D] (d : Fin D → ℕ) (hd : ∑ x, d x = 2 ^ q) (φ : Fin D → ℝ)
    (k : Fin D → ℤ)
    (hφ : ∀ x, 0 < d x → ‖binPhase (2 ^ (e + 4)) (k x) - Complex.exp (φ x * Complex.I)‖ ≤
      2 * Real.pi / 2 ^ (e + 4))
    (m : Fin D → ℕ) (hmLt : ∀ x, 0 < d x → m x < 2 ^ (e + 6))
    (hm : ∀ x, 0 < d x → |2 * Real.pi * (m x : ℝ) / 2 ^ (e + 6) - flagAngle (d x)| ≤
      (Real.pi + 1 / 8) / 2 ^ (e + 6)) :
    ‖(ivPrepCirc D q e).evalW (ivWords D q e d hd k m) *
        ket (gClean (K₁ := (ppIv D q e).K₁) (K₂ := (ppIv D q e).KW) (Q := (ppIv D q e).Qn)
          (0 : Fin D)) -
      ∑ x, (Complex.exp (φ x * Complex.I) *
        ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) •
          ket (gClean (K₁ := (ppIv D q e).K₁) (K₂ := (ppIv D q e).KW) (Q := (ppIv D q e).Qn) x)‖ ≤
      (1 / 2 : ℝ) ^ e / 2 := by
  have hD : D ≤ 2 ^ (ppIv D q e).K₁ := card_le D
  have hcodeInj : Function.Injective (fun x : Fin D => natBits (ppIv D q e).K₁ x.val) :=
    fun a b h => by
      have := congrArg bitsNat h
      rw [bitsNat_natBits (a.2.trans_le hD), bitsNat_natBits (b.2.trans_le hD)] at this
      exact Fin.ext this
  have hcode0 : natBits (ppIv D q e).K₁ (0 : Fin D).val = 0 := natBits_zero_word _
  let k' : Fin D → ℤ := fun x => ((k x % ((2 ^ (e + 4) : ℕ) : ℤ)).toNat : ℤ)
  have hφ' : ∀ x, 0 < d x → ‖binPhase (2 ^ (e + 4)) (k' x) - Complex.exp (φ x * Complex.I)‖ ≤
      2 * Real.pi / 2 ^ (e + 4) := fun x hx => by
    have hB : 0 < 2 ^ (e + 4) := by positivity
    have heq : binPhase (2 ^ (e + 4)) (k' x) = binPhase (2 ^ (e + 4)) (k x) :=
      binPhase_toNat_emod hB (k x)
    rw [heq]
    exact hφ x hx
  have hf := fun x => ivRec_fields D q e d hd k m hmLt x
  have h := (lemma_4_1 (Equiv.refl (Fin D)) q e
    (hF := fun w => hFldG (Kh := (ppIv D q e).Kh) (b := (ppIv D q e).b) (splitR w))
    (dF := fun w => dFld (ppIv D q e).K₂ (ppIv D q e).Qn (ppIv D q e).Bn (splitL w))
    (mF := fun w => mFldG (Kh := (ppIv D q e).Kh) (b := (ppIv D q e).b) (splitR w))
    (lF := pLF (ppIv D q e))
    (kF := fun w => kFld (ppIv D q e).K₂ (ppIv D q e).Qn (ppIv D q e).Bn (splitL w))
    (fun x : Fin D => natBits (ppIv D q e).K₁ x.val) hcodeInj hcode0 false true
    (lg := id) Function.injective_id d hd φ k' hφ' (ivRec D q e d hd k m)
    (fun x => (hf x).1) (fun x => (hf x).2.1) (fun x hx => (hf x).2.2.1 hx)
    (fun x hx => (hf x).2.2.2.1 hx)
    (fun x hx => by rw [(hf x).2.2.2.2 hx]; exact hm x hx)
    (ivWords D q e d hd k m)
    (fun t => by simp [ivWords])
    (fun x => by
      simp only [ivWords, Bool.not_true, Bool.false_eq_true, ↓reduceIte, id]
      have hx : bitsNat (natBits (ppIv D q e).K₁ x.val) = x.val := bitsNat_natBits (x.2.trans_le hD)
      have hlt : bitsNat (natBits (ppIv D q e).K₁ x.val) < D := by rw [hx]; exact x.2
      simp only [hlt, ↓reduceDIte]
      congr 1
      exact congrArg (ivRec D q e d hd k m) (Fin.ext hx))).2.2
  exact h

/-- Gate count bound of the compiled Lemma D.1 circuit. -/
theorem gates_ivCircL_le {cS cU cP cDec : ECirc (WIv D q e)} {L : ℕ}
    (hS : cS.length ≤ 15000 * ((ppIv D q e).K₂ + 4))
    (hU : cU.length ≤ 1000000 * ((ppIv D q e).K₂ + 4) * (L + 1))
    (hP : cP.length ≤ 10000 * ((ppIv D q e).K₂ + 4) * (L + 1))
    (hDec : cDec.length ≤ lbsB (ppIv D q e).K₁) :
    EOps.gates (ecompile (convIv D q e) (ivOpsL D q e cS cU cP cDec)) ≤
      2 * 10 ^ 7 * (1 + q + Nat.clog 2 D + e) * (L + 1) := by
  have h := gates_ecompile_le (conv := convIv D q e) (c := 1) (length_convIv D q e)
    (ivOpsL D q e cS cU cP cDec)
  have hG := gates_ivOpsL_le D q e cS cU cP cDec
  rw [looks_ivOpsL] at h
  have hKh := ppIv_Kh_le_q D q e
  have hb : lbsB (ppIv D q e).K₁ =
      19 * (8 * (2 + 20 * ((ppIv D q e).K₁ + 2)) + 5 * (2 * (ppIv D q e).K₁)) := rfl
  rw [hb] at hDec
  set M := 1 + q + Nat.clog 2 D + e with hMdef
  have hM1 : 1 ≤ M := by omega
  have hK2 : (ppIv D q e).K₂ + 4 ≤ 10 * M := by dsimp [ppIv]; omega
  have hK1 : (ppIv D q e).K₁ ≤ M := by dsimp [ppIv]; omega
  have hKIv : KIv D q e ≤ 14 * M := by dsimp only [KIv, PPar.KW, ppIv] at hKh ⊢; omega
  have hML : M ≤ M * (L + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
  have hU' : cU.length ≤ 10000000 * (M * (L + 1)) := by
    have : 1000000 * ((ppIv D q e).K₂ + 4) * (L + 1) ≤ 1000000 * (10 * M) * (L + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK2)
    have e1 : 1000000 * (10 * M) * (L + 1) = 10000000 * (M * (L + 1)) := by ring
    omega
  have hP' : cP.length ≤ 100000 * (M * (L + 1)) := by
    have : 10000 * ((ppIv D q e).K₂ + 4) * (L + 1) ≤ 10000 * (10 * M) * (L + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK2)
    have e1 : 10000 * (10 * M) * (L + 1) = 100000 * (M * (L + 1)) := by ring
    omega
  have e2 : 2 * 10 ^ 7 * M * (L + 1) = 20000000 * (M * (L + 1)) := by ring
  rw [e2]
  generalize M * (L + 1) = X at hU' hP' hML ⊢
  omega

/-- Compiled-circuit implementation of `ivPrepCirc` on `CW (WIv D q e) (KIv D q e) Unit`. -/
theorem ivCircL_impl [NeZero D] {cS cU cP cDec : ECirc (WIv D q e)} {η : ℝ}
    (hS : Impl (ivEnc D q e) cS.eval (permMat (subPermg (pLF (ppIv D q e)))) 0)
    (hU : Impl (ivEnc D q e) cU.eval
      (ctrl fun c : PCt (Fin D) (ppIv D q e) => (pU (ppIv D q e) c.2.2.1)ᴴ)
      (6 * η * (ppIv D q e).b))
    (hP : Impl (ivEnc D q e) cP.eval
      (ctrl fun c : PCt (Fin D) (ppIv D q e) =>
        binPhase (ppIv D q e).Bn
            (kFld (ppIv D q e).K₂ (ppIv D q e).Qn (ppIv D q e).Bn (splitL c.2.2.1)) •
          (1 : Matrix (Fin (ppIv D q e).Qn × Bool) (Fin (ppIv D q e).Qn × Bool) ℂ))
      (2 * η * (ppIv D q e).bB))
    (hDec : Impl (ivEnc D q e) cDec.eval
      (decGateg (Tg := Fin D) (K₁ := (ppIv D q e).K₁) (K₂ := (ppIv D q e).KW)
        (Q := (ppIv D q e).Qn) (fun x : Fin D => natBits (ppIv D q e).K₁ x.val)) 0)
    (d : Fin D → ℕ) (hd : ∑ x, d x = 2 ^ q) (k : Fin D → ℤ) (m : Fin D → ℕ) :
    Impl ((ivEnc D q e).clean (K := KIv D q e) (A := Unit))
      (EOps.eval (qWord (wordFn (gIv D q e d hd k m)))
        (ecompile (convIv D q e) (ivOpsL D q e cS cU cP cDec)))
      ((ivPrepCirc D q e).evalW (ivWords D q e d hd k m))
      (6 * η * (ppIv D q e).b + 2 * η * (ppIv D q e).bB) := by
  have h := ecompile_impl (ivOpsL_wimpl D q e hS hU hP hDec) (ivPrepCirc_isUnitary D q e)
    (conv := convIv D q e) (convIv_spec D q e) (gIv D q e d hd k m) (ivWords D q e d hd k m)
    (fun t r => by
      show ivWords D q e d hd k m (decide ((if t then (1 : ZMod 2) else 0) = 1))
        ((ivEnc D q e).dec ((ivEnc D q e).enc r)) = _
      rw [Enc.dec_enc]
      cases t <;> rfl)
  exact h.mono (le_of_eq (by ring))

/-- End-to-end error bound for the compiled Lemma D.1 elementary circuit. -/
theorem ivCircL_err [NeZero D] {cS cU cP cDec : ECirc (WIv D q e)} {η : ℝ}
    (hS : Impl (ivEnc D q e) cS.eval (permMat (subPermg (pLF (ppIv D q e)))) 0)
    (hU : Impl (ivEnc D q e) cU.eval
      (ctrl fun c : PCt (Fin D) (ppIv D q e) => (pU (ppIv D q e) c.2.2.1)ᴴ)
      (6 * η * (ppIv D q e).b))
    (hP : Impl (ivEnc D q e) cP.eval
      (ctrl fun c : PCt (Fin D) (ppIv D q e) =>
        binPhase (ppIv D q e).Bn
            (kFld (ppIv D q e).K₂ (ppIv D q e).Qn (ppIv D q e).Bn (splitL c.2.2.1)) •
          (1 : Matrix (Fin (ppIv D q e).Qn × Bool) (Fin (ppIv D q e).Qn × Bool) ℂ))
      (2 * η * (ppIv D q e).bB))
    (hDec : Impl (ivEnc D q e) cDec.eval
      (decGateg (Tg := Fin D) (K₁ := (ppIv D q e).K₁) (K₂ := (ppIv D q e).KW)
        (Q := (ppIv D q e).Qn) (fun x : Fin D => natBits (ppIv D q e).K₁ x.val)) 0)
    (hη : (8 * e + 44) * η ≤ (1 / 2 : ℝ) ^ e / 2)
    (d : Fin D → ℕ) (hd : ∑ x, d x = 2 ^ q) (φ : Fin D → ℝ) (k : Fin D → ℤ)
    (hφ : ∀ x, 0 < d x → ‖binPhase (2 ^ (e + 4)) (k x) - Complex.exp (φ x * Complex.I)‖ ≤
      2 * Real.pi / 2 ^ (e + 4))
    (m : Fin D → ℕ) (hmLt : ∀ x, 0 < d x → m x < 2 ^ (e + 6))
    (hm : ∀ x, 0 < d x → |2 * Real.pi * (m x : ℝ) / 2 ^ (e + 6) - flagAngle (d x)| ≤
      (Real.pi + 1 / 8) / 2 ^ (e + 6)) :
    ‖EOps.eval (qWord (wordFn (gIv D q e d hd k m)))
        (ecompile (convIv D q e) (ivOpsL D q e cS cU cP cDec)) * ket (clIv D q e 0) -
      ∑ x, (Complex.exp (φ x * Complex.I) *
        ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) • ket (clIv D q e x)‖ ≤
      (1 / 2 : ℝ) ^ e := by
  set E' := (ivEnc D q e).clean (K := KIv D q e) (A := Unit) with hE'
  set M := EOps.eval (qWord (wordFn (gIv D q e d hd k m)))
    (ecompile (convIv D q e) (ivOpsL D q e cS cU cP cDec)) with hM
  set G := (ivPrepCirc D q e).evalW (ivWords D q e d hd k m) with hG
  set g₀ := gClean (K₁ := (ppIv D q e).K₁) (K₂ := (ppIv D q e).KW) (Q := (ppIv D q e).Qn)
    (0 : Fin D) with hg₀
  set T := ∑ x, (Complex.exp (φ x * Complex.I) *
    ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) •
      ket (gClean (K₁ := (ppIv D q e).K₁) (K₂ := (ppIv D q e).KW) (Q := (ppIv D q e).Qn) x) with hT
  have hI := ivCircL_impl D q e hS hU hP hDec d hd k m
  rw [← hE', ← hM, ← hG] at hI
  have hk : ‖ket g₀‖ ≤ 1 := norm_le_one_of_isometry (ket_isometry _)
  have h1 : ‖M * E'.emb * ket g₀ - E'.emb * G * ket g₀‖ ≤
      6 * η * (ppIv D q e).b + 2 * η * (ppIv D q e).bB := by
    rw [← Matrix.sub_mul]
    exact (norm_mul_le' _ _).trans (by
      have := mul_le_mul hI hk (norm_nonneg _) hI.nonneg
      simpa using this)
  have h2 : ‖E'.emb * G * ket g₀ - E'.emb * T‖ ≤ (1 / 2 : ℝ) ^ e / 2 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_sub, Enc.emb,
      norm_isometry_mul (basisEmb_isometry E'.enc_injective)]
    exact ivPrepCirc_err D q e d hd φ k hφ m hmLt hm
  have e1 : M * ket (clIv D q e 0) = M * E'.emb * ket g₀ := by
    rw [Matrix.mul_assoc, Enc.emb_mul_ket]; rfl
  have e2 : ∑ x, (Complex.exp (φ x * Complex.I) *
        ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) • ket (clIv D q e x) =
      E'.emb * T := by
    rw [hT, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, Enc.emb_mul_ket]; rfl
  rw [e1, e2]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (M * E'.emb * ket g₀) (E'.emb * G * ket g₀)
    (E'.emb * T)
  have hb : 6 * η * (ppIv D q e).b + 2 * η * (ppIv D q e).bB = (8 * e + 44) * η := by
    dsimp [ppIv]; push_cast; ring
  linarith

/-- Helper constructing the four linear circuits on `WIv D q e` for given rotation words `wd`. -/
theorem ivGates_exist [NeZero D] {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {L : ℕ}
    (hL : ∀ β, (wd β).length ≤ L) :
    ∃ (cS cU cP cDec : ECirc (WIv D q e)),
      cS.length ≤ 15000 * ((ppIv D q e).K₂ + 4) ∧
      cU.length ≤ 1000000 * ((ppIv D q e).K₂ + 4) * (L + 1) ∧
      cP.length ≤ 10000 * ((ppIv D q e).K₂ + 4) * (L + 1) ∧
      cDec.length ≤ lbsB (ppIv D q e).K₁ ∧
      Impl (ivEnc D q e) cS.eval (permMat (subPermg (pLF (ppIv D q e)))) 0 ∧
      Impl (ivEnc D q e) cU.eval
        (ctrl fun c : PCt (Fin D) (ppIv D q e) => (pU (ppIv D q e) c.2.2.1)ᴴ)
        (6 * η * (ppIv D q e).b) ∧
      Impl (ivEnc D q e) cP.eval
        (ctrl fun c : PCt (Fin D) (ppIv D q e) =>
          binPhase (ppIv D q e).Bn
              (kFld (ppIv D q e).K₂ (ppIv D q e).Qn (ppIv D q e).Bn (splitL c.2.2.1)) •
            (1 : Matrix (Fin (ppIv D q e).Qn × Bool) (Fin (ppIv D q e).Qn × Bool) ℂ))
        (2 * η * (ppIv D q e).bB) ∧
      Impl (ivEnc D q e) cDec.eval
        (decGateg (Tg := Fin D) (K₁ := (ppIv D q e).K₁) (K₂ := (ppIv D q e).KW)
          (Q := (ppIv D q e).Qn) (fun x : Fin D => natBits (ppIv D q e).K₁ x.val)) 0 := by
  have : Nonempty (Fin D) := ⟨⟨0, NeZero.pos D⟩⟩
  have hok := ppIv_ok D q e
  obtain ⟨AS, _, hAS, hcS⟩ := pSubL_lin (ppIv D q e) hok (ivLeaf D q e)
  obtain ⟨AU, _, hAU, hcU⟩ := pUdLG_lin hok (ppIv_two_pow_Kh_le D q e) (ppIv_Kh_le_q D q e)
    (by dsimp [ppIv]; omega) (by dsimp [ppIv]; omega) (ivLeaf D q e) hwd hL
  obtain ⟨AP, _, hAP, hcP⟩ := pPhL_lin (ppIv D q e) hok (ivLeaf D q e) hwd hL
  obtain ⟨cS, lS, iS⟩ := hcS (PoolIv D q e) (embFin (hAS.trans (by omega)))
  obtain ⟨cU, lU, iU⟩ := hcU (PoolIv D q e) (embFin (hAU.trans (by omega)))
  obtain ⟨cP, lP, iP⟩ := hcP (PoolIv D q e) (embFin (hAP.trans (by omega)))
  have hAD : Fintype.card (LBsA (ppIv D q e).K₁) ≤
      320 * ((ppIv D q e).K₂ + 4) + 22 * (ppIv D q e).K₁ + 46 := by
    rw [card_LBsA_eq]; omega
  let eD : LBsA (ppIv D q e).K₁ ↪ PoolIv D q e := embFin hAD
  exact ⟨cS, cU, cP, pDecLC (ppIv D q e) D eD, lS, lU, lP, length_pDecLC_le _ D eD,
    iS, iU, iP, pDecLG_impl (ppIv D q e) (card_le D) eD⟩

/-- Every Boolean-oracle lookup emitted by `ecompile conv os` targets the response wire
`respEmb W K A` (disjoint from all register and address wires). -/
theorem ecompile_look_tgt {W A T : Type*} [DecidableEq W] [DecidableEq A] {K : ℕ}
    (conv : T → RCirc (CW W K A)) (os : List (EOp T K W)) :
    ∀ t tgt, EOp.look t tgt ∈ ecompile conv os → tgt = respEmb W K A := by
  induction os with
  | nil => intro t tgt h; simp [ecompile] at h
  | cons op rest ih =>
    cases op with
    | g e =>
      intro t tgt h
      simp only [ecompile, List.mem_cons] at h
      rcases h with hEq | hMem
      · cases hEq
      · exact ih t tgt hMem
    | look t0 tgt0 =>
      intro t tgt h
      simp only [ecompile, List.mem_append, List.mem_cons] at h
      rcases h with (hin | (hlook | hout)) | hrest
      · simp only [EOps.ofCirc, List.mem_map] at hin
        obtain ⟨_, _, hEq⟩ := hin; cases hEq
      · cases hlook; rfl
      · simp only [EOps.ofCirc, List.mem_map] at hout
        obtain ⟨_, _, hEq⟩ := hout; cases hEq
      · exact ih t tgt hrest

/-- **Lemma D.1 in elementary gates with linear qubit count and polynomial gates**, for
arbitrary label count `D ≥ 1`, arbitrary interval precision `q`, and arbitrary error parameter `e`:
two Boolean queries (each targeting the dedicated response wire `respEmb`), at most
`5000 (1 + q + ⌈log₂ D⌉ + e)` wires, at most `2 · 10⁷ (1 + q + ⌈log₂ D⌉ + e) (ℓ_w + 1)` elementary
gates, and vector error `≤ 2^{-e}` including all work wires for every interval partition summing to
`2^q` and every phase and flag-angle encoding meeting the Lemma D.1 tolerances. -/
theorem lemma_4_1_elementary_linear (hRz : RzSynth) :
    ∃ (c : ℝ) (k : ℕ), ∀ (D q e : ℕ) [NeZero D],
      ∃ circ : List (EOp Unit 1 (CW (WIv D q e) (KIv D q e) Unit)),
        EOps.looks circ = 2 ∧
        (∀ t tgt, EOp.look t tgt ∈ circ → tgt = respEmb (WIv D q e) (KIv D q e) Unit) ∧
        EOps.gates circ ≤
          2 * 10 ^ 7 * (1 + q + Nat.clog 2 D + e) *
            (⌈c * (Real.logb 2 (2 * (8 * e + 44) * 2 ^ e) + 1) ^ k⌉₊ + 1) ∧
        Fintype.card (CW (WIv D q e) (KIv D q e) Unit) ≤ 5000 * (1 + q + Nat.clog 2 D + e) ∧
        ∀ (d : Fin D → ℕ) (hd : ∑ x, d x = 2 ^ q) (φ : Fin D → ℝ) (k : Fin D → ℤ),
          (∀ x, 0 < d x → ‖binPhase (2 ^ (e + 4)) (k x) - Complex.exp (φ x * Complex.I)‖ ≤
            2 * Real.pi / 2 ^ (e + 4)) →
          ∀ (m : Fin D → ℕ),
            (∀ x, 0 < d x → m x < 2 ^ (e + 6)) →
            (∀ x, 0 < d x → |2 * Real.pi * (m x : ℝ) / 2 ^ (e + 6) - flagAngle (d x)| ≤
              (Real.pi + 1 / 8) / 2 ^ (e + 6)) →
            ‖EOps.eval (qWord (wordFn (gIv D q e d hd k m))) circ * ket (clIv D q e 0) -
              ∑ x, (Complex.exp (φ x * Complex.I) *
                ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) • ket (clIv D q e x)‖ ≤
              (1 / 2 : ℝ) ^ e := by
  obtain ⟨c, k, hw⟩ := hRz.words
  refine ⟨c, k, fun D q e _ => ?_⟩
  set η : ℝ := (1 / 2 : ℝ) ^ e / (2 * (8 * e + 44)) with hη
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ e := by positivity
  have hden : (0 : ℝ) < 2 * (8 * e + 44) := by positivity
  have hη0 : 0 < η := div_pos hp hden
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one hden]
    have : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (1 : ℝ) ≤ 2 * (8 * e + 44) := by have := (Nat.cast_nonneg e : (0 : ℝ) ≤ e); linarith
    linarith
  obtain ⟨wd, hok, hlen⟩ := hw η hη0 hη1
  have hinv : 1 / η = 2 * (8 * e + 44) * 2 ^ e := by
    rw [hη, one_div_div, div_eq_mul_inv, one_div, inv_pow, inv_inv]
  rw [hinv] at hlen
  obtain ⟨cS, cU, cP, cDec, lS, lU, lP, lDec, iS, iU, iP, iDec⟩ := ivGates_exist D q e hok hlen
  refine ⟨ecompile (convIv D q e) (ivOpsL D q e cS cU cP cDec), ?_,
    ecompile_look_tgt (convIv D q e) _,
    gates_ivCircL_le D q e lS lU lP lDec, card_wiresIv_le D q e,
    fun d hd φ kk hφ m hmLt hm => ivCircL_err D q e iS iU iP iDec ?_ d hd φ kk hφ m hmLt hm⟩
  · rw [looks_ecompile, looks_ivOpsL]
  · apply le_of_eq
    rw [hη]
    have h8 : (8 * (e : ℝ) + 44) ≠ 0 := by positivity
    field_simp

/-! ### 6. Full controlled Lemma D.1 with preserved control register and `0 < η ≤ 1/2` -/

section Controlled

variable {Cc WC : Type} [Fintype Cc] [DecidableEq Cc] [Fintype WC] [DecidableEq WC]

/-- Product encoding of a preserved control register `WC` together with the Lemma D.1 register. -/
def ivCtrlEnc (NC : NumEnc Cc WC) [NeZero D] :
    Enc (Cc × PRg (Fin D) (ppIv D q e)) (WC ⊕ WIv D q e) :=
  (NumEnc.prod NC ((pReg (ivLeaf D q e) (ppIv D q e)).addClean (PoolIv D q e))).E

/-- Clean basis state of the controlled compiled circuit for control `c` and label `x`. -/
noncomputable def clIvC (NC : NumEnc Cc WC) [NeZero D] (c : Cc) (x : Fin D) :
    St (CW (WC ⊕ WIv D q e) (KIv D q e) Unit) :=
  ((ivCtrlEnc D q e NC).clean (K := KIv D q e) (A := Unit)).enc
    (c, gClean (K₁ := (ppIv D q e).K₁) (K₂ := (ppIv D q e).KW) (Q := (ppIv D q e).Qn) x)

theorem clIvC_injective (NC : NumEnc Cc WC) [NeZero D] :
    Function.Injective (fun p : Cc × Fin D => clIvC D q e NC p.1 p.2) := fun ⟨c, x⟩ ⟨c', x'⟩ h => by
  have h1 := Enc.enc_injective _ h
  have hc : c = c' := congrArg Prod.fst h1
  have hx : x = x' := by simpa [gClean] using congrArg Prod.snd h1
  exact Prod.ext hc hx

/-- Address computation on the controlled circuit: acts only on the tag address wire. -/
def convIvC (t : Bool) : RCirc (CW (WC ⊕ WIv D q e) (KIv D q e) Unit) :=
  if t then [RG.X (auxW (KIv D q e) ())] else []

/-- Address map for `convIvC`. -/
def αIvC (t : Bool) (_x : St (WC ⊕ WIv D q e)) : St Unit := fun _ => if t then 1 else 0

theorem convIvC_spec (t : Bool) : ConvSpec (convIvC (WC := WC) D q e t) (αIvC D q e t) := by
  intro w x
  cases t
  · show RCirc.perm [] _ = _; rw [RCirc.perm_nil]; rfl
  · show RCirc.perm [RG.X (auxW (KIv D q e) ())] _ = _
    rw [RCirc.perm_cons, RCirc.perm_nil, one_mul, RG.perm_X]
    funext v
    rcases v with v | (k | a) | u
    · rfl
    · rfl
    · simp only [auxW, Function.update_self]; rfl
    · rfl

omit [Fintype WC] [DecidableEq WC] in
theorem length_convIvC (t : Bool) : (convIvC (WC := WC) D q e t).length ≤ 1 := by
  unfold convIvC; cases t <;> simp

/-- Controlled logical lookup word assignment reading `c` in place. -/
def ivWordsC (d : Cc → Fin D → ℕ) (hd : ∀ c, ∑ x, d c x = 2 ^ q)
    (k : Cc → Fin D → ℤ) (m : Cc → Fin D → ℕ)
    (t : Bool) (r : Cc × PRg (Fin D) (ppIv D q e)) : Fin (KIv D q e) → ZMod 2 :=
  ivWords D q e (d r.1) (hd r.1) (k r.1) (m r.1) t r.2

/-- Controlled Boolean oracle word function reading the control wires `WC` in place. -/
noncomputable def gIvCtrl (NC : NumEnc Cc WC) [NeZero D]
    (d : Cc → Fin D → ℕ) (hd : ∀ c, ∑ x, d c x = 2 ^ q)
    (k : Cc → Fin D → ℤ) (m : Cc → Fin D → ℕ)
    (p : St Unit × St (WC ⊕ WIv D q e)) : Fin (KIv D q e) → ZMod 2 :=
  ivWordsC D q e d hd k m (decide (p.1 () = 1)) ((ivCtrlEnc D q e NC).dec p.2)

/-- Input isometry `|c⟩ ↦ |c⟩|0⟩|0⟩_work` on the controlled compiled wires. -/
noncomputable def ivIsomIn (NC : NumEnc Cc WC) [NeZero D] :
    Matrix (St (CW (WC ⊕ WIv D q e) (KIv D q e) Unit)) Cc ℂ :=
  basisEmb fun c => clIvC D q e NC c 0

/-- Target isometry `|c⟩ ↦ |c⟩ ∑_x e^{i φ_{c,x}} √(d_{c,x}/Q) |x⟩|0⟩_work`. -/
noncomputable def ivIsomOut (NC : NumEnc Cc WC) [NeZero D]
    (d : Cc → Fin D → ℕ) (φ : Cc → Fin D → ℝ) :
    Matrix (St (CW (WC ⊕ WIv D q e) (KIv D q e) Unit)) Cc ℂ :=
  Matrix.of fun s c =>
    ∑ x : Fin D, (Complex.exp (φ c x * Complex.I) *
      ((Real.sqrt ((d c x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) *
        (if s = clIvC D q e NC c x then 1 else 0)

omit [DecidableEq WC] in
theorem ivIsomOut_mul_ket (NC : NumEnc Cc WC) [NeZero D]
    (d : Cc → Fin D → ℕ) (φ : Cc → Fin D → ℝ) (c : Cc) :
    ivIsomOut D q e NC d φ * ket c =
      ∑ x : Fin D, (Complex.exp (φ c x * Complex.I) *
        ((Real.sqrt ((d c x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) • ket (clIvC D q e NC c x) := by
  ext s u
  simp only [Matrix.mul_apply, ivIsomOut, ket, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Every wire acted on by an elementary gate `eg` differs from `u`. -/
def egNotOn {W : Type*} (u : W) : EG W → Prop
  | .H i => i ≠ u
  | .T i => i ≠ u
  | .Tdg i => i ≠ u
  | .CNOT c t => c ≠ u ∧ t ≠ u

/-- Every wire acted on by a reversible gate `rg` differs from `u`. -/
def rgNotOn {W : Type*} (u : W) : RG W → Prop
  | .X i => i ≠ u
  | .CNOT c t => c ≠ u ∧ t ≠ u
  | .CCX a b t => a ≠ u ∧ b ≠ u ∧ t ≠ u

theorem rg_lower_notOn {W : Type*} [DecidableEq W] {u : W} {rg : RG W} (h : rgNotOn u rg) :
    ∀ eg ∈ rg.lower, egNotOn u eg := by
  cases rg with
  | X i =>
    intro eg heg
    simp only [RG.lower, xW, List.mem_cons, List.not_mem_nil, or_false] at heg
    rcases heg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
  | CNOT c t =>
    intro eg heg
    simp only [RG.lower, List.mem_cons, List.not_mem_nil, or_false] at heg
    subst heg; exact h
  | CCX a b t =>
    intro eg heg
    simp only [RG.lower] at heg
    split_ifs at heg with hne
    · simp only [ccxW, cczW, pairW, tripW, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at heg
      rcases h with ⟨ha, hb, ht⟩
      repeat' rcases heg with heg | heg
      all_goals first | exact ha | exact hb | exact ht | exact ⟨ha, hb⟩ | exact ⟨ha, ht⟩ | exact ⟨hb, ht⟩
    · simp at heg

theorem rcirc_lower_notOn {W : Type*} [DecidableEq W] {u : W} {rc : RCirc W}
    (h : ∀ rg ∈ rc, rgNotOn u rg) :
    ∀ eg ∈ RCirc.lower rc, egNotOn u eg := by
  intro eg heg
  simp only [RCirc.lower, List.mem_flatMap] at heg
  obtain ⟨rg, hrg, heg'⟩ := heg
  exact rg_lower_notOn (h rg hrg) eg heg'

/-- Every gate of `ecompile conv (ops.map (EOp.map inr))` leaves the left control wires `WC`
strictly untouched, and every Boolean-oracle query targets only `respW` (reading `WC` strictly in
place). -/
theorem ecompile_notOn_ctrl {WC W A T : Type*} [Fintype WC] [DecidableEq WC]
    [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A] {K : ℕ}
    (conv : T → RCirc (CW (WC ⊕ W) K A))
    (hconv : ∀ t, ∀ rg ∈ conv t, ∀ w : WC, rgNotOn (Sum.inl (Sum.inl w)) rg)
    (ops : List (EOp T K W)) :
    let ιR : W ↪ WC ⊕ W := ⟨Sum.inr, Sum.inr_injective⟩
    let circ := ecompile conv (ops.map (EOp.map ιR))
    (∀ eg, EOp.g eg ∈ circ → ∀ w : WC, egNotOn (Sum.inl (Sum.inl w)) eg) ∧
    (∀ t tgt, EOp.look t tgt ∈ circ → ∀ j (w : WC), tgt j ≠ Sum.inl (Sum.inl w)) := by
  intro ιR circ
  dsimp only [circ]
  induction ops with
  | nil => simp [ecompile]
  | cons op os ih =>
    obtain ⟨ihG, ihL⟩ := ih
    cases op with
    | g eg0 =>
      simp only [List.map_cons, EOp.map, ecompile, List.mem_cons]
      constructor
      · intro eg heg w
        rcases heg with hEq | hMem
        · cases hEq
          cases eg0 <;> simp [EG.map, egNotOn, ιR]
        · exact ihG eg hMem w
      · intro t tgt hMem j w
        rcases hMem with hEq | hMem
        · cases hEq
        · exact ihL t tgt hMem j w
    | look t0 tgt0 =>
      simp only [List.map_cons, EOp.map, ecompile, List.mem_append, List.mem_cons]
      have hsiteRC : ∀ w : WC, ∀ rg ∈ siteRC (conv t0) (tgt0.trans ιR),
          rgNotOn (Sum.inl (Sum.inl w)) rg := fun w rg hrg => by
        simp only [siteRC, List.mem_append] at hrg
        rcases hrg with hsw | hc
        · simp only [swapsRC, List.mem_flatMap] at hsw
          obtain ⟨p, hp, hrg'⟩ := hsw
          obtain ⟨k, rfl⟩ := mem_sitePairs hp
          simp only [swapRC, List.mem_cons, List.not_mem_nil, or_false] at hrg'
          rcases hrg' with rfl | rfl | rfl <;>
            simp [rgNotOn, bufW, ιR]
        · exact hconv t0 rg hc w
      have hrespIn : ∀ w : WC, ∀ eg ∈ respIn (WC ⊕ W) K A, egNotOn (Sum.inl (Sum.inl w)) eg := by
        intro w eg heg
        simp only [respIn, xW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at heg
        rcases heg with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> simp [egNotOn, respW]
      have hrespOut : ∀ w : WC, ∀ eg ∈ respOut (WC ⊕ W) K A, egNotOn (Sum.inl (Sum.inl w)) eg := by
        intro w eg heg
        simp only [respOut, xW, List.mem_cons, List.not_mem_nil, or_false] at heg
        rcases heg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [egNotOn, respW]
      have hhBuf : ∀ w : WC, ∀ eg ∈ hBuf (WC ⊕ W) K A, egNotOn (Sum.inl (Sum.inl w)) eg := by
        intro w eg heg
        simp only [hBuf, hLayer, bufList, List.mem_map, List.mem_ofFn] at heg
        obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := heg
        simp [egNotOn, bufW]
      have hsiteIn : ∀ w : WC, ∀ eg ∈ siteIn (conv t0) (tgt0.trans ιR),
          egNotOn (Sum.inl (Sum.inl w)) eg := fun w eg heg => by
        simp only [siteIn, List.mem_append] at heg
        rcases heg with (hl | hr) | hb
        · exact rcirc_lower_notOn (hsiteRC w) eg hl
        · exact hrespIn w eg hr
        · exact hhBuf w eg hb
      have hsiteOut : ∀ w : WC, ∀ eg ∈ siteOut (conv t0) (tgt0.trans ιR),
          egNotOn (Sum.inl (Sum.inl w)) eg := fun w eg heg => by
        simp only [siteOut, List.mem_append] at heg
        rcases heg with (hb | hr) | hl
        · exact hhBuf w eg hb
        · exact hrespOut w eg hr
        · exact rcirc_lower_notOn (fun rg hrg => by
            simp only [RCirc.rev, List.mem_reverse] at hrg
            exact hsiteRC w rg hrg) eg hl
      constructor
      · intro eg heg w
        rcases heg with (hin | (hlook | hout)) | hrest
        · simp only [EOps.ofCirc, List.mem_map] at hin
          obtain ⟨eg', heg', hEq⟩ := hin
          cases hEq
          exact hsiteIn w eg heg'
        · cases hlook
        · simp only [EOps.ofCirc, List.mem_map] at hout
          obtain ⟨eg', heg', hEq⟩ := hout
          cases hEq
          exact hsiteOut w eg heg'
        · exact ihG eg hrest w
      · intro t tgt hMem j w
        rcases hMem with (hin | (hlook | hout)) | hrest
        · simp only [EOps.ofCirc, List.mem_map] at hin
          obtain ⟨_, _, hEq⟩ := hin; cases hEq
        · cases hlook; simp [respEmb, respW]
        · simp only [EOps.ofCirc, List.mem_map] at hout
          obtain ⟨_, _, hEq⟩ := hout; cases hEq
        · exact ihL t tgt hrest j w

/-- **Lemma D.1 (controlled isometry, general `q`, `0 < η ≤ 1/2`)**: for every `D ≥ 1`, `q`,
`0 < η ≤ 1/2` (setting `e = ⌈log₂(1/η)⌉₊`), and every preserved control register `NC : NumEnc Cc WC`,
there is ONE target-independent two-query elementary circuit `circC` on `CW (WC ⊕ WIv) KIv Unit`
leaving the control wires `WC` untouched gatewise (every elementary gate acts strictly outside `WC`,
and every Boolean-oracle lookup writes only outside `WC`, reading `WC` strictly in place), using
`≤ 5000 (1 + q + ⌈log₂(D + 1)⌉ + ⌈log₂(1/η)⌉)` additional qubits beyond `WC` and
`≤ 2 · 10⁷ (1 + q + ⌈log₂(D + 1)⌉ + ⌈log₂(1/η)⌉) (ℓ_w + 1)` elementary gates, such that for every
family of interval partitions `d c` summing to `2^q` and phase/flag-angle encodings meeting the
Lemma D.1 precision requirements, the operator-norm isometry error on `|c⟩|0⟩ ↦ |c⟩ ∑_x e^{iφ_{c,x}}
√(d_{c,x}/Q)|x⟩|0⟩_work` is at most `η` (including all work qubits). -/
theorem lemma_4_1_elementary_linear_ctrl (hRz : RzSynth) :
    ∃ (c : ℝ) (k : ℕ), ∀ (D q : ℕ) [NeZero D] (η : ℝ) (_hη0 : 0 < η) (_hη1 : η ≤ 1 / 2)
      {Cc WC : Type} [Fintype Cc] [DecidableEq Cc] [Fintype WC] [DecidableEq WC]
      (NC : NumEnc Cc WC),
      let e := ⌈Real.logb 2 (1 / η)⌉₊
      ∃ circ : List (EOp Unit 1 (CW (WC ⊕ WIv D q e) (KIv D q e) Unit)),
        EOps.looks circ = 2 ∧
        EOps.gates circ ≤
          2 * 10 ^ 7 * (1 + q + Nat.clog 2 (D + 1) + e) *
            (⌈c * (Real.logb 2 (2 * (8 * e + 44) * 2 ^ e) + 1) ^ k⌉₊ + 1) ∧
        Fintype.card (CW (WC ⊕ WIv D q e) (KIv D q e) Unit) ≤
          Fintype.card WC + 5000 * (1 + q + Nat.clog 2 (D + 1) + e) ∧
        (∀ eg, EOp.g eg ∈ circ → ∀ w : WC, egNotOn (Sum.inl (Sum.inl w)) eg) ∧
        (∀ t tgt, EOp.look t tgt ∈ circ → tgt = respEmb (WC ⊕ WIv D q e) (KIv D q e) Unit) ∧
        (∀ t tgt, EOp.look t tgt ∈ circ → ∀ j (w : WC), tgt j ≠ Sum.inl (Sum.inl w)) ∧
        ∀ (d : Cc → Fin D → ℕ) (hd : ∀ cc, ∑ x, d cc x = 2 ^ q)
          (φ : Cc → Fin D → ℝ) (kk : Cc → Fin D → ℤ),
          (∀ cc x, 0 < d cc x →
            ‖binPhase (2 ^ (e + 4)) (kk cc x) - Complex.exp (φ cc x * Complex.I)‖ ≤
              2 * Real.pi / 2 ^ (e + 4)) →
          ∀ (m : Cc → Fin D → ℕ),
            (∀ cc x, 0 < d cc x → m cc x < 2 ^ (e + 6)) →
            (∀ cc x, 0 < d cc x →
              |2 * Real.pi * (m cc x : ℝ) / 2 ^ (e + 6) - flagAngle (d cc x)| ≤
                (Real.pi + 1 / 8) / 2 ^ (e + 6)) →
            ‖EOps.eval (qWord (wordFn (gIvCtrl D q e NC d hd kk m))) circ *
                ivIsomIn D q e NC - ivIsomOut D q e NC d φ‖ ≤ η := by
  obtain ⟨c, k, hw⟩ := hRz.words
  refine ⟨c, k, fun D q _ η hη0 hη1 Cc WC _ _ _ _ NC => ?_⟩
  dsimp only
  set e := ⌈Real.logb 2 (1 / η)⌉₊ with heDef
  have h2e : (1 / 2 : ℝ) ^ e ≤ η := by
    have hlog : Real.logb 2 (1 / η) ≤ (e : ℝ) := Nat.le_ceil _
    have h1 : 1 / η ≤ (2 : ℝ) ^ (e : ℝ) := by
      have := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).1 hlog
      exact this
    rw [Real.rpow_natCast] at h1
    rw [_root_.one_div_pow, div_le_iff₀ (by positivity)]
    have h2 := (div_le_iff₀ hη0).1 h1
    linarith
  set ηr : ℝ := (1 / 2 : ℝ) ^ e / (2 * (8 * e + 44)) with hηr
  have hden : (0 : ℝ) < 2 * (8 * e + 44) := by positivity
  have hηr0 : 0 < ηr := div_pos (by positivity) hden
  have hηr1 : ηr ≤ 1 := by
    rw [hηr, div_le_one hden]
    have : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (1 : ℝ) ≤ 2 * (8 * e + 44) := by have := (Nat.cast_nonneg e : (0 : ℝ) ≤ e); linarith
    linarith
  obtain ⟨wd, hok, hlen⟩ := hw ηr hηr0 hηr1
  have hinv : 1 / ηr = 2 * (8 * e + 44) * 2 ^ e := by
    rw [hηr, one_div_div, div_eq_mul_inv, one_div, inv_pow, inv_inv]
  rw [hinv] at hlen
  obtain ⟨cS, cU, cP, cDec, lS, lU, lP, lDec, iS, iU, iP, iDec⟩ := ivGates_exist D q e hok hlen
  let ops := ivOpsL D q e cS cU cP cDec
  let ιR : WIv D q e ↪ WC ⊕ WIv D q e := ⟨Sum.inr, Sum.inr_injective⟩
  let opsC : List (EOp Bool (KIv D q e) (WC ⊕ WIv D q e)) := ops.map (EOp.map ιR)
  let circC := ecompile (convIvC (WC := WC) D q e) opsC
  have hDclog : Nat.clog 2 D ≤ Nat.clog 2 (D + 1) := Nat.clog_mono_right 2 (Nat.le_succ D)
  have hctrl := ecompile_notOn_ctrl (conv := convIvC (WC := WC) D q e)
    (fun t rg hrg w => by
      unfold convIvC at hrg
      cases t <;> simp at hrg
      subst hrg; simp [rgNotOn, auxW]) ops
  refine ⟨circC, ?_, ?_, ?_, hctrl.1, ecompile_look_tgt (convIvC (WC := WC) D q e) opsC, hctrl.2, ?_⟩
  · simp only [circC, looks_ecompile, opsC, EOps.looks_map, ops, looks_ivOpsL]
  · have hg1 := gates_ecompile_le (conv := convIvC (WC := WC) D q e) (c := 1)
      (length_convIvC D q e) opsC
    have hG := gates_ivOpsL_le D q e cS cU cP cDec
    have hKh := ppIv_Kh_le_q D q e
    have hb : lbsB (ppIv D q e).K₁ =
        19 * (8 * (2 + 20 * ((ppIv D q e).K₁ + 2)) + 5 * (2 * (ppIv D q e).K₁)) := rfl
    rw [hb] at lDec
    rw [EOps.gates_map, EOps.looks_map, looks_ivOpsL] at hg1
    set L := ⌈c * (Real.logb 2 (2 * (8 * e + 44) * 2 ^ e) + 1) ^ k⌉₊
    set M := 1 + q + Nat.clog 2 (D + 1) + e
    have hK2 : (ppIv D q e).K₂ + 4 ≤ 10 * M := by dsimp [ppIv]; omega
    have hK1 : (ppIv D q e).K₁ ≤ M := by dsimp [ppIv]; omega
    have hKIv : KIv D q e ≤ 14 * M := by dsimp only [KIv, PPar.KW, ppIv] at hKh ⊢; omega
    have hML : M ≤ M * (L + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
    have hU' : cU.length ≤ 10000000 * (M * (L + 1)) := by
      have : 1000000 * ((ppIv D q e).K₂ + 4) * (L + 1) ≤ 1000000 * (10 * M) * (L + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK2)
      have e1 : 1000000 * (10 * M) * (L + 1) = 10000000 * (M * (L + 1)) := by ring
      omega
    have hP' : cP.length ≤ 100000 * (M * (L + 1)) := by
      have : 10000 * ((ppIv D q e).K₂ + 4) * (L + 1) ≤ 10000 * (10 * M) * (L + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK2)
      have e1 : 10000 * (10 * M) * (L + 1) = 100000 * (M * (L + 1)) := by ring
      omega
    have hS' : cS.length ≤ 150000 * M := by omega
    have hDec' : cDec.length ≤ 11000 * M := by omega
    have hqM : q ≤ M := by omega
    have e2 : 2 * 10 ^ 7 * M * (L + 1) = 20000000 * (M * (L + 1)) := by ring
    rw [e2]
    dsimp only [circC, ops] at hg1 ⊢
    generalize M * (L + 1) = X at hU' hP' hML ⊢
    omega
  · have hc := card_wiresIv_le D q e
    have hc' : 5000 * (1 + q + Nat.clog 2 D + e) ≤ 5000 * (1 + q + Nat.clog 2 (D + 1) + e) :=
      Nat.mul_le_mul_left _ (by omega)
    have hcw : Fintype.card (CW (WC ⊕ WIv D q e) (KIv D q e) Unit) =
        Fintype.card WC + Fintype.card (CW (WIv D q e) (KIv D q e) Unit) := by
      simp only [CW, Fintype.card_sum]; omega
    rw [hcw]
    omega
  · intro d hd φ kk hφ m hmLt hm
    -- Lift `ivOpsL_wimpl` to the controlled encoding via `WImpl.liftPart`
    by_cases hCc : IsEmpty Cc
    · have hzero : EOps.eval (qWord (wordFn (gIvCtrl D q e NC d hd kk m))) circC *
          ivIsomIn D q e NC - ivIsomOut D q e NC d φ = 0 := by
        ext s cc; exact hCc.elim cc
      rw [hzero, norm_zero]; exact hη0.le
    rw [not_isEmpty_iff] at hCc
    obtain ⟨c₀⟩ := hCc
    let z₀ : PRg (Fin D) (ppIv D q e) :=
      gClean (K₁ := (ppIv D q e).K₁) (K₂ := (ppIv D q e).KW) (Q := (ppIv D q e).Qn) 0
    have hWL : WImpl (ivCtrlEnc D q e NC) opsC
        ((ivPrepCirc D q e).lift (Equiv.refl (Cc × PRg (Fin D) (ppIv D q e))))
        (0 + (0 + (0 + (6 * ηr * (ppIv D q e).b + (2 * ηr * (ppIv D q e).bB + (0 + 0)))))) :=
      WImpl.liftPart (Equiv.refl _) ιR z₀ c₀
        (fun y w => rfl)
        (fun y y' h1 w hw => by
          rcases w with wc | wr
          · show NC.E.enc y.1 wc = NC.E.enc y'.1 wc
            dsimp only [Equiv.refl_apply] at h1
            rw [h1]
          · exact absurd ⟨wr, rfl⟩ hw)
        (ivOpsL_wimpl D q e iS iU iP iDec)
    have hComp : Impl ((ivCtrlEnc D q e NC).clean (K := KIv D q e) (A := Unit))
        (EOps.eval (qWord (wordFn (gIvCtrl D q e NC d hd kk m))) circC)
        (((ivPrepCirc D q e).lift (Equiv.refl _)).evalW (ivWordsC D q e d hd kk m))
        ((1 / 2 : ℝ) ^ e / 2) := by
      have h := ecompile_impl hWL (WCirc.isUnitary_lift _ (ivPrepCirc_isUnitary D q e))
        (conv := convIvC (WC := WC) D q e) (convIvC_spec D q e)
        (gIvCtrl D q e NC d hd kk m) (ivWordsC D q e d hd kk m)
        (fun t r => by
          show ivWordsC D q e d hd kk m (decide ((if t then (1 : ZMod 2) else 0) = 1))
            ((ivCtrlEnc D q e NC).dec ((ivCtrlEnc D q e NC).enc r)) = _
          rw [Enc.dec_enc]
          cases t <;> rfl)
      have hb : 0 + (0 + (0 + (6 * ηr * (ppIv D q e).b + (2 * ηr * (ppIv D q e).bB + (0 + 0))))) =
          (1 / 2 : ℝ) ^ e / 2 := by
        dsimp [ppIv]; rw [hηr]
        have h8 : (8 * (e : ℝ) + 44) ≠ 0 := by positivity
        push_cast
        field_simp; ring
      exact h.mono (le_of_eq hb)
    -- Compare via `norm_le_of_orthogonal_cols` on the `Cc` columns!
    set E' := (ivCtrlEnc D q e NC).clean (K := KIv D q e) (A := Unit) with hE'
    set M := EOps.eval (qWord (wordFn (gIvCtrl D q e NC d hd kk m))) circC with hM
    set G := ((ivPrepCirc D q e).lift (Equiv.refl _)).evalW (ivWordsC D q e d hd kk m) with hG
    set J := basisEmb (fun cc : Cc => (cc, z₀)) with hJ
    -- First bound `‖M * ivIsomIn - E'.emb * G * J‖ ≤ (1/2)^e / 2`
    have hIn : ivIsomIn D q e NC = E'.emb * J := by
      rw [ivIsomIn, hE', Enc.emb, hJ, basisEmb_mul_basisEmb]; rfl
    have hJiso : Jᴴ * J = 1 := basisEmb_isometry fun a b h => congrArg Prod.fst h
    have hPart1 : ‖M * ivIsomIn D q e NC - E'.emb * G * J‖ ≤ (1 / 2 : ℝ) ^ e / 2 := by
      rw [hIn, ← Matrix.mul_assoc, ← Matrix.sub_mul]
      exact (norm_mul_le' _ _).trans (by
        have := mul_le_mul hComp (norm_le_one_of_isometry hJiso) (norm_nonneg _) (by positivity)
        simpa using this)
    -- Next bound `‖E'.emb * G * J - ivIsomOut‖ ≤ (1/2)^e / 2` via orthogonal columns
    set W_out : Matrix (Cc × PRg (Fin D) (ppIv D q e)) Cc ℂ :=
      Matrix.of fun p cc =>
        if p.1 = cc then
          ∑ x : Fin D, (Complex.exp (φ cc x * Complex.I) *
            ((Real.sqrt ((d cc x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) *
              (if p.2 = gClean (K₁ := (ppIv D q e).K₁) (K₂ := (ppIv D q e).KW)
                (Q := (ppIv D q e).Qn) x then 1 else 0)
        else 0
    have hOut : ivIsomOut D q e NC d φ = E'.emb * W_out := by
      ext s cc
      simp only [Matrix.mul_apply, hE', Enc.emb, basisEmb, W_out, ivIsomOut, Matrix.of_apply,
        mul_ite, mul_zero, ite_mul, one_mul, zero_mul]
      have hL : ∀ x : Fin D,
          ∑ p : Cc × PRg (Fin D) (ppIv D q e),
            (if s = E'.enc p then (1 : ℂ) else 0) *
              (if p.1 = cc then (Complex.exp (φ cc x * Complex.I) *
                ((Real.sqrt ((d cc x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) *
                (if p.2 = gClean x then 1 else 0) else 0) =
          (Complex.exp (φ cc x * Complex.I) *
            ((Real.sqrt ((d cc x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) *
            (if s = clIvC D q e NC cc x then 1 else 0) := by
        intro x
        rw [Finset.sum_eq_single (cc, gClean x)]
        · by_cases hs : s = clIvC D q e NC cc x
          · simp [clIvC, hE', hs]
          · have hs' : s ≠ E'.enc (cc, gClean x) := by simpa [clIvC, hE'] using hs
            simp [hs, hs']
        · rintro ⟨c1, r1⟩ _ hne
          by_cases hc1 : c1 = cc
          · subst hc1
            have hr1 : r1 ≠ gClean x := fun h => hne (by subst h; rfl)
            simp [hr1]
          · simp [hc1]
        · simp
      trans (∑ x : Fin D, ∑ p : Cc × PRg (Fin D) (ppIv D q e),
        (if s = E'.enc p then (1 : ℂ) else 0) *
          (if p.1 = cc then (Complex.exp (φ cc x * Complex.I) *
            ((Real.sqrt ((d cc x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) *
            (if p.2 = gClean x then 1 else 0) else 0))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [hL x]
        by_cases hs : s = clIvC D q e NC cc x <;> simp [hs]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp1 : p.1 = cc
        · rw [← hE']
          by_cases hs : s = E'.enc p
          · simp only [hp1, hs, ↓reduceIte, one_mul]
            exact Finset.sum_congr rfl fun x _ => by by_cases hx : p.2 = gClean x <;> simp [hx]
          · simp only [hp1, hs, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        · simp [hp1]
    have hGcol : ∀ cc : Cc, ∀ p : Cc × PRg (Fin D) (ppIv D q e),
        (G * J - W_out) p cc = if p.1 = cc then
          (((ivPrepCirc D q e).evalW (ivWords D q e (d cc) (hd cc) (kk cc) (m cc)) * ket z₀ -
            ∑ x, (Complex.exp (φ cc x * Complex.I) *
              ((Real.sqrt ((d cc x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) • ket (gClean x)) :
            Matrix (PRg (Fin D) (ppIv D q e)) Unit ℂ) p.2 ()
          else 0 := by
      intro cc ⟨c1, r1⟩
      have hGeq : G = ctrl fun cc' : Cc =>
          (ivPrepCirc D q e).evalW (ivWords D q e (d cc') (hd cc') (kk cc') (m cc')) := by
        rw [hG, WCirc.evalW_lift]; rfl
      rw [Matrix.sub_apply, hGeq]
      simp only [Matrix.mul_apply, hJ, basisEmb, ctrl_apply, W_out, Matrix.of_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases h1 : c1 = cc
      · subst h1
        simp only [↓reduceIte, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply,
          Matrix.smul_apply, ket, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ]
      · simp [h1]
    have hPart2 : ‖E'.emb * G * J - ivIsomOut D q e NC d φ‖ ≤ (1 / 2 : ℝ) ^ e / 2 := by
      rw [hOut, Matrix.mul_assoc, ← Matrix.mul_sub, Enc.emb,
        norm_isometry_mul (basisEmb_isometry E'.enc_injective)]
      refine norm_le_of_orthogonal_cols (fun j j' hjj' => ?_) (by positivity) (fun cc => ?_)
      · refine Finset.sum_eq_zero fun ⟨c1, r1⟩ _ => ?_
        rw [hGcol j (c1, r1), hGcol j' (c1, r1)]
        by_cases h1 : c1 = j
        · subst h1; simp [hjj']
        · simp [h1]
      · let Dcol : Matrix (PRg (Fin D) (ppIv D q e)) Unit ℂ :=
          (ivPrepCirc D q e).evalW (ivWords D q e (d cc) (hd cc) (kk cc) (m cc)) * ket z₀ -
            ∑ x, (Complex.exp (φ cc x * Complex.I) *
              ((Real.sqrt ((d cc x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) • ket (gClean x)
        have hcolSq : ∑ p : Cc × PRg (Fin D) (ppIv D q e), ‖(G * J - W_out) p cc‖ ^ 2 ≤
            ‖Dcol‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          have hsum : ∀ c1 : Cc, ∑ r1 : PRg (Fin D) (ppIv D q e), ‖(G * J - W_out) (c1, r1) cc‖ ^ 2 =
              if c1 = cc then ∑ r1, ‖Dcol r1 ()‖ ^ 2 else 0 := fun c1 => by
            by_cases h1 : c1 = cc
            · subst h1
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun r1 _ => ?_
              rw [hGcol c1 (c1, r1)]
              simp [Dcol]
            · simp only [h1, ↓reduceIte]
              exact Finset.sum_eq_zero fun r1 _ => by rw [hGcol cc (c1, r1)]; simp [h1]
          simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact sum_col_normSq_le Dcol
        refine hcolSq.trans ?_
        exact pow_le_pow_left₀ (norm_nonneg _)
          (ivPrepCirc_err D q e (d cc) (hd cc) (φ cc) (kk cc) (hφ cc) (m cc) (hmLt cc) (hm cc)) 2
    have hTri := norm_sub_le_norm_sub_add_norm_sub (M * ivIsomIn D q e NC) (E'.emb * G * J)
      (ivIsomOut D q e NC d φ)
    linarith

end Controlled

end IntervalParams

end Elem

end LinearQuerySynthesis
