/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.PrepG2
import LinearQuerySynthesis.Refined.IvBin
import LinearQuerySynthesis.Elem.PrAsm
import LinearQuerySynthesis.Refined.LinAct

/-!
# Wire-oracle preparation in elementary gates: register layout and subtraction

The words `CoefW.cwW` of the wire oracle are the binary record part (`l` and `d` in `q + 1` bits
each, `k` in `β` bits) followed by the gate fields of `CoefR.cwC` (the width in `Kh` bits and the
four signed coefficient fields). With the parameters `ppW` (record part `KR q β`, width field `Kh`,
the coefficient fields as the angle part) the preparation register of the equal-register construction holds these words
on its record wires, `(ppW …).KW = CoefW.KW q Kh r β` by definition, and its width field is the
width field of the wire words (`pHW_eq`). The gates of the preparation that act on the label,
record and padding words, the offset and the flag of that register are therefore those of
`Elem/Pr*.lean`; only the left end is read differently (in binary).

* `ppW`, `ppW_ok`: the parameters and their conditions.
* `subWProg`, **`subWProg_spec`**: the let-program `O ↦ O ∓ l mod 2^q` on two input words, the
  low `q` bits of the left-end field and the offset (`LinX.lean`, `lletsCost ≤ 12(q + 3)` and
  `2 + lletsCost ≤ 12(q + 3) + 2` compiled gates).
* `pSubWC`, **`pSubW_impl`**: the subtraction `subPermg CoefW.lW` in elementary gates, exactly,
  with `O(q)` gates and wires;
  **`xSubW_impl`**: on the register with a flag register, `subPermx CoefW.lW`, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace PrepGW

open Matrix SLC Elem PrepX PrepG

/-! ### The parameters -/

/-- **The preparation parameters of the wire words**: label bits `K₁`, offset bits `q`, record part
`KR q β`, width field `Kh`, the four signed coefficient fields, phase bits `β`. -/
abbrev ppW (K₁ q Kh r β : ℕ) : PPar := ⟨K₁, q, CoefW.KR q β, Kh, CoefR.KF r, β⟩

theorem ppW_KW (K₁ q Kh r β : ℕ) : (ppW K₁ q Kh r β).KW = CoefW.KW q Kh r β := rfl

theorem ppW_ok {K₁ q Kh r β : ℕ} (hKh : q < 2 ^ Kh) : (ppW K₁ q Kh r β).OK where
  hrec := by
    show (2 ^ q + 1) * (2 ^ q + 1) * 2 ^ β ≤ 2 ^ ((q + 1) + ((q + 1) + β))
    have h1 : 2 ^ q + 1 ≤ 2 ^ (q + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := q); omega
    have e : 2 ^ ((q + 1) + ((q + 1) + β)) = 2 ^ (q + 1) * 2 ^ (q + 1) * 2 ^ β := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h1)
  qK := by show q ≤ (q + 1) + ((q + 1) + β); omega
  qKh := hKh

/-- The width field of the register is the width field of the wire word. -/
theorem pHW_eq {Tg : Type*} {K₁ q Kh r β : ℕ} (c : PCt Tg (ppW K₁ q Kh r β)) :
    pHW Tg (ppW K₁ q Kh r β) c = CoefR.hFW (splitR c.2.2.1) := rfl

/-! ### The subtraction program -/

section SubProg

open LX

/-- **The subtraction program** on two input words, the low `q` bits `l` of the left end (word `0`)
and the offset `O` (word `1`): variable `2` is the new offset `O - l + 2^q` (forward) or `O + l`
(inverse), whose low `q` bits are the result. -/
def subWProg (q : ℕ) (fwd : Bool) : List LE :=
  [.e (if fwd then .add (.sub (.var 1) (.var 0)) (.cst (2 ^ q)) else .add (.var 1) (.var 0))]

/-- The outputs: the left-end bits unchanged (the bits of word `0`), then the bits of the new
offset. -/
def subWO (q : ℕ) (j : Fin (2 * q)) : ℕ × ℕ :=
  if (j : ℕ) < q then (0, (j : ℕ)) else (2, (j : ℕ) - q)

theorem subWProg_ok (q : ℕ) (fwd : Bool) : LLetsOK (subWProg q fwd) 2 := by
  refine lletsOK_cons ?_ (lletsOK_nil _)
  cases fwd <;> simp only [LE.VarsLt, WExp.VarsLt, and_true, Bool.false_eq_true, ite_false,
    ite_true] <;> omega

theorem lletsCost_subWProg (q W : ℕ) (fwd : Bool) : lletsCost W (subWProg q fwd) ≤ 12 * W := by
  cases fwd <;> simp only [lletsCost, subWProg, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, LE.cost, wcostE, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem inRange_subW (q : ℕ) {x : ℤ} :
    InRange (q + 3) x ↔ -(4 * 2 ^ q) ≤ x ∧ x < 4 * 2 ^ q := by
  have : (2 : ℤ) ^ (q + 3 - 1) = 4 * 2 ^ q := by
    rw [show q + 3 - 1 = q + 2 by omega, pow_add]; ring
  rw [InRange, this]

/-- **The subtraction program is in range and computes the new offset.** -/
theorem subWProg_spec {q : ℕ} (fwd : Bool) {v : ℕ → ℤ} {l O : ℕ} (hl : l < 2 ^ q)
    (hO : O < 2 ^ q) (h0 : v 0 = l) (h1 : v 1 = O) :
    LLetsIn (q + 3) (subWProg q fwd) v 2 ∧
      lletsEval (subWProg q fwd) v 2 2 =
        if fwd then (O : ℤ) - l + 2 ^ q else (O : ℤ) + l := by
  have hlz : (l : ℤ) < 2 ^ q := by exact_mod_cast hl
  have hOz : (O : ℤ) < 2 ^ q := by exact_mod_cast hO
  have hl0 : (0 : ℤ) ≤ l := by positivity
  have hO0 : (0 : ℤ) ≤ O := by positivity
  refine ⟨⟨?_, trivial⟩, ?_⟩
  · cases fwd <;> simp only [LE.AllIn, WExp.AllIn, WExp.eval, inRange_subW, h0, h1,
      Bool.false_eq_true, ite_false, ite_true] <;> refine ⟨?_, ?_, ?_⟩ <;> try (refine ⟨?_, ?_⟩)
    all_goals omega
  · show lletsEval [] (Function.update v 2 _) 3 2 = _
    simp only [lletsEval, Function.update_self]
    cases fwd <;> simp [LE.eval, WExp.eval, h0, h1]

end SubProg

/-! ### The subtraction gate -/

section SubGate

open LX

variable (K₁ q Kh r β : ℕ)

/-- The word width of the subtraction program. -/
abbrev sWd (q : ℕ) : ℕ := q + 3

/-- The number of work wires of the subtraction. -/
def sG (q : ℕ) : ℕ := 2 + 12 * sWd q

theorem sG_pos (q : ℕ) : 0 < sG q := by unfold sG; omega

/-- The ancillas of the subtraction: copy, padding and work wires. -/
abbrev PSubWA (q : ℕ) := Fin (2 * q) ⊕ ((Fin 2 × Fin (sWd q - q)) ⊕ Fin (sG q))

variable (WT : Type*) [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P]

/-- The bits read and written: the low `q` bits of the left-end field, then the offset. -/
def sInF (j : Fin (2 * q)) : PW WT (ppW K₁ q Kh r β) ⊕ P :=
  if h : (j : ℕ) < q then
    Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨j, by
      show (j : ℕ) < (q + 1) + ((q + 1) + β) + (Kh + CoefR.KF r); omega⟩))))
  else Sum.inl (Sum.inr (Sum.inl (⟨j - q, by omega⟩ : Fin q)))

theorem sInF_inj : Function.Injective (sInF K₁ q Kh r β WT (P := P)) := by
  intro j j' h
  have := j.2
  have := j'.2
  unfold sInF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- The bits read and written: data bit `j + q i` is bit `j` of input word `i`. -/
def sIn : Fin (2 * q) ↪ PW WT (ppW K₁ q Kh r β) ⊕ P := ⟨sInF K₁ q Kh r β WT, sInF_inj K₁ q Kh r β WT⟩

variable (pa : PSubWA q ↪ P)

/-- **The subtraction circuit**: the permutation circuit of the two programs on two words. -/
noncomputable def pSubWRC : RCirc (PW WT (ppW K₁ q Kh r β) ⊕ P) :=
  lwordPermRC (sWd q) q (sIn K₁ q Kh r β WT)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, sG_pos q⟩))))
    (subWProg q true) (subWProg q false) (subWO q) (subWO q)

/-- The subtraction in elementary gates. -/
noncomputable def pSubWC : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ P) :=
  RCirc.lower (pSubWRC K₁ q Kh r β WT pa)

variable {K₁ q Kh r β WT}

theorem sIn_lo {j : Fin (2 * q)} (h : (j : ℕ) < q) :
    sIn K₁ q Kh r β WT (P := P) j = Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨j, by
      show (j : ℕ) < (q + 1) + ((q + 1) + β) + (Kh + CoefR.KF r); omega⟩)))) := by
  show sInF K₁ q Kh r β WT j = _
  rw [sInF, dite_eq_left h]

theorem sIn_hi {j : Fin (2 * q)} (h : ¬ (j : ℕ) < q) :
    sIn K₁ q Kh r β WT (P := P) j = Sum.inl (Sum.inr (Sum.inl (⟨j - q, by omega⟩ : Fin q))) := by
  show sInF K₁ q Kh r β WT j = _
  rw [sInF, dite_eq_right h]

variable {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {NT : NumEnc Tg WT}

/-- The low `q` bits of the left-end field. -/
def lLow (w : Fin (CoefW.KW q Kh r β) → ZMod 2) : ℕ :=
  bitsNat fun j : Fin q => w ⟨j, by
    show (j : ℕ) < (q + 1) + ((q + 1) + β) + (Kh + CoefR.KF r); omega⟩

theorem lLow_lt (w : Fin (CoefW.KW q Kh r β) → ZMod 2) : lLow w < 2 ^ q := bitsNat_lt _

/-- The left end modulo `2^q` is its low `q` bits. -/
theorem lW_mod (w : Fin (CoefW.KW q Kh r β) → ZMod 2) : CoefW.lW w % 2 ^ q = lLow w := by
  unfold CoefW.lW lLow
  rw [bitsNat_eq_sum, bitsNat_eq_sum, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have h1 : ∑ i : Fin q, (splitL (splitL w) (Fin.castSucc i)).val * 2 ^ (i : ℕ) =
      ∑ i : Fin q, (w ⟨i, by
        show (i : ℕ) < (q + 1) + ((q + 1) + β) + (Kh + CoefR.KF r); omega⟩).val * 2 ^ (i : ℕ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  rw [h1]
  have hlt : ∑ i : Fin q, (w ⟨i, by
        show (i : ℕ) < (q + 1) + ((q + 1) + β) + (Kh + CoefR.KF r); omega⟩).val * 2 ^ (i : ℕ) <
      2 ^ q := by
    have := bitsNat_lt (fun j : Fin q => w ⟨j, by
      show (j : ℕ) < (q + 1) + ((q + 1) + β) + (Kh + CoefR.KF r); omega⟩)
    rwa [bitsNat_eq_sum] at this
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

omit [Fintype Tg] [DecidableEq Tg] in
/-- **The two input words of the subtraction**: the low bits of the left end and the offset. -/
theorem sW_words (y : PRg Tg (ppW K₁ q Kh r β)) :
    wordsZ (fun i => (pEnc NT (ppW K₁ q Kh r β) P).enc y (sIn K₁ q Kh r β WT i)) 0 =
        lLow y.1.2.2.1 ∧
      wordsZ (fun i => (pEnc NT (ppW K₁ q Kh r β) P).enc y (sIn K₁ q Kh r β WT i)) 1 =
        y.2.1.val := by
  constructor
  · rw [wordsZ, dite_eq_left (show 0 < 2 by norm_num)]
    unfold lLow
    congr 2
    funext j
    rw [sIn_lo (show ((⟨(j : ℕ) + q * 0, _⟩ : Fin (2 * q)) : ℕ) < q by simp), pg_rec]
    congr 1
  · rw [wordsZ, dite_eq_left (show 1 < 2 by norm_num)]
    have e : (fun j : Fin q => (pEnc NT (ppW K₁ q Kh r β) P).enc y
        (sIn K₁ q Kh r β WT ⟨(j : ℕ) + q * 1, flat_lt (show 1 < 2 by norm_num) j.2⟩)) =
        natBits q y.2.1.val := by
      funext j
      rw [sIn_hi (show ¬ ((⟨(j : ℕ) + q * 1, _⟩ : Fin (2 * q)) : ℕ) < q by simp)]
      show natBits q y.2.1.val _ = _
      congr 1; ext; simp
    rw [e, bitsNat_natBits y.2.1.2]

/-- **The subtraction program computes the bits of the updated register**: of `y'` with the record
of `y` and the offset `O ∓ l mod 2^q`. -/
theorem sWBits (fwd : Bool) (y y' : PRg Tg (ppW K₁ q Kh r β)) (h1 : y'.1 = y.1)
    (hoff : (y'.2.1 : ℕ) = (if fwd then y.2.1.val + 2 ^ q - lLow y.1.2.2.1
      else y.2.1.val + lLow y.1.2.2.1) % 2 ^ q) :
    LProgBits (sWd q) (subWProg q fwd) (subWO q)
      (fun i => (pEnc NT (ppW K₁ q Kh r β) P).enc y (sIn K₁ q Kh r β WT i))
      (fun i => (pEnc NT (ppW K₁ q Kh r β) P).enc y' (sIn K₁ q Kh r β WT i)) := by
  set b := fun i => (pEnc NT (ppW K₁ q Kh r β) P).enc y (sIn K₁ q Kh r β WT i) with hb
  obtain ⟨w0, w1⟩ := sW_words (NT := NT) (P := P) (WT := WT) y
  have hll := lLow_lt y.1.2.2.1
  have hO : y.2.1.val < 2 ^ q := y.2.1.2
  obtain ⟨hLets, h5⟩ := subWProg_spec fwd hll hO w0 w1
  refine ⟨hLets, fun j => ?_⟩
  have hj := j.2
  by_cases h : (j : ℕ) < q
  · have hO' : subWO q j = (0, (j : ℕ)) := by rw [subWO, ite_eq_left h]
    rw [hO']
    have hv := lletsEval_lt (subWProg q fwd) (wordsZ b) 2 (show 0 < 2 by norm_num)
    rw [hv, w0]
    refine ⟨by simp [subWProg], by unfold sWd; omega, by positivity, ?_⟩
    rw [Int.toNat_natCast]
    show _ = ((pEnc NT (ppW K₁ q Kh r β) P).enc y' (sIn K₁ q Kh r β WT j)).val
    rw [sIn_lo h, pg_rec, h1]
    unfold lLow
    have e := natBits_apply q (bitsNat fun j : Fin q => y.1.2.2.1 ⟨j, by
      show (j : ℕ) < (q + 1) + ((q + 1) + β) + (Kh + CoefR.KF r); omega⟩) ⟨j, h⟩
    rw [natBits_bitsNat, Nat.mod_eq_of_lt (bitsNat_lt _)] at e
    exact e.symm
  · have hO' : subWO q j = (2, (j : ℕ) - q) := by rw [subWO, ite_eq_right h]
    rw [hO', h5]
    have hval : (if fwd then (y.2.1.val : ℤ) - (lLow y.1.2.2.1 : ℤ) + 2 ^ q
        else (y.2.1.val : ℤ) + (lLow y.1.2.2.1 : ℤ)) =
        ((if fwd then y.2.1.val + 2 ^ q - lLow y.1.2.2.1
          else y.2.1.val + lLow y.1.2.2.1 : ℕ) : ℤ) := by
      cases fwd
      · simp
      · simp only [ite_true]
        rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hval]
    refine ⟨by simp [subWProg], by unfold sWd; omega, by positivity, ?_⟩
    rw [Int.toNat_natCast]
    show _ = ((pEnc NT (ppW K₁ q Kh r β) P).enc y' (sIn K₁ q Kh r β WT j)).val
    rw [sIn_hi h]
    show _ = (natBits q y'.2.1.val ⟨(j : ℕ) - q, by omega⟩).val
    rw [natBits_apply, Nat.mod_eq_of_lt y'.2.1.2, hoff,
      bit_mod_pow _ (show (j : ℕ) - q < q by omega)]

omit [Fintype Tg] [DecidableEq Tg] in
theorem subPermgW_off (y : PRg Tg (ppW K₁ q Kh r β)) :
    ((subPermg (Tg := Tg) (K₁ := K₁) (K₂ := CoefW.KW q Kh r β) (Q := (ppW K₁ q Kh r β).Qn)
      CoefW.lW y).2.1 : ℕ) = (y.2.1.val + 2 ^ q - lLow y.1.2.2.1) % 2 ^ q := by
  show ((y.2.1 - Fin.ofNat (ppW K₁ q Kh r β).Qn (CoefW.lW y.1.2.2.1) :
    Fin (ppW K₁ q Kh r β).Qn) : ℕ) = _
  have hL := lLow_lt y.1.2.2.1
  have hQ : (ppW K₁ q Kh r β).Qn = 2 ^ q := rfl
  rw [Fin.sub_def]
  simp only [Fin.val_ofNat, hQ]
  rw [lW_mod]
  congr 1; omega

theorem sG_bound (fwd : Bool) : 2 + lletsCost (sWd q) (subWProg q fwd) ≤ sG q := by
  have := lletsCost_subWProg q (sWd q) fwd
  unfold sG; omega

/-- **The subtraction of the left end of the wire word, exactly.** -/
theorem pSubW_impl : Impl (pEnc NT (ppW K₁ q Kh r β) P) (ECirc.eval (pSubWC K₁ q Kh r β WT pa))
    (permMat (subPermg (Tg := Tg) (K₁ := K₁) (K₂ := CoefW.KW q Kh r β)
      (Q := (ppW K₁ q Kh r β).Qn) CoefW.lW)) 0 := by
  have hl : ∀ j, ∃ g, sIn K₁ q Kh r β WT (P := P) j = Sum.inl g := fun j => by
    by_cases h1 : (j : ℕ) < q
    · exact ⟨_, sIn_lo h1⟩
    · exact ⟨_, sIn_hi h1⟩
  have hinj : Function.Injective (Sum.elim (sIn K₁ q Kh r β WT (P := P))
      (Sum.elim (⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩ :
        Fin (2 * q) ↪ PW WT (ppW K₁ q Kh r β) ⊕ P)
        (Sum.elim (fun p => (Sum.inr (pa (Sum.inr (Sum.inl p))) : PW WT (ppW K₁ q Kh r β) ⊕ P))
          (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(sIn K₁ q Kh r β WT).injective h]
    all_goals first
      | (obtain ⟨g, hg⟩ := hl i; rw [hg] at h; exact absurd h (by simp))
      | (obtain ⟨g, hg⟩ := hl i'; rw [hg] at h; exact absurd h (by simp))
      | (have := pa.injective (Sum.inr_injective h); simp at this; try rw [this])
  unfold pSubWC pSubWRC
  refine Impl.of_lwordPerm (by unfold sWd; omega) hinj (subWProg_ok _ _) (subWProg_ok _ _)
    (sG_bound true) (sG_bound false) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun y w hw => ?_) (fun y => sWBits true y _ rfl (subPermgW_off y)) (fun y => ?_)
  · rcases w with (((j | j | j | j) | (j | j)) | p)
    · rfl
    · rfl
    · rfl
    · rfl
    · refine absurd ?_ (hw ⟨j + q, by have hj : (j : ℕ) < q := j.2; omega⟩)
      rw [sIn_hi (by simp)]
      congr 3; ext; simp
    · rfl
    · rfl
  · refine sWBits false _ y rfl ?_
    have h2 : (subPermg (Tg := Tg) (K₁ := K₁) (K₂ := CoefW.KW q Kh r β)
      (Q := (ppW K₁ q Kh r β).Qn) CoefW.lW y).1 = y.1 := rfl
    simp only [ite_false, Bool.false_eq_true]
    rw [h2]
    show y.2.1.val = ((y.2.1 - Fin.ofNat (ppW K₁ q Kh r β).Qn (CoefW.lW y.1.2.2.1) :
      Fin (ppW K₁ q Kh r β).Qn).val + lLow y.1.2.2.1) % 2 ^ q
    have h3 := congrArg Fin.val (sub_add_cancel y.2.1
      (Fin.ofNat (ppW K₁ q Kh r β).Qn (CoefW.lW y.1.2.2.1)))
    rw [Fin.val_add, Fin.val_ofNat, lW_mod] at h3
    exact h3.symm

end SubGate

/-! ### The subtraction with a flag register -/

section XSub

variable {K₁ q Kh r β : ℕ} {Tg WT : Type*} [Fintype Tg] [DecidableEq Tg] [Fintype WT]
  [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P] {NT : NumEnc Tg WT}

theorem subPermxW_eq :
    permMat (subPermx (Tg := Tg) (K₁ := K₁) (K₂ := CoefW.KW q Kh r β) (Q := 2 ^ q)
      (F := IvC.FW r) CoefW.lW) =
      (permMat (subPermg (Tg := Tg) (K₁ := K₁) (K₂ := CoefW.KW q Kh r β) (Q := 2 ^ q)
        CoefW.lW) ⊗ₖ (1 : Matrix (WS r) (WS r) ℂ)).submatrix xgE xgE := by
  rw [permMat_kron_submatrix]
  congr 1

/-- **The subtraction of the left end of the wire word**, on the register with a flag register,
exactly. -/
theorem xSubW_impl (pa : PSubWA q ↪ P) :
    Impl (xEnc NT (ppW K₁ q Kh r β) P r)
      ((pSubWC K₁ q Kh r β WT pa).map (Sum.inl : PW WT (ppW K₁ q Kh r β) ⊕ P → XW WT (ppW K₁ q Kh r β) P r)).eval
      (permMat (subPermx (Tg := Tg) (K₁ := K₁) (K₂ := CoefW.KW q Kh r β) (Q := 2 ^ q)
        (F := IvC.FW r) CoefW.lW)) 0 := by
  rw [subPermxW_eq]
  exact impl_lift _ (pSubW_impl pa)

end XSub

end PrepGW

end Refined

end LinearQuerySynthesis
