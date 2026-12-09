/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.CostPr
import LinearQuerySynthesis.Refined.LinAct

/-!
# The binary exchange with a linear number of gates

The exchange `(a, c) ↦ (c, a)` when `c < D` of two `K`-bit numbers, as a let-program on two words
of `K` data bits and width `K + 2`: `t = [c < D]`, then `t ? c : a` and `t ? a : c`. It uses
`20 (K + 2)` gates per program.

* `ldecProg`, **`ldecProg_spec`**;
* `lbinSwapC`, **`Impl.of_lbinSwap`**: the analogue of `Elem.Impl.of_binSwap`;
* `lpDecC`, **`lpDecR_impl`**: the analogue of `Elem.pDecR_impl`, the label exchange of a
  preparation with a binary target;
* `length_lbinSwapC_le`, `length_lpDecC_le`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Refined

namespace LX

open Matrix SLC Elem

/-! ### The program -/

/-- **The binary exchange program** on the words `a` (variable `0`) and `c` (variable `1`). -/
def ldecProg (K D : ℕ) : List LE :=
  [.e (.sub (.cst 0) (.sar (.sub (.var 1) (.cst D)) K)), .sel 2 1 0, .sel 2 0 1]

/-- The outputs: the bits of the new `a`, then of the new `c`. -/
def ldecO (K : ℕ) (q : Fin (2 * K)) : ℕ × ℕ :=
  if (q : ℕ) < K then (3, (q : ℕ)) else (4, (q : ℕ) - K)

theorem ldecProg_ok (K D : ℕ) : LLetsOK (ldecProg K D) 2 := by
  refine lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_nil _)))
  all_goals simp only [LE.VarsLt, WExp.VarsLt, true_and, and_true]
  all_goals omega

theorem lletsCost_ldecProg (K D W : ℕ) : lletsCost W (ldecProg K D) = 20 * W := by
  simp only [lletsCost, ldecProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    LE.cost, wcostE]
  ring

/-- **The binary exchange program is in range and computes the exchanged numbers.** -/
theorem ldecProg_spec {K D : ℕ} (hD : D ≤ 2 ^ K) (b : Fin (2 * K) → ZMod 2) :
    LLetsIn (K + 2) (ldecProg K D) (wordsZ b) 2 ∧
      lletsEval (ldecProg K D) (wordsZ b) 2 3 =
        (if wordsZ b 1 < D then wordsZ b 1 else wordsZ b 0) ∧
      lletsEval (ldecProg K D) (wordsZ b) 2 4 =
        (if wordsZ b 1 < D then wordsZ b 0 else wordsZ b 1) := by
  obtain ⟨F, hF⟩ : ∃ F, lletsEval (ldecProg K D) (wordsZ b) 2 = F := ⟨_, rfl⟩
  have ha0 := wordsZ_nonneg b 0
  have ha1 := wordsZ_lt b 0
  have hc0 := wordsZ_nonneg b 1
  have hc1 := wordsZ_lt b 1
  obtain ⟨a, ha⟩ : ∃ a, wordsZ b 0 = a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, wordsZ b 1 = c := ⟨_, rfl⟩
  rw [ha] at ha0 ha1 ⊢
  rw [hc] at hc0 hc1 ⊢
  have hp : (0 : ℤ) < 2 ^ K := by positivity
  have hDz : (D : ℤ) ≤ 2 ^ K := by exact_mod_cast hD
  have hok := ldecProg_ok K D
  have hfix : ∀ j (hj : j < 3), F (2 + j) = ((ldecProg K D)[j]'(by simp [ldecProg]; omega)).eval F :=
    fun j hj => by rw [← hF]; exact lletsEval_fix _ _ _ hok j _
  have f0 : F 0 = a := by rw [← hF, lletsEval_lt _ _ _ (by norm_num), ha]
  have f1 : F 1 = c := by rw [← hF, lletsEval_lt _ _ _ (by norm_num), hc]
  have hs : (c - D) / 2 ^ K = if c < D then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have f2 : F 2 = if c < D then 1 else 0 := by
    rw [hfix 0 (by omega)]
    show 0 - (F 1 - D) / 2 ^ K = _
    rw [f1, hs]
    split_ifs <;> simp
  have hodd : (F 2 % 2 = 1) ↔ c < D := by
    rw [f2]; split_ifs with h <;> simp [h]
  have f3 : F 3 = if c < D then c else a := by
    rw [hfix 1 (by omega)]
    show (if F 2 % 2 = 1 then F 1 else F 0) = _
    rw [f0, f1]
    by_cases h : c < D
    · rw [ite_eq_left (hodd.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hodd.1 h')), ite_eq_right h]
  have f4 : F 4 = if c < D then a else c := by
    rw [hfix 2 (by omega)]
    show (if F 2 % 2 = 1 then F 0 else F 1) = _
    rw [f0, f1]
    by_cases h : c < D
    · rw [ite_eq_left (hodd.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hodd.1 h')), ite_eq_right h]
  have hin : ∀ x : ℤ, InRange (K + 2) x ↔ -(2 * 2 ^ K) ≤ x ∧ x < 2 * 2 ^ K := fun x => by
    have : (2 : ℤ) ^ (K + 2 - 1) = 2 * 2 ^ K := by
      rw [show K + 2 - 1 = K + 1 by omega, pow_succ]; ring
    rw [InRange, this]
  refine ⟨?_, by rw [hF]; exact f3, by rw [hF]; exact f4⟩
  refine LLetsIn_of_fix _ _ _ _ hok fun j hj => ?_
  rw [hF]
  have hj3 : j < 3 := by simpa [ldecProg] using hj
  interval_cases j
  · simp only [ldecProg, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, WExp.eval, hin, f1, hs]
    split_ifs <;> omega
  · simp only [ldecProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, hin, f0, f1]
    split_ifs <;> omega
  · simp only [ldecProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, hin, f0, f1]
    split_ifs <;> omega

/-! ### Two blocks of wires as two words -/

section App

variable {W : Type*} [DecidableEq W] [Fintype W]

omit [DecidableEq W] [Fintype W] in
/-- **Two disjoint blocks of `K` wires as two words.** -/
def lappEmb {K : ℕ} (ιa ιc : Fin K ↪ W) (hac : ∀ i j, ιa i ≠ ιc j) : Fin (2 * K) ↪ W :=
  ⟨fun d => appF ιa ιc ⟨d, by have := d.2; omega⟩, fun x y h => by
    have := (appEmb ιa ιc hac).injective h
    ext; simpa using congrArg Fin.val this⟩

omit [DecidableEq W] [Fintype W] in
theorem lappEmb_lo {K : ℕ} (ιa ιc : Fin K ↪ W) (hac : ∀ i j, ιa i ≠ ιc j) {q : Fin (2 * K)}
    (h : (q : ℕ) < K) : lappEmb ιa ιc hac q = ιa ⟨q, h⟩ :=
  appF_lo ιa ιc (q := ⟨q, _⟩) h

omit [DecidableEq W] [Fintype W] in
theorem lappEmb_hi {K : ℕ} (ιa ιc : Fin K ↪ W) (hac : ∀ i j, ιa i ≠ ιc j) {q : Fin (2 * K)}
    (h : ¬ (q : ℕ) < K) : lappEmb ιa ιc hac q = ιc ⟨q - K, by have := q.2; omega⟩ :=
  appF_hi ιa ιc (q := ⟨q, _⟩) h

omit [DecidableEq W] [Fintype W] in
theorem wordsZ_lapp {K : ℕ} (ιa ιc : Fin K ↪ W) (hac : ∀ i j, ιa i ≠ ιc j) (x : W → ZMod 2) :
    wordsZ (fun i => x (lappEmb ιa ιc hac i)) 0 = (bitsNat fun j => x (ιa j) : ℤ) ∧
      wordsZ (fun i => x (lappEmb ιa ιc hac i)) 1 = (bitsNat fun j => x (ιc j) : ℤ) := by
  constructor
  · rw [wordsZ, dite_eq_left (by norm_num)]
    congr 2
    funext j
    rw [lappEmb_lo ιa ιc hac (by simp)]
    congr 2
  · rw [wordsZ, dite_eq_left (by norm_num)]
    congr 2
    funext j
    rw [lappEmb_hi ιa ιc hac (by simp)]
    congr 2
    ext
    simp

end App

/-! ### The binary exchange circuit -/

section BinSwap

variable {W : Type*} [DecidableEq W] [Fintype W]

variable (K : ℕ)

/-- The number of work wires of the linear binary exchange. -/
def lbsG : ℕ := 2 + 20 * (K + 2)

theorem lbsG_pos : 0 < lbsG K := by unfold lbsG; omega

/-- The ancillas of the linear binary exchange: copies, padding, work. -/
abbrev LBsA := Fin (2 * K) ⊕ ((Fin 2 × Fin (K + 2 - K)) ⊕ Fin (lbsG K))

variable {K} (D : ℕ) (ιa ιc : Fin K ↪ W) (hac : ∀ i j, ιa i ≠ ιc j) (pa : LBsA K ↪ W)

/-- **The linear binary exchange circuit.** -/
def lbinSwapC : ECirc W :=
  RCirc.lower (lwordPermRC (K + 2) K (lappEmb ιa ιc hac)
    ⟨fun j => pa (Sum.inl j), fun a b h => by simpa using h⟩
    (fun p => pa (Sum.inr (Sum.inl p))) (fun g => pa (Sum.inr (Sum.inr g)))
    (pa (Sum.inr (Sum.inr ⟨0, lbsG_pos K⟩))) (ldecProg K D) (ldecProg K D) (ldecO K) (ldecO K))

/-- The gates of the linear binary exchange. -/
abbrev lbsB (K : ℕ) : ℕ := 19 * (8 * lbsG K + 5 * (2 * K))

theorem length_lbinSwapC_le : (lbinSwapC D ιa ιc hac pa).length ≤ lbsB K :=
  length_lowerLPerm_le _ _ _ _ _ _ _ _ _ _ _ (by rw [lletsCost_ldecProg]; unfold lbsG; omega)
    (by rw [lletsCost_ldecProg]; unfold lbsG; omega)

variable {D ιa ιc hac pa}

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Enc Y W}

variable {τ : Equiv.Perm Y} (hD : D ≤ 2 ^ K) {fa fc : Y → ℕ} (hfa : ∀ y, fa y < 2 ^ K)
  (hfc : ∀ y, fc y < 2 ^ K)
  (ha : ∀ y j, E.enc y (ιa j) = natBits K (fa y) j)
  (hc : ∀ y j, E.enc y (ιc j) = natBits K (fc y) j)
  (hτa : ∀ y, fa (τ y) = if fc y < D then fc y else fa y)
  (hτc : ∀ y, fc (τ y) = if fc y < D then fa y else fc y)

include hD hfa hfc ha hc hτa hτc in
omit [Fintype W] [Fintype Y] [DecidableEq Y] [DecidableEq W] in
/-- **The linear exchange program computes the bits of the exchanged register.** -/
theorem lbinSwapBits (y : Y) :
    LProgBits (K + 2) (ldecProg K D) (ldecO K) (fun i => E.enc y (lappEmb ιa ιc hac i))
      (fun i => E.enc (τ y) (lappEmb ιa ιc hac i)) := by
  obtain ⟨w0, w1⟩ := wordsZ_lapp ιa ιc hac (E.enc y)
  have e0 : (bitsNat fun j => E.enc y (ιa j)) = fa y := by
    rw [show (fun j => E.enc y (ιa j)) = natBits K (fa y) from funext (ha y),
      bitsNat_natBits (hfa y)]
  have e1 : (bitsNat fun j => E.enc y (ιc j)) = fc y := by
    rw [show (fun j => E.enc y (ιc j)) = natBits K (fc y) from funext (hc y),
      bitsNat_natBits (hfc y)]
  rw [e0] at w0
  rw [e1] at w1
  obtain ⟨hLets, h3, h4⟩ := ldecProg_spec (D := D) hD (fun i => E.enc y (lappEmb ιa ιc hac i))
  rw [w0, w1] at h3 h4
  have hlen : (ldecProg K D).length = 3 := rfl
  refine ⟨hLets, fun q => ?_⟩
  have hq := q.2
  have hcD : ((fc y : ℤ) < D) ↔ fc y < D := by exact_mod_cast Iff.rfl
  by_cases h1 : (q : ℕ) < K
  · have hO : ldecO K q = (3, (q : ℕ)) := by rw [ldecO, ite_eq_left h1]
    rw [hO]
    dsimp only
    rw [h3]
    have hv : (if (fc y : ℤ) < D then (fc y : ℤ) else (fa y : ℤ)) =
        ((if fc y < D then fc y else fa y : ℕ) : ℤ) := by
      split_ifs <;> simp_all
    rw [hv]
    refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
    rw [Int.toNat_natCast, lappEmb_lo ιa ιc hac h1, ha, hτa, natBits_apply]
    have hlt : (if fc y < D then fc y else fa y) < 2 ^ K := by
      split_ifs; exacts [hfc y, hfa y]
    rw [Nat.mod_eq_of_lt hlt]
  · have hO : ldecO K q = (4, (q : ℕ) - K) := by rw [ldecO, ite_eq_right h1]
    rw [hO]
    dsimp only
    rw [h4]
    have hv : (if (fc y : ℤ) < D then (fa y : ℤ) else (fc y : ℤ)) =
        ((if fc y < D then fa y else fc y : ℕ) : ℤ) := by
      split_ifs <;> simp_all
    rw [hv]
    refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
    rw [Int.toNat_natCast, lappEmb_hi ιa ιc hac h1, hc, hτc, natBits_apply]
    have hlt : (if fc y < D then fa y else fc y) < 2 ^ K := by
      split_ifs; exacts [hfa y, hfc y]
    rw [Nat.mod_eq_of_lt hlt]

include hD hfa hfc ha hc hτa hτc in
/-- **A linear binary exchange of two blocks of wires**: a permutation of an encoded register that
exchanges the binary numbers `a` and `c` on the blocks `ιa`, `ιc` when `c < D`, and changes
nothing else, is implemented exactly by the linear exchange circuit, for clean ancillas `pa` off
the blocks. -/
theorem Impl.of_lbinSwap (hpa : ∀ a i, pa a ≠ ιa i ∧ pa a ≠ ιc i)
    (h0 : ∀ y a, E.enc y (pa a) = 0)
    (hrest : ∀ y w, (∀ j, ιa j ≠ w) → (∀ j, ιc j ≠ w) → E.enc (τ y) w = E.enc y w)
    (hinv : ∀ y, τ (τ y) = y) :
    Impl E (ECirc.eval (lbinSwapC D ιa ιc hac pa)) (permMat τ) 0 := by
  have hpi : ∀ a q, pa a ≠ lappEmb ιa ιc hac q := fun a q => by
    by_cases h : (q : ℕ) < K
    · rw [lappEmb_lo _ _ _ h]; exact (hpa a _).1
    · rw [lappEmb_hi _ _ _ h]; exact (hpa a _).2
  have hinj : Function.Injective (Sum.elim (lappEmb ιa ιc hac)
      (Sum.elim (⟨fun j => pa (Sum.inl j), fun a b h => by simpa using h⟩ : Fin (2 * K) ↪ W)
        (Sum.elim (fun p => pa (Sum.inr (Sum.inl p))) (fun g => pa (Sum.inr (Sum.inr g)))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(lappEmb ιa ιc hac).injective h]
    all_goals first
      | exact absurd h.symm (hpi _ _)
      | exact absurd h (hpi _ _)
      | (have := pa.injective h; simp at this; try rw [this])
  have hG : 2 + lletsCost (K + 2) (ldecProg K D) ≤ lbsG K := by
    rw [lletsCost_ldecProg]; unfold lbsG; omega
  unfold lbinSwapC
  refine Impl.of_lwordPerm (by omega) hinj (ldecProg_ok _ _) (ldecProg_ok _ _) hG hG
    (fun y _ => h0 y _) (fun y _ => h0 y _) (fun y _ => h0 y _) (fun y w hw => ?_)
    (fun y => lbinSwapBits hD hfa hfc ha hc hτa hτc y) (fun y => ?_)
  · refine hrest y w (fun j e => ?_) (fun j e => ?_)
    · refine hw ⟨j, by omega⟩ ?_
      rw [lappEmb_lo _ _ _ (show ((⟨j, _⟩ : Fin (2 * K)) : ℕ) < K from j.2)]; exact e
    · refine hw ⟨K + j, by omega⟩ ?_
      rw [lappEmb_hi _ _ _ (show ¬ ((⟨K + j, _⟩ : Fin (2 * K)) : ℕ) < K by simp)]
      convert e using 2; ext; simp
  · have := lbinSwapBits (hac := hac) hD hfa hfc ha hc hτa hτc (τ y)
    rwa [hinv y] at this

end BinSwap

/-! ### The label exchange of a preparation with a binary target -/

section DecR

variable (pp : PPar)

/-- The number of work wires of the linear label exchange. -/
def lpDecG : ℕ := 2 + 20 * (pp.K₁ + 2)

theorem lpDecG_pos : 0 < lpDecG pp := by unfold lpDecG; omega

/-- The ancillas of the linear label exchange: copies, padding, work. -/
abbrev LPDecA := Fin (2 * pp.K₁) ⊕ ((Fin 2 × Fin (pp.K₁ + 2 - pp.K₁)) ⊕ Fin (lpDecG pp))

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The target, then the label word, as two words. -/
def lpDecIn : Fin (2 * pp.K₁) ↪ PW (Fin pp.K₁) pp ⊕ P :=
  ⟨fun d => pDecIn pp ⟨d, by have := d.2; omega⟩, fun a b h => by
    have := (pDecIn pp).injective h
    ext; simpa using congrArg Fin.val this⟩

variable (D : ℕ) (pa : LPDecA pp ↪ P)

/-- **The linear label-exchange circuit** for `D` labels. -/
def lpDecRC : RCirc (PW (Fin pp.K₁) pp ⊕ P) :=
  lwordPermRC (pp.K₁ + 2) pp.K₁ (lpDecIn pp)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, lpDecG_pos pp⟩)))) (ldecProg pp.K₁ D) (ldecProg pp.K₁ D)
    (ldecO pp.K₁) (ldecO pp.K₁)

/-- The linear label exchange in elementary gates. -/
def lpDecC : ECirc (PW (Fin pp.K₁) pp ⊕ P) := RCirc.lower (lpDecRC pp D pa)

/-- The gates of the linear label exchange. -/
abbrev ldecB : ℕ := 19 * (8 * lpDecG pp + 5 * (2 * pp.K₁))

theorem length_lpDecC_le : (lpDecC pp D pa).length ≤ ldecB pp :=
  length_lowerLPerm_le _ _ _ _ _ _ _ _ _ _ _ (by rw [lletsCost_ldecProg]; unfold lpDecG; omega)
    (by rw [lletsCost_ldecProg]; unfold lpDecG; omega)

variable {pp D}

omit [Fintype P] [DecidableEq P] in
theorem lpDecIn_lo {q : Fin (2 * pp.K₁)} (h : (q : ℕ) < pp.K₁) :
    lpDecIn pp (P := P) q = Sum.inl (Sum.inl (Sum.inl ⟨q, h⟩)) :=
  pDecIn_lo (q := ⟨q, _⟩) h

omit [Fintype P] [DecidableEq P] in
theorem lpDecIn_hi {q : Fin (2 * pp.K₁)} (h : ¬ (q : ℕ) < pp.K₁) :
    lpDecIn pp (P := P) q = Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨q - pp.K₁, by
      have := q.2; omega⟩))) :=
  pDecIn_hi (q := ⟨q, _⟩) h

variable {Tg : Type*} [Fintype Tg] [DecidableEq Tg] [Enum Tg] (hc : Enum.card Tg ≤ 2 ^ pp.K₁)
  (hpos : 0 < Enum.card Tg)

include hc hpos in
omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
/-- The two words of the linear label exchange. -/
theorem lpDec_words (y : PRg Tg pp) :
    wordsZ (fun i => (pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P).enc y (lpDecIn pp i)) 0 =
        ((Enum.equiv y.1.1 : ℕ) : ℤ) ∧
      wordsZ (fun i => (pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P).enc y (lpDecIn pp i)) 1 =
        ((bitsNat y.1.2.1 : ℕ) : ℤ) := by
  have ht : (Enum.equiv y.1.1 : ℕ) < 2 ^ pp.K₁ := (Enum.equiv y.1.1).2.trans_le hc
  have hw := bitsNat_lt y.1.2.1
  constructor
  · rw [wordsZ, dite_eq_left (by norm_num)]
    congr 1
    rw [← bitsNat_natBits ht]
    congr 1
    funext j
    apply ZMod.val_injective
    have := pDec_bits (P := P) hc hpos y j (by have := j.2; omega)
    rw [bitsZ, dite_eq_left (by have := j.2; omega), dite_eq_left j.2] at this
    exact_mod_cast this
  · rw [wordsZ, dite_eq_left (by norm_num)]
    congr 1
    rw [← bitsNat_natBits hw]
    congr 1
    funext j
    apply ZMod.val_injective
    have := pDec_bits (P := P) hc hpos y (j + pp.K₁ * 1) (by have := j.2; omega)
    rw [bitsZ, dite_eq_left (by have := j.2; omega), dite_eq_right (by omega)] at this
    have e : natBits pp.K₁ (bitsNat y.1.2.1) ⟨j + pp.K₁ * 1 - pp.K₁, by have := j.2; omega⟩ =
        natBits pp.K₁ (bitsNat y.1.2.1) j := by congr 1; ext; simp
    rw [e] at this
    exact_mod_cast this

include hc hpos in
omit [DecidableEq P] [Fintype Tg] [DecidableEq Tg] in
/-- **The linear label-exchange program computes the bits of the exchanged register.** -/
theorem lpDecBits (y : PRg Tg pp) :
    LProgBits (pp.K₁ + 2) (ldecProg pp.K₁ (Enum.card Tg)) (ldecO pp.K₁)
      (fun i => (pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P).enc y (lpDecIn pp i))
      (fun i => (pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P).enc
        (decPermg (K₂ := pp.KW) (Q := pp.Qn) ⟨enumCode Tg pp.K₁, enumCode_injective hc⟩ y)
        (lpDecIn pp i)) := by
  have ht : (Enum.equiv y.1.1 : ℕ) < 2 ^ pp.K₁ := (Enum.equiv y.1.1).2.trans_le hc
  have hw := bitsNat_lt y.1.2.1
  obtain ⟨w0, w1⟩ := lpDec_words (P := P) hc hpos y
  obtain ⟨hLets, h3, h4⟩ := ldecProg_spec (D := Enum.card Tg) hc
    (fun i => (pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P).enc y (lpDecIn pp i))
  rw [w0, w1] at h3 h4
  have hlen : (ldecProg pp.K₁ (Enum.card Tg)).length = 3 := rfl
  refine ⟨hLets, fun q => ?_⟩
  have hq := q.2
  rw [pDecPermg_apply hc]
  by_cases h1 : (q : ℕ) < pp.K₁
  · have hO : ldecO pp.K₁ q = (3, (q : ℕ)) := by rw [ldecO, ite_eq_left h1]
    rw [hO]
    dsimp only
    rw [h3]
    have hv : (if ((bitsNat y.1.2.1 : ℕ) : ℤ) < (Enum.card Tg : ℕ) then ((bitsNat y.1.2.1 : ℕ) : ℤ)
        else ((Enum.equiv y.1.1 : ℕ) : ℤ)) =
        ((if bitsNat y.1.2.1 < Enum.card Tg then bitsNat y.1.2.1 else (Enum.equiv y.1.1 : ℕ) :
          ℕ) : ℤ) := by
      split_ifs <;> simp_all
    rw [hv]
    refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
    rw [Int.toNat_natCast, lpDecIn_lo h1, pg_tag, NumEnc.leaf_enc, natBits_apply]
    by_cases hcw : bitsNat y.1.2.1 < Enum.card Tg
    · simp only [hcw, ite_true, dite_true, Equiv.apply_symm_apply]
      rw [Nat.mod_eq_of_lt hw]
    · simp only [hcw, ite_false, dite_false]
      rw [Nat.mod_eq_of_lt ht]
  · have hO : ldecO pp.K₁ q = (4, (q : ℕ) - pp.K₁) := by rw [ldecO, ite_eq_right h1]
    rw [hO]
    dsimp only
    rw [h4]
    have hv : (if ((bitsNat y.1.2.1 : ℕ) : ℤ) < (Enum.card Tg : ℕ) then
        ((Enum.equiv y.1.1 : ℕ) : ℤ) else ((bitsNat y.1.2.1 : ℕ) : ℤ)) =
        ((if bitsNat y.1.2.1 < Enum.card Tg then (Enum.equiv y.1.1 : ℕ) else bitsNat y.1.2.1 :
          ℕ) : ℤ) := by
      split_ifs <;> simp_all
    rw [hv]
    refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
    rw [Int.toNat_natCast, lpDecIn_hi h1, pg_lab]
    by_cases hcw : bitsNat y.1.2.1 < Enum.card Tg
    · simp only [hcw, ite_true]
      rw [enumCode, natBits_apply, Nat.mod_eq_of_lt ht]
    · simp only [hcw, ite_false]
      conv_rhs => rw [← natBits_bitsNat y.1.2.1]
      rw [natBits_apply, Nat.mod_eq_of_lt hw]

include hc hpos in
/-- **The linear label exchange, exactly**: the analogue of `Elem.pDecR_impl`. -/
theorem lpDecR_impl :
    Impl (pEnc (NumEnc.leaf Tg pp.K₁ hc hpos) pp P) (ECirc.eval (lpDecC pp (Enum.card Tg) pa))
      (decGateg (K₂ := pp.KW) (Q := pp.Qn) (enumCode Tg pp.K₁)) 0 := by
  rw [decGateg_eq (enumCode Tg pp.K₁) (enumCode_injective hc)]
  have hl : ∀ q, ∃ g, lpDecIn pp (P := P) q = Sum.inl g := fun q => by
    by_cases h1 : (q : ℕ) < pp.K₁
    · exact ⟨_, lpDecIn_lo h1⟩
    · exact ⟨_, lpDecIn_hi h1⟩
  have hinj : Function.Injective (Sum.elim (lpDecIn pp (P := P))
      (Sum.elim (⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩ :
        Fin (2 * pp.K₁) ↪ PW (Fin pp.K₁) pp ⊕ P)
        (Sum.elim (fun p => (Sum.inr (pa (Sum.inr (Sum.inl p))) : PW (Fin pp.K₁) pp ⊕ P))
          (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(lpDecIn pp).injective h]
    all_goals first
      | (obtain ⟨g, hg⟩ := hl i; rw [hg] at h; exact absurd h (by simp))
      | (obtain ⟨g, hg⟩ := hl i'; rw [hg] at h; exact absurd h (by simp))
      | (have := pa.injective (Sum.inr_injective h); simp at this; try rw [this])
  have hG : 2 + lletsCost (pp.K₁ + 2) (ldecProg pp.K₁ (Enum.card Tg)) ≤ lpDecG pp := by
    rw [lletsCost_ldecProg]; unfold lpDecG; omega
  unfold lpDecC lpDecRC
  refine Impl.of_lwordPerm (by omega) hinj (ldecProg_ok _ _) (ldecProg_ok _ _) hG hG
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun y w hw => ?_)
    (fun y => lpDecBits hc hpos y) (fun y => ?_)
  · rw [pDecPermg_apply hc]
    rcases w with (((j | j | j | j) | (j | j)) | p)
    · exact absurd (lpDecIn_lo (P := P) (q := ⟨j, by omega⟩) j.2) (hw _)
    · refine absurd ?_ (hw ⟨pp.K₁ + j, by omega⟩)
      rw [lpDecIn_hi (by simp)]
      congr 4; ext; simp
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · have := lpDecBits (P := P) hc hpos (decPermg (K₂ := pp.KW) (Q := pp.Qn)
      ⟨enumCode Tg pp.K₁, enumCode_injective hc⟩ y)
    rwa [pDecPermg_invol hc y] at this

end DecR

end LX

end Refined

end LinearQuerySynthesis
