/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.WLift
import LinearQuerySynthesis.GatePrep

/-!
# The register of Corollary D.2 in binary, and its label exchange

The register `RegG D e` of the gate-level preparation of Corollary D.2 (`Dense.prepG`): the label
`x ∈ Fin D` in `K₁` bits, the label, record and padding words bit by bit, the offset in `q` bits and
the flag; a pool of clean wires for the ancillas of the gates.

* `wordLeaf`, `wordLeaf_enc`: a word stored literally.
* `dgReg`, `dgEnc`: the register in binary, with the pool.
* `decProg`, **`decProg_spec`**: the let-program of the exchange of a `K`-bit number `t` with a
  `K`-bit word `w` that codes a number below `D`: `(t, w) ↦ (w, t)` when `w < D`, else unchanged.
* `decFun_natBits`, `dense_code_eq`: the label code of Corollary D.2 is the binary code.
* **`decG_impl`**: the exchange gate `decGateg (code D)` of `prepG`, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### Words in binary -/

/-- A word stored literally on its wires. -/
def wordLeaf (K : ℕ) : NumEnc (Fin K → ZMod 2) (Fin K) :=
  NumEnc.leaf (Fin K → ZMod 2) K le_rfl (Nat.two_pow_pos K)

theorem wordLeaf_enc (K : ℕ) (w : Fin K → ZMod 2) : (wordLeaf K).E.enc w = w :=
  natBits_bitsNat w

/-! ### The exchange program -/

section Exchange

/-- **The exchange program** on a `K`-bit number `t` (variables `0, …, K - 1`) and a `K`-bit word
`w` (`K, …, 2K - 1`): variables `2K` and `2K + 1` are `t` and `w`, `2K + 2` is `[w < D]`, `2K + 3`
and `2K + 4` are the exchanged values. -/
def decProg (K D : ℕ) : List WExp :=
  [binExp K 0, binExp K K,
    .sub (.cst 0) (.sar (.sub (.var (K + K + 1)) (.cst D)) K),
    .add (.var (K + K)) (.mul (.var (K + K + 2)) (.sub (.var (K + K + 1)) (.var (K + K)))),
    .add (.var (K + K + 1)) (.mul (.var (K + K + 2)) (.sub (.var (K + K)) (.var (K + K + 1))))]

/-- The outputs: bit `q` of the number, then bit `q - K` of the word. -/
def decO (K : ℕ) (q : Fin (K + K)) : ℕ × ℕ :=
  if (q : ℕ) < K then (K + K + 3, (q : ℕ)) else (K + K + 4, (q : ℕ) - K)

theorem decProg_ok (K D : ℕ) : LetsOK (decProg K D) (K + K) := by
  refine letsOK_cons (binExp_varsLt (by omega)) (letsOK_cons (binExp_varsLt (by omega))
    (letsOK_cons ?_ (letsOK_cons ?_ (letsOK_cons ?_ (letsOK_nil _)))))
  all_goals simp only [WExp.VarsLt, true_and, and_true]
  all_goals omega

theorem letsSize_decProg (K D : ℕ) : letsSize (decProg K D) = 6 * K + 13 := by
  simp only [letsSize, decProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    WExp.size, binExp_size]
  ring

theorem inRange_dec_iff (K : ℕ) {x : ℤ} :
    InRange (K + 4) x ↔ -(8 * 2 ^ K) ≤ x ∧ x < 8 * 2 ^ K := by
  have : (2 : ℤ) ^ (K + 4 - 1) = 8 * 2 ^ K := by
    rw [show K + 4 - 1 = K + 3 by omega, pow_add]; ring
  rw [InRange, this]

/-- **The exchange program is in range and exchanges `t` and `w` when `w < D`.** -/
theorem decProg_spec {K D : ℕ} (hD : D ≤ 2 ^ K) {v : ℕ → ℤ} {t w : ℕ} (ht : t < 2 ^ K)
    (hw : w < 2 ^ K) (h01 : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (htb : ∀ j : Fin K, v (0 + j) = ((natBits K t j).val : ℤ))
    (hwb : ∀ j : Fin K, v (K + j) = ((natBits K w j).val : ℤ)) :
    LetsIn (K + 4) (decProg K D) v (K + K) ∧
      letsEval (decProg K D) v (K + K) (K + K + 3) = ((if w < D then w else t : ℕ) : ℤ) ∧
      letsEval (decProg K D) v (K + K) (K + K + 4) = ((if w < D then t else w : ℕ) : ℤ) := by
  set F := letsEval (decProg K D) v (K + K) with hF
  have hok := decProg_ok K D
  have hlen : (decProg K D).length = 5 := rfl
  have hlt : ∀ u < K + K, F u = v u := fun u hu => letsEval_lt _ _ _ hu
  have hfix : ∀ j (hj : j < 5), F (K + K + j) =
      ((decProg K D)[j]'(by rw [hlen]; exact hj)).eval F :=
    fun j hj => letsEval_fix _ _ _ hok j _
  have hp : (0 : ℤ) < 2 ^ K := by positivity
  have htz : (t : ℤ) < 2 ^ K := by exact_mod_cast ht
  have hwz : (w : ℤ) < 2 ^ K := by exact_mod_cast hw
  have hDz : (D : ℤ) ≤ 2 ^ K := by exact_mod_cast hD
  have e0 : F (K + K) = t := by
    have h := hfix 0 (by omega)
    simp only [add_zero] at h
    rw [h]
    exact binExp_eval ht fun j => by rw [hlt (0 + j) (by have := j.2; omega)]; exact htb j
  have e1 : F (K + K + 1) = w := by
    have h := hfix 1 (by omega)
    rw [h]
    exact binExp_eval hw fun j => by rw [hlt (K + j) (by have := j.2; omega)]; exact hwb j
  have hdc : ((w : ℤ) - D) / 2 ^ K = if w < D then -1 else 0 := by
    split_ifs with hwD
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have e2 : F (K + K + 2) = if w < D then 1 else 0 := by
    have h := hfix 2 (by omega)
    rw [h]
    show 0 - (F (K + K + 1) - D) / 2 ^ K = _
    rw [e1, hdc]
    split_ifs <;> simp
  have e3 : F (K + K + 3) = F (K + K) + F (K + K + 2) * (F (K + K + 1) - F (K + K)) := hfix 3
    (by omega)
  have e4 : F (K + K + 4) = F (K + K + 1) + F (K + K + 2) * (F (K + K) - F (K + K + 1)) := hfix 4
    (by omega)
  have a0 : ((decProg K D)[0]'(by rw [hlen]; omega)).AllIn (K + 4) F :=
    WExp.allIn_congr (binExp_varsLt (by omega : 0 + K ≤ K + K)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) ht h01 htb)
  have a1 : ((decProg K D)[1]'(by rw [hlen]; omega)).AllIn (K + 4) F :=
    WExp.allIn_congr (binExp_varsLt (by omega : K + K ≤ K + K)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) hw h01 hwb)
  have hcase : (w < D ∧ F (K + K + 2) = 1) ∨ (¬ w < D ∧ F (K + K + 2) = 0) := by
    rw [e2]; by_cases h : w < D
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · exact Or.inr ⟨h, ite_eq_right h⟩
  refine ⟨LetsIn_of_fix _ _ _ _ hok fun j hj => ?_, ?_, ?_⟩
  · rw [← hF]
    rw [hlen] at hj
    interval_cases j
    · exact a0
    · exact a1
    all_goals rcases hcase with ⟨hwD, hc⟩ | ⟨hwD, hc⟩
    all_goals simp only [decProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn,
      WExp.eval, inRange_dec_iff, e0, e1, hc, hdc, hwD, ite_true, ite_false]
    all_goals have h2c : ((2 : ℕ) : ℤ) ^ K = (2 : ℤ) ^ K := by norm_num
    all_goals omega
  · rw [e3, e0, e1]
    rcases hcase with ⟨hwD, hc⟩ | ⟨hwD, hc⟩ <;> simp [hc, hwD]
  · rw [e4, e0, e1]
    rcases hcase with ⟨hwD, hc⟩ | ⟨hwD, hc⟩ <;> simp [hc, hwD]

/-- **The exchange with a binary code**: when the code of `x` is the binary word of `x`, a word
codes a label exactly when its number is below `D`. -/
theorem decFun_natBits {D K : ℕ} (hD : D ≤ 2 ^ K) (code : Fin D ↪ (Fin K → ZMod 2))
    (hc : ∀ x, code x = natBits K x.val) (t : Fin D) (w : Fin K → ZMod 2) :
    decFun code (t, w) =
      if h : bitsNat w < D then (⟨bitsNat w, h⟩, natBits K t.val) else (t, w) := by
  classical
  unfold decFun
  by_cases h : bitsNat w < D
  · have hex : ∃ t', code t' = (t, w).2 := ⟨⟨bitsNat w, h⟩, by rw [hc]; exact natBits_bitsNat w⟩
    rw [dite_eq_left hex, dite_eq_left h]
    have hch := hex.choose_spec
    have : hex.choose = ⟨bitsNat w, h⟩ :=
      code.injective (hch.trans (by rw [hc]; exact (natBits_bitsNat w).symm))
    rw [this, hc]
  · have hex : ¬ ∃ t', code t' = (t, w).2 := by
      rintro ⟨t', ht'⟩
      apply h
      rw [show w = natBits K t'.val from ht'.symm.trans (hc t'),
        bitsNat_natBits (t'.2.trans_le hD)]
      exact t'.2
    rw [dite_eq_right hex, dite_eq_right h]

end Exchange

/-! ### The register of Corollary D.2 -/

section Reg

variable (D e : ℕ) [NeZero D]

open _root_.LinearQuerySynthesis.Dense

/-- **The wires of the register of Corollary D.2**: the label, the label word, the record word and
the padding word; the offset and the flag. -/
abbrev DgW := (Fin (K₁ D) ⊕ (Fin (K₁ D) ⊕ (Fin (K₂ D e + Kx D e) ⊕ Fin (K₁ D)))) ⊕
  (Fin (q D e) ⊕ Fin 1)

/-- **The register of Corollary D.2 in binary.** -/
def dgReg : NumEnc (RegG D e) (DgW D e) :=
  NumEnc.prod
    (NumEnc.prod (NumEnc.leaf (Fin D) (K₁ D) (card_le D) (NeZero.pos D))
      (NumEnc.prod (wordLeaf (K₁ D)) (NumEnc.prod (wordLeaf (K₂ D e + Kx D e)) (wordLeaf (K₁ D)))))
    (NumEnc.prod (NumEnc.leaf (Fin (Qn D e)) (q D e) le_rfl (Nat.two_pow_pos _)) boolLeaf)

/-- The register with a pool `P` of clean wires. -/
abbrev dgEnc (P : Type*) [Fintype P] := ((dgReg D e).addClean P).E

variable {D e}
variable {P : Type*} [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
theorem dg_tgt (y : RegG D e) (j : Fin (K₁ D)) :
    (dgEnc D e P).enc y (Sum.inl (Sum.inl (Sum.inl j))) = natBits (K₁ D) y.1.1.val j := rfl

omit [DecidableEq P] in
theorem dg_lab (y : RegG D e) (j : Fin (K₁ D)) :
    (dgEnc D e P).enc y (Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))) = y.1.2.1 j := by
  show (wordLeaf (K₁ D)).E.enc y.1.2.1 j = _
  rw [wordLeaf_enc]

omit [DecidableEq P] in
theorem dg_rec (y : RegG D e) (j : Fin (K₂ D e + Kx D e)) :
    (dgEnc D e P).enc y (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl j))))) = y.1.2.2.1 j := by
  show (wordLeaf (K₂ D e + Kx D e)).E.enc y.1.2.2.1 j = _
  rw [wordLeaf_enc]

omit [DecidableEq P] in
theorem dg_pad (y : RegG D e) (j : Fin (K₁ D)) :
    (dgEnc D e P).enc y (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr j))))) = y.1.2.2.2 j := by
  show (wordLeaf (K₁ D)).E.enc y.1.2.2.2 j = _
  rw [wordLeaf_enc]

omit [DecidableEq P] in
theorem dg_off (y : RegG D e) (j : Fin (q D e)) :
    (dgEnc D e P).enc y (Sum.inl (Sum.inr (Sum.inl j))) = natBits (q D e) y.2.1.val j := rfl

omit [DecidableEq P] in
theorem dg_flag (y : RegG D e) :
    ((dgEnc D e P).enc y (Sum.inl (Sum.inr (Sum.inr 0)))).val = y.2.2.toNat :=
  boolLeaf_val y.2.2

omit [DecidableEq P] in
theorem dg_pool (y : RegG D e) (p : P) : (dgEnc D e P).enc y (Sum.inr p) = 0 := rfl

theorem dense_code_eq (x : Fin D) : code D x = natBits (K₁ D) x.val := by
  funext j
  show natBits (K₁ D) x.val j + natBits (K₁ D) (0 : Fin D).val j = _
  rw [show (0 : Fin D).val = 0 from rfl, natBits_zero_word, Pi.zero_apply, add_zero]

end Reg

/-! ### The label exchange of Corollary D.2 -/

section DecGate

variable (D e : ℕ) [NeZero D]

open _root_.LinearQuerySynthesis.Dense

/-- The width of the exchange program. -/
abbrev decWd : ℕ := K₁ D + 4

/-- The number of work wires of the exchange. -/
def decG : ℕ := 2 + 6 * decWd D ^ 2 * (6 * K₁ D + 13)

omit [NeZero D] in
theorem decG_pos : 0 < decG D := by unfold decG; omega

/-- The ancillas of the exchange: copies, padding, work. -/
abbrev DecA := Fin (K₁ D + K₁ D) ⊕ ((Fin (K₁ D + K₁ D) × Fin (decWd D - 1)) ⊕ Fin (decG D))

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The bits read and written: the label, then the label word. -/
def decInF (q : Fin (K₁ D + K₁ D)) : DgW D e ⊕ P :=
  if h : (q : ℕ) < K₁ D then Sum.inl (Sum.inl (Sum.inl ⟨q, h⟩))
  else Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨q - K₁ D, by omega⟩)))

omit [DecidableEq P] [Fintype P] [NeZero D] in
theorem decInF_inj : Function.Injective (decInF D e (P := P)) := by
  intro q q' h
  have := q.2
  have := q'.2
  unfold decInF at h
  split_ifs at h <;> simp at h <;> ext <;> omega

/-- The bits read and written. -/
def decIn : Fin (K₁ D + K₁ D) ↪ DgW D e ⊕ P := ⟨decInF D e, decInF_inj D e⟩

variable (pa : DecA D ↪ P)

/-- **The label exchange circuit.** -/
def decRC : RCirc (DgW D e ⊕ P) :=
  wordPermRC (decWd D) (decIn D e)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, decG_pos D⟩)))) (decProg (K₁ D) D) (decProg (K₁ D) D)
    (decO (K₁ D)) (decO (K₁ D))

/-- The label exchange in elementary gates. -/
def decC : ECirc (DgW D e ⊕ P) := RCirc.lower (decRC D e pa)

variable {D e}

omit [Fintype P] [DecidableEq P] [NeZero D] in
theorem decIn_lo {q : Fin (K₁ D + K₁ D)} (h : (q : ℕ) < K₁ D) :
    decIn D e (P := P) q = Sum.inl (Sum.inl (Sum.inl ⟨q, h⟩)) := by
  show decInF D e q = _
  rw [decInF, dite_eq_left h]

omit [Fintype P] [DecidableEq P] [NeZero D] in
theorem decIn_hi {q : Fin (K₁ D + K₁ D)} (h : ¬ (q : ℕ) < K₁ D) :
    decIn D e (P := P) q = Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨q - K₁ D, by omega⟩))) := by
  show decInF D e q = _
  rw [decInF, dite_eq_right h]

omit [DecidableEq P] in
/-- The values of the exchanged bits. -/
theorem dec_bits (y : RegG D e) (u : ℕ) (hu : u < K₁ D + K₁ D) :
    bitsZ (fun i => (dgEnc D e P).enc y (decIn D e i)) u =
      if h : u < K₁ D then ((natBits (K₁ D) y.1.1.val ⟨u, h⟩).val : ℤ)
      else ((natBits (K₁ D) (bitsNat y.1.2.1) ⟨u - K₁ D, by omega⟩).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  by_cases h : u < K₁ D
  · rw [dite_eq_left h]
    show (((dgEnc D e P).enc y (decIn D e ⟨u, hu⟩)).val : ℤ) = _
    rw [decIn_lo (show ((⟨u, hu⟩ : Fin _) : ℕ) < K₁ D from h)]
    rfl
  · rw [dite_eq_right h]
    show (((dgEnc D e P).enc y (decIn D e ⟨u, hu⟩)).val : ℤ) = _
    rw [decIn_hi (show ¬ ((⟨u, hu⟩ : Fin _) : ℕ) < K₁ D from h), dg_lab, natBits_bitsNat]

/-- The exchange on the register. -/
theorem decPermg_apply (y : RegG D e) :
    decPermg (K₂ := K₂ D e + Kx D e) (Q := Qn D e) ⟨code D, code_injective D⟩ y =
      ((if h : bitsNat y.1.2.1 < D then ⟨bitsNat y.1.2.1, h⟩ else y.1.1,
        (if bitsNat y.1.2.1 < D then natBits (K₁ D) y.1.1.val else y.1.2.1, y.1.2.2)), y.2) := by
  show decPermFung _ y = _
  rw [decPermFung, decFun_natBits (card_le D) _ dense_code_eq]
  by_cases h : bitsNat y.1.2.1 < D
  · rw [dite_eq_left h, dite_eq_left h, ite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, ite_eq_right h]

omit [DecidableEq P] in
/-- **The exchange program computes the bits of the exchanged register.** -/
theorem decBits (y : RegG D e) :
    ProgBits (decWd D) (decProg (K₁ D) D) (decO (K₁ D))
      (fun i => (dgEnc D e P).enc y (decIn D e i))
      (fun i => (dgEnc D e P).enc
        (decPermg (K₂ := K₂ D e + Kx D e) (Q := Qn D e) ⟨code D, code_injective D⟩ y)
        (decIn D e i)) := by
  set b := fun i => (dgEnc D e P).enc y (decIn D e i) with hb
  have ht := y.1.1.2.trans_le (card_le D)
  have hw := bitsNat_lt y.1.2.1
  obtain ⟨hLets, h3, h4⟩ := decProg_spec (card_le D) ht hw (bitsZ_bounds b)
    (fun j => by
      rw [zero_add, dec_bits y j (by have := j.2; omega), dite_eq_left j.2])
    (fun j => by
      rw [dec_bits y (K₁ D + j) (by have := j.2; omega),
        dite_eq_right (show ¬ K₁ D + (j : ℕ) < K₁ D by omega)]
      congr 3; ext; simp)
  have hlen : (decProg (K₁ D) D).length = 5 := rfl
  refine ⟨hLets, fun q => ?_⟩
  have hq := q.2
  rw [decPermg_apply]
  by_cases h1 : (q : ℕ) < K₁ D
  · have hO : decO (K₁ D) q = (K₁ D + K₁ D + 3, (q : ℕ)) := by rw [decO, ite_eq_left h1]
    rw [hO, h3]
    refine ⟨by rw [hlen]; omega, by unfold decWd; omega, by positivity, ?_⟩
    rw [Int.toNat_natCast]
    show _ = ((dgEnc D e P).enc _ (decIn D e q)).val
    rw [decIn_lo h1, dg_tgt, natBits_apply]
    have hlt : (if bitsNat y.1.2.1 < D then bitsNat y.1.2.1 else y.1.1.val) < 2 ^ K₁ D := by
      split_ifs <;> omega
    by_cases hc : bitsNat y.1.2.1 < D
    · simp only [hc, ite_true, dite_true]
      rw [Nat.mod_eq_of_lt hw]
    · simp only [hc, ite_false, dite_false]
      rw [Nat.mod_eq_of_lt ht]
  · have hO : decO (K₁ D) q = (K₁ D + K₁ D + 4, (q : ℕ) - K₁ D) := by rw [decO, ite_eq_right h1]
    rw [hO, h4]
    refine ⟨by rw [hlen]; omega, by unfold decWd; omega, by positivity, ?_⟩
    rw [Int.toNat_natCast]
    show _ = ((dgEnc D e P).enc _ (decIn D e q)).val
    rw [decIn_hi h1, dg_lab]
    by_cases hc : bitsNat y.1.2.1 < D
    · simp only [hc, ite_true]
      rw [natBits_apply, Nat.mod_eq_of_lt ht]
    · simp only [hc, ite_false]
      conv_rhs => rw [← natBits_bitsNat y.1.2.1]
      rw [natBits_apply, Nat.mod_eq_of_lt hw]

/-- **The label exchange of `prepG`, exactly.** -/
theorem decG_impl : Impl (dgEnc D e P) (ECirc.eval (decC D e pa))
    (decGateg (K₂ := K₂ D e + Kx D e) (Q := Qn D e) (code D)) 0 := by
  rw [decGateg_eq (code D) (code_injective D)]
  have hl : ∀ q, ∃ g, decIn D e (P := P) q = Sum.inl g := fun q => by
    by_cases h1 : (q : ℕ) < K₁ D
    · exact ⟨_, decIn_lo h1⟩
    · exact ⟨_, decIn_hi h1⟩
  have hinj : Function.Injective (Sum.elim (decIn D e (P := P))
      (Sum.elim (⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩ :
        Fin (K₁ D + K₁ D) ↪ DgW D e ⊕ P)
        (Sum.elim (fun p => (Sum.inr (pa (Sum.inr (Sum.inl p))) : DgW D e ⊕ P))
          (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(decIn D e).injective h]
    all_goals first
      | (obtain ⟨g, hg⟩ := hl i; rw [hg] at h; exact absurd h (by simp))
      | (obtain ⟨g, hg⟩ := hl i'; rw [hg] at h; exact absurd h (by simp))
      | (have := pa.injective (Sum.inr_injective h); simp at this; try rw [this])
  have hG : 2 + 6 * decWd D ^ 2 * letsSize (decProg (K₁ D) D) ≤ decG D := by
    rw [letsSize_decProg]; rfl
  unfold decC decRC
  refine Impl.of_wordPerm (by unfold decWd; omega) hinj (decProg_ok _ _) (decProg_ok _ _) hG hG
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun y w hw => ?_) (fun y => decBits y)
    (fun y => ?_)
  · rw [decPermg_apply]
    rcases w with (((j | j | j | j) | (j | j)) | p)
    · exact absurd (decIn_lo (P := P) (q := ⟨j, by omega⟩) j.2) (hw _)
    · refine absurd ?_ (hw ⟨K₁ D + j, by omega⟩)
      rw [decIn_hi (by simp)]
      congr 4; ext; simp
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · have := decBits (P := P) (decPermg (K₂ := K₂ D e + Kx D e) (Q := Qn D e)
      ⟨code D, code_injective D⟩ y)
    rwa [show decPermg (K₂ := K₂ D e + Kx D e) (Q := Qn D e) ⟨code D, code_injective D⟩
      (decPermg (K₂ := K₂ D e + Kx D e) (Q := Qn D e) ⟨code D, code_injective D⟩ y) = y from
      decPermFung_invol _ y] at this

end DecGate

end Elem

end LinearQuerySynthesis
