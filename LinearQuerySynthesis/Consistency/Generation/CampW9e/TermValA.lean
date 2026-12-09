import LinearQuerySynthesis.Consistency.Generation.CampW9e.TermPreR
import LinearQuerySynthesis.Consistency.Generation.CampW9c.CoefAWf

/-!
# The values of the terminal block `TmA.TermA`

* `TmA.pW_vars`, **`TmA.TermA_ok`**: the block reads earlier words only (no condition on the mask
 beyond the words the block reads: `TermW_ok`'s `hmask`, `hbB`, `hbF` are not needed);
 `TmA.TermA_fix_pre`: a fixed point of the block is one of the prefix.
* **`TmA.TWAIn`**: the inputs of the block: a fixed point, the prefix inputs, the tag fields, the mask
 layout, `q < 2^{K_h}` and the word length of the coefficient blocks at `E = e + 1` (`CfA.hW_WTA`);
 no angle, gate or residue-width condition.
* **`TWAIn.cIn1`, `cIn2`**: the two coefficient blocks receive the selected length and the selected
 entry `(X, Y)` (zero for the failure label), `|X|, |Y| ≤ 2^{E+1}`.
* **`TWAIn.P1W_val`, `P2W_val`** (the value lemma): the parities of the two words with the mask are
 the label code (first word), the binary fields `l`, `d`, and the coefficient fields
 `CfA.coefFieldsXY K_h r d X Y` (phase coefficients `Coeffs.phaseCoeffs r X (-Y)`) of the selected
 entry, at the mask offset `K₁ + K_R` (the zero residue field adds nothing);
 **`P1W_valA`, `P2W_valA`**: for an entry that is a positive multiple of the numerators of an
 amplitude `z`, the fields are `CoefA.coefFieldsA K_h r d z` (those of `CoefA.cwA`);
 **`TWAIn.sel_val`**: the tag selection `[p₁ = 0]([p₂ = 0] P₁ + [p₂ = 1] P₂)`.
* **`TWAIn.allIn_pre`**: on its inputs every entry of the block is in range at `T.W` and meets its
 precondition.
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace TmA

open SLC SLC.WExp Exec FbC TmC Refined Refined.XC

variable (T : TPar) (q r β Kh : ℕ)

/-! ### Well-formedness -/

section Wf

theorem pW_vars {p1 p2 o u : ℕ} (hp1 : p1 < o) (hp2 : p2 < o) (hm : T.K₁ + 2 * (q + 1) ≤ o)
    (hu : u < 3) : (pW T q p1 p2 o u).VarsLt (oPW T q o + u) := by
  have e1 : oPW T q o = o + T.nPre + 2 * CfA.nB q := by simp only [oPW, oC2, oC1]; ring
  have hT : T.oS1 + 6 ≤ T.nPre ∧ T.oS2 + 5 ≤ T.nPre := by tomega
  have hpP1 : CfA.pP q (oC1 T o) < oPW T q o := by
    simp only [CfA.pP, CfA.os, CfA.oP, CfA.nF, oPW, oC2, oC1, CfA.nB]; omega
  have hpP2 : CfA.pP q (oC2 T q o) < oPW T q o + 1 := by
    simp only [CfA.pP, CfA.os, CfA.oP, CfA.nF, oPW, oC2, oC1, CfA.nB]; omega
  unfold pW
  split_ifs with h0 h1
  · simp only [VarsLt]
    refine ⟨⟨⟨TPar.bitDot_vars ?_ ?_, TPar.bitDot_vars ?_ ?_⟩, TPar.bitDot_vars ?_ ?_⟩, ?_⟩ <;>
      omega
  · simp only [VarsLt]
    refine ⟨⟨TPar.bitDot_vars ?_ ?_, TPar.bitDot_vars ?_ ?_⟩, ?_⟩ <;> omega
  · simp only [VarsLt, Prm.eqW, geZ, and_true, true_and]
    (repeat' apply And.intro) <;> omega

/-- **The terminal block with amplitude-coefficient records reads earlier words only.** -/
theorem TermA_ok {pr p1 p2 : ℕ} {msrc : ℕ → WExp} {o : ℕ} (hpr : pr < o) (hp1 : p1 < o)
    (hp2 : p2 < o) (hm : ∀ j, (msrc j).VarsLt o)
    (hK : T.K₁ + TmW.KR q β + (Kh + CoefR.KF r) ≤ o) :
    XLetsOK (TermA T q r β Kh pr p1 p2 msrc o) o := by
  have hT : T.oS1 + 6 ≤ T.nPre ∧ T.oS2 + 5 ≤ T.nPre := by tomega
  have hkr : TmW.KR q β = (q + 1) + ((q + 1) + β) := rfl
  have h1 : oC1 T o = o + T.nPre := rfl
  have h2 : oC2 T q o = o + T.nPre + CfA.nB q := rfl
  unfold TermA
  refine xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro j hj
    have hj' : j < T.nPre := by simpa using hj
    simp only [List.getElem_map, List.getElem_ofFn, XE.VarsLt]
    exact T.preE_vars hpr hm hj'
  · simp only [List.length_map, List.length_ofFn]
    exact CfA.CoefA_ok T.W q r Kh (by omega) (by omega) (by omega) (by omega)
  · simp only [List.length_append, List.length_map, List.length_ofFn, CfA.CoefA_length]
    rw [show o + (T.nPre + CfA.nB q) = oC2 T q o by rw [h2]; ring]
    exact CfA.CoefA_ok T.W q r Kh (by omega) (by omega) (by omega) (by omega)
  · simp only [List.length_append, List.length_map, List.length_ofFn, CfA.CoefA_length]
    rw [show o + (T.nPre + CfA.nB q + CfA.nB q) = oPW T q o by simp only [oPW, oC2, oC1]; ring]
    exact xLetsOK_ofFn.2 fun u => pW_vars T q hp1 hp2 (by omega) u.2

end Wf

/-- The prefix of a fixed point of the block is a fixed point of the prefix of `TmC.Term`. -/
theorem TermA_fix_pre {G : ℕ → ℤ} {pr p1 p2 : ℕ} {msrc : ℕ → WExp} {o : ℕ}
    (h : XIsFix (TermA T q r β Kh pr p1 p2 msrc o) G o) :
    IsFix (List.ofFn fun u : Fin T.nPre => T.preE pr msrc o u) G o := by
  have h1 := h.left.left.left
  intro j hj
  have := h1 j (by rw [List.length_map]; exact hj)
  simpa only [List.getElem_map, XE.eval] using this

/-! ### The values -/

/-- **The inputs of the terminal block with amplitude-coefficient records**: a fixed point of the
block, the inputs of its prefix (`TmC.TPar.PIn`), the tag fields, the mask layout (record part
`K_R` then the gate fields), `q < 2^{K_h}`, and the word length of the coefficient blocks for entries
`|X|, |Y| ≤ 2^{E+1}` (`CfA.CIn.hW` at `E + 1`). -/
structure TWAIn (pr p1 p2 : ℕ) (msrc : ℕ → WExp) (o : ℕ) (G : ℕ → ℤ) (rr : ℕ)
    (Xn Yn : ℕ → ℕ → ℤ) : Prop where
  fix : XIsFix (TermA T q r β Kh pr p1 p2 msrc o) G o
  pin : T.PIn pr msrc o G rr Xn Yn
  hp1 : 0 ≤ G p1 ∧ G p1 ≤ 2 ^ T.A
  hp2 : 0 ≤ G p2 ∧ G p2 ≤ 2 ^ T.A
  hq : T.qQ = q
  hK : T.K₂ + T.Kh + T.bF = TmW.KR q β + (Kh + CoefR.KF r)
  hKh : q < 2 ^ Kh
  hWA : 4 * r + 2 * q + 2 * (T.E + 1) + 3 * Kh + 12 < T.W - 1

namespace TWAIn

variable {T q r β Kh} {pr p1 p2 : ℕ} {msrc : ℕ → WExp} {o : ℕ} {G : ℕ → ℤ} {rr : ℕ}
  {Xn Yn : ℕ → ℕ → ℤ} (S : TWAIn T q r β Kh pr p1 p2 msrc o G rr Xn Yn)
include S

theorem fixP (u : ℕ) (hu : u < 3) : G (oPW T q o + u) = (pW T q p1 p2 o u).eval G := by
  have h := S.fix.right
  simp only [List.length_append, List.length_map, List.length_ofFn, CfA.CoefA_length] at h
  have := h.ofFn ⟨u, hu⟩
  simp only [XE.eval] at this
  rw [← this]
  congr 1
  simp only [oPW, oC2, oC1]
  omega

theorem len1_eq : G (o + T.oS1 + 1) =
    (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)) : ℤ) := by
  rw [S.pin.len1_val, T.lenOf_lab Xn Yn rr (T.k1_le Xn Yn rr)]

theorem len2_eq : G (o + T.oS2 + 1) =
    (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)) : ℤ) := by
  rw [S.pin.len2_val, T.lenOf_lab Xn Yn rr (T.k2_le rr)]

theorem left1_eq : G (o + T.oS1) =
    (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)) : ℤ) := by
  rw [S.pin.left1_val, T.leftOf_lab Xn Yn rr (T.k1_le Xn Yn rr)]

theorem left2_eq : G (o + T.oS2) =
    (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)) : ℤ) := by
  rw [S.pin.left2_val, T.leftOf_lab Xn Yn rr (T.k2_le rr)]

theorem lenOf_le' (x : Fin T.d ⊕ Unit) :
    TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) x ≤ 2 ^ q := by
  rw [← S.hq]
  exact TermS.lenOf_le _ (fun i => by unfold TPar.msG; positivity) S.pin.hS x

theorem mask01 {i : ℕ} (hi : i < Kh + CoefR.KF r) :
    G (T.K₁ + TmW.KR q β + i) = 0 ∨ G (T.K₁ + TmW.KR q β + i) = 1 := by
  have h := S.pin.hmask (T.K₁ + TmW.KR q β + i) (by have := S.hK; omega)
  omega

/-- The selected entry of a word is at most `2^{E+1}` (zero for the failure label). -/
theorem selE_bd {k : ℕ} {Zn : ℕ → ℕ → ℤ}
    (hZ : ∀ i c, i < T.d → c < T.d → (Zn i c).natAbs ≤ 2 ^ (T.E + 1)) :
    (if k < T.d then T.xsel Zn rr k else 0).natAbs ≤ 2 ^ (T.E + 1) := by
  split_ifs with h
  · exact S.pin.xsel_bd h Zn hZ
  · simp

/-- **The inputs of the first coefficient block**: the selected length and the selected entry. -/
theorem cIn1 : CfA.CIn T.W q r Kh (T.E + 1) (o + T.oS1 + 1) (o + T.oS1 + 3) (o + T.oS1 + 4)
    (T.K₁ + TmW.KR q β) (oC1 T o) G
    (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
    (if T.k1 Xn Yn rr < T.d then T.xsel Xn rr (T.k1 Xn Yn rr) else 0)
    (if T.k1 Xn Yn rr < T.d then T.xsel Yn rr (T.k1 Xn Yn rr) else 0) where
  fix := by
    have h := S.fix.left.left.right
    simp only [List.length_map, List.length_ofFn] at h
    exact h
  hd := S.len1_eq
  hx := by
    rw [show o + T.oS1 + 3 = o + T.oS1 + 3 + 0 by ring, S.pin.xy1_val (q := 0) (by norm_num)]
    simp
  hy := by
    rw [show o + T.oS1 + 4 = o + T.oS1 + 3 + 1 by ring, S.pin.xy1_val (q := 1) (by norm_num)]
    simp
  hdQ := S.lenOf_le' _
  hXb := S.selE_bd S.pin.hXb
  hYb := S.selE_bd S.pin.hYb
  hm _ hi := S.mask01 hi
  hKh := S.hKh
  hW := S.hWA

/-- **The inputs of the second coefficient block.** -/
theorem cIn2 : CfA.CIn T.W q r Kh (T.E + 1) (o + T.oS2 + 1) (o + T.oS2 + 2) (o + T.oS2 + 3)
    (T.K₁ + TmW.KR q β) (oC2 T q o) G
    (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
    (if T.k2 rr < T.d then T.xsel Xn rr (T.k2 rr) else 0)
    (if T.k2 rr < T.d then T.xsel Yn rr (T.k2 rr) else 0) where
  fix := by
    have h := S.fix.left.right
    simp only [List.length_append, List.length_map, List.length_ofFn, CfA.CoefA_length] at h
    rw [show o + (T.nPre + CfA.nB q) = oC2 T q o by simp only [oC2, oC1]; ring] at h
    exact h
  hd := S.len2_eq
  hx := by
    rw [show o + T.oS2 + 2 = o + T.oS2 + 2 + 0 by ring, S.pin.xy2_val (q := 0) (by norm_num)]
    simp
  hy := by
    rw [show o + T.oS2 + 3 = o + T.oS2 + 2 + 1 by ring, S.pin.xy2_val (q := 1) (by norm_num)]
    simp
  hdQ := S.lenOf_le' _
  hXb := S.selE_bd S.pin.hXb
  hYb := S.selE_bd S.pin.hYb
  hm _ hi := S.mask01 hi
  hKh := S.hKh
  hW := S.hWA

/-- **The parity of the first word** of `oracleBitWireA` with the mask: the label code, the binary
record fields `l`, `d`, and the coefficient fields of its length and of the selected entry (the
phase coefficients `Coeffs.phaseCoeffs r X (-Y)`; the default at the failure label). -/
theorem P1W_val : G (oPW T q o) =
    TPar.bsum G (TermS.codeOf (T.lab (T.k1 Xn Yn rr))) 0 T.K₁ +
      TPar.bsum G (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr))) T.K₁ (q + 1) +
      TPar.bsum G (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
        (T.K₁ + (q + 1)) (q + 1) +
      CfB.dotI (CfA.coefFieldsXY Kh r
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
        (if T.k1 Xn Yn rr < T.d then T.xsel Xn rr (T.k1 Xn Yn rr) else 0)
        (if T.k1 Xn Yn rr < T.d then T.xsel Yn rr (T.k1 Xn Yn rr) else 0)) G
        (T.K₁ + TmW.KR q β) := by
  have := S.fixP 0 (by norm_num)
  rw [add_zero, pW, ite_eq_left rfl] at this
  simp only [eval] at this
  rw [this, S.pin.bitDot_val (v := TermS.codeOf (T.lab (T.k1 Xn Yn rr)))
      (by rw [S.pin.code1_val, T.codeOf_lab (T.k1_le Xn Yn rr)]),
    S.pin.bitDot_val S.left1_eq, S.pin.bitDot_val S.len1_eq, S.cIn1.par_val]

/-- **The parity of the second word.** -/
theorem P2W_val : G (oPW T q o + 1) =
    TPar.bsum G (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr))) T.K₁ (q + 1) +
      TPar.bsum G (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr))) (T.K₁ + (q + 1))
        (q + 1) +
      CfB.dotI (CfA.coefFieldsXY Kh r (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
        (if T.k2 rr < T.d then T.xsel Xn rr (T.k2 rr) else 0)
        (if T.k2 rr < T.d then T.xsel Yn rr (T.k2 rr) else 0)) G (T.K₁ + TmW.KR q β) := by
  have := S.fixP 1 (by norm_num)
  rw [pW, ite_eq_right (by norm_num), ite_eq_left rfl] at this
  simp only [eval] at this
  rw [this, S.pin.bitDot_val S.left2_eq, S.pin.bitDot_val S.len2_eq, S.cIn2.par_val]

/-- **The parity of the first word with the amplitude fields**: when the selected entry is a
positive multiple of the numerators `CoefA.numXY z` of an amplitude `z`, the coefficient fields are
`CoefA.coefFieldsA K_h r d z`, the gate fields of `CoefA.cwA`. -/
theorem P1W_valA (z : QC) {c c' : ℤ} (hc : 0 < c) (hc' : 0 < c')
    (hX : c * (if T.k1 Xn Yn rr < T.d then T.xsel Xn rr (T.k1 Xn Yn rr) else 0) =
      c' * (CoefA.numXY z).1)
    (hY : c * (if T.k1 Xn Yn rr < T.d then T.xsel Yn rr (T.k1 Xn Yn rr) else 0) =
      c' * (CoefA.numXY z).2) :
    G (oPW T q o) =
      TPar.bsum G (TermS.codeOf (T.lab (T.k1 Xn Yn rr))) 0 T.K₁ +
        TPar.bsum G (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr))) T.K₁
          (q + 1) +
        TPar.bsum G (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
          (T.K₁ + (q + 1)) (q + 1) +
        CfB.dotI (CoefA.coefFieldsA Kh r
          (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr))) z) G
          (T.K₁ + TmW.KR q β) := by
  rw [S.P1W_val, CfA.coefFieldsXY_eq Kh r _ hc hc' hX hY, CfA.coefFieldsXY_numXY]

/-- **The parity of the second word with the amplitude fields.** -/
theorem P2W_valA (z : QC) {c c' : ℤ} (hc : 0 < c) (hc' : 0 < c')
    (hX : c * (if T.k2 rr < T.d then T.xsel Xn rr (T.k2 rr) else 0) = c' * (CoefA.numXY z).1)
    (hY : c * (if T.k2 rr < T.d then T.xsel Yn rr (T.k2 rr) else 0) = c' * (CoefA.numXY z).2) :
    G (oPW T q o + 1) =
      TPar.bsum G (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr))) T.K₁ (q + 1) +
        TPar.bsum G (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr))) (T.K₁ + (q + 1))
          (q + 1) +
        CfB.dotI (CoefA.coefFieldsA Kh r (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
          z) G (T.K₁ + TmW.KR q β) := by
  rw [S.P2W_val, CfA.coefFieldsXY_eq Kh r _ hc hc' hX hY, CfA.coefFieldsXY_numXY]

/-- **The tag selection**: `[p₁ = 0] ([p₂ = 0] P₁ + [p₂ = 1] P₂)`. -/
theorem sel_val : G (oPW T q o + 2) =
    (if G p1 = 0 then 1 else 0) * ((if G p2 = 0 then 1 else 0) * G (oPW T q o) +
      (if G p2 = 1 then 1 else 0) * G (oPW T q o + 1)) := by
  rw [S.fixP 2 (by norm_num), pW, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  have hn : ∀ {x : ℤ} {N : ℕ}, 0 ≤ x → x ≤ (N : ℤ) → x.natAbs ≤ N := fun h0 h1 => by omega
  have hp1 : (G p1).natAbs ≤ 2 ^ T.A := hn S.hp1.1 (by exact_mod_cast S.hp1.2)
  have hp2 : (G p2).natAbs ≤ 2 ^ T.A := hn S.hp2.1 (by exact_mod_cast S.hp2.2)
  have hA : 2 ^ T.A + 1 ≤ 2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) := by
    have e : 2 ^ (T.A + 2) = 4 * 2 ^ T.A := by rw [pow_add]; ring
    have := Nat.one_le_two_pow (n := T.A)
    have := Nat.one_le_two_pow (n := T.qQ + 2)
    omega
  have h21 : (G p2 - 1).natAbs ≤ 2 ^ T.A + 1 := by
    have := Int.natAbs_sub_le (G p2) 1
    simp only [Int.natAbs_one] at this
    omega
  simp only [eval]
  rw [S.pin.eqv (a := G p1) (b := 0) rfl rfl (by rw [sub_zero]; omega),
    S.pin.eqv (a := G p2) (b := 0) rfl rfl (by rw [sub_zero]; omega),
    S.pin.eqv (a := G p2) (b := 1) rfl rfl (by omega)]

/-! #### The ranges -/

theorem pW_allIn {u : ℕ} (hu : u < 3) : (pW T q p1 p2 o u).AllIn T.W G := by
  have _ := hu  -- not needed by this proof; kept in the statement (as `TmW.TWIn.pW_allIn`)
  have hV : 1 ≤ T.V0 := by tomega
  have hW := S.pin.hWc
  have hKK : T.K₁ + T.K₂ + T.Kh + T.bF =
      T.K₁ + (q + 1) + (q + 1) + β + (Kh + CoefR.KF r) := by
    have := S.hK; simp only [TmW.KR] at this; omega
  have hab : ∀ u, |G u| ≤ ((fun v => (G v).natAbs) u : ℤ) := fun u => by
    simp only [Int.natCast_natAbs, le_refl]
  apply allIn_of_magOK' hab
  have hmk : ∀ p K, p + K ≤ T.K₁ + T.K₂ + T.Kh + T.bF → ∀ m < K,
      (G (p + m)).natAbs ≤ 2 ^ T.V0 := fun p K h m hm => S.pin.mask_bd (by omega)
  have hlt : ∀ x : ℕ, x ≤ (T.K₁ + T.K₂ + T.Kh + T.bF) * 2 ^ (T.V0 * (6 + 1)) →
      x < 2 ^ (T.W - 1) :=
    fun x hx => lt_of_le_of_lt hx (S.pin.pow_lt_W (by omega) 6 (by norm_num))
  have hX1 : 1 ≤ 2 ^ (T.V0 * (6 + 1)) := Nat.one_le_two_pow
  have e : (T.K₁ + T.K₂ + T.Kh + T.bF) * 2 ^ (T.V0 * (6 + 1)) =
      T.K₁ * 2 ^ (T.V0 * (6 + 1)) + (q + 1) * 2 ^ (T.V0 * (6 + 1)) +
        (q + 1) * 2 ^ (T.V0 * (6 + 1)) + β * 2 ^ (T.V0 * (6 + 1)) +
        (Kh + CoefR.KF r) * 2 ^ (T.V0 * (6 + 1)) := by rw [hKK]; ring
  have hβX : 0 ≤ β * 2 ^ (T.V0 * (6 + 1)) := Nat.zero_le _
  have hmask01 : ∀ i < Kh + CoefR.KF r,
      0 ≤ G (T.K₁ + TmW.KR q β + i) ∧ G (T.K₁ + TmW.KR q β + i) ≤ 1 := fun i hi => by
    rcases S.mask01 hi with h | h <;> rw [h] <;> norm_num
  have hP1 : (G (CfA.pP q (oC1 T o))).natAbs ≤ Kh + CoefR.KF r := by
    rw [S.cIn1.par_val]; exact TmW.TWIn.dotI_bd _ hmask01
  have hP2 : (G (CfA.pP q (oC2 T q o))).natAbs ≤ Kh + CoefR.KF r := by
    rw [S.cIn2.par_val]; exact TmW.TWIn.dotI_bd _ hmask01
  have hPX : Kh + CoefR.KF r ≤ (Kh + CoefR.KF r) * 2 ^ (T.V0 * (6 + 1)) :=
    Nat.le_mul_of_pos_right _ hX1
  unfold pW
  split_ifs with h0 h1
  · obtain ⟨m1, b1⟩ := S.pin.bitDot_magOK (pv := o + T.oS1 + 2) (p := 0) (K := T.K₁)
      (S.pin.pre_bd' (by tomega) (by tomega)) (hmk 0 T.K₁ (by omega)) (by omega)
    obtain ⟨m2, b2⟩ := S.pin.bitDot_magOK (pv := o + T.oS1) (p := T.K₁) (K := q + 1)
      (S.pin.pre_bd' (by tomega) (by tomega)) (hmk T.K₁ (q + 1) (by omega)) (by omega)
    obtain ⟨m3, b3⟩ := S.pin.bitDot_magOK (pv := o + T.oS1 + 1) (p := T.K₁ + (q + 1))
      (K := q + 1) (S.pin.pre_bd' (by tomega) (by tomega))
      (hmk (T.K₁ + (q + 1)) (q + 1) (by omega)) (by omega)
    refine ⟨⟨⟨m1, m2, hlt _ ?_⟩, m3, hlt _ ?_⟩, hlt _ ?_, hlt _ ?_⟩ <;>
      (try simp only [mag]) <;> omega
  · obtain ⟨m2, b2⟩ := S.pin.bitDot_magOK (pv := o + T.oS2) (p := T.K₁) (K := q + 1)
      (S.pin.pre_bd' (by tomega) (by tomega)) (hmk T.K₁ (q + 1) (by omega)) (by omega)
    obtain ⟨m3, b3⟩ := S.pin.bitDot_magOK (pv := o + T.oS2 + 1) (p := T.K₁ + (q + 1))
      (K := q + 1) (S.pin.pre_bd' (by tomega) (by tomega))
      (hmk (T.K₁ + (q + 1)) (q + 1) (by omega)) (by omega)
    refine ⟨⟨m2, m3, hlt _ ?_⟩, hlt _ ?_, hlt _ ?_⟩ <;>
      (try simp only [mag]) <;> omega
  · have hp1 : (G p1).natAbs ≤ 2 ^ T.V0 := by
      have h := S.hp1
      have : (G p1).natAbs ≤ 2 ^ T.A := by
        have : G p1 ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast h.2
        omega
      exact this.trans (Nat.pow_le_pow_right (by norm_num) (by tomega))
    have hp2 : (G p2).natAbs ≤ 2 ^ T.V0 := by
      have h := S.hp2
      have : (G p2).natAbs ≤ 2 ^ T.A := by
        have : G p2 ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast h.2
        omega
      exact this.trans (Nat.pow_le_pow_right (by norm_num) (by tomega))
    have hKV : T.K₁ + T.K₂ + T.Kh + T.bF ≤ 2 ^ T.V0 :=
      (show T.K₁ + T.K₂ + T.Kh + T.bF ≤ T.V0 by tomega).trans Nat.lt_two_pow_self.le
    have hKC : CoefR.KC Kh r = Kh + CoefR.KF r := rfl
    have hP1W : (G (oPW T q o)).natAbs ≤ 2 ^ T.V0 := by
      rw [S.P1W_val]
      have c1 := S.pin.bsum_bd (TermS.codeOf (T.lab (T.k1 Xn Yn rr))) 0 T.K₁ (by omega)
      have c2 := S.pin.bsum_bd
        (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr))) T.K₁ (q + 1) (by omega)
      have c3 := S.pin.bsum_bd
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
        (T.K₁ + (q + 1)) (q + 1) (by omega)
      have c5 := TmW.TWIn.dotI_bd (CfA.coefFieldsXY Kh r
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
        (if T.k1 Xn Yn rr < T.d then T.xsel Xn rr (T.k1 Xn Yn rr) else 0)
        (if T.k1 Xn Yn rr < T.d then T.xsel Yn rr (T.k1 Xn Yn rr) else 0)) hmask01
      have := TmW.TWIn.natAbs4 (TPar.bsum G (TermS.codeOf (T.lab (T.k1 Xn Yn rr))) 0 T.K₁)
        (TPar.bsum G (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr))) T.K₁
          (q + 1))
        (TPar.bsum G (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
          (T.K₁ + (q + 1)) (q + 1))
        (CfB.dotI (CfA.coefFieldsXY Kh r
          (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
          (if T.k1 Xn Yn rr < T.d then T.xsel Xn rr (T.k1 Xn Yn rr) else 0)
          (if T.k1 Xn Yn rr < T.d then T.xsel Yn rr (T.k1 Xn Yn rr) else 0)) G
          (T.K₁ + TmW.KR q β))
      omega
    have hP2W : (G (oPW T q o + 1)).natAbs ≤ 2 ^ T.V0 := by
      rw [S.P2W_val]
      have c2 := S.pin.bsum_bd (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
        T.K₁ (q + 1) (by omega)
      have c3 := S.pin.bsum_bd (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
        (T.K₁ + (q + 1)) (q + 1) (by omega)
      have c5 := TmW.TWIn.dotI_bd (CfA.coefFieldsXY Kh r
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
        (if T.k2 rr < T.d then T.xsel Xn rr (T.k2 rr) else 0)
        (if T.k2 rr < T.d then T.xsel Yn rr (T.k2 rr) else 0)) hmask01
      have h3 := Int.natAbs_add_le
        (TPar.bsum G (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr))) T.K₁ (q + 1) +
          TPar.bsum G (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
            (T.K₁ + (q + 1)) (q + 1))
        (CfB.dotI (CfA.coefFieldsXY Kh r
          (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
          (if T.k2 rr < T.d then T.xsel Xn rr (T.k2 rr) else 0)
          (if T.k2 rr < T.d then T.xsel Yn rr (T.k2 rr) else 0)) G (T.K₁ + TmW.KR q β))
      have h2 := Int.natAbs_add_le
        (TPar.bsum G (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr))) T.K₁ (q + 1))
        (TPar.bsum G (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
          (T.K₁ + (q + 1)) (q + 1))
      omega
    have h1 : (1 : ℤ).natAbs ≤ 2 ^ T.V0 := by simpa using Nat.one_le_two_pow
    have h0 : (0 : ℤ).natAbs ≤ 2 ^ T.V0 := by simp
    have h41 : T.V0 * 41 < T.W - 1 := by omega
    exact magOK_crude hV _ ⟨⟨CBd_geZ ⟨hp1, h0⟩, CBd_geZ ⟨h0, hp1⟩⟩,
      ⟨⟨⟨CBd_geZ ⟨hp2, h0⟩, CBd_geZ ⟨h0, hp2⟩⟩, hP1W⟩,
        ⟨⟨CBd_geZ ⟨hp2, h1⟩, CBd_geZ ⟨h1, hp2⟩⟩, hP2W⟩⟩⟩
      (lt_of_le_of_lt (Nat.mul_le_mul_left T.V0
        (show _ + 1 ≤ 41 by simp only [size, Prm.eqW, geZ]; omega)) h41)

/-- **The ranges and preconditions of the terminal block with amplitude-coefficient records.** -/
theorem allIn_pre : ∀ y ∈ TermA T q r β Kh pr p1 p2 msrc o, y.AllIn T.W G ∧ y.Pre G := by
  intro y hy
  unfold TermA at hy
  rcases List.mem_append.1 hy with h | h4
  · rcases List.mem_append.1 h with h | h3
    · rcases List.mem_append.1 h with h1 | h2
      · obtain ⟨ex, hex, rfl⟩ := List.mem_map.1 h1
        exact ⟨S.pin.allIn ex hex, trivial⟩
      · exact S.cIn1.allIn_pre y h2
    · exact S.cIn2.allIn_pre y h3
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h4
    exact ⟨S.pW_allIn u.2, trivial⟩

end TWAIn

end TmA

end LinearQuerySynthesis

