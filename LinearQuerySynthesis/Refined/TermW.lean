/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.TermBit
import LinearQuerySynthesis.Refined.CoefWf

/-!
# The terminal block with binary coefficient records

`TmW.TermW`: the terminal block `TmC.Term` of the generator (up to the raw records `(l, d, k)` of
the two terminal words: the selected left ends, lengths, label codes and phase residues), followed
by the parities of the words of `oracleBitWire`: the label code, the binary record fields `l`, `d`,
`k` (each in its own fixed-width field), and the coefficient fields computed by the coefficient
block `CfB.Coef` from `d` and `k`. The record index and gate fields of the prefix (those of the
binary-angle oracle) are computed but not read.

The block is run with the parameters of `TmC.TPar` in which the record width `K₂` is
`K_R + K_F - 1` and the flag precision is `1`, so that the mask bits of the prefix
(`K₁ + K₂ + K_h + 1`) are exactly the mask bits of the new words.

* `kE`: the phase residues `[col][label ≠ fail] k` of the two words; `TermW`.
* `TermW_ok`, `TWIn.allIn_pre`: the block reads earlier words only, and on its inputs every entry
  is in range and meets its precondition; `TermW_size`: its size beyond that of `TmC.Term`.
* **`TWIn.P1W_val`**, **`TWIn.P2W_val`**: the parities of the two new words with the mask; the
  tag selection is word `oPW + 2`.
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace TmW

open SLC SLC.WExp Exec FbC TmC Refined Refined.XC

variable (T : TPar) (q r β Kh : ℕ) (wr wi : ℤ)

/-- The width of the binary record part. -/
abbrev KR : ℕ := (q + 1) + ((q + 1) + β)

/-- The start of the new words. -/
abbrev oK (o : ℕ) : ℕ := o + T.nTerm

/-- The start of the first coefficient block. -/
abbrev oC1 (o : ℕ) : ℕ := oK T o + 2

/-- The start of the second coefficient block. -/
abbrev oC2 (o : ℕ) : ℕ := oC1 T o + CfB.nB q β

/-- The start of the parities. -/
abbrev oPW (o : ℕ) : ℕ := oC2 T q β o + CfB.nB q β

/-- The number of words of the block. -/
abbrev nTW : ℕ := T.nTerm + 2 + 2 * CfB.nB q β + 3

/-- The phase residues of the two words, `[col][label ≠ fail] k`. -/
def kE (o u : ℕ) : WExp :=
  if u = 0 then mul (mul (var (o + 6)) (var (o + T.oS1 + 5))) (var (T.pIdx (T.oA1 o)))
  else mul (mul (var (o + 6)) (var (o + T.oS2 + 4))) (var (T.pIdx (T.oA2 o)))

/-- The parities of the two new words and the tag selection. -/
def pW (p1 p2 o u : ℕ) : WExp :=
  if u = 0 then
    add (add (add (add (TPar.bitDot (o + T.oS1 + 2) 0 T.K₁) (TPar.bitDot (o + T.oS1) T.K₁ (q + 1)))
      (TPar.bitDot (o + T.oS1 + 1) (T.K₁ + (q + 1)) (q + 1)))
      (TPar.bitDot (oK T o) (T.K₁ + (q + 1) + (q + 1)) β))
      (var (CfB.pP q β (oC1 T o)))
  else if u = 1 then
    add (add (add (TPar.bitDot (o + T.oS2) T.K₁ (q + 1))
      (TPar.bitDot (o + T.oS2 + 1) (T.K₁ + (q + 1)) (q + 1)))
      (TPar.bitDot (oK T o + 1) (T.K₁ + (q + 1) + (q + 1)) β))
      (var (CfB.pP q β (oC2 T q β o)))
  else
    mul (Prm.eqW T.W (var p1) (cst 0))
      (add (mul (Prm.eqW T.W (var p2) (cst 0)) (var (oPW T q β o)))
        (mul (Prm.eqW T.W (var p2) (cst 1)) (var (oPW T q β o + 1))))

/-- **The terminal block with binary coefficient records.** -/
def TermW (pr p1 p2 : ℕ) (msrc : ℕ → WExp) (o : ℕ) : List XE :=
  (T.Term pr p1 p2 msrc o).map XE.e ++
    List.ofFn (fun u : Fin 2 => XE.e (kE T o u)) ++
    CfB.Coef T.W q r β Kh wr wi (o + T.oS1 + 1) (oK T o) (T.K₁ + KR q β) (oC1 T o) ++
    CfB.Coef T.W q r β Kh wr wi (o + T.oS2 + 1) (oK T o + 1) (T.K₁ + KR q β) (oC2 T q β o) ++
    List.ofFn (fun u : Fin 3 => XE.e (pW T q β p1 p2 o u))

theorem TermW_length (pr p1 p2 : ℕ) (msrc : ℕ → WExp) (o : ℕ) :
    (TermW T q r β Kh wr wi pr p1 p2 msrc o).length = nTW T q β := by
  simp only [TermW, List.length_append, List.length_map, List.length_ofFn, TPar.Term_length,
    CfB.Coef_length]
  show _ = T.nTerm + 2 + 2 * CfB.nB q β + 3
  omega

/-! ### Well-formedness -/

section Wf

theorem kE_vars {o u : ℕ} (hu : u < 2) : (kE T o u).VarsLt (oK T o + u) := by
  unfold kE
  split_ifs <;> simp only [VarsLt, oK] <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> tomega

theorem pW_vars {p1 p2 o u : ℕ} (hp1 : p1 < o) (hp2 : p2 < o) (hm : T.K₁ + KR q β ≤ o)
    (hu : u < 3) : (pW T q β p1 p2 o u).VarsLt (oPW T q β o + u) := by
  have e1 : oPW T q β o = o + T.nTerm + 2 + 2 * CfB.nB q β := by
    simp only [oPW, oC2, oC1, oK]; ring
  have hT : T.oS1 + 6 ≤ T.nTerm ∧ T.oS2 + 5 ≤ T.nTerm := by tomega
  have hpP1 : CfB.pP q β (oC1 T o) < oPW T q β o := by
    simp only [CfB.pP, CfB.os, CfB.pe, CfB.oL, CfB.nF, oPW, oC2, oC1, oK, CfB.nB]; omega
  have hpP2 : CfB.pP q β (oC2 T q β o) < oPW T q β o + 1 := by
    simp only [CfB.pP, CfB.os, CfB.pe, CfB.oL, CfB.nF, oPW, oC2, oC1, oK, CfB.nB]; omega
  have hkr : KR q β = (q + 1) + ((q + 1) + β) := rfl
  have eK : oK T o = o + T.nTerm := rfl
  unfold pW
  split_ifs with h0 h1
  · simp only [VarsLt]
    refine ⟨⟨⟨⟨TPar.bitDot_vars ?_ ?_, TPar.bitDot_vars ?_ ?_⟩, TPar.bitDot_vars ?_ ?_⟩,
      TPar.bitDot_vars ?_ ?_⟩, ?_⟩ <;> omega
  · simp only [VarsLt]
    refine ⟨⟨⟨TPar.bitDot_vars ?_ ?_, TPar.bitDot_vars ?_ ?_⟩, TPar.bitDot_vars ?_ ?_⟩, ?_⟩ <;>
      omega
  · simp only [VarsLt, Prm.eqW, geZ, and_true, true_and]
    (repeat' apply And.intro) <;> omega

/-- **The terminal block with binary coefficient records reads earlier words only.** -/
theorem TermW_ok {pr p1 p2 : ℕ} {msrc : ℕ → WExp} {o : ℕ} (hpr : pr < o) (hp1 : p1 < o)
    (hp2 : p2 < o) (hm : ∀ j, (msrc j).VarsLt o) (hmask : T.K₁ + T.K₂ + T.Kh + T.bF ≤ o)
    (hbB : 1 ≤ T.bB) (hbF : 1 ≤ T.bF) (hK : T.K₁ + KR q β + (Kh + CoefR.KF r) ≤ o) :
    XLetsOK (TermW T q r β Kh wr wi pr p1 p2 msrc o) o := by
  have hT : T.oS1 + 6 ≤ T.nTerm ∧ T.oS2 + 5 ≤ T.nTerm := by tomega
  unfold TermW
  refine xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨?_, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩
  · intro j hj
    have hj' : j < (T.Term pr p1 p2 msrc o).length := by rwa [List.length_map] at hj
    simp only [List.getElem_map]
    exact T.Term_ok hpr hp1 hp2 hm hmask hbB hbF j hj'
  · rw [List.length_map, TPar.Term_length]
    exact xLetsOK_ofFn.2 fun u => kE_vars T u.2
  · simp only [List.length_append, List.length_map, List.length_ofFn, TPar.Term_length]
    have e : o + (T.nTerm + 2) = oC1 T o := by simp only [oC1, oK]; ring
    rw [e]
    exact CfB.Coef_ok T.W q r β Kh wr wi (by simp only [oC1, oK]; omega)
      (by simp only [oC1, oK]; omega) (by simp only [oC1, oK]; omega)
  · simp only [List.length_append, List.length_map, List.length_ofFn, TPar.Term_length,
      CfB.Coef_length]
    have e : o + (T.nTerm + 2 + CfB.nB q β) = oC2 T q β o := by simp only [oC2, oC1, oK]; ring
    rw [e]
    exact CfB.Coef_ok T.W q r β Kh wr wi (by simp only [oC2, oC1, oK]; omega)
      (by simp only [oC2, oC1, oK]; omega) (by simp only [oC2, oC1, oK]; omega)
  · simp only [List.length_append, List.length_map, List.length_ofFn, TPar.Term_length,
      CfB.Coef_length]
    have e : o + (T.nTerm + 2 + CfB.nB q β + CfB.nB q β) = oPW T q β o := by
      simp only [oPW, oC2, oC1, oK]; ring
    rw [e]
    exact xLetsOK_ofFn.2 fun u => pW_vars T q β hp1 hp2 (by omega) u.2

theorem xletsSize_map_e' (l : List WExp) : xletsSize (l.map XE.e) = letsSize l := by
  simp only [xletsSize, letsSize, List.map_map]
  rfl

theorem pW_size (p1 p2 o u : ℕ) : (pW T q β p1 p2 o u).size ≤ 7 * (T.K₁ + KR q β) + 37 := by
  have b1 := TPar.size_bitDot (o + T.oS1 + 2) 0 T.K₁
  have b2 := TPar.size_bitDot (o + T.oS1) T.K₁ (q + 1)
  have b3 := TPar.size_bitDot (o + T.oS1 + 1) (T.K₁ + (q + 1)) (q + 1)
  have b4 := TPar.size_bitDot (oK T o) (T.K₁ + (q + 1) + (q + 1)) β
  have c2 := TPar.size_bitDot (o + T.oS2) T.K₁ (q + 1)
  have c3 := TPar.size_bitDot (o + T.oS2 + 1) (T.K₁ + (q + 1)) (q + 1)
  have c4 := TPar.size_bitDot (oK T o + 1) (T.K₁ + (q + 1) + (q + 1)) β
  have hkr : KR q β = (q + 1) + ((q + 1) + β) := rfl
  unfold pW
  split_ifs
  · simp only [size]; omega
  · simp only [size]; omega
  · simp only [size, Prm.eqW, geZ]; omega

/-- **The size of the terminal block with binary coefficient records.** -/
theorem TermW_size (pr p1 p2 : ℕ) (msrc : ℕ → WExp) (o : ℕ) :
    xletsSize (TermW T q r β Kh wr wi pr p1 p2 msrc o) ≤
      letsSize (T.Term pr p1 p2 msrc o) + 2 * (43 * q + 49 * β + 7 * Kh + 28 * r + 232) +
        21 * (T.K₁ + KR q β) + 115 := by
  unfold TermW
  simp only [xletsSize_append, xletsSize_map_e', xletsSize_ofFn]
  have h1 := CfB.Coef_size T.W q r β Kh wr wi (o + T.oS1 + 1) (oK T o) (T.K₁ + KR q β) (oC1 T o)
  have h2 := CfB.Coef_size T.W q r β Kh wr wi (o + T.oS2 + 1) (oK T o + 1) (T.K₁ + KR q β)
    (oC2 T q β o)
  have h3 : ∑ u : Fin 2, (XE.e (kE T o u)).size ≤ 2 * 2 := by
    calc _ ≤ ∑ _u : Fin 2, 2 := Finset.sum_le_sum fun u _ => by
          show (kE T o u).size ≤ 2
          unfold kE; split_ifs <;> simp [size]
      _ = _ := by simp
  have h4 : ∑ u : Fin 3, (XE.e (pW T q β p1 p2 o u)).size ≤ 3 * (7 * (T.K₁ + KR q β) + 37) := by
    calc _ ≤ ∑ _u : Fin 3, (7 * (T.K₁ + KR q β) + 37) :=
          Finset.sum_le_sum fun u _ => pW_size T q β p1 p2 o u
      _ = _ := by simp
  omega

end Wf

/-- The prefix of a fixed point of the block is a fixed point of `TmC.Term`. -/
theorem TermW_fix_term {G : ℕ → ℤ} {pr p1 p2 : ℕ} {msrc : ℕ → WExp} {o : ℕ}
    (h : XIsFix (TermW T q r β Kh wr wi pr p1 p2 msrc o) G o) : IsFix (T.Term pr p1 p2 msrc o) G o := by
  have h1 := h.left.left.left.left
  intro j hj
  have := h1 j (by rw [List.length_map]; exact hj)
  simpa only [List.getElem_map, XE.eval] using this

/-! ### The values -/

/-- **The inputs of the terminal block with binary coefficient records**: a fixed point of the
block, the inputs of the prefix `TmC.Term` (`TIn`), the record and phase widths of the block's
parameters, the root of the coefficient block, and the word length. -/
structure TWIn (pr p1 p2 : ℕ) (msrc : ℕ → WExp) (o : ℕ) (G : ℕ → ℤ) (rr : ℕ)
    (Xn Yn : ℕ → ℕ → ℤ) : Prop where
  fix : XIsFix (TermW T q r β Kh wr wi pr p1 p2 msrc o) G o
  tin : T.TIn pr p1 p2 msrc o G rr Xn Yn
  hq : T.qQ = q
  hβ : T.bB = β
  hK : T.K₂ + T.Kh + T.bF = KR q β + (Kh + CoefR.KF r)
  hw : (rootQ (CfB.bP r β) β).re = (wr : ℚ) / 2 ^ CfB.bP r β ∧
    (rootQ (CfB.bP r β) β).im = (wi : ℚ) / 2 ^ CfB.bP r β
  hKh : q < 2 ^ Kh
  hWc : 4 * CfB.bP r β + 2 * r + 3 * q + 3 * Kh + 60 < T.W - 1

namespace TWIn

variable {T q r β Kh wr wi} {pr p1 p2 : ℕ} {msrc : ℕ → WExp} {o : ℕ} {G : ℕ → ℤ} {rr : ℕ}
  {Xn Yn : ℕ → ℕ → ℤ} (S : TWIn T q r β Kh wr wi pr p1 p2 msrc o G rr Xn Yn)
include S

theorem fixK (u : ℕ) (hu : u < 2) : G (oK T o + u) = (kE T o u).eval G := by
  have h := S.fix.left.left.left.right
  simp only [List.length_map, TPar.Term_length] at h
  have := h.ofFn ⟨u, hu⟩
  simpa [XE.eval] using this

theorem fixP (u : ℕ) (hu : u < 3) : G (oPW T q β o + u) = (pW T q β p1 p2 o u).eval G := by
  have h := S.fix.right
  simp only [List.length_append, List.length_map, List.length_ofFn, TPar.Term_length,
    CfB.Coef_length] at h
  have := h.ofFn ⟨u, hu⟩
  simp only [XE.eval] at this
  rw [← this]
  congr 1
  simp only [oPW, oC2, oC1, oK]
  omega

/-- The phase residue of the first word. -/
theorem k1_val : G (oK T o) = (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)) : ℤ) := by
  have := S.fixK 0 (by norm_num)
  rw [add_zero, kE, ite_eq_left rfl] at this
  simp only [eval] at this
  rw [this, S.tin.ph1_val]

/-- The phase residue of the second word. -/
theorem k2_val : G (oK T o + 1) = (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k2 rr)) : ℤ) := by
  have := S.fixK 1 (by norm_num)
  rw [kE, ite_eq_right (by norm_num)] at this
  simp only [eval] at this
  rw [this, S.tin.ph2_val]

theorem len1_eq : G (o + T.oS1 + 1) =
    (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)) : ℤ) := by
  rw [S.tin.len1_val, T.lenOf_lab Xn Yn rr (T.k1_le Xn Yn rr)]

theorem len2_eq : G (o + T.oS2 + 1) =
    (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)) : ℤ) := by
  rw [S.tin.len2_val, T.lenOf_lab Xn Yn rr (T.k2_le rr)]

theorem left1_eq : G (o + T.oS1) =
    (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)) : ℤ) := by
  rw [S.tin.left1_val, T.leftOf_lab Xn Yn rr (T.k1_le Xn Yn rr)]

theorem left2_eq : G (o + T.oS2) =
    (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)) : ℤ) := by
  rw [S.tin.left2_val, T.leftOf_lab Xn Yn rr (T.k2_le rr)]

theorem lenOf_le' (x : Fin T.d ⊕ Unit) :
    TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) x ≤ 2 ^ q := by
  rw [← S.hq]
  exact TermS.lenOf_le _ (fun i => by unfold TPar.msG; positivity) S.tin.hS x

theorem phOf_lt' (x : Fin T.d ⊕ Unit) : TermS.phOf (T.phG Xn Yn rr) x < 2 ^ β := by
  rw [← S.hβ]
  rcases x with i | u
  · show T.phG Xn Yn rr i < 2 ^ T.bB
    unfold TPar.phG
    split_ifs
    · unfold angleIdx; exact Nat.mod_lt _ (by positivity)
    · positivity
  · simp [TermS.phOf]

theorem mask01 {i : ℕ} (hi : i < Kh + CoefR.KF r) :
    G (T.K₁ + KR q β + i) = 0 ∨ G (T.K₁ + KR q β + i) = 1 := by
  have h := S.tin.hmask (T.K₁ + KR q β + i) (by have := S.hK; omega)
  omega

/-- The inputs of the first coefficient block. -/
theorem cIn1 : CfB.CIn T.W q r β Kh wr wi (o + T.oS1 + 1) (oK T o) (T.K₁ + KR q β) (oC1 T o) G
    (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
    (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k1 Xn Yn rr))) where
  fix := by
    have h := S.fix.left.left.right
    simp only [List.length_append, List.length_map, List.length_ofFn, TPar.Term_length] at h
    exact h
  hd := S.len1_eq
  hk := S.k1_val
  hdQ := S.lenOf_le' _
  hkB := S.phOf_lt' _
  hm i hi := S.mask01 hi
  hw := S.hw
  hKh := S.hKh
  hW := S.hWc

/-- The inputs of the second coefficient block. -/
theorem cIn2 : CfB.CIn T.W q r β Kh wr wi (o + T.oS2 + 1) (oK T o + 1) (T.K₁ + KR q β)
    (oC2 T q β o) G (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
    (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k2 rr))) where
  fix := by
    have h := S.fix.left.right
    simp only [List.length_append, List.length_map, List.length_ofFn, TPar.Term_length,
      CfB.Coef_length] at h
    have e : o + (T.nTerm + 2 + CfB.nB q β) = oC2 T q β o := by simp only [oC2, oC1, oK]; omega
    rw [e] at h
    exact h
  hd := S.len2_eq
  hk := S.k2_val
  hdQ := S.lenOf_le' _
  hkB := S.phOf_lt' _
  hm i hi := S.mask01 hi
  hw := S.hw
  hKh := S.hKh
  hW := S.hWc

/-- **The parity of the first word** of `oracleBitWire` with the mask: the label code, the binary
record fields, and the coefficient fields of its length and phase residue. -/
theorem P1W_val : G (oPW T q β o) =
    TPar.bsum G (TermS.codeOf (T.lab (T.k1 Xn Yn rr))) 0 T.K₁ +
      TPar.bsum G (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr))) T.K₁ (q + 1) +
      TPar.bsum G (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr))) (T.K₁ + (q + 1))
        (q + 1) +
      TPar.bsum G (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k1 Xn Yn rr))) (T.K₁ + (q + 1) + (q + 1)) β +
      CfB.dotI (CoefR.coefFields Kh r β (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
        (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))) G (T.K₁ + KR q β) := by
  have := S.fixP 0 (by norm_num)
  rw [add_zero, pW, ite_eq_left rfl] at this
  simp only [eval] at this
  rw [this, S.tin.bitDot_val (v := TermS.codeOf (T.lab (T.k1 Xn Yn rr)))
      (by rw [S.tin.code1_val, T.codeOf_lab (T.k1_le Xn Yn rr)]),
    S.tin.bitDot_val S.left1_eq, S.tin.bitDot_val S.len1_eq, S.tin.bitDot_val S.k1_val,
    S.cIn1.par_val]

/-- **The parity of the second word.** -/
theorem P2W_val : G (oPW T q β o + 1) =
    TPar.bsum G (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr))) T.K₁ (q + 1) +
      TPar.bsum G (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr))) (T.K₁ + (q + 1))
        (q + 1) +
      TPar.bsum G (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k2 rr))) (T.K₁ + (q + 1) + (q + 1)) β +
      CfB.dotI (CoefR.coefFields Kh r β (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
        (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k2 rr)))) G (T.K₁ + KR q β) := by
  have := S.fixP 1 (by norm_num)
  rw [pW, ite_eq_right (by norm_num), ite_eq_left rfl] at this
  simp only [eval] at this
  rw [this, S.tin.bitDot_val S.left2_eq, S.tin.bitDot_val S.len2_eq, S.tin.bitDot_val S.k2_val,
    S.cIn2.par_val]

/-- **The tag selection**: `[p₁ = 0] ([p₂ = 0] P₁ + [p₂ = 1] P₂)`. -/
theorem sel_val : G (oPW T q β o + 2) =
    (if G p1 = 0 then 1 else 0) * ((if G p2 = 0 then 1 else 0) * G (oPW T q β o) +
      (if G p2 = 1 then 1 else 0) * G (oPW T q β o + 1)) := by
  rw [S.fixP 2 (by norm_num), pW, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  have hn : ∀ {x : ℤ} {N : ℕ}, 0 ≤ x → x ≤ (N : ℤ) → x.natAbs ≤ N := fun h0 h1 => by omega
  have hp1 : (G p1).natAbs ≤ 2 ^ T.A := hn S.tin.hp1.1 (by exact_mod_cast S.tin.hp1.2)
  have hp2 : (G p2).natAbs ≤ 2 ^ T.A := hn S.tin.hp2.1 (by exact_mod_cast S.tin.hp2.2)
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
  rw [S.tin.eqv (a := G p1) (b := 0) rfl rfl (by rw [sub_zero]; omega),
    S.tin.eqv (a := G p2) (b := 0) rfl rfl (by rw [sub_zero]; omega),
    S.tin.eqv (a := G p2) (b := 1) rfl rfl (by omega)]

/-! #### The ranges -/

omit S in
theorem natAbs4 (a b c d : ℤ) : (a + b + c + d).natAbs ≤ a.natAbs + b.natAbs + c.natAbs + d.natAbs :=
  (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right ((Int.natAbs_add_le _ _).trans
    (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)) _)

omit S in
theorem natAbs5 (a b c d e : ℤ) :
    (a + b + c + d + e).natAbs ≤ a.natAbs + b.natAbs + c.natAbs + d.natAbs + e.natAbs :=
  (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (natAbs4 a b c d) _)

theorem kE_allIn {u : ℕ} (hu : u < 2) : (kE T o u).AllIn T.W G := by
  have _ := hu  -- not needed by this proof; kept in the statement
  have hW := S.tin.hWang
  have hp := S.tin.hprec
  have h10 : 10 * (T.bB + 1) ≤ (T.prec + 3) * (T.bB + 1) := Nat.mul_le_mul_right _ (by omega)
  have h1 : (1 : ℤ) ≤ 2 ^ T.bB := one_le_pow₀ (by norm_num)
  have hcv : |G (o + 6)| ≤ 2 ^ T.bB := by
    rw [S.tin.cv_val]; split_ifs
    · rw [abs_one]; exact h1
    · simp
  have hn1 : |G (o + T.oS1 + 5)| ≤ 2 ^ T.bB := by
    rw [S.tin.nf1_val]; split_ifs
    · rw [abs_one]; exact h1
    · simp
  have hn2 : |G (o + T.oS2 + 4)| ≤ 2 ^ T.bB := by
    rw [S.tin.nf2_val]; split_ifs
    · rw [abs_one]; exact h1
    · simp
  have hi1 : |G (T.pIdx (T.oA1 o))| ≤ 2 ^ T.bB := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast S.tin.idx1_bd
  have hi2 : |G (T.pIdx (T.oA2 o))| ≤ 2 ^ T.bB := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast S.tin.idx2_bd
  unfold kE
  split_ifs
  · exact (CfB.BV.ml (CfB.BV.ml (CfB.BV.vr hcv) (CfB.BV.vr hn1)) (CfB.BV.vr hi1)).allIn (by omega)
  · exact (CfB.BV.ml (CfB.BV.ml (CfB.BV.vr hcv) (CfB.BV.vr hn2)) (CfB.BV.vr hi2)).allIn (by omega)

omit S in
theorem dotI_bd {n : ℕ} (w : Fin n → ZMod 2) {pm : ℕ}
    (hm : ∀ i < n, 0 ≤ G (pm + i) ∧ G (pm + i) ≤ 1) : (CfB.dotI w G pm).natAbs ≤ n := by
  unfold CfB.dotI
  have h : ∀ i : Fin n, |((w i).val : ℤ) * G (pm + i)| ≤ 1 := by
    intro i
    obtain ⟨h0, h1⟩ := hm i i.2
    have hv : (w i).val < 2 := ZMod.val_lt (w i)
    rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg (by positivity)]
    have : ((w i).val : ℤ) ≤ 1 := by exact_mod_cast (by omega : (w i).val ≤ 1)
    nlinarith
  have h2 := Finset.abs_sum_le_sum_abs (fun i : Fin n => ((w i).val : ℤ) * G (pm + i))
    Finset.univ
  have h3 : ∑ i : Fin n, |((w i).val : ℤ) * G (pm + i)| ≤ ∑ _i : Fin n, (1 : ℤ) :=
    Finset.sum_le_sum fun i _ => h i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h3
  have h4 := h2.trans h3
  rw [Int.abs_eq_natAbs] at h4
  exact_mod_cast h4

theorem pW_allIn {u : ℕ} (hu : u < 3) : (pW T q β p1 p2 o u).AllIn T.W G := by
  have _ := hu  -- not needed by this proof; kept in the statement
  have hKC : CoefR.KC Kh r = Kh + CoefR.KF r := rfl
  have hV : 1 ≤ T.V0 := by tomega
  have hW := S.tin.hWc
  have hKK : T.K₁ + T.K₂ + T.Kh + T.bF =
      T.K₁ + (q + 1) + (q + 1) + β + (Kh + CoefR.KF r) := by
    have := S.hK; simp only [KR] at this; omega
  have hab : ∀ u, |G u| ≤ ((fun v => (G v).natAbs) u : ℤ) := fun u => by
    simp only [Int.natCast_natAbs, le_refl]
  apply allIn_of_magOK' hab
  have hmk : ∀ p K, p + K ≤ T.K₁ + T.K₂ + T.Kh + T.bF → ∀ m < K,
      (G (p + m)).natAbs ≤ 2 ^ T.V0 := fun p K h m hm => S.tin.mask_bd (by omega)
  have hlt : ∀ x : ℕ, x ≤ (T.K₁ + T.K₂ + T.Kh + T.bF) * 2 ^ (T.V0 * (6 + 1)) →
      x < 2 ^ (T.W - 1) :=
    fun x hx => lt_of_le_of_lt hx (S.tin.pow_lt_W (by omega) 6 (by norm_num))
  have hX1 : 1 ≤ 2 ^ (T.V0 * (6 + 1)) := Nat.one_le_two_pow
  have e : (T.K₁ + T.K₂ + T.Kh + T.bF) * 2 ^ (T.V0 * (6 + 1)) =
      T.K₁ * 2 ^ (T.V0 * (6 + 1)) + (q + 1) * 2 ^ (T.V0 * (6 + 1)) +
        (q + 1) * 2 ^ (T.V0 * (6 + 1)) + β * 2 ^ (T.V0 * (6 + 1)) +
        (Kh + CoefR.KF r) * 2 ^ (T.V0 * (6 + 1)) := by rw [hKK]; ring
  have hβV : β ≤ T.V0 := by rw [← S.hβ]; tomega
  have hk1 : (G (oK T o)).natAbs ≤ 2 ^ T.V0 := by
    rw [S.k1_val, Int.natAbs_natCast]
    exact (S.phOf_lt' _).le.trans (Nat.pow_le_pow_right (by norm_num) hβV)
  have hk2 : (G (oK T o + 1)).natAbs ≤ 2 ^ T.V0 := by
    rw [S.k2_val, Int.natAbs_natCast]
    exact (S.phOf_lt' _).le.trans (Nat.pow_le_pow_right (by norm_num) hβV)
  have hmask01 : ∀ i < Kh + CoefR.KF r,
      0 ≤ G (T.K₁ + KR q β + i) ∧ G (T.K₁ + KR q β + i) ≤ 1 := fun i hi => by
    rcases S.mask01 hi with h | h <;> rw [h] <;> norm_num
  have hP1 : (G (CfB.pP q β (oC1 T o))).natAbs ≤ Kh + CoefR.KF r := by
    rw [S.cIn1.par_val]; exact dotI_bd _ hmask01
  have hP2 : (G (CfB.pP q β (oC2 T q β o))).natAbs ≤ Kh + CoefR.KF r := by
    rw [S.cIn2.par_val]; exact dotI_bd _ hmask01
  have hPX : Kh + CoefR.KF r ≤ (Kh + CoefR.KF r) * 2 ^ (T.V0 * (6 + 1)) :=
    Nat.le_mul_of_pos_right _ hX1
  unfold pW
  split_ifs with h0 h1
  · obtain ⟨m1, b1⟩ := S.tin.bitDot_magOK (pv := o + T.oS1 + 2) (p := 0) (K := T.K₁)
      (S.tin.pre_bd' (by tomega) (by tomega)) (hmk 0 T.K₁ (by omega)) (by omega)
    obtain ⟨m2, b2⟩ := S.tin.bitDot_magOK (pv := o + T.oS1) (p := T.K₁) (K := q + 1)
      (S.tin.pre_bd' (by tomega) (by tomega)) (hmk T.K₁ (q + 1) (by omega)) (by omega)
    obtain ⟨m3, b3⟩ := S.tin.bitDot_magOK (pv := o + T.oS1 + 1) (p := T.K₁ + (q + 1))
      (K := q + 1) (S.tin.pre_bd' (by tomega) (by tomega))
      (hmk (T.K₁ + (q + 1)) (q + 1) (by omega)) (by omega)
    obtain ⟨m4, b4⟩ := S.tin.bitDot_magOK (pv := oK T o) (p := T.K₁ + (q + 1) + (q + 1))
      (K := β) hk1 (hmk (T.K₁ + (q + 1) + (q + 1)) β (by omega)) (by omega)
    refine ⟨⟨⟨⟨m1, m2, hlt _ ?_⟩, m3, hlt _ ?_⟩, m4, hlt _ ?_⟩, hlt _ ?_, hlt _ ?_⟩ <;>
      (try simp only [mag]) <;> omega
  · obtain ⟨m2, b2⟩ := S.tin.bitDot_magOK (pv := o + T.oS2) (p := T.K₁) (K := q + 1)
      (S.tin.pre_bd' (by tomega) (by tomega)) (hmk T.K₁ (q + 1) (by omega)) (by omega)
    obtain ⟨m3, b3⟩ := S.tin.bitDot_magOK (pv := o + T.oS2 + 1) (p := T.K₁ + (q + 1))
      (K := q + 1) (S.tin.pre_bd' (by tomega) (by tomega))
      (hmk (T.K₁ + (q + 1)) (q + 1) (by omega)) (by omega)
    obtain ⟨m4, b4⟩ := S.tin.bitDot_magOK (pv := oK T o + 1) (p := T.K₁ + (q + 1) + (q + 1))
      (K := β) hk2 (hmk (T.K₁ + (q + 1) + (q + 1)) β (by omega)) (by omega)
    refine ⟨⟨⟨m2, m3, hlt _ ?_⟩, m4, hlt _ ?_⟩, hlt _ ?_, hlt _ ?_⟩ <;>
      (try simp only [mag]) <;> omega
  · have hp1 : (G p1).natAbs ≤ 2 ^ T.V0 := by
      have h := S.tin.hp1
      have : (G p1).natAbs ≤ 2 ^ T.A := by
        have : G p1 ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast h.2
        omega
      exact this.trans (Nat.pow_le_pow_right (by norm_num) (by tomega))
    have hp2 : (G p2).natAbs ≤ 2 ^ T.V0 := by
      have h := S.tin.hp2
      have : (G p2).natAbs ≤ 2 ^ T.A := by
        have : G p2 ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast h.2
        omega
      exact this.trans (Nat.pow_le_pow_right (by norm_num) (by tomega))
    have hKV : T.K₁ + T.K₂ + T.Kh + T.bF ≤ 2 ^ T.V0 :=
      (show T.K₁ + T.K₂ + T.Kh + T.bF ≤ T.V0 by tomega).trans Nat.lt_two_pow_self.le
    have hP1W : (G (oPW T q β o)).natAbs ≤ 2 ^ T.V0 := by
      rw [S.P1W_val]
      have c1 := S.tin.bsum_bd (TermS.codeOf (T.lab (T.k1 Xn Yn rr))) 0 T.K₁ (by omega)
      have c2 := S.tin.bsum_bd (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
        T.K₁ (q + 1) (by omega)
      have c3 := S.tin.bsum_bd (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
        (T.K₁ + (q + 1)) (q + 1) (by omega)
      have c4 := S.tin.bsum_bd (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
        (T.K₁ + (q + 1) + (q + 1)) β (by omega)
      have c5 := dotI_bd (CoefR.coefFields Kh r β
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
        (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))) hmask01
      have := natAbs5 (TPar.bsum G (TermS.codeOf (T.lab (T.k1 Xn Yn rr))) 0 T.K₁)
        (TPar.bsum G (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr))) T.K₁ (q + 1))
        (TPar.bsum G (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
          (T.K₁ + (q + 1)) (q + 1))
        (TPar.bsum G (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
          (T.K₁ + (q + 1) + (q + 1)) β)
        (CfB.dotI (CoefR.coefFields Kh r β
          (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))
          (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k1 Xn Yn rr)))) G (T.K₁ + KR q β))
      omega
    have hP2W : (G (oPW T q β o + 1)).natAbs ≤ 2 ^ T.V0 := by
      rw [S.P2W_val]
      have c2 := S.tin.bsum_bd (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
        T.K₁ (q + 1) (by omega)
      have c3 := S.tin.bsum_bd (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
        (T.K₁ + (q + 1)) (q + 1) (by omega)
      have c4 := S.tin.bsum_bd (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k2 rr)))
        (T.K₁ + (q + 1) + (q + 1)) β (by omega)
      have c5 := dotI_bd (CoefR.coefFields Kh r β
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
        (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k2 rr)))) hmask01
      have := natAbs4
        (TPar.bsum G (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr))) T.K₁ (q + 1))
        (TPar.bsum G (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
          (T.K₁ + (q + 1)) (q + 1))
        (TPar.bsum G (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k2 rr)))
          (T.K₁ + (q + 1) + (q + 1)) β)
        (CfB.dotI (CoefR.coefFields Kh r β
          (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn rr) (T.lab (T.k2 rr)))
          (TermS.phOf (T.phG Xn Yn rr) (T.lab (T.k2 rr)))) G (T.K₁ + KR q β))
      omega
    have h1 : (1 : ℤ).natAbs ≤ 2 ^ T.V0 := by simpa using Nat.one_le_two_pow
    have h0 : (0 : ℤ).natAbs ≤ 2 ^ T.V0 := by simp
    have h41 : T.V0 * 41 < T.W - 1 := by omega
    exact magOK_crude hV _ ⟨⟨CBd_geZ ⟨hp1, h0⟩, CBd_geZ ⟨h0, hp1⟩⟩,
      ⟨⟨⟨CBd_geZ ⟨hp2, h0⟩, CBd_geZ ⟨h0, hp2⟩⟩, hP1W⟩, ⟨⟨CBd_geZ ⟨hp2, h1⟩, CBd_geZ ⟨h1, hp2⟩⟩, hP2W⟩⟩⟩
      (lt_of_le_of_lt (Nat.mul_le_mul_left T.V0
        (show _ + 1 ≤ 41 by simp only [size, Prm.eqW, geZ]; omega)) h41)

/-- **The ranges and preconditions of the terminal block with binary coefficient records.** -/
theorem allIn_pre : ∀ y ∈ TermW T q r β Kh wr wi pr p1 p2 msrc o, y.AllIn T.W G ∧ y.Pre G := by
  intro y hy
  simp only [TermW, List.mem_append, List.mem_map, List.mem_ofFn] at hy
  rcases hy with ((((⟨ex, hex, rfl⟩ | ⟨u, rfl⟩) | h3) | h4) | ⟨u, rfl⟩)
  · exact ⟨S.tin.allIn ex hex, trivial⟩
  · exact ⟨S.kE_allIn u.2, trivial⟩
  · exact S.cIn1.allIn_pre y h3
  · exact S.cIn2.allIn_pre y h4
  · exact ⟨S.pW_allIn u.2, trivial⟩

end TWIn

end TmW

end LinearQuerySynthesis
