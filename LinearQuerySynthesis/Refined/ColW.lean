/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ColRangeZ
import LinearQuerySynthesis.Refined.CoefWf
import LinearQuerySynthesis.Refined.TermW

/-!
# The column-word block with binary coefficient records

`ClW.ColW`: the column-word block `ClC.CPar.Col` of the generator (up to the raw records
`(l, d, k)` of the two column words: the selected left ends, lengths, label codes and phase
residues), followed by the parities of the words of `oracleBitWire`: the label code, the binary
record fields `l`, `d`, `k` (each in its own fixed-width field), and the coefficient fields
computed by the coefficient block `CfB.Coef` from `d` and `k`. The record index and gate fields of
the prefix (those of the binary-angle oracle) are computed but not read.

The block is run with the parameters of `ClC.CPar` in which the record width `K₂` is
`K_R + K_F - 1` and the flag precision is `1`, so that the mask bits of the prefix
(`K₁ + K₂ + K_h + 1`) are exactly the mask bits of the new words.

* `kE`: the phase residues `flag · idx` of the two words; `ColW`;
* `ColW_ok`, `CWIn.allIn_pre`: the block reads earlier words only, and on its inputs every entry
  is in range and meets its precondition; `ColW_size`: its size beyond that of `ClC.CPar.Col`;
* **`CWIn.P1W_val`**, **`CWIn.P2W_val`**: the parities of the two new words with the mask.
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace ClW

open SLC SLC.WExp Exec FbC ClC Refined Refined.XC

variable (C : CPar) (q r β Kh : ℕ) (wr wi : ℤ)

/-- The width of the binary record part. -/
abbrev KR : ℕ := (q + 1) + ((q + 1) + β)

/-- The start of the new words. -/
abbrev oK (o : ℕ) : ℕ := o + C.nCol

/-- The start of the first coefficient block. -/
abbrev oC1 (o : ℕ) : ℕ := oK C o + 2

/-- The start of the second coefficient block. -/
abbrev oC2 (o : ℕ) : ℕ := oC1 C o + CfB.nB q β

/-- The start of the parities. -/
abbrev oPW (o : ℕ) : ℕ := oC2 C q β o + CfB.nB q β

/-- The number of words of the block. -/
abbrev nCW : ℕ := C.nCol + 2 + 2 * CfB.nB q β + 2

/-- The phase residues of the two words, `flag · idx`. -/
def kE (o u : ℕ) : WExp :=
  if u = 0 then mul (var (C.sP o 6)) (var (C.pIdx (C.oA1 o)))
  else mul (var (C.sP o 12)) (var (C.pIdx (C.oA2 o)))

/-- The parities of the two new words. -/
def parE (o u : ℕ) : WExp :=
  if u = 0 then
    add (add (add (add (TmC.TPar.bitDot (C.sP o 0) 0 C.K₁)
      (TmC.TPar.bitDot (C.sP o 1) C.K₁ (q + 1)))
      (TmC.TPar.bitDot (C.sP o 3) (C.K₁ + (q + 1)) (q + 1)))
      (TmC.TPar.bitDot (oK C o) (C.K₁ + (q + 1) + (q + 1)) β))
      (var (CfB.pP q β (oC1 C o)))
  else
    add (add (add (TmC.TPar.bitDot (C.sP o 7) C.K₁ (q + 1))
      (TmC.TPar.bitDot (C.sP o 9) (C.K₁ + (q + 1)) (q + 1)))
      (TmC.TPar.bitDot (oK C o + 1) (C.K₁ + (q + 1) + (q + 1)) β))
      (var (CfB.pP q β (oC2 C q β o)))

/-- **The column-word block with binary coefficient records.** -/
def ColW (pq pρ pκ pW pB o : ℕ) : List XE :=
  (C.Col pq pρ pκ pW pB o).map XE.e ++
    List.ofFn (fun u : Fin 2 => XE.e (kE C o u)) ++
    CfB.Coef C.W q r β Kh wr wi (C.sP o 3) (oK C o) (C.K₁ + KR q β) (oC1 C o) ++
    CfB.Coef C.W q r β Kh wr wi (C.sP o 9) (oK C o + 1) (C.K₁ + KR q β) (oC2 C q β o) ++
    List.ofFn (fun u : Fin 2 => XE.e (parE C q β o u))

theorem ColW_length (pq pρ pκ pW pB o : ℕ) :
    (ColW C q r β Kh wr wi pq pρ pκ pW pB o).length = nCW C q β := by
  simp only [ColW, List.length_append, List.length_map, List.length_ofFn, CPar.Col_length,
    CfB.Coef_length]
  show _ = C.nCol + 2 + 2 * CfB.nB q β + 2
  omega

/-! ### Well-formedness -/

section Wf

theorem kE_vars {o u : ℕ} (hu : u < 2) : (kE C o u).VarsLt (oK C o + u) := by
  unfold kE
  split_ifs <;> simp only [VarsLt, oK] <;> refine ⟨?_, ?_⟩ <;> comega

theorem parE_vars {o u : ℕ} (hm : C.K₁ + KR q β ≤ o) (hu : u < 2) :
    (parE C q β o u).VarsLt (oPW C q β o + u) := by
  have hm' : C.K₁ + ((q + 1) + ((q + 1) + β)) ≤ o := hm
  have e1 : oPW C q β o = o + C.nCol + 2 + 2 * CfB.nB q β := by
    simp only [oPW, oC2, oC1, oK]; ring
  have hS : C.oS + 13 ≤ C.nCol := by comega
  have hpP1 : CfB.pP q β (oC1 C o) < oPW C q β o := by
    simp only [CfB.pP, CfB.os, CfB.pe, CfB.oL, CfB.nF, oPW, oC2, oC1, oK, CfB.nB]; omega
  have hpP2 : CfB.pP q β (oC2 C q β o) < oPW C q β o + 1 := by
    simp only [CfB.pP, CfB.os, CfB.pe, CfB.oL, CfB.nF, oPW, oC2, oC1, oK, CfB.nB]; omega
  have hkr : KR q β = (q + 1) + ((q + 1) + β) := rfl
  have eK : oK C o = o + C.nCol := rfl
  have es : ∀ j, C.sP o j = o + C.oS + j := fun j => rfl
  unfold parE
  split_ifs with h0
  · simp only [VarsLt]
    refine ⟨⟨⟨⟨TmC.TPar.bitDot_vars ?_ ?_, TmC.TPar.bitDot_vars ?_ ?_⟩,
      TmC.TPar.bitDot_vars ?_ ?_⟩, TmC.TPar.bitDot_vars ?_ ?_⟩, ?_⟩ <;> (try simp only [es, oK, oPW, oC2, oC1] at *) <;> omega
  · simp only [VarsLt]
    refine ⟨⟨⟨TmC.TPar.bitDot_vars ?_ ?_, TmC.TPar.bitDot_vars ?_ ?_⟩,
      TmC.TPar.bitDot_vars ?_ ?_⟩, ?_⟩ <;> (try simp only [es, oK, oPW, oC2, oC1] at *) <;> omega

/-- **The column-word block with binary coefficient records reads earlier words only.** -/
theorem ColW_ok {pq pρ pκ pW pB o : ℕ} (hpq : pq < o) (hpρ : pρ < o) (hpκ : pκ < o)
    (hpW : ∀ p < C.d, ∀ c < C.d, ∀ q' < 2, C.wP pW p c q' < o)
    (hpB : ∀ j < C.s, ∀ i < C.K, C.bP pB j i < o)
    (hmask : C.K₁ + C.K₂ + C.Kh + C.bF ≤ o) (hbF : 1 ≤ C.bF)
    (hK : C.K₁ + KR q β + (Kh + CoefR.KF r) ≤ o) :
    XLetsOK (ColW C q r β Kh wr wi pq pρ pκ pW pB o) o := by
  have hS : C.oS + 13 ≤ C.nCol := by comega
  have es : ∀ j, C.sP o j = o + C.oS + j := fun j => rfl
  unfold ColW
  refine xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨?_, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩
  · intro j hj
    have hj' : j < (C.Col pq pρ pκ pW pB o).length := by rwa [List.length_map] at hj
    simp only [List.getElem_map]
    exact C.Col_ok hpq hpρ hpκ hpW hpB hmask hbF j hj'
  · rw [List.length_map, CPar.Col_length]
    exact xLetsOK_ofFn.2 fun u => kE_vars C u.2
  · simp only [List.length_append, List.length_map, List.length_ofFn, CPar.Col_length]
    have e : o + (C.nCol + 2) = oC1 C o := by simp only [oC1, oK]; ring
    rw [e]
    exact CfB.Coef_ok C.W q r β Kh wr wi (by simp only [oC1, oK]; rw [es]; omega)
      (by simp only [oC1, oK]; omega) (by simp only [oC1, oK]; omega)
  · simp only [List.length_append, List.length_map, List.length_ofFn, CPar.Col_length,
      CfB.Coef_length]
    have e : o + (C.nCol + 2 + CfB.nB q β) = oC2 C q β o := by simp only [oC2, oC1, oK]; ring
    rw [e]
    exact CfB.Coef_ok C.W q r β Kh wr wi (by simp only [oC2, oC1, oK]; rw [es]; omega)
      (by simp only [oC2, oC1, oK]; omega) (by simp only [oC2, oC1, oK]; omega)
  · simp only [List.length_append, List.length_map, List.length_ofFn, CPar.Col_length,
      CfB.Coef_length]
    have e : o + (C.nCol + 2 + CfB.nB q β + CfB.nB q β) = oPW C q β o := by
      simp only [oPW, oC2, oC1, oK]; ring
    rw [e]
    exact xLetsOK_ofFn.2 fun u => parE_vars C q β (by omega) u.2

theorem parE_size (o u : ℕ) : (parE C q β o u).size ≤ 7 * (C.K₁ + KR q β) + 37 := by
  have b1 := TmC.TPar.size_bitDot (C.sP o 0) 0 C.K₁
  have b2 := TmC.TPar.size_bitDot (C.sP o 1) C.K₁ (q + 1)
  have b3 := TmC.TPar.size_bitDot (C.sP o 3) (C.K₁ + (q + 1)) (q + 1)
  have b4 := TmC.TPar.size_bitDot (oK C o) (C.K₁ + (q + 1) + (q + 1)) β
  have c2 := TmC.TPar.size_bitDot (C.sP o 7) C.K₁ (q + 1)
  have c3 := TmC.TPar.size_bitDot (C.sP o 9) (C.K₁ + (q + 1)) (q + 1)
  have c4 := TmC.TPar.size_bitDot (oK C o + 1) (C.K₁ + (q + 1) + (q + 1)) β
  have hkr : KR q β = (q + 1) + ((q + 1) + β) := rfl
  unfold parE
  split_ifs
  · simp only [size]; omega
  · simp only [size]; omega

/-- **The size of the column-word block with binary coefficient records.** -/
theorem ColW_size (pq pρ pκ pW pB o : ℕ) :
    xletsSize (ColW C q r β Kh wr wi pq pρ pκ pW pB o) ≤
      letsSize (C.Col pq pρ pκ pW pB o) + 2 * (43 * q + 49 * β + 7 * Kh + 28 * r + 232) +
        14 * (C.K₁ + KR q β) + 78 := by
  unfold ColW
  simp only [xletsSize_append, TmW.xletsSize_map_e', xletsSize_ofFn]
  have h1 := CfB.Coef_size C.W q r β Kh wr wi (C.sP o 3) (oK C o) (C.K₁ + KR q β) (oC1 C o)
  have h2 := CfB.Coef_size C.W q r β Kh wr wi (C.sP o 9) (oK C o + 1) (C.K₁ + KR q β)
    (oC2 C q β o)
  have h3 : ∑ u : Fin 2, (XE.e (kE C o u)).size ≤ 2 * 1 := by
    calc _ ≤ ∑ _u : Fin 2, 1 := Finset.sum_le_sum fun u _ => by
          show (kE C o u).size ≤ 1
          unfold kE; split_ifs <;> simp [size]
      _ = _ := by simp
  have h4 : ∑ u : Fin 2, (XE.e (parE C q β o u)).size ≤ 2 * (7 * (C.K₁ + KR q β) + 37) := by
    calc _ ≤ ∑ _u : Fin 2, (7 * (C.K₁ + KR q β) + 37) :=
          Finset.sum_le_sum fun u _ => parE_size C q β o u
      _ = _ := by simp
  omega

end Wf

/-- The prefix of a fixed point of the block is a fixed point of `ClC.CPar.Col`. -/
theorem ColW_fix_col {G : ℕ → ℤ} {pq pρ pκ pW pB o : ℕ}
    (h : XIsFix (ColW C q r β Kh wr wi pq pρ pκ pW pB o) G o) :
    IsFix (C.Col pq pρ pκ pW pB o) G o := by
  have h1 := h.left.left.left.left
  intro j hj
  have := h1 j (by rw [List.length_map]; exact hj)
  simpa only [List.getElem_map, XE.eval] using this

/-! ### The values -/

/-- **The inputs of the column-word block with binary coefficient records**: a fixed point of the
block, the inputs `CIn2` of the prefix `ClC.CPar.Col`, the record and phase widths of the block's
parameters, the mask bits, the root of the coefficient block, and the word length. -/
structure CWIn (pq pρ pκ pW pB o : ℕ) (G : ℕ → ℤ) (qr ρ κ A : ℕ) : Prop where
  fix : XIsFix (ColW C q r β Kh wr wi pq pρ pκ pW pB o) G o
  cin : C.CIn2 pq pρ pκ pW pB o G qr ρ κ A
  hq : C.qQ = q
  hβ : C.bB = β
  hK : C.K₂ + C.Kh + C.bF = KR q β + (Kh + CoefR.KF r)
  hm01 : ∀ m < C.K₁ + C.K₂ + C.Kh + C.bF, G m = 0 ∨ G m = 1
  hw : (rootQ (CfB.bP r β) β).re = (wr : ℚ) / 2 ^ CfB.bP r β ∧
    (rootQ (CfB.bP r β) β).im = (wi : ℚ) / 2 ^ CfB.bP r β
  hKh : q < 2 ^ Kh
  hWc : 4 * CfB.bP r β + 2 * r + 3 * q + 3 * Kh + 60 < C.W - 1

namespace CWIn

variable {C q r β Kh wr wi} {pq pρ pκ pW pB o : ℕ} {G : ℕ → ℤ} {qr ρ κ A : ℕ}
  (S : CWIn C q r β Kh wr wi pq pρ pκ pW pB o G qr ρ κ A)
include S

theorem fixK (u : ℕ) (hu : u < 2) : G (oK C o + u) = (kE C o u).eval G := by
  have h := S.fix.left.left.left.right
  simp only [List.length_map, CPar.Col_length] at h
  have := h.ofFn ⟨u, hu⟩
  simpa [XE.eval] using this

theorem fixP (u : ℕ) (hu : u < 2) : G (oPW C q β o + u) = (parE C q β o u).eval G := by
  have h := S.fix.right
  simp only [List.length_append, List.length_map, List.length_ofFn, CPar.Col_length,
    CfB.Coef_length] at h
  have := h.ofFn ⟨u, hu⟩
  simp only [XE.eval] at this
  rw [← this]
  congr 1
  simp only [oPW, oC2, oC1, oK]
  omega

theorem fl1_01 : G (C.sP o 6) = 0 ∨ G (C.sP o 6) = 1 := by
  rw [S.cin.fl1_val]; unfold CPar.flN; split_ifs <;> simp

theorem fl2_01 : G (C.sP o 12) = 0 ∨ G (C.sP o 12) = 1 := by
  rw [S.cin.fl2_val]; unfold CPar.flN; split_ifs <;> simp

/-- The phase residue of the first word. -/
theorem k1_val : G (oK C o) = (S.cin.ph1 : ℤ) := by
  have := S.fixK 0 (by norm_num)
  rw [add_zero, kE, ite_eq_left rfl] at this
  simp only [eval] at this
  rw [this, S.cin.fl1_val, show C.pIdx (C.oA1 o) = C.oA1 o + 7 + 3 * AngC.nS C.bB from rfl,
    S.cin.angIn1.idx]
  push_cast; ring

/-- The phase residue of the second word. -/
theorem k2_val : G (oK C o + 1) = (S.cin.ph2 : ℤ) := by
  have := S.fixK 1 (by norm_num)
  rw [kE, ite_eq_right (by norm_num)] at this
  simp only [eval] at this
  rw [this, S.cin.fl2_val, show C.pIdx (C.oA2 o) = C.oA2 o + 7 + 3 * AngC.nS C.bB from rfl,
    S.cin.angIn2.idx]
  push_cast; ring

theorem angleIdx_lt (z : QC) : angleIdx C.prec C.bB z < 2 ^ C.bB := by
  unfold angleIdx; exact Nat.mod_lt _ (by positivity)

theorem ph1_lt : S.cin.ph1 < 2 ^ β := by
  have h := angleIdx_lt S (zOfB C.bR G (C.sP o 4) (C.sP o 5))
  have hb : S.cin.ph1 < 2 ^ C.bB := by
    show C.flN ρ S.cin.k1 * angleIdx C.prec C.bB (zOfB C.bR G (C.sP o 4) (C.sP o 5)) < _
    unfold CPar.flN; split_ifs <;> omega
  rwa [S.hβ] at hb

theorem ph2_lt : S.cin.ph2 < 2 ^ β := by
  have h := angleIdx_lt S (zOfB C.bR G (C.sP o 10) (C.sP o 11))
  have hb : S.cin.ph2 < 2 ^ C.bB := by
    show C.flN ρ S.cin.k2 * angleIdx C.prec C.bB (zOfB C.bR G (C.sP o 10) (C.sP o 11)) < _
    unfold CPar.flN; split_ifs <;> omega
  rwa [S.hβ] at hb

theorem len1_le : C.FRN ρ S.cin.gW S.cin.k1 - C.FN ρ S.cin.gW S.cin.k1 ≤ 2 ^ q := by
  have h : C.FRN ρ S.cin.gW S.cin.k1 - C.FN ρ S.cin.gW S.cin.k1 ≤ 2 ^ C.qQ :=
    (Nat.sub_le _ _).trans (CPar.FRN_le S.cin.hS)
  rwa [S.hq] at h

theorem len2_le : C.FRN ρ S.cin.gW S.cin.k2 - C.FN ρ S.cin.gW S.cin.k2 ≤ 2 ^ q := by
  have h : C.FRN ρ S.cin.gW S.cin.k2 - C.FN ρ S.cin.gW S.cin.k2 ≤ 2 ^ C.qQ :=
    (Nat.sub_le _ _).trans (CPar.FRN_le S.cin.hS)
  rwa [S.hq] at h

theorem mask01 {i : ℕ} (hi : i < Kh + CoefR.KF r) :
    G (C.K₁ + KR q β + i) = 0 ∨ G (C.K₁ + KR q β + i) = 1 :=
  S.hm01 _ (by have := S.hK; omega)

/-- The inputs of the first coefficient block. -/
theorem cIn1 : CfB.CIn C.W q r β Kh wr wi (C.sP o 3) (oK C o) (C.K₁ + KR q β) (oC1 C o) G
    (C.FRN ρ S.cin.gW S.cin.k1 - C.FN ρ S.cin.gW S.cin.k1) S.cin.ph1 where
  fix := by
    have h := S.fix.left.left.right
    simp only [List.length_append, List.length_map, List.length_ofFn, CPar.Col_length] at h
    exact h
  hd := S.cin.len1_val
  hk := S.k1_val
  hdQ := S.len1_le
  hkB := S.ph1_lt
  hm i hi := S.mask01 hi
  hw := S.hw
  hKh := S.hKh
  hW := S.hWc

/-- The inputs of the second coefficient block. -/
theorem cIn2 : CfB.CIn C.W q r β Kh wr wi (C.sP o 9) (oK C o + 1) (C.K₁ + KR q β) (oC2 C q β o) G
    (C.FRN ρ S.cin.gW S.cin.k2 - C.FN ρ S.cin.gW S.cin.k2) S.cin.ph2 where
  fix := by
    have h := S.fix.left.right
    simp only [List.length_append, List.length_map, List.length_ofFn, CPar.Col_length,
      CfB.Coef_length] at h
    have e : o + (C.nCol + 2 + CfB.nB q β) = oC2 C q β o := by simp only [oC2, oC1, oK]; omega
    rw [e] at h
    exact h
  hd := S.cin.len2_val
  hk := S.k2_val
  hdQ := S.len2_le
  hkB := S.ph2_lt
  hm i hi := S.mask01 hi
  hw := S.hw
  hKh := S.hKh
  hW := S.hWc

/-- **The parity of the first word** of `oracleBitWire` with the mask: the label code, the binary
record fields, and the coefficient fields of its length and phase residue. -/
theorem P1W_val : G (oPW C q β o) =
    TmC.TPar.bsum G (C.codeN S.cin.k1) 0 C.K₁ +
      TmC.TPar.bsum G (C.FN ρ S.cin.gW S.cin.k1) C.K₁ (q + 1) +
      TmC.TPar.bsum G (C.FRN ρ S.cin.gW S.cin.k1 - C.FN ρ S.cin.gW S.cin.k1) (C.K₁ + (q + 1))
        (q + 1) +
      TmC.TPar.bsum G S.cin.ph1 (C.K₁ + (q + 1) + (q + 1)) β +
      CfB.dotI (CoefR.coefFields Kh r β (C.FRN ρ S.cin.gW S.cin.k1 - C.FN ρ S.cin.gW S.cin.k1)
        S.cin.ph1) G (C.K₁ + KR q β) := by
  have := S.fixP 0 (by norm_num)
  rw [add_zero, parE, ite_eq_left rfl] at this
  simp only [eval] at this
  rw [this, CPar.CIn2.bitDot_val S.cin.code1_val, CPar.CIn2.bitDot_val S.cin.left1_val,
    CPar.CIn2.bitDot_val S.cin.len1_val, CPar.CIn2.bitDot_val S.k1_val, S.cIn1.par_val]

/-- **The parity of the second word.** -/
theorem P2W_val : G (oPW C q β o + 1) =
    TmC.TPar.bsum G (C.FN ρ S.cin.gW S.cin.k2) C.K₁ (q + 1) +
      TmC.TPar.bsum G (C.FRN ρ S.cin.gW S.cin.k2 - C.FN ρ S.cin.gW S.cin.k2) (C.K₁ + (q + 1))
        (q + 1) +
      TmC.TPar.bsum G S.cin.ph2 (C.K₁ + (q + 1) + (q + 1)) β +
      CfB.dotI (CoefR.coefFields Kh r β (C.FRN ρ S.cin.gW S.cin.k2 - C.FN ρ S.cin.gW S.cin.k2)
        S.cin.ph2) G (C.K₁ + KR q β) := by
  have := S.fixP 1 (by norm_num)
  rw [parE, ite_eq_right (by norm_num)] at this
  simp only [eval] at this
  rw [this, CPar.CIn2.bitDot_val S.cin.left2_val, CPar.CIn2.bitDot_val S.cin.len2_val,
    CPar.CIn2.bitDot_val S.k2_val, S.cIn2.par_val]

/-! #### The ranges -/

section Ranges

variable {Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC} {cz : ℕ → ℕ}
  {Zt : QArr C.s C.s} {x : (Fin C.k ⊕ Fin C.s) ⊕ Fin C.L} {T : S.cin.toCIn.SpecZ Wm cz Zt x}
  {V : ℕ} (R : S.cin.CRgZ T V)
include R

theorem kE_allIn {u : ℕ} (hu : u < 2) : (kE C o u).AllIn C.W G := by
  have _ := hu  -- not needed by this proof; kept in the statement
  have hWa := R.hWa
  have hp := S.cin.hprec
  have h10 : 2 * C.bB + 2 < (C.prec + 3) * (C.bB + 1) := by nlinarith
  have h1 : (1 : ℤ) ≤ 2 ^ C.bB := one_le_pow₀ (by norm_num)
  have hf : ∀ {v : ℕ}, (G v = 0 ∨ G v = 1) → |G v| ≤ 2 ^ C.bB := fun h => by
    rcases h with h | h <;> rw [h]
    · rw [abs_zero]; positivity
    · rw [abs_one]; exact h1
  have hi1 : |G (C.pIdx (C.oA1 o))| ≤ 2 ^ C.bB := by
    rw [show C.pIdx (C.oA1 o) = C.oA1 o + 7 + 3 * AngC.nS C.bB from rfl, S.cin.angIn1.idx,
      abs_of_nonneg (by positivity)]
    exact_mod_cast (S.angleIdx_lt _).le
  have hi2 : |G (C.pIdx (C.oA2 o))| ≤ 2 ^ C.bB := by
    rw [show C.pIdx (C.oA2 o) = C.oA2 o + 7 + 3 * AngC.nS C.bB from rfl, S.cin.angIn2.idx,
      abs_of_nonneg (by positivity)]
    exact_mod_cast (S.angleIdx_lt _).le
  unfold kE
  split_ifs
  · exact (CfB.BV.ml (CfB.BV.vr (hf S.fl1_01)) (CfB.BV.vr hi1)).allIn (by omega)
  · exact (CfB.BV.ml (CfB.BV.vr (hf S.fl2_01)) (CfB.BV.vr hi2)).allIn (by omega)

/-- The static bound of the parities of the new words. -/
theorem parE_MO {u : ℕ} (hu : u < 2) :
    MO (fun v => (G v).natAbs) C.W (parE C q β o u) (2 ^ (V * 8)) := by
  have _ := hu  -- not needed by this proof; kept in the statement
  have hV := R.V1
  have hVs := R.hVs
  have hK := R.hK
  have hKK := S.hK
  have hkr : KR q β = (q + 1) + ((q + 1) + β) := rfl
  have hKC : CoefR.KC Kh r = Kh + CoefR.KF r := rfl
  have hW1 : V * 7 < C.W - 1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) R.hW
  have hK8 : (C.K₁ + C.K₂ + C.Kh + C.bF) * 2 ^ (V * 7) ≤ 2 ^ (V * 8) := by
    calc (C.K₁ + C.K₂ + C.Kh + C.bF) * 2 ^ (V * 7) ≤ 2 ^ V * 2 ^ (V * 7) :=
          Nat.mul_le_mul_right _ hK
      _ = 2 ^ (V * 8) := by rw [← pow_add]; ring_nf
  have hlt : ∀ y : ℕ, y ≤ (C.K₁ + C.K₂ + C.Kh + C.bF) * 2 ^ (V * 7) → y < 2 ^ (C.W - 1) :=
    fun y hy => lt_of_le_of_lt (hy.trans hK8) (R.pw2 (c := 8) (by norm_num))
  have hmk : ∀ p K, p + K ≤ C.K₁ + C.K₂ + C.Kh + C.bF → ∀ m < K, (G (p + m)).natAbs ≤ 2 ^ V :=
    fun p K h m hm => (R.hmask (p + m) (by omega)).trans Nat.one_le_two_pow
  have bm : ∀ {pv p K : ℕ}, (G pv).natAbs ≤ 2 ^ V → p + K ≤ C.K₁ + C.K₂ + C.Kh + C.bF →
      MO (fun v => (G v).natAbs) C.W (TmC.TPar.bitDot pv p K) (K * 2 ^ (V * 7)) :=
    fun hv hp => CPar.CIn2.CRgZ.bitDot_MO' hV hv (hmk _ _ hp) hW1
      (hlt _ (Nat.mul_le_mul_right _ (by omega)))
  have hs : ∀ j < 13, (G (C.sP o j)).natAbs ≤ 2 ^ V := fun j hj => by
    have := R.pre_bd (u := C.oS + j) (by comega)
    rwa [← Nat.add_assoc] at this
  have hbV : 2 ^ C.bB ≤ 2 ^ V := R.pwV (by omega)
  have hb : C.bB = β := S.hβ
  have hk1 : (G (oK C o)).natAbs ≤ 2 ^ V := by
    rw [S.k1_val, Int.natAbs_natCast]
    exact (S.ph1_lt).le.trans (by rw [← hb]; exact hbV)
  have hk2 : (G (oK C o + 1)).natAbs ≤ 2 ^ V := by
    rw [S.k2_val, Int.natAbs_natCast]
    exact (S.ph2_lt).le.trans (by rw [← hb]; exact hbV)
  have hmask01 : ∀ i < Kh + CoefR.KF r,
      0 ≤ G (C.K₁ + KR q β + i) ∧ G (C.K₁ + KR q β + i) ≤ 1 := fun i hi => by
    rcases S.mask01 hi with h | h <;> rw [h] <;> norm_num
  have hP1 : (G (CfB.pP q β (oC1 C o))).natAbs ≤ (Kh + CoefR.KF r) * 2 ^ (V * 7) := by
    rw [S.cIn1.par_val]
    exact (TmW.TWIn.dotI_bd _ hmask01).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hP2 : (G (CfB.pP q β (oC2 C q β o))).natAbs ≤ (Kh + CoefR.KF r) * 2 ^ (V * 7) := by
    rw [S.cIn2.par_val]
    exact (TmW.TWIn.dotI_bd _ hmask01).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hsum : C.K₁ + (q + 1) + (q + 1) + β + (Kh + CoefR.KF r) = C.K₁ + C.K₂ + C.Kh + C.bF := by
    omega
  unfold parE
  split_ifs with h0
  · have m1 := bm (pv := C.sP o 0) (p := 0) (K := C.K₁) (hs 0 (by norm_num)) (by omega)
    have m2 := bm (pv := C.sP o 1) (p := C.K₁) (K := q + 1) (hs 1 (by norm_num)) (by omega)
    have m3 := bm (pv := C.sP o 3) (p := C.K₁ + (q + 1)) (K := q + 1) (hs 3 (by norm_num))
      (by omega)
    have m4 := bm (pv := oK C o) (p := C.K₁ + (q + 1) + (q + 1)) (K := β) hk1 (by omega)
    have m5 : MO (fun v => (G v).natAbs) C.W (var (CfB.pP q β (oC1 C o)))
        ((Kh + CoefR.KF r) * 2 ^ (V * 7)) :=
      MO.var' hP1 (hlt _ (Nat.mul_le_mul_right _ (by omega)))
    refine (MO.add' (MO.add' (MO.add' (MO.add' m1 m2 (hlt _ (by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))) m3
      (hlt _ (by rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))) m4
      (hlt _ (by rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
                 exact Nat.mul_le_mul_right _ (by omega)))) m5
      (hlt _ (by rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
                 exact Nat.mul_le_mul_right _ (by omega)))).mono ?_
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) hK8
  · have m2 := bm (pv := C.sP o 7) (p := C.K₁) (K := q + 1) (hs 7 (by norm_num)) (by omega)
    have m3 := bm (pv := C.sP o 9) (p := C.K₁ + (q + 1)) (K := q + 1) (hs 9 (by norm_num))
      (by omega)
    have m4 := bm (pv := oK C o + 1) (p := C.K₁ + (q + 1) + (q + 1)) (K := β) hk2 (by omega)
    have m5 : MO (fun v => (G v).natAbs) C.W (var (CfB.pP q β (oC2 C q β o)))
        ((Kh + CoefR.KF r) * 2 ^ (V * 7)) :=
      MO.var' hP2 (hlt _ (Nat.mul_le_mul_right _ (by omega)))
    refine (MO.add' (MO.add' (MO.add' m2 m3 (hlt _ (by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))) m4
      (hlt _ (by rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))) m5
      (hlt _ (by rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
                 exact Nat.mul_le_mul_right _ (by omega)))).mono ?_
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) hK8

theorem parE_allIn {u : ℕ} (hu : u < 2) : (parE C q β o u).AllIn C.W G :=
  allIn_of_MO (S.parE_MO R hu)

/-- **The parities of the new words** are at most `2^{8V}` in absolute value. -/
theorem parW_bd {u : ℕ} (hu : u < 2) : (G (oPW C q β o + u)).natAbs ≤ 2 ^ (V * 8) := by
  have h : G (oPW C q β o + u) = (parE C q β o u).eval G := S.fixP u hu
  have hm := (S.parE_MO R hu).2
  have ha := abs_eval_le' (B := fun v => (G v).natAbs) (v := G)
    (fun w => by rw [Int.abs_eq_natAbs]) (parE C q β o u)
  rw [← h, Int.abs_eq_natAbs] at ha
  have : (G (oPW C q β o + u)).natAbs ≤ (parE C q β o u).mag (fun v => (G v).natAbs) := by
    exact_mod_cast ha
  omega

/-- **The ranges and preconditions of the column-word block with binary coefficient records.** -/
theorem allIn_pre : ∀ y ∈ ColW C q r β Kh wr wi pq pρ pκ pW pB o, y.AllIn C.W G ∧ y.Pre G := by
  intro y hy
  simp only [ColW, List.mem_append, List.mem_map, List.mem_ofFn] at hy
  rcases hy with ((((⟨ex, hex, rfl⟩ | ⟨u, rfl⟩) | h3) | h4) | ⟨u, rfl⟩)
  · exact ⟨R.Col_allIn ex hex, trivial⟩
  · exact ⟨S.kE_allIn R u.2, trivial⟩
  · exact S.cIn1.allIn_pre y h3
  · exact S.cIn2.allIn_pre y h4
  · exact ⟨S.parE_allIn R u.2, trivial⟩

end Ranges

end CWIn

end ClW

end LinearQuerySynthesis
