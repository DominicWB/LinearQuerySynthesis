/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ColW
import LinearQuerySynthesis.FbCirc.RowRange

/-!
# The row-word block with binary coefficient records

`RwW.RowW`: the row-word block `RwC.RPar.Row` of the generator (up to the raw records `(l, d, k)`
of the two row words: the label of the offset, the decoded label, their left ends and lengths;
the phase residues of the erasure records are `0`), followed by a zero word, the coefficient block
`CfB.Coef` of each of the two words (from its length `d` and the phase residue `0`), and the
parities of the words of `oracleBitWire`: the label index, the binary record fields `l`, `d`, `k`
(the field `k` is `0`), and the coefficient fields. The record index and gate fields of the prefix
(those of the binary-angle oracle) are computed but not read.

The block is run with the parameters of `RwC.RPar` in which the record width `K₂` is
`K_R + K_F - 1` and the flag precision is `1`, so that the mask bits of the prefix
(`K₁ + K₂ + K_h + 1`) are exactly the mask bits of the new words.

* `RowW`, `RowW_ok`, `RowW_size`;
* **`RWIn.row1W`**, **`RWIn.row2W`**: the parities of the two new words with the mask, from the
  floors of the block;
* `RWIn.allIn_pre`, `RWIn.parW_bd`: the ranges.
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace RwW

open SLC SLC.WExp Exec FbC RwC Refined Refined.XC

variable (R : RPar) (q r β Kh : ℕ) (wr wi : ℤ)

/-- The width of the binary record part. -/
abbrev KR : ℕ := (q + 1) + ((q + 1) + β)

/-- The zero word (the phase residue of both words). -/
abbrev oK (o : ℕ) : ℕ := o + R.nRow

/-- The start of the first coefficient block. -/
abbrev oC1 (o : ℕ) : ℕ := oK R o + 1

/-- The start of the second coefficient block. -/
abbrev oC2 (o : ℕ) : ℕ := oC1 R o + CfB.nB q β

/-- The start of the parities. -/
abbrev oPW (o : ℕ) : ℕ := oC2 R q β o + CfB.nB q β

/-- The number of words of the block. -/
abbrev nRW : ℕ := R.nRow + 1 + 2 * CfB.nB q β + 2

/-- The parities of the two new words. -/
def parE (o u : ℕ) : WExp :=
  if u = 0 then
    add (add (add (TmC.TPar.bitDot (o + R.oD) 0 R.K₁)
      (TmC.TPar.bitDot (o + R.oD + 1) R.K₁ (q + 1)))
      (TmC.TPar.bitDot (o + R.oD + 3) (R.K₁ + (q + 1)) (q + 1)))
      (var (CfB.pP q β (oC1 R o)))
  else
    add (add (TmC.TPar.bitDot (o + R.oD + 4) R.K₁ (q + 1))
      (TmC.TPar.bitDot (o + R.oD + 6) (R.K₁ + (q + 1)) (q + 1)))
      (var (CfB.pP q β (oC2 R q β o)))

/-- **The row-word block with binary coefficient records.** -/
def RowW (pq pm pu pok o : ℕ) : List XE :=
  (R.Row pq pm pu pok o).map XE.e ++ [XE.e (cst 0)] ++
    CfB.Coef R.W q r β Kh wr wi (o + R.oD + 3) (oK R o) (R.K₁ + KR q β) (oC1 R o) ++
    CfB.Coef R.W q r β Kh wr wi (o + R.oD + 6) (oK R o) (R.K₁ + KR q β) (oC2 R q β o) ++
    List.ofFn (fun u : Fin 2 => XE.e (parE R q β o u))

theorem RowW_length (pq pm pu pok o : ℕ) :
    (RowW R q r β Kh wr wi pq pm pu pok o).length = nRW R q β := by
  simp only [RowW, List.length_append, List.length_map, List.length_ofFn, RPar.Row_length,
    CfB.Coef_length, List.length_singleton]
  show _ = R.nRow + 1 + 2 * CfB.nB q β + 2
  omega

theorem oD_le : R.oD + 9 ≤ R.nRow := by romega

/-! ### Well-formedness -/

section Wf

theorem parE_vars {o u : ℕ} (hm : R.K₁ + KR q β ≤ o) (hu : u < 2) :
    (parE R q β o u).VarsLt (oPW R q β o + u) := by
  have hm' : R.K₁ + ((q + 1) + ((q + 1) + β)) ≤ o := hm
  have hD := oD_le R
  have hpP1 : CfB.pP q β (oC1 R o) < oPW R q β o := by
    simp only [CfB.pP, CfB.os, CfB.pe, CfB.oL, CfB.nF, oPW, oC2, oC1, oK, CfB.nB]; omega
  have hpP2 : CfB.pP q β (oC2 R q β o) < oPW R q β o + 1 := by
    simp only [CfB.pP, CfB.os, CfB.pe, CfB.oL, CfB.nF, oPW, oC2, oC1, oK, CfB.nB]; omega
  have e1 : oPW R q β o = o + R.nRow + 1 + 2 * CfB.nB q β := by
    simp only [oPW, oC2, oC1, oK]; ring
  unfold parE
  split_ifs with h0
  · simp only [VarsLt]
    refine ⟨⟨⟨TmC.TPar.bitDot_vars ?_ ?_, TmC.TPar.bitDot_vars ?_ ?_⟩,
      TmC.TPar.bitDot_vars ?_ ?_⟩, ?_⟩ <;> omega
  · simp only [VarsLt]
    refine ⟨⟨TmC.TPar.bitDot_vars ?_ ?_, TmC.TPar.bitDot_vars ?_ ?_⟩, ?_⟩ <;> omega

/-- **The row-word block with binary coefficient records reads earlier words only.** -/
theorem RowW_ok {pq pm pu pok o : ℕ} (hpq : pq < o) (hpm : pm < o) (hpu : pu + R.s ≤ o)
    (hpok : pok < o) (hmask : R.K₁ + R.K₂ + R.Kh + R.bF ≤ o) (hbF : 1 ≤ R.bF)
    (hK : R.K₁ + KR q β + (Kh + CoefR.KF r) ≤ o) :
    XLetsOK (RowW R q r β Kh wr wi pq pm pu pok o) o := by
  have hD := oD_le R
  unfold RowW
  refine xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨?_, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩
  · intro j hj
    have hj' : j < (R.Row pq pm pu pok o).length := by rwa [List.length_map] at hj
    simp only [List.getElem_map]
    exact R.Row_ok hpq hpm hpu hpok hmask hbF j hj'
  · rw [List.length_map, RPar.Row_length]
    intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    trivial
  · simp only [List.length_append, List.length_map, List.length_singleton, RPar.Row_length]
    have e : o + (R.nRow + 1) = oC1 R o := by simp only [oC1, oK]; ring
    rw [e]
    exact CfB.Coef_ok R.W q r β Kh wr wi (by simp only [oC1, oK]; omega)
      (by simp only [oC1, oK]; omega) (by simp only [oC1, oK]; omega)
  · simp only [List.length_append, List.length_map, List.length_singleton, RPar.Row_length,
      CfB.Coef_length]
    have e : o + (R.nRow + 1 + CfB.nB q β) = oC2 R q β o := by simp only [oC2, oC1, oK]; ring
    rw [e]
    exact CfB.Coef_ok R.W q r β Kh wr wi (by simp only [oC2, oC1, oK]; omega)
      (by simp only [oC2, oC1, oK]; omega) (by simp only [oC2, oC1, oK]; omega)
  · simp only [List.length_append, List.length_map, List.length_singleton, RPar.Row_length,
      CfB.Coef_length]
    have e : o + (R.nRow + 1 + CfB.nB q β + CfB.nB q β) = oPW R q β o := by
      simp only [oPW, oC2, oC1, oK]; ring
    rw [e]
    exact xLetsOK_ofFn.2 fun u => parE_vars R q β (by omega) u.2

theorem parE_size (o u : ℕ) : (parE R q β o u).size ≤ 7 * (R.K₁ + KR q β) + 37 := by
  have b1 := TmC.TPar.size_bitDot (o + R.oD) 0 R.K₁
  have b2 := TmC.TPar.size_bitDot (o + R.oD + 1) R.K₁ (q + 1)
  have b3 := TmC.TPar.size_bitDot (o + R.oD + 3) (R.K₁ + (q + 1)) (q + 1)
  have c2 := TmC.TPar.size_bitDot (o + R.oD + 4) R.K₁ (q + 1)
  have c3 := TmC.TPar.size_bitDot (o + R.oD + 6) (R.K₁ + (q + 1)) (q + 1)
  have hkr : KR q β = (q + 1) + ((q + 1) + β) := rfl
  unfold parE
  split_ifs
  · simp only [size]; omega
  · simp only [size]; omega

/-- **The size of the row-word block with binary coefficient records.** -/
theorem RowW_size (pq pm pu pok o : ℕ) :
    xletsSize (RowW R q r β Kh wr wi pq pm pu pok o) ≤
      letsSize (R.Row pq pm pu pok o) + 2 * (43 * q + 49 * β + 7 * Kh + 28 * r + 232) +
        14 * (R.K₁ + KR q β) + 78 := by
  unfold RowW
  simp only [xletsSize_append, TmW.xletsSize_map_e', xletsSize_ofFn]
  have h1 := CfB.Coef_size R.W q r β Kh wr wi (o + R.oD + 3) (oK R o) (R.K₁ + KR q β) (oC1 R o)
  have h2 := CfB.Coef_size R.W q r β Kh wr wi (o + R.oD + 6) (oK R o) (R.K₁ + KR q β)
    (oC2 R q β o)
  have h3 : xletsSize [XE.e (cst 0)] ≤ 1 := by simp [xletsSize, XE.size, WExp.size]
  have h4 : ∑ u : Fin 2, (XE.e (parE R q β o u)).size ≤ 2 * (7 * (R.K₁ + KR q β) + 37) := by
    calc _ ≤ ∑ _u : Fin 2, (7 * (R.K₁ + KR q β) + 37) :=
          Finset.sum_le_sum fun u _ => parE_size R q β o u
      _ = _ := by simp
  omega

end Wf

/-- The prefix of a fixed point of the block is a fixed point of `RwC.RPar.Row`. -/
theorem RowW_fix_row {G : ℕ → ℤ} {pq pm pu pok o : ℕ}
    (h : XIsFix (RowW R q r β Kh wr wi pq pm pu pok o) G o) :
    IsFix (R.Row pq pm pu pok o) G o := by
  have h1 := h.left.left.left.left
  intro j hj
  have := h1 j (by rw [List.length_map]; exact hj)
  simpa only [List.getElem_map, XE.eval] using this

/-! ### The values -/

/-- **The inputs of the row-word block with binary coefficient records**: a fixed point of the
block, the inputs `RIn` of the prefix `RwC.RPar.Row`, the record width of the block's parameters,
the mask bits, the root of the coefficient block, and the word length. -/
structure RWIn (pq pm pu pok o : ℕ) (G : ℕ → ℤ) (qn m₀ Aq : ℕ) (uN : ℕ → ℕ) (okN : ℕ) :
    Prop where
  fix : XIsFix (RowW R q r β Kh wr wi pq pm pu pok o) G o
  rin : R.RIn pq pm pu pok o G qn m₀ Aq uN okN
  hq : R.qQ = q
  hK : R.K₂ + R.Kh + R.bF = KR q β + (Kh + CoefR.KF r)
  hm01 : ∀ m < R.K₁ + R.K₂ + R.Kh + R.bF, G m = 0 ∨ G m = 1
  hw : (rootQ (CfB.bP r β) β).re = (wr : ℚ) / 2 ^ CfB.bP r β ∧
    (rootQ (CfB.bP r β) β).im = (wi : ℚ) / 2 ^ CfB.bP r β
  hKh : q < 2 ^ Kh
  hWc : 4 * CfB.bP r β + 2 * r + 3 * q + 3 * Kh + 60 < R.W - 1

namespace RWIn

variable {R q r β Kh wr wi} {pq pm pu pok o : ℕ} {G : ℕ → ℤ} {qn m₀ Aq : ℕ} {uN : ℕ → ℕ}
  {okN : ℕ} (S : RWIn R q r β Kh wr wi pq pm pu pok o G qn m₀ Aq uN okN)
include S

theorem fixZ : G (oK R o) = 0 := by
  have h := S.fix.left.left.left.right
  simp only [List.length_map, RPar.Row_length] at h
  have := h 0 (by simp)
  simpa [XE.eval, WExp.eval] using this

theorem fixP (u : ℕ) (hu : u < 2) : G (oPW R q β o + u) = (parE R q β o u).eval G := by
  have h := S.fix.right
  simp only [List.length_append, List.length_map, RPar.Row_length,
    CfB.Coef_length, List.length_singleton] at h
  have := h.ofFn ⟨u, hu⟩
  simp only [XE.eval] at this
  rw [← this]
  congr 1
  simp only [oPW, oC2, oC1, oK]
  omega

theorem mask01 {i : ℕ} (hi : i < Kh + CoefR.KF r) :
    G (R.K₁ + KR q β + i) = 0 ∨ G (R.K₁ + KR q β + i) = 1 :=
  S.hm01 _ (by have := S.hK; omega)

/-- The inputs of the first coefficient block. -/
theorem cIn1 {d : ℕ} (hd : G (o + R.oD + 3) = (d : ℤ)) (hdQ : d ≤ 2 ^ q) :
    CfB.CIn R.W q r β Kh wr wi (o + R.oD + 3) (oK R o) (R.K₁ + KR q β) (oC1 R o) G d 0 where
  fix := by
    have h := S.fix.left.left.right
    simp only [List.length_append, List.length_map, List.length_singleton,
      RPar.Row_length] at h
    exact h
  hd := hd
  hk := by rw [S.fixZ]; rfl
  hdQ := hdQ
  hkB := by positivity
  hm i hi := S.mask01 hi
  hw := S.hw
  hKh := S.hKh
  hW := S.hWc

/-- The inputs of the second coefficient block. -/
theorem cIn2 {d : ℕ} (hd : G (o + R.oD + 6) = (d : ℤ)) (hdQ : d ≤ 2 ^ q) :
    CfB.CIn R.W q r β Kh wr wi (o + R.oD + 6) (oK R o) (R.K₁ + KR q β) (oC2 R q β o) G d 0 where
  fix := by
    have h := S.fix.left.right
    simp only [List.length_append, List.length_map, List.length_singleton, RPar.Row_length,
      CfB.Coef_length] at h
    have e : o + (R.nRow + 1 + CfB.nB q β) = oC2 R q β o := by simp only [oC2, oC1, oK]; ring
    rw [e] at h
    exact h
  hd := hd
  hk := by rw [S.fixZ]; rfl
  hdQ := hdQ
  hkB := by positivity
  hm i hi := S.mask01 hi
  hw := S.hw
  hKh := S.hKh
  hW := S.hWc

/-- **The parity of the first new word**: the label index, the left end, the length and the
coefficient fields. -/
theorem P1W_val {v1 v2 d : ℕ} (h1 : G (o + R.oD) = v1) (h2 : G (o + R.oD + 1) = v2)
    (hd : G (o + R.oD + 3) = (d : ℤ)) (hdQ : d ≤ 2 ^ q) :
    G (oPW R q β o) = TmC.TPar.bsum G v1 0 R.K₁ + TmC.TPar.bsum G v2 R.K₁ (q + 1) +
      TmC.TPar.bsum G d (R.K₁ + (q + 1)) (q + 1) +
      CfB.dotI (CoefR.coefFields Kh r β d 0) G (R.K₁ + KR q β) := by
  have := S.fixP 0 (by norm_num)
  rw [add_zero, parE, ite_eq_left rfl] at this
  simp only [eval] at this
  rw [this, RPar.RIn.bitDot_val' h1, RPar.RIn.bitDot_val' h2, RPar.RIn.bitDot_val' hd,
    (S.cIn1 hd hdQ).par_val]

/-- **The parity of the second new word.** -/
theorem P2W_val {v2 d : ℕ} (h2 : G (o + R.oD + 4) = v2) (hd : G (o + R.oD + 6) = (d : ℤ))
    (hdQ : d ≤ 2 ^ q) :
    G (oPW R q β o + 1) = TmC.TPar.bsum G v2 R.K₁ (q + 1) +
      TmC.TPar.bsum G d (R.K₁ + (q + 1)) (q + 1) +
      CfB.dotI (CoefR.coefFields Kh r β d 0) G (R.K₁ + KR q β) := by
  have := S.fixP 1 (by norm_num)
  rw [parE, ite_eq_right (by norm_num)] at this
  simp only [eval] at this
  rw [this, RPar.RIn.bitDot_val' h2, RPar.RIn.bitDot_val' hd, (S.cIn2 hd hdQ).par_val]

/-- **The first new row word**, from a label `x₁` whose interval holds the offset and floors at
most `Q`. -/
theorem row1W {x₁ : ℕ} (hx₁ : x₁ < R.X)
    (hsel : ∀ x < R.X, (RPar.FN R qn m₀ okN uN x ≤ RPar.offN R qn ∧
      RPar.offN R qn < RPar.FN R qn m₀ okN uN (x + 1)) ↔ x = x₁)
    (hQ : RPar.FN R qn m₀ okN uN (x₁ + 1) ≤ 2 ^ q) :
    G (oPW R q β o) =
      TmC.TPar.bsum G x₁ 0 R.K₁ + TmC.TPar.bsum G (RPar.FN R qn m₀ okN uN x₁) R.K₁ (q + 1) +
      TmC.TPar.bsum G (RPar.FN R qn m₀ okN uN (x₁ + 1) - RPar.FN R qn m₀ okN uN x₁)
        (R.K₁ + (q + 1)) (q + 1) +
      CfB.dotI (CoefR.coefFields Kh r β
        (RPar.FN R qn m₀ okN uN (x₁ + 1) - RPar.FN R qn m₀ okN uN x₁) 0) G (R.K₁ + KR q β) := by
  obtain ⟨a1, a2, a3⟩ := S.rin.agg1 hx₁ hsel
  have hle : RPar.FN R qn m₀ okN uN x₁ ≤ RPar.FN R qn m₀ okN uN (x₁ + 1) := by
    have := (hsel x₁ hx₁).2 rfl; omega
  have hd : G (o + R.oD + 3) =
      ((RPar.FN R qn m₀ okN uN (x₁ + 1) - RPar.FN R qn m₀ okN uN x₁ : ℕ) : ℤ) := by
    rw [S.rin.len1_val, a2, a3]; push_cast [hle]; ring
  exact S.P1W_val (by rw [← a1]; rfl) a2 hd ((Nat.sub_le _ _).trans hQ)

/-- **The second new row word**, for floors monotone at the decoded label and at most `Q`. -/
theorem row2W (hle : RPar.FN R qn m₀ okN uN (RPar.x2N R qn) ≤
      RPar.FN R qn m₀ okN uN (RPar.x2N R qn + 1))
    (hQ : RPar.FN R qn m₀ okN uN (RPar.x2N R qn + 1) ≤ 2 ^ q) :
    G (oPW R q β o + 1) =
      TmC.TPar.bsum G (RPar.FN R qn m₀ okN uN (RPar.x2N R qn)) R.K₁ (q + 1) +
      TmC.TPar.bsum G (RPar.FN R qn m₀ okN uN (RPar.x2N R qn + 1) -
        RPar.FN R qn m₀ okN uN (RPar.x2N R qn)) (R.K₁ + (q + 1)) (q + 1) +
      CfB.dotI (CoefR.coefFields Kh r β (RPar.FN R qn m₀ okN uN (RPar.x2N R qn + 1) -
        RPar.FN R qn m₀ okN uN (RPar.x2N R qn)) 0) G (R.K₁ + KR q β) := by
  obtain ⟨b1, b2⟩ := S.rin.agg2
  have hd : G (o + R.oD + 6) =
      ((RPar.FN R qn m₀ okN uN (RPar.x2N R qn + 1) - RPar.FN R qn m₀ okN uN (RPar.x2N R qn) :
        ℕ) : ℤ) := by
    rw [S.rin.len2_val, b1, b2]; push_cast [hle]; ring
  exact S.P2W_val b1 hd ((Nat.sub_le _ _).trans hQ)

/-! #### The ranges -/

section Ranges

variable {x₁ : ℕ} (V : R.Valid qn m₀ Aq uN okN x₁) (htA : Aq + 1 ≤ R.tD)
  (hWr : R.tD * (11 * R.L + 26) < R.W - 1)
  (hKt : R.K₁ + R.K₂ + R.Kh + R.bF ≤ 2 ^ R.tD) (hbF : R.bF ≤ R.tD)
  (hmask : ∀ m < R.K₁ + R.K₂ + R.Kh + R.bF, (G m).natAbs ≤ 1)
include V htA hWr hKt hmask

/-- The static bound of the parities of the new words. -/
theorem parE_MO {u : ℕ} (hu : u < 2) :
    MO (fun v => (G v).natAbs) R.W (parE R q β o u) (2 ^ (R.tD * 8)) := by
  have _ := hu  -- not needed by this proof; kept in the statement
  have hKK := S.hK
  have hkr : KR q β = (q + 1) + ((q + 1) + β) := rfl
  have hKC : CoefR.KC Kh r = Kh + CoefR.KF r := rfl
  have hAt := S.rin.pAt V htA hWr
  have hV : 1 ≤ R.tD := by omega
  have hW1 : R.tD * 7 < R.W - 1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hWr
  have hK8 : (R.K₁ + R.K₂ + R.Kh + R.bF) * 2 ^ (R.tD * 7) ≤ 2 ^ (R.tD * 8) := by
    calc (R.K₁ + R.K₂ + R.Kh + R.bF) * 2 ^ (R.tD * 7) ≤ 2 ^ R.tD * 2 ^ (R.tD * 7) :=
          Nat.mul_le_mul_right _ hKt
      _ = 2 ^ (R.tD * 8) := by rw [← pow_add]; ring_nf
  have hlt : ∀ y : ℕ, y ≤ (R.K₁ + R.K₂ + R.Kh + R.bF) * 2 ^ (R.tD * 7) → y < 2 ^ (R.W - 1) :=
    fun y hy => lt_of_le_of_lt (hy.trans hK8) (S.rin.pw V htA hWr (k := 8) (by norm_num))
  have hmk : ∀ p K, p + K ≤ R.K₁ + R.K₂ + R.Kh + R.bF → ∀ m < K,
      (G (p + m)).natAbs ≤ 2 ^ R.tD :=
    fun p K h m hm => (hmask (p + m) (by omega)).trans Nat.one_le_two_pow
  have bm : ∀ {pv p K : ℕ}, (G pv).natAbs ≤ 2 ^ R.tD → p + K ≤ R.K₁ + R.K₂ + R.Kh + R.bF →
      MO (fun v => (G v).natAbs) R.W (TmC.TPar.bitDot pv p K) (K * 2 ^ (R.tD * 7)) :=
    fun hv hp => RPar.RIn.bitDot_MO (R := R) hV hv (hmk _ _ hp) hW1
      (hlt _ (Nat.mul_le_mul_right _ (by omega)))
  have pb : ∀ {j : ℕ}, j < 9 → (G (o + R.oD + j)).natAbs ≤ 2 ^ R.tD := fun {j} hj =>
    (S.rin.pre_bd V (u := R.oD + j) (by romega)).trans hAt |>.trans' (by rw [Nat.add_assoc])
  have hmask01 : ∀ i < Kh + CoefR.KF r,
      0 ≤ G (R.K₁ + KR q β + i) ∧ G (R.K₁ + KR q β + i) ≤ 1 := fun i hi => by
    rcases S.mask01 hi with h | h <;> rw [h] <;> norm_num
  have hdl : ∀ {d : ℕ}, (CfB.dotI (CoefR.coefFields Kh r β d 0) G (R.K₁ + KR q β)).natAbs ≤
      (Kh + CoefR.KF r) * 2 ^ (R.tD * 7) := fun {d} =>
    (TmW.TWIn.dotI_bd _ hmask01).trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨a1, a2, a3⟩ := S.rin.agg1 V.hx₁ V.hsel
  obtain ⟨b1, b2⟩ := S.rin.agg2
  have hle : RPar.FN R qn m₀ okN uN x₁ ≤ RPar.FN R qn m₀ okN uN (x₁ + 1) := by
    have := (V.hsel x₁ V.hx₁).2 rfl; omega
  have hQ : R.Q = 2 ^ q := by rw [← S.hq]
  have hd1 : G (o + R.oD + 3) =
      ((RPar.FN R qn m₀ okN uN (x₁ + 1) - RPar.FN R qn m₀ okN uN x₁ : ℕ) : ℤ) := by
    rw [S.rin.len1_val, a2, a3]; push_cast [hle]; ring
  have hd2 : G (o + R.oD + 6) =
      ((RPar.FN R qn m₀ okN uN (RPar.x2N R qn + 1) - RPar.FN R qn m₀ okN uN (RPar.x2N R qn) :
        ℕ) : ℤ) := by
    rw [S.rin.len2_val, b1, b2]; push_cast [V.hm2]; ring
  have hq1 : RPar.FN R qn m₀ okN uN (x₁ + 1) - RPar.FN R qn m₀ okN uN x₁ ≤ 2 ^ q := by
    rw [← hQ]; exact (Nat.sub_le _ _).trans (V.hFQ _ V.hx₁)
  have hq2 : RPar.FN R qn m₀ okN uN (RPar.x2N R qn + 1) -
      RPar.FN R qn m₀ okN uN (RPar.x2N R qn) ≤ 2 ^ q := by
    rw [← hQ]; exact (Nat.sub_le _ _).trans (V.hFQ _ S.rin.x2_lt)
  have hP1 : (G (CfB.pP q β (oC1 R o))).natAbs ≤ (Kh + CoefR.KF r) * 2 ^ (R.tD * 7) := by
    rw [(S.cIn1 hd1 hq1).par_val]; exact hdl
  have hP2 : (G (CfB.pP q β (oC2 R q β o))).natAbs ≤ (Kh + CoefR.KF r) * 2 ^ (R.tD * 7) := by
    rw [(S.cIn2 hd2 hq2).par_val]; exact hdl
  have hsum : R.K₁ + (q + 1) + (q + 1) + (Kh + CoefR.KF r) ≤ R.K₁ + R.K₂ + R.Kh + R.bF := by
    omega
  unfold parE
  split_ifs with h0
  · have m1 := bm (pv := o + R.oD) (p := 0) (K := R.K₁) (by simpa using pb (j := 0) (by norm_num))
      (by omega)
    have m2 := bm (pv := o + R.oD + 1) (p := R.K₁) (K := q + 1) (pb (by norm_num)) (by omega)
    have m3 := bm (pv := o + R.oD + 3) (p := R.K₁ + (q + 1)) (K := q + 1) (pb (by norm_num))
      (by omega)
    have m5 : MO (fun v => (G v).natAbs) R.W (var (CfB.pP q β (oC1 R o)))
        ((Kh + CoefR.KF r) * 2 ^ (R.tD * 7)) :=
      MO.var' hP1 (hlt _ (Nat.mul_le_mul_right _ (by omega)))
    refine (MO.add' (MO.add' (MO.add' m1 m2 (hlt _ (by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))) m3
      (hlt _ (by rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))) m5
      (hlt _ (by rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
                 exact Nat.mul_le_mul_right _ (by omega)))).mono ?_
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) hK8
  · have m2 := bm (pv := o + R.oD + 4) (p := R.K₁) (K := q + 1) (pb (by norm_num)) (by omega)
    have m3 := bm (pv := o + R.oD + 6) (p := R.K₁ + (q + 1)) (K := q + 1) (pb (by norm_num))
      (by omega)
    have m5 : MO (fun v => (G v).natAbs) R.W (var (CfB.pP q β (oC2 R q β o)))
        ((Kh + CoefR.KF r) * 2 ^ (R.tD * 7)) :=
      MO.var' hP2 (hlt _ (Nat.mul_le_mul_right _ (by omega)))
    refine (MO.add' (MO.add' m2 m3 (hlt _ (by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))) m5
      (hlt _ (by rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))).mono
      ?_
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) hK8

theorem parE_allIn {u : ℕ} (hu : u < 2) : (parE R q β o u).AllIn R.W G :=
  allIn_of_MO (S.parE_MO V htA hWr hKt hmask hu)

/-- **The parities of the new words** are at most `2^{8 t_D}` in absolute value. -/
theorem parW_bd {u : ℕ} (hu : u < 2) : (G (oPW R q β o + u)).natAbs ≤ 2 ^ (R.tD * 8) := by
  have h : G (oPW R q β o + u) = (parE R q β o u).eval G := S.fixP u hu
  have hm := (S.parE_MO V htA hWr hKt hmask hu).2
  have ha := abs_eval_le' (B := fun v => (G v).natAbs) (v := G)
    (fun w => by rw [Int.abs_eq_natAbs]) (parE R q β o u)
  rw [← h, Int.abs_eq_natAbs] at ha
  have : (G (oPW R q β o + u)).natAbs ≤ (parE R q β o u).mag (fun v => (G v).natAbs) := by
    exact_mod_cast ha
  omega

include hbF in
/-- **The ranges and preconditions of the row-word block with binary coefficient records.** -/
theorem allIn_pre : ∀ y ∈ RowW R q r β Kh wr wi pq pm pu pok o, y.AllIn R.W G ∧ y.Pre G := by
  obtain ⟨a1, a2, a3⟩ := S.rin.agg1 V.hx₁ V.hsel
  obtain ⟨b1, b2⟩ := S.rin.agg2
  have hle : RPar.FN R qn m₀ okN uN x₁ ≤ RPar.FN R qn m₀ okN uN (x₁ + 1) := by
    have := (V.hsel x₁ V.hx₁).2 rfl; omega
  have hQ : R.Q = 2 ^ q := by rw [← S.hq]
  have hd1 : G (o + R.oD + 3) =
      ((RPar.FN R qn m₀ okN uN (x₁ + 1) - RPar.FN R qn m₀ okN uN x₁ : ℕ) : ℤ) := by
    rw [S.rin.len1_val, a2, a3]; push_cast [hle]; ring
  have hd2 : G (o + R.oD + 6) =
      ((RPar.FN R qn m₀ okN uN (RPar.x2N R qn + 1) - RPar.FN R qn m₀ okN uN (RPar.x2N R qn) :
        ℕ) : ℤ) := by
    rw [S.rin.len2_val, b1, b2]; push_cast [V.hm2]; ring
  have hq1 : RPar.FN R qn m₀ okN uN (x₁ + 1) - RPar.FN R qn m₀ okN uN x₁ ≤ 2 ^ q := by
    rw [← hQ]; exact (Nat.sub_le _ _).trans (V.hFQ _ V.hx₁)
  have hq2 : RPar.FN R qn m₀ okN uN (RPar.x2N R qn + 1) -
      RPar.FN R qn m₀ okN uN (RPar.x2N R qn) ≤ 2 ^ q := by
    rw [← hQ]; exact (Nat.sub_le _ _).trans (V.hFQ _ S.rin.x2_lt)
  intro y hy
  simp only [RowW, List.mem_append, List.mem_map, List.mem_ofFn, List.mem_cons,
    List.not_mem_nil, or_false] at hy
  rcases hy with ((((⟨ex, hex, rfl⟩ | rfl) | h3) | h4) | ⟨u, rfl⟩)
  · exact ⟨S.rin.Row_allIn V htA hWr hKt hbF hmask ex hex, trivial⟩
  · exact ⟨inRange_zero, trivial⟩
  · exact (S.cIn1 hd1 hq1).allIn_pre y h3
  · exact (S.cIn2 hd2 hq2).allIn_pre y h4
  · exact ⟨S.parE_allIn V htA hWr hKt hmask u.2, trivial⟩

end Ranges

end RWIn

end RwW

end LinearQuerySynthesis
