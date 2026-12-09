import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA
import LinearQuerySynthesis.Consistency.Generation.CampW9c.CoefAWf
import LinearQuerySynthesis.Refined.CoefWf
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefBlkA
import LinearQuerySynthesis.Consistency.Generation.CampW9c.CoefAVal

/-!
# The values of the column-word block `ClA.ColA`

`ClA.ColA` keeps the prefix `C.preE` of `ClC.CPar.Col` (the selection of the two column words) and
replaces the angle, record and gate blocks by two amplitude-coefficient blocks `CfA.CoefA` on the
selected entries and the two parities. The package's value lemmas of the prefix (`CPar.CIn2`,
`FbCirc/ColVal2.lean`) and its ranges (`CPar.CIn2.CRgZ`, `Refined/ColRangeZ.lean`) take a fixed point
of the whole block `C.Col` and the word length of its angle and gate blocks. Here they are used
through a completion:

* `aux C`: `C` with the angle precision `7` (`{ C with prec:= 7 }`). The prefix does not read the
  precision, so `(aux C).preE = C.preE` and the layouts agree; the angle condition of `CIn2` becomes
  `b_R + 1 + 10 (b_B + 1) + 4 < W - 1`, which holds at the word length `WireCA.WWA` (the package's
  `prec` does not fit there);
* `ext C … G`: the values of the program `(aux C).Col` from `o` on the point `G`. On a fixed point of
  the prefix it agrees with `G` below the end `o + nPre` of the prefix (`ext_eq`), and it is a fixed
  point of all of `(aux C).Col` (`ext_fix`, `aux_Col_ok`). `CIn_ext`, `RepW_ext`, `RepB_ext`,
  `CIn2_aux` build the package's inputs of `aux C` at `ext C … G` from facts about `G`.

**`CWInA`**: a fixed point `G` of `ColA`, the inputs `CIn2` of `aux C` at `ext C … G`, `q = qQ`, mask
bits, `q < 2^{K_h}`, `b_R + 1 ≤ E` and the word length `4 r + 2 q + 2 E + 3 K_h + 12 < W - 1`.

* `X1_bd`, `Y1_bd`, `X2_bd`, `Y2_bd` (**the column entry bound**): the selected entries are at most
  `2^{b_R + 1}` in absolute value (`CIn2.gx_bd`); `WireCA.bR_le_VW`: `b_R + 1 ≤ V_W + 1`, so the
  coefficient blocks of the stage take `E = V_W + 1` (`CfA.hW_WWA`);
* `cIn1`, `cIn2`: the inputs `CfA.CIn` of the two coefficient blocks (built from the fixed point of
  `ColA`, with the entries `X = G (sP o 4)`, `Y = G (sP o 5)` and `X = G (sP o 10)`, `Y = G (sP o 11)`);
* **`P1W_val`**, **`P2W_val`**: the two parity words are the parities of the label code, `l`, `d`
  and the amplitude-coefficient fields `CoefA.coefFieldsA K_h r d z` of the selected amplitude
  `z = zOfB b_R G (sP o 4) (sP o 5)` (resp. `(sP o 10)`, `(sP o 11)`) with the mask;
* `parE_MO`, `parE_allIn`, **`parW_bd`**, **`allIn_pre`**: the ranges (the package's
  `ClW.CWIn.parW_bd`, `ClW.CWIn.allIn_pre` for `ColA`), given ranges `CRgZ` of `aux C` at `ext C … G`.
-/


namespace LinearQuerySynthesis

namespace ClA

open SLC SLC.WExp Exec FbC ClC Refined Refined.XC

variable (C : CPar) (q r β Kh : ℕ)

/-! ### The completion of the prefix -/

/-- The column parameters `C` with the angle precision `7`. The prefix of `ClC.CPar.Col` does not
read the precision. -/
def aux : CPar := { C with prec := 7 }

/-- The completion of `G` by the column-word block of `aux C` from `o`: `G` below `o`, then the
words of `(aux C).Col`. -/
def ext (pq pρ pκ pW pB o : ℕ) (G : ℕ → ℤ) : ℕ → ℤ :=
  letsEval ((aux C).Col pq pρ pκ pW pB o) G o

/-- **The inputs of the column-word block with amplitude-coefficient records**: a fixed point `G` of
the block, the inputs `CIn2` of the prefix (for `aux C`, at the completion `ext C … G`), the record
width, the mask bits, the width field of the coefficient blocks, the bound `2^E` of the entries
(`b_R + 1 ≤ E`), and the word length of the coefficient blocks (linear in `r + q + E + K_h`). -/
structure CWInA (pq pρ pκ pW pB o : ℕ) (G : ℕ → ℤ) (qr ρ κ A E : ℕ) : Prop where
  fix : XIsFix (ColA C q r β Kh pq pρ pκ pW pB o) G o
  cin : (aux C).CIn2 pq pρ pκ pW pB o (ext C pq pρ pκ pW pB o G) qr ρ κ A
  hq : C.qQ = q
  hm01 : ∀ m < C.K₁ + ClW.KR q β + (Kh + CoefR.KF r), G m = 0 ∨ G m = 1
  hKh : q < 2 ^ Kh
  hE : C.bR + 1 ≤ E
  hWc : 4 * r + 2 * q + 2 * E + 3 * Kh + 12 < C.W - 1

section Ext

variable {C q r β Kh} {pq pρ pκ pW pB o : ℕ} {G : ℕ → ℤ}

/-- **The completion agrees with a fixed point of the prefix below the end of the prefix.** -/
theorem ext_eq (h : IsFix (List.ofFn fun u : Fin C.nPre => C.preE pq pρ pκ pW pB o u) G o)
    {u : ℕ} (hu : u < o + C.nPre) : ext C pq pρ pκ pW pB o G u = G u := by
  unfold ext CPar.Col
  simp only [List.append_assoc]
  rw [letsEval_append, List.length_ofFn,
    letsEval_lt _ _ _ (show u < o + (aux C).nPre from hu)]
  exact congrFun (letsEval_eq_self _ G o h) u

/-- **The completion is a fixed point of the column-word block of `aux C`.** -/
theorem ext_fix (hok : LetsOK ((aux C).Col pq pρ pκ pW pB o) o) :
    IsFix ((aux C).Col pq pρ pκ pW pB o) (ext C pq pρ pκ pW pB o G) o :=
  isFix_letsEval hok G

/-- The block of `aux C` reads earlier words only (`CPar.Col_ok`). -/
theorem aux_Col_ok (hpq : pq < o) (hpρ : pρ < o) (hpκ : pκ < o)
    (hpW : ∀ p < C.d, ∀ c < C.d, ∀ q' < 2, C.wP pW p c q' < o)
    (hpB : ∀ j < C.s, ∀ i < C.K, C.bP pB j i < o) (hmask : C.K₁ + C.K₂ + C.Kh + C.bF ≤ o)
    (hbF : 1 ≤ C.bF) : LetsOK ((aux C).Col pq pρ pκ pW pB o) o :=
  (aux C).Col_ok hpq hpρ hpκ hpW hpB hmask hbF

/-- **The inputs `CIn` of `aux C` at the completion**, from facts about `G`. -/
theorem CIn_ext {qr ρ κ A : ℕ}
    (h : IsFix (List.ofFn fun u : Fin C.nPre => C.preE pq pρ pκ pW pB o u) G o)
    (hok : LetsOK ((aux C).Col pq pρ pκ pW pB o) o) (hpq : pq < o) (hpρ : pρ < o)
    (hpκ : pκ < o) (hq : G pq = (qr : ℤ)) (hρ : G pρ = (ρ : ℤ)) (hκ : G pκ = (κ : ℤ))
    (hqA : qr < 2 ^ A) (hρA : ρ < 2 ^ A) (hκA : κ < 2 ^ A) (hk : 0 < C.k)
    (hDA : 2 * C.D + C.d + C.Q + 4 ≤ 2 ^ A) (hWA : A + 4 < C.W - 1) :
    (aux C).CIn pq pρ pκ pW pB o (ext C pq pρ pκ pW pB o G) qr ρ κ A :=
  ⟨ext_fix hok, (ext_eq h (by omega)).trans hq, (ext_eq h (by omega)).trans hρ,
    (ext_eq h (by omega)).trans hκ, hqA, hρA, hκA, hk, hDA, hWA⟩

/-- The weight words of the completion. -/
theorem RepW_ext (h : IsFix (List.ofFn fun u : Fin C.nPre => C.preE pq pρ pκ pW pB o u) G o)
    (hpW : ∀ p < C.d, ∀ c < C.d, ∀ q' < 2, C.wP pW p c q' < o)
    {Wm : Matrix (Fin C.k ⊕ Fin C.s) (Fin C.k ⊕ Fin C.s) QC} (hW : C.RepW G pW Wm) :
    (aux C).RepW (ext C pq pρ pκ pW pB o G) pW Wm := by
  intro p c q' hq'
  have hlt : C.wP pW p c q' < o := hpW p p.2 c c.2 q' hq'
  have e : ext C pq pρ pκ pW pB o G (C.wP pW p c q') = G (C.wP pW p c q') :=
    ext_eq h (by omega)
  exact e ▸ hW p c q' hq'

/-- The bit words of the completion. -/
theorem RepB_ext (h : IsFix (List.ofFn fun u : Fin C.nPre => C.preE pq pρ pκ pW pB o u) G o)
    (hpB : ∀ j < C.s, ∀ i < C.K, C.bP pB j i < o) {cz : ℕ → ℕ} (hB : C.RepB G pB cz) :
    (aux C).RepB (ext C pq pρ pκ pW pB o G) pB cz := by
  intro j hj i hi
  have hlt : C.bP pB j i < o := hpB j hj i hi
  have e : ext C pq pρ pκ pW pB o G (C.bP pB j i) = G (C.bP pB j i) := ext_eq h (by omega)
  exact e ▸ hB j hj i hi

/-- **The inputs `CIn2` of `aux C`**: the angle condition at the precision `7`. -/
theorem CIn2_aux {G' : ℕ → ℤ} {qr ρ κ A : ℕ} (S : (aux C).CIn pq pρ pκ pW pB o G' qr ρ κ A)
    (hS : (aux C).FN ρ (fun h a q' => G' ((aux C).gP o h a q')) (aux C).D ≤ (aux C).Q)
    (hgb : ∀ h < C.L, ∀ a < C.k, ∀ q' < 2, (G' (C.gP o h a q')).natAbs ≤ 2 ^ (C.bR + 1))
    (hbB : 1 ≤ C.bB) (hbF : 1 ≤ C.bF) (hWang : C.bR + 1 + (7 + 3) * (C.bB + 1) + 4 < C.W - 1)
    (hWgate : 3 * GtC.Ks C.qQ C.bF + (GtC.pF C.bF + 3) * (C.bF + 1) + 8 < C.W - 1) :
    (aux C).CIn2 pq pρ pκ pW pB o G' qr ρ κ A :=
  { toCIn := S, hS := hS, hgb := hgb, hprec := le_rfl, hbB := hbB, hbF := hbF, hWang := hWang,
    hWgate := hWgate }

/-- The prefix of a fixed point of `ColA` is a fixed point of the prefix of `ClC.CPar.Col`. -/
theorem ColA_fix_pre (h : XIsFix (ColA C q r β Kh pq pρ pκ pW pB o) G o) :
    IsFix (List.ofFn fun u : Fin C.nPre => C.preE pq pρ pκ pW pB o u) G o := by
  have h1 := h.left.left.left
  intro j hj
  have := h1 j (by rw [List.length_map]; exact hj)
  simpa only [List.getElem_map, XE.eval] using this

end Ext

/-- The numerators of a point `zOfB E G px py` are a positive multiple of its words: with
`c = den(re) den(im)`, `c G px = 2^E (numXY z).1` and `c G py = 2^E (numXY z).2`. -/
theorem numXY_zOfB (E : ℕ) (G : ℕ → ℤ) (px py : ℕ) :
    (((zOfB E G px py).re.den * (zOfB E G px py).im.den : ℕ) : ℤ) * G px =
        2 ^ E * (Refined.CoefA.numXY (zOfB E G px py)).1 ∧
      (((zOfB E G px py).re.den * (zOfB E G px py).im.den : ℕ) : ℤ) * G py =
        2 ^ E * (Refined.CoefA.numXY (zOfB E G px py)).2 := by
  have hE : (2 : ℚ) ^ E ≠ 0 := by positivity
  have ha : (zOfB E G px py).re * 2 ^ E = ((G px : ℤ) : ℚ) := by
    show ((G px : ℤ) : ℚ) / 2 ^ E * 2 ^ E = _
    exact div_mul_cancel₀ _ hE
  have hb : (zOfB E G px py).im * 2 ^ E = ((G py : ℤ) : ℚ) := by
    show ((G py : ℤ) : ℚ) / 2 ^ E * 2 ^ E = _
    exact div_mul_cancel₀ _ hE
  have h1 : (zOfB E G px py).re * (zOfB E G px py).re.den = (zOfB E G px py).re.num :=
    Rat.mul_den_eq_num _
  have h2 : (zOfB E G px py).im * (zOfB E G px py).im.den = (zOfB E G px py).im.num :=
    Rat.mul_den_eq_num _
  constructor
  · have : (((((zOfB E G px py).re.den * (zOfB E G px py).im.den : ℕ) : ℤ) * G px : ℤ) : ℚ) =
        ((2 ^ E * (Refined.CoefA.numXY (zOfB E G px py)).1 : ℤ) : ℚ) := by
      simp only [Refined.CoefA.numXY]
      push_cast
      rw [← h1]
      linear_combination
        (((zOfB E G px py).re.den : ℚ) * ((zOfB E G px py).im.den : ℚ)) * ha.symm
    exact_mod_cast this
  · have : (((((zOfB E G px py).re.den * (zOfB E G px py).im.den : ℕ) : ℤ) * G py : ℤ) : ℚ) =
        ((2 ^ E * (Refined.CoefA.numXY (zOfB E G px py)).2 : ℤ) : ℚ) := by
      simp only [Refined.CoefA.numXY]
      push_cast
      rw [← h2]
      linear_combination
        (((zOfB E G px py).re.den : ℚ) * ((zOfB E G px py).im.den : ℚ)) * hb.symm
    exact_mod_cast this

theorem den_mul_pos (z : QC) : (0 : ℤ) < ((z.re.den * z.im.den : ℕ) : ℤ) := by
  exact_mod_cast Nat.mul_pos z.re.den_pos z.im.den_pos

/-! ### The values -/

namespace CWInA

variable {C q r β Kh} {pq pρ pκ pW pB o : ℕ} {G : ℕ → ℤ} {qr ρ κ A E : ℕ}
  (S : CWInA C q r β Kh pq pρ pκ pW pB o G qr ρ κ A E)
include S

theorem fixPre : IsFix (List.ofFn fun u : Fin C.nPre => C.preE pq pρ pκ pW pB o u) G o :=
  ColA_fix_pre S.fix

/-- The completion agrees with `G` below the end of the prefix. -/
theorem eqE {u : ℕ} (hu : u < o + C.nPre) : ext C pq pρ pκ pW pB o G u = G u :=
  ext_eq S.fixPre hu

theorem sP_eq {j : ℕ} (hj : j < 13) :
    ext C pq pρ pκ pW pB o G (C.sP o j) = G (C.sP o j) :=
  S.eqE (by comega)

theorem fixP (u : ℕ) (hu : u < 2) : G (oPW C q o + u) = (parE C q o u).eval G := by
  have h := S.fix.right
  simp only [List.length_append, List.length_map, List.length_ofFn, CfA.CoefA_length] at h
  have := h.ofFn ⟨u, hu⟩
  simp only [XE.eval] at this
  rw [← this]
  congr 1
  all_goals (simp only [oPW, oC2, oC1]; omega)

/-! #### The words of the prefix -/

theorem code1 : G (C.sP o 0) = ((aux C).codeN S.cin.k1 : ℤ) :=
  (S.sP_eq (j := 0) (by norm_num)).symm.trans S.cin.code1_val

theorem left1 : G (C.sP o 1) = ((aux C).FN ρ S.cin.gW S.cin.k1 : ℤ) :=
  (S.sP_eq (j := 1) (by norm_num)).symm.trans S.cin.left1_val

theorem len1 : G (C.sP o 3) =
    (((aux C).FRN ρ S.cin.gW S.cin.k1 - (aux C).FN ρ S.cin.gW S.cin.k1 : ℕ) : ℤ) :=
  (S.sP_eq (j := 3) (by norm_num)).symm.trans S.cin.len1_val

theorem X1 : G (C.sP o 4) = (aux C).gx S.cin.gW S.cin.k1 0 :=
  (S.sP_eq (j := 4) (by norm_num)).symm.trans S.cin.X1_val

theorem Y1 : G (C.sP o 5) = - (aux C).gx S.cin.gW S.cin.k1 1 :=
  (S.sP_eq (j := 5) (by norm_num)).symm.trans S.cin.Y1_val

theorem left2 : G (C.sP o 7) = ((aux C).FN ρ S.cin.gW S.cin.k2 : ℤ) :=
  (S.sP_eq (j := 7) (by norm_num)).symm.trans S.cin.left2_val

theorem len2 : G (C.sP o 9) =
    (((aux C).FRN ρ S.cin.gW S.cin.k2 - (aux C).FN ρ S.cin.gW S.cin.k2 : ℕ) : ℤ) :=
  (S.sP_eq (j := 9) (by norm_num)).symm.trans S.cin.len2_val

theorem X2 : G (C.sP o 10) = (aux C).gx S.cin.gW S.cin.k2 0 :=
  (S.sP_eq (j := 10) (by norm_num)).symm.trans S.cin.X2_val

theorem Y2 : G (C.sP o 11) = - (aux C).gx S.cin.gW S.cin.k2 1 :=
  (S.sP_eq (j := 11) (by norm_num)).symm.trans S.cin.Y2_val

/-- The selected amplitudes read from `G` are those read from the completion. -/
theorem z1_ext : zOfB C.bR (ext C pq pρ pκ pW pB o G) (C.sP o 4) (C.sP o 5) =
    zOfB C.bR G (C.sP o 4) (C.sP o 5) := by
  unfold zOfB
  rw [S.sP_eq (j := 4) (by norm_num), S.sP_eq (j := 5) (by norm_num)]

theorem z2_ext : zOfB C.bR (ext C pq pρ pκ pW pB o G) (C.sP o 10) (C.sP o 11) =
    zOfB C.bR G (C.sP o 10) (C.sP o 11) := by
  unfold zOfB
  rw [S.sP_eq (j := 10) (by norm_num), S.sP_eq (j := 11) (by norm_num)]

/-! #### The column entry bound -/

/-- **The column entry bound**: the selected entries are at most `2^{b_R + 1}`. -/
theorem X1_bd : (G (C.sP o 4)).natAbs ≤ 2 ^ (C.bR + 1) := by
  rw [S.X1]; exact S.cin.gx_bd _ (by norm_num)

theorem Y1_bd : (G (C.sP o 5)).natAbs ≤ 2 ^ (C.bR + 1) := by
  rw [S.Y1, Int.natAbs_neg]; exact S.cin.gx_bd _ (by norm_num)

theorem X2_bd : (G (C.sP o 10)).natAbs ≤ 2 ^ (C.bR + 1) := by
  rw [S.X2]; exact S.cin.gx_bd _ (by norm_num)

theorem Y2_bd : (G (C.sP o 11)).natAbs ≤ 2 ^ (C.bR + 1) := by
  rw [S.Y2, Int.natAbs_neg]; exact S.cin.gx_bd _ (by norm_num)

theorem pow_E : 2 ^ (C.bR + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) S.hE

theorem len1_le : (aux C).FRN ρ S.cin.gW S.cin.k1 - (aux C).FN ρ S.cin.gW S.cin.k1 ≤ 2 ^ q := by
  have h : (aux C).FRN ρ S.cin.gW S.cin.k1 - (aux C).FN ρ S.cin.gW S.cin.k1 ≤ 2 ^ C.qQ :=
    (Nat.sub_le _ _).trans (CPar.FRN_le S.cin.hS)
  rwa [S.hq] at h

theorem len2_le : (aux C).FRN ρ S.cin.gW S.cin.k2 - (aux C).FN ρ S.cin.gW S.cin.k2 ≤ 2 ^ q := by
  have h : (aux C).FRN ρ S.cin.gW S.cin.k2 - (aux C).FN ρ S.cin.gW S.cin.k2 ≤ 2 ^ C.qQ :=
    (Nat.sub_le _ _).trans (CPar.FRN_le S.cin.hS)
  rwa [S.hq] at h

theorem mask01 {i : ℕ} (hi : i < Kh + CoefR.KF r) :
    G (C.K₁ + ClW.KR q β + i) = 0 ∨ G (C.K₁ + ClW.KR q β + i) = 1 :=
  S.hm01 _ (by omega)

/-! #### The coefficient blocks -/

/-- **The inputs of the first coefficient block** (entry `(G (sP o 4), G (sP o 5))`). -/
theorem cIn1 : CfA.CIn C.W q r Kh E (C.sP o 3) (C.sP o 4) (C.sP o 5) (C.K₁ + ClW.KR q β)
    (oC1 C o) G ((aux C).FRN ρ S.cin.gW S.cin.k1 - (aux C).FN ρ S.cin.gW S.cin.k1)
    (G (C.sP o 4)) (G (C.sP o 5)) where
  fix := by
    have h := S.fix.left.left.right
    simp only [List.length_map, List.length_ofFn] at h
    exact h
  hd := S.len1
  hx := rfl
  hy := rfl
  hdQ := S.len1_le
  hXb := S.X1_bd.trans S.pow_E
  hYb := S.Y1_bd.trans S.pow_E
  hm _ hi := S.mask01 hi
  hKh := S.hKh
  hW := S.hWc

/-- **The inputs of the second coefficient block** (entry `(G (sP o 10), G (sP o 11))`). -/
theorem cIn2 : CfA.CIn C.W q r Kh E (C.sP o 9) (C.sP o 10) (C.sP o 11) (C.K₁ + ClW.KR q β)
    (oC2 C q o) G ((aux C).FRN ρ S.cin.gW S.cin.k2 - (aux C).FN ρ S.cin.gW S.cin.k2)
    (G (C.sP o 10)) (G (C.sP o 11)) where
  fix := by
    have h := S.fix.left.right
    simp only [List.length_append, List.length_map, List.length_ofFn, CfA.CoefA_length] at h
    have e : o + (C.nPre + CfA.nB q) = oC2 C q o := by simp only [oC2, oC1]; omega
    rwa [e] at h
  hd := S.len2
  hx := rfl
  hy := rfl
  hdQ := S.len2_le
  hXb := S.X2_bd.trans S.pow_E
  hYb := S.Y2_bd.trans S.pow_E
  hm _ hi := S.mask01 hi
  hKh := S.hKh
  hW := S.hWc

/-- The parity word of the first coefficient block: the amplitude-coefficient fields of the
selected amplitude `zOfB b_R G (sP o 4) (sP o 5)`. -/
theorem par1A : G (CfA.pP q (oC1 C o)) =
    CfB.dotI (Refined.CoefA.coefFieldsA Kh r
      ((aux C).FRN ρ S.cin.gW S.cin.k1 - (aux C).FN ρ S.cin.gW S.cin.k1)
      (zOfB C.bR G (C.sP o 4) (C.sP o 5))) G (C.K₁ + ClW.KR q β) := by
  obtain ⟨h1, h2⟩ := numXY_zOfB C.bR G (C.sP o 4) (C.sP o 5)
  exact S.cIn1.par_valA _ (den_mul_pos _) (by positivity) h1 h2

/-- The parity word of the second coefficient block. -/
theorem par2A : G (CfA.pP q (oC2 C q o)) =
    CfB.dotI (Refined.CoefA.coefFieldsA Kh r
      ((aux C).FRN ρ S.cin.gW S.cin.k2 - (aux C).FN ρ S.cin.gW S.cin.k2)
      (zOfB C.bR G (C.sP o 10) (C.sP o 11))) G (C.K₁ + ClW.KR q β) := by
  obtain ⟨h1, h2⟩ := numXY_zOfB C.bR G (C.sP o 10) (C.sP o 11)
  exact S.cIn2.par_valA _ (den_mul_pos _) (by positivity) h1 h2

/-! #### The parities -/

/-- **The parity of the first word** of `oracleBitWireA` with the mask: the label code, the record
fields `l`, `d`, and the amplitude-coefficient fields of `d` and the selected amplitude. -/
theorem P1W_val : G (oPW C q o) =
    TmC.TPar.bsum G ((aux C).codeN S.cin.k1) 0 C.K₁ +
      TmC.TPar.bsum G ((aux C).FN ρ S.cin.gW S.cin.k1) C.K₁ (q + 1) +
      TmC.TPar.bsum G ((aux C).FRN ρ S.cin.gW S.cin.k1 - (aux C).FN ρ S.cin.gW S.cin.k1)
        (C.K₁ + (q + 1)) (q + 1) +
      CfB.dotI (Refined.CoefA.coefFieldsA Kh r
        ((aux C).FRN ρ S.cin.gW S.cin.k1 - (aux C).FN ρ S.cin.gW S.cin.k1)
        (zOfB C.bR G (C.sP o 4) (C.sP o 5))) G (C.K₁ + ClW.KR q β) := by
  have := S.fixP 0 (by norm_num)
  rw [add_zero, parE, ite_eq_left rfl] at this
  simp only [eval] at this
  rw [this, CPar.CIn2.bitDot_val S.code1, CPar.CIn2.bitDot_val S.left1,
    CPar.CIn2.bitDot_val S.len1, S.par1A]

/-- **The parity of the second word.** -/
theorem P2W_val : G (oPW C q o + 1) =
    TmC.TPar.bsum G ((aux C).FN ρ S.cin.gW S.cin.k2) C.K₁ (q + 1) +
      TmC.TPar.bsum G ((aux C).FRN ρ S.cin.gW S.cin.k2 - (aux C).FN ρ S.cin.gW S.cin.k2)
        (C.K₁ + (q + 1)) (q + 1) +
      CfB.dotI (Refined.CoefA.coefFieldsA Kh r
        ((aux C).FRN ρ S.cin.gW S.cin.k2 - (aux C).FN ρ S.cin.gW S.cin.k2)
        (zOfB C.bR G (C.sP o 10) (C.sP o 11))) G (C.K₁ + ClW.KR q β) := by
  have := S.fixP 1 (by norm_num)
  rw [parE, ite_eq_right (by norm_num)] at this
  simp only [eval] at this
  rw [this, CPar.CIn2.bitDot_val S.left2, CPar.CIn2.bitDot_val S.len2, S.par2A]

/-! #### The ranges -/

section Ranges

variable {Wm : Matrix (Fin (aux C).k ⊕ Fin (aux C).s) (Fin (aux C).k ⊕ Fin (aux C).s) QC}
  {cz : ℕ → ℕ} {Zt : QArr (aux C).s (aux C).s}
  {x : (Fin (aux C).k ⊕ Fin (aux C).s) ⊕ Fin (aux C).L} {T : S.cin.toCIn.SpecZ Wm cz Zt x}
  {V : ℕ} (R : S.cin.CRgZ T V)
include R

/-- The words of the prefix are in range at `G` (from the ranges of the completion). -/
theorem preG_allIn (hpq : pq < o) (hpρ : pρ < o) (hpκ : pκ < o)
    (hpW : ∀ p < C.d, ∀ c < C.d, ∀ q' < 2, C.wP pW p c q' < o)
    (hpB : ∀ j < C.s, ∀ i < C.K, C.bP pB j i < o) {u : ℕ} (hu : u < C.nPre) :
    (C.preE pq pρ pκ pW pB o u).AllIn C.W G :=
  SLC.WExp.allIn_congr (C.preE_vars hpq hpρ hpκ hpW hpB hu) (fun _ hv => S.eqE (by omega))
    (R.pre_allIn hu)

/-- The static bound of the parities of the two words (every `u`: `parE` of `u ≥ 1` is the second
word; `ClW.CWIn.parE_MO` also asks `u < 2`). -/
theorem parE_MO (hK : ClW.KR q β + (Kh + CoefR.KF r) ≤ C.K₂ + C.Kh + C.bF) (u : ℕ) :
    MO (fun v => (G v).natAbs) C.W (parE C q o u) (2 ^ (V * 8)) := by
  have hV := R.V1
  have hKV : C.K₁ + C.K₂ + C.Kh + C.bF ≤ 2 ^ V := R.hK
  have hkr : ClW.KR q β = (q + 1) + ((q + 1) + β) := rfl
  have hW1 : V * 7 < C.W - 1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) R.hW
  have hK8 : (C.K₁ + ClW.KR q β + (Kh + CoefR.KF r)) * 2 ^ (V * 7) ≤ 2 ^ (V * 8) := by
    calc (C.K₁ + ClW.KR q β + (Kh + CoefR.KF r)) * 2 ^ (V * 7) ≤ 2 ^ V * 2 ^ (V * 7) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (V * 8) := by rw [← pow_add]; ring_nf
  have hlt : ∀ y : ℕ, y ≤ (C.K₁ + ClW.KR q β + (Kh + CoefR.KF r)) * 2 ^ (V * 7) →
      y < 2 ^ (C.W - 1) :=
    fun y hy => lt_of_le_of_lt (hy.trans hK8) (R.pw2 (c := 8) (by norm_num))
  have hmk : ∀ p K, p + K ≤ C.K₁ + ClW.KR q β + (Kh + CoefR.KF r) → ∀ m < K,
      (G (p + m)).natAbs ≤ 2 ^ V := fun p K h m hm => by
    have h01 : (G (p + m)).natAbs ≤ 1 := by
      rcases S.hm01 (p + m) (by omega) with h0 | h0 <;> rw [h0] <;> norm_num
    exact h01.trans Nat.one_le_two_pow
  have bm : ∀ {pv p K : ℕ}, (G pv).natAbs ≤ 2 ^ V →
      p + K ≤ C.K₁ + ClW.KR q β + (Kh + CoefR.KF r) →
      MO (fun v => (G v).natAbs) C.W (TmC.TPar.bitDot pv p K) (K * 2 ^ (V * 7)) :=
    fun hv hp => CPar.CIn2.CRgZ.bitDot_MO' hV hv (hmk _ _ hp) hW1
      (hlt _ (Nat.mul_le_mul_right _ (by omega)))
  have hs : ∀ j < 13, (G (C.sP o j)).natAbs ≤ 2 ^ V := fun j hj => by
    have h := R.pre_bd (u := C.oS + j) (show C.oS + j < C.nPre by comega)
    rw [← Nat.add_assoc] at h
    rw [← S.sP_eq hj]
    exact h
  have hmask01 : ∀ i < Kh + CoefR.KF r,
      0 ≤ G (C.K₁ + ClW.KR q β + i) ∧ G (C.K₁ + ClW.KR q β + i) ≤ 1 := fun i hi => by
    rcases S.mask01 hi with h | h <;> rw [h] <;> norm_num
  have hP1 : (G (CfA.pP q (oC1 C o))).natAbs ≤ (Kh + CoefR.KF r) * 2 ^ (V * 7) := by
    rw [S.cIn1.par_val]
    exact (TmW.TWIn.dotI_bd _ hmask01).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hP2 : (G (CfA.pP q (oC2 C q o))).natAbs ≤ (Kh + CoefR.KF r) * 2 ^ (V * 7) := by
    rw [S.cIn2.par_val]
    exact (TmW.TWIn.dotI_bd _ hmask01).trans (Nat.le_mul_of_pos_right _ (by positivity))
  unfold parE
  split_ifs with h0
  · have m1 := bm (pv := C.sP o 0) (p := 0) (K := C.K₁) (hs 0 (by norm_num)) (by omega)
    have m2 := bm (pv := C.sP o 1) (p := C.K₁) (K := q + 1) (hs 1 (by norm_num)) (by omega)
    have m3 := bm (pv := C.sP o 3) (p := C.K₁ + (q + 1)) (K := q + 1) (hs 3 (by norm_num))
      (by omega)
    have m5 : MO (fun v => (G v).natAbs) C.W (var (CfA.pP q (oC1 C o)))
        ((Kh + CoefR.KF r) * 2 ^ (V * 7)) :=
      MO.var' hP1 (hlt _ (Nat.mul_le_mul_right _ (by omega)))
    refine (MO.add' (MO.add' (MO.add' m1 m2 (hlt _ (by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))) m3
      (hlt _ (by rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))) m5
      (hlt _ (by rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
                 exact Nat.mul_le_mul_right _ (by omega)))).mono ?_
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) hK8
  · have m2 := bm (pv := C.sP o 7) (p := C.K₁) (K := q + 1) (hs 7 (by norm_num)) (by omega)
    have m3 := bm (pv := C.sP o 9) (p := C.K₁ + (q + 1)) (K := q + 1) (hs 9 (by norm_num))
      (by omega)
    have m5 : MO (fun v => (G v).natAbs) C.W (var (CfA.pP q (oC2 C q o)))
        ((Kh + CoefR.KF r) * 2 ^ (V * 7)) :=
      MO.var' hP2 (hlt _ (Nat.mul_le_mul_right _ (by omega)))
    refine (MO.add' (MO.add' m2 m3 (hlt _ (by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)))) m5
      (hlt _ (by rw [← Nat.add_mul, ← Nat.add_mul]
                 exact Nat.mul_le_mul_right _ (by omega)))).mono ?_
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) hK8

theorem parE_allIn (hK : ClW.KR q β + (Kh + CoefR.KF r) ≤ C.K₂ + C.Kh + C.bF) (u : ℕ) :
    (parE C q o u).AllIn C.W G :=
  allIn_of_MO (S.parE_MO R hK u)

/-- **The parities of the two words** are at most `2^{8V}` in absolute value. -/
theorem parW_bd (hK : ClW.KR q β + (Kh + CoefR.KF r) ≤ C.K₂ + C.Kh + C.bF) {u : ℕ}
    (hu : u < 2) : (G (oPW C q o + u)).natAbs ≤ 2 ^ (V * 8) := by
  have h : G (oPW C q o + u) = (parE C q o u).eval G := S.fixP u hu
  have hm := (S.parE_MO R hK u).2
  have ha := abs_eval_le' (B := fun v => (G v).natAbs) (v := G)
    (fun w => by rw [Int.abs_eq_natAbs]) (parE C q o u)
  rw [← h, Int.abs_eq_natAbs] at ha
  have : (G (oPW C q o + u)).natAbs ≤ (parE C q o u).mag (fun v => (G v).natAbs) := by
    exact_mod_cast ha
  omega

/-- **The ranges and preconditions of the column-word block with amplitude-coefficient records.** -/
theorem allIn_pre (hK : ClW.KR q β + (Kh + CoefR.KF r) ≤ C.K₂ + C.Kh + C.bF)
    (hpq : pq < o) (hpρ : pρ < o) (hpκ : pκ < o)
    (hpW : ∀ p < C.d, ∀ c < C.d, ∀ q' < 2, C.wP pW p c q' < o)
    (hpB : ∀ j < C.s, ∀ i < C.K, C.bP pB j i < o) :
    ∀ y ∈ ColA C q r β Kh pq pρ pκ pW pB o, y.AllIn C.W G ∧ y.Pre G := by
  intro y hy
  simp only [ColA, List.mem_append, List.mem_map, List.mem_ofFn] at hy
  rcases hy with ((⟨ex, ⟨u, rfl⟩, rfl⟩ | h2) | h3) | ⟨u, rfl⟩
  · exact ⟨S.preG_allIn R hpq hpρ hpκ hpW hpB u.2, trivial⟩
  · exact S.cIn1.allIn_pre y h2
  · exact S.cIn2.allIn_pre y h3
  · exact ⟨S.parE_allIn R hK u, trivial⟩

end Ranges

end CWInA

end ClA

namespace Refined

namespace WireCA

open WireC

/-- **The column entry bound at the stage**: the selected entries of the column blocks are at most
`2^{b_R + 1} ≤ 2^{V_W + 1}` (`ClA.CWInA.X1_bd`), so the coefficient blocks of `WireCA` take
`E = V_W + 1`, whose word length is `CfA.hW_WWA`. -/
theorem bR_le_VW (n p r W i : ℕ) : (cP n p r W i).bR + 1 ≤ VW n p r + 1 := by
  show Prm.bR n p + 1 ≤ VW n p r + 1
  unfold VW; omega

/-- **The completion fits the stage's word length**: the angle and gate conditions of `CIn2` for
`ClA.aux` (`ClA.CIn2_aux`) and the condition `CRgZ.hWa` of `ClA.aux` hold at `WWA` (the
precision `7`, `b_F = 1`). -/
theorem aux_widths_WWA (n p r i : ℕ) :
    (cP n p r (WWA n p r) i).bR + 1 + (7 + 3) * ((cP n p r (WWA n p r) i).bB + 1) + 4 <
        (cP n p r (WWA n p r) i).W - 1 ∧
      3 * GtC.Ks (cP n p r (WWA n p r) i).qQ (cP n p r (WWA n p r) i).bF +
          (GtC.pF (cP n p r (WWA n p r) i).bF + 3) * ((cP n p r (WWA n p r) i).bF + 1) + 8 <
        (cP n p r (WWA n p r) i).W - 1 ∧
      2 * ((ClA.aux (cP n p r (WWA n p r) i)).bR + 1) +
          ((ClA.aux (cP n p r (WWA n p r) i)).prec + 3) *
            ((ClA.aux (cP n p r (WWA n p r) i)).bB + 1) + 8 <
        (ClA.aux (cP n p r (WWA n p r) i)).W - 1 := by
  show Prm.bR n p + 1 + (7 + 3) * (Prm.bB n p + 1) + 4 < WWA n p r - 1 ∧
    3 * GtC.Ks (Prm.qQ n p) 1 + (GtC.pF 1 + 3) * (1 + 1) + 8 < WWA n p r - 1 ∧
    2 * (Prm.bR n p + 1) + (7 + 3) * (Prm.bB n p + 1) + 8 < WWA n p r - 1
  simp only [GtC.Ks, GtC.sF, GtC.pF]
  unfold WWA VW
  omega

end WireCA

end Refined

end LinearQuerySynthesis
