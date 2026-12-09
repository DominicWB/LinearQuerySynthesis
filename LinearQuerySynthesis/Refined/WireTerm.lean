/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireProg
import LinearQuerySynthesis.Refined.TermW

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The terminal stage of the classical compiler on wire addresses

A word program read from the values of the wire first stage (`WireP.prog`): the mask bits, the
validity bit, the depth, kind, offset and column words, the label bits of the address, and the words
of the matrix of level `0` along the history of the address. It computes the bit
`v_X = [X ≤ d₀ + L - 1]` of the column number, the register number
`v_X X · 2^{e_Sc} + t + 2^q N` (`N` the little-endian label number) read by the terminal block
`TmW.TermW` with binary coefficient records, runs that block, and outputs
`[depth ≤ J] · v_X ·` (its tag selection).

* `WireT.tP`, `WireT.WT`: the parameters and the word length of the stage (the record width of the
  block is `K_R + K_F - 1` and its flag precision `1`, so that its mask is the mask of the wire
  oracle);
* `WireT.progT`: the program on `nT` input words; `progT_ok`;
* `WireT.GT`: its run on the words read from the first stage, and the values of its input and
  register words; **`tInW`**, **`twInW`**: the inputs of the terminal block along an address.
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireT

open SLC SLC.WExp XC Exec Bin ChainC

/-! ### The parameters and the program -/

section Params

variable (n p r : ℕ)

/-- The mask width `K₁ + K_W`. -/
abbrev KMt : ℕ := OW.KM n p r
/-- The terminal dimension. -/
abbrev dT : ℕ := Prm.d₀ n
/-- `log₂` of the number of scratch values read by the block: offset and label word. -/
abbrev eSc : ℕ := Prm.qQ n p + Prm.K₁ n p
/-- The bits of the register numbers of the block. -/
abbrev aT : ℕ := eSc n p + Prm.K₁ n p
/-- The scale of the matrix of level `0`. -/
abbrev eT : ℕ := PrmB.eS n p 0
/-- The width of the binary record part. -/
abbrev KRq : ℕ := TmW.KR (Prm.qQ n p) (Prm.bB n p)

/-- **The parameters of the terminal block** at word length `W`. -/
def tP (W : ℕ) : TmC.TPar where
  W := W
  A := aT n p
  d := dT n
  cR0 := (dT n + Prm.L n p) * 2 ^ eSc n p
  cTW := 2 ^ eSc n p
  eSc := eSc n p
  qQ := Prm.qQ n p
  eLb := Prm.qQ n p
  E := eT n p
  prec := Prm.prec n p
  bB := Prm.bB n p
  K₁ := Prm.K₁ n p
  K₂ := KRq n p + CoefR.KF r - 1
  Kh := Prm.Kh n p
  bF := 1

/-- **The word length of the terminal stage**: the sum of the conditions of the block and of the
coefficient blocks. -/
def WT : ℕ :=
  41 * (tP n p r 0).V0 + dT n + Prm.K₁ n p + (KRq n p + CoefR.KF r - 1) + Prm.Kh n p + 1 + 12 +
    (2 * (eT n p + 1) + (Prm.prec n p + 3) * (Prm.bB n p + 1) + 8) +
    (3 * GtC.Ks (Prm.qQ n p) 1 + (GtC.pF 1 + 3) * (1 + 1) + 8) +
    (aT n p + Prm.qQ n p + 4) +
    (4 * CfB.bP r (Prm.bB n p) + 2 * r + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 62)

/-- The terminal block of the stage. -/
abbrev T : TmC.TPar := tP n p r (WT n p r)

theorem V0_eq : (T n p r).V0 = (tP n p r 0).V0 := rfl

/-- The root of unity of the coefficient blocks at scale `2^b`, real part. -/
def wrR : ℤ := ⌊(rootQ (CfB.bP r (Prm.bB n p)) (Prm.bB n p)).re * 2 ^ CfB.bP r (Prm.bB n p)⌋
/-- The imaginary part. -/
def wiR : ℤ := ⌊(rootQ (CfB.bP r (Prm.bB n p)) (Prm.bB n p)).im * 2 ^ CfB.bP r (Prm.bB n p)⌋

/-- The number of input words: the mask, five words, the label bits, the matrix words. -/
abbrev nT : ℕ := KMt n p r + 5 + Prm.K₁ n p + 2 * (dT n * dT n)

/-- The first matrix word. -/
abbrev mB : ℕ := KMt n p r + 5 + Prm.K₁ n p

/-- The matrix sources of the block (real parts first, then imaginary parts). -/
def msrc (u : ℕ) : WExp :=
  if u < 2 * (dT n * dT n) then
    var (mB n p r + (if u % 2 = 0 then u / 2 else dT n * dT n + u / 2))
  else cst 0

/-- The words before the block: `v_X = [X ≤ d₀ + L - 1]`, `v_X X`, the label number `N`, and the
register number `v_X X 2^{e_Sc} + t + 2^q N`. -/
def preW (u : ℕ) : WExp :=
  if u = 0 then geZ (WT n p r) (sub (cst ((dT n + Prm.L n p - 1 : ℕ) : ℤ)) (var (KMt n p r + 4)))
  else if u = 1 then mul (var (nT n p r)) (var (KMt n p r + 4))
  else if u = 2 then sumF (Prm.K₁ n p) (fun i => mul (cst (2 ^ i)) (var (KMt n p r + 5 + i)))
  else add (mul (var (nT n p r + 1)) (cst (2 ^ eSc n p)))
    (add (var (KMt n p r + 3)) (mul (cst (2 ^ Prm.qQ n p)) (var (nT n p r + 2))))

/-- The position of the register number. -/
abbrev pr : ℕ := nT n p r + 3
/-- The position of the block. -/
abbrev oTm : ℕ := nT n p r + 4

/-- The block of the stage. -/
abbrev blkT : List XE :=
  TmW.TermW (T n p r) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (wrR n p r) (wiR n p r) (pr n p r)
    (KMt n p r + 1) (KMt n p r + 2) (msrc n p r) (oTm n p r)

/-- The position of the tag selection of the block. -/
abbrev selT : ℕ := TmW.oPW (T n p r) (Prm.qQ n p) (Prm.bB n p) (oTm n p r) + 2

/-- The output: validity times `v_X` times the tag selection of the block. -/
def finW : WExp := mul (mul (var (KMt n p r)) (var (nT n p r))) (var (selT n p r))

/-- **The program of the terminal stage.** -/
def progT : List XE :=
  List.ofFn (fun u : Fin 4 => XE.e (preW n p r u)) ++ (blkT n p r ++ [XE.e (finW n p r)])

/-- The position of the output. -/
abbrev outT : ℕ := oTm n p r + TmW.nTW (T n p r) (Prm.qQ n p) (Prm.bB n p)

theorem progT_length : (progT n p r).length = 4 + TmW.nTW (T n p r) (Prm.qQ n p) (Prm.bB n p) + 1 := by
  simp only [progT, List.length_append, List.length_ofFn, TmW.TermW_length, List.length_singleton]
  omega

theorem outT_lt : outT n p r < nT n p r + (progT n p r).length := by
  rw [progT_length]; unfold outT oTm; omega

/-! ### Well-formedness -/

theorem KF_pos : 1 ≤ CoefR.KF r := by unfold CoefR.KF CoefR.SW; omega

theorem KMt_eq : KMt n p r = Prm.K₁ n p + (KRq n p + (Prm.Kh n p + CoefR.KF r)) := by
  unfold KMt OW.KM OW.KWW CoefW.KW CoefW.KR CoefR.KC KRq TmW.KR Prm.bB; ring

theorem mask_eq : (T n p r).K₁ + (T n p r).K₂ + (T n p r).Kh + (T n p r).bF = KMt n p r := by
  rw [KMt_eq]
  show Prm.K₁ n p + (KRq n p + CoefR.KF r - 1) + Prm.Kh n p + 1 = _
  have := KF_pos r
  omega

theorem msrc_vars (u : ℕ) : (msrc n p r u).VarsLt (nT n p r) := by
  unfold msrc
  split_ifs with h1 h2
  · show _ < _; unfold mB nT; omega
  · show _ < _; unfold mB nT; omega
  · trivial

theorem preW_vars (u : ℕ) (hu : u < 4) : (preW n p r u).VarsLt (nT n p r + u) := by
  unfold preW
  split_ifs with h0 h1 h2
  · exact ⟨trivial, ⟨trivial, show KMt n p r + 4 < nT n p r + u by unfold nT; omega⟩⟩
  · exact ⟨show nT n p r < nT n p r + u by omega, show KMt n p r + 4 < nT n p r + u by
      unfold nT; omega⟩
  · exact sumF_varsLt _ _ fun i hi => ⟨trivial, show KMt n p r + 5 + i < nT n p r + u by
      unfold nT; omega⟩
  · exact ⟨⟨show nT n p r + 1 < nT n p r + u by omega, trivial⟩,
      ⟨show KMt n p r + 3 < nT n p r + u by unfold nT; omega,
        ⟨trivial, show nT n p r + 2 < nT n p r + u by omega⟩⟩⟩

theorem T_bB : 1 ≤ (T n p r).bB := by show 1 ≤ Prm.bB n p; unfold Prm.bB; omega

theorem blkT_ok : XLetsOK (blkT n p r) (oTm n p r) := by
  have hmk := mask_eq n p r
  have hK := KMt_eq n p r
  have h1 : pr n p r < oTm n p r := by unfold pr oTm; omega
  have h2 : KMt n p r + 1 < oTm n p r := by unfold oTm nT; omega
  have h3 : KMt n p r + 2 < oTm n p r := by unfold oTm nT; omega
  have h4 : ∀ j, (msrc n p r j).VarsLt (oTm n p r) := fun j =>
    WExp.VarsLt.mono (show nT n p r ≤ oTm n p r by unfold oTm; omega) (msrc_vars n p r j)
  have h5 : (T n p r).K₁ + (T n p r).K₂ + (T n p r).Kh + (T n p r).bF ≤ oTm n p r := by
    rw [hmk]; show KMt n p r ≤ nT n p r + 4; unfold nT; omega
  have h6 : (T n p r).K₁ + TmW.KR (Prm.qQ n p) (Prm.bB n p) + (Prm.Kh n p + CoefR.KF r) ≤
      oTm n p r := by
    show Prm.K₁ n p + KRq n p + (Prm.Kh n p + CoefR.KF r) ≤ nT n p r + 4
    unfold nT; omega
  exact TmW.TermW_ok (T n p r) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (wrR n p r) (wiR n p r)
    h1 h2 h3 h4 h5 (T_bB n p r) le_rfl h6

theorem finW_ok : XLetsOK [XE.e (finW n p r)] (outT n p r) := by
  intro j hj
  simp only [List.length_singleton] at hj
  obtain rfl : j = 0 := by omega
  show (finW n p r).VarsLt _
  refine ⟨⟨show KMt n p r < _ by unfold outT oTm nT; omega, show nT n p r < _ by
    unfold outT oTm; omega⟩, show selT n p r < _ by
      simp only [selT, outT, TmW.oPW, TmW.oC2, TmW.oC1, TmW.oK, TmW.nTW]; omega⟩

theorem progT_ok : XLetsOK (progT n p r) (nT n p r) := by
  have hb := blkT_ok n p r
  have hf := finW_ok n p r
  have hlen : (blkT n p r).length = TmW.nTW (T n p r) (Prm.qQ n p) (Prm.bB n p) :=
    TmW.TermW_length _ _ _ _ _ _ _ _ _ _ _ _
  have hpre : XLetsOK (List.ofFn (fun u : Fin 4 => XE.e (preW n p r u))) (nT n p r) :=
    xLetsOK_ofFn.2 fun u => preW_vars n p r u u.2
  unfold progT
  generalize blkT n p r = B at hb hlen ⊢
  refine xLetsOK_append.2 ⟨hpre, ?_⟩
  rw [List.length_ofFn]
  refine xLetsOK_append.2 ⟨hb, ?_⟩
  rw [hlen]
  exact hf

end Params

/-! ### The values of the stage -/

section Values

variable (n p r : ℕ)

/-- The base of the frame of level `0` in the values of the chain. -/
abbrev b0 : ℕ := AddrT.b0 n p

/-- **The variable of the first stage read by input word `q`**: the mask bits, the validity,
depth, kind, offset and column words, the label bits, the words of the matrix of level `0`. -/
def src1 (q : ℕ) : ℕ :=
  if q < KMt n p r then q
  else if q = KMt n p r then WireP.nIn n p r + 4
  else if q = KMt n p r + 1 then WireP.nIn n p r
  else if q = KMt n p r + 2 then WireP.nIn n p r + 1
  else if q = KMt n p r + 3 then WireP.nIn n p r + 3
  else if q = KMt n p r + 4 then WireP.nIn n p r + 2
  else if q < mB n p r then OW.pLb n p r + (q - (KMt n p r + 5))
  else WireP.oA n p r + (b0 n p + (q - mB n p r))

variable (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
  (a : Fin (OW.width n p r) → ZMod 2)

/-- The input words of the stage. -/
noncomputable def xT (q : ℕ) : ℤ := if q < nT n p r then WireP.G n p r Uin a (src1 n p r q) else 0

/-- **The values of the terminal stage.** -/
noncomputable def GT : ℕ → ℤ := xletsEval (progT n p r) (xT n p r Uin a) (nT n p r)

variable {n p r Uin}

theorem GT_fix : XIsFix (progT n p r) (GT n p r Uin a) (nT n p r) :=
  fix_xletsEval _ _ _ (progT_ok n p r)

theorem GT_inp {q : ℕ} (hq : q < nT n p r) : GT n p r Uin a q = WireP.G n p r Uin a (src1 n p r q) := by
  rw [GT, xletsEval_lt _ _ _ hq, xT, ite_eq_left hq]

theorem KMt_le : KMt n p r ≤ OW.pJ n p r := le_rfl

theorem GT_mask {b : ℕ} (hb : b < KMt n p r) : GT n p r Uin a b = ((OW.bitAt a b).val : ℤ) := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_left hb]
  exact WireP.G_bit a (by unfold WireP.nIn OW.width; unfold KMt at hb; omega)

theorem GT_valid (hA : AddrP.Adm n p Uin) :
    GT n p r Uin a (KMt n p r) = if OW.depthW a ≤ Prm.J n then 1 else 0 := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  exact WireP.G_valid a hA

theorem GT_depth (hA : AddrP.Adm n p Uin) : GT n p r Uin a (KMt n p r + 1) = (OW.depthW a : ℤ) := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]
  exact WireP.G_depth a hA

theorem GT_kind (hA : AddrP.Adm n p Uin) :
    GT n p r Uin a (KMt n p r + 2) = ((OW.kindW a : ℕ) : ℤ) := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_kind a hA

theorem GT_off (hA : AddrP.Adm n p Uin) :
    GT n p r Uin a (KMt n p r + 3) = ((OW.offW a : ℕ) : ℤ) := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_off a hA

theorem GT_X (hA : AddrP.Adm n p Uin) :
    GT n p r Uin a (KMt n p r + 4) = (OW.fieldV a (OW.pX n p r) (Prm.K₁ n p) : ℤ) := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_X a hA

theorem GT_lab {i : ℕ} (hi : i < Prm.K₁ n p) :
    GT n p r Uin a (KMt n p r + 5 + i) = ((OW.labW a ⟨i, hi⟩).val : ℤ) := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by unfold mB; omega),
    show KMt n p r + 5 + i - (KMt n p r + 5) = i by omega]
  have hlt : OW.pLb n p r + i < WireP.nIn n p r := by
    simp only [WireP.nIn, OW.width, OW.pLb, OW.pO, OW.pA, OW.pM, OW.pX, OW.pC, OW.pJ, OW.locW]
    omega
  rw [WireP.G_bit a hlt]
  rfl

/-- **The matrix words** are the numerators of the matrix of level `0` along the history. -/
theorem GT_mat (hA : AddrP.Adm n p Uin) {q : ℕ} (hq : q < 2 * (dT n * dT n)) :
    GT n p r Uin a (mB n p r + q) =
      ChainC.matIn (Prm.d₀ n) (PrmB.eS n p 0) (WireP.Mh n p r Uin a 0) q := by
  rw [GT_inp a (by unfold nT mB; omega), src1, ite_eq_right (by unfold mB; omega),
    ite_eq_right (by unfold mB; omega), ite_eq_right (by unfold mB; omega),
    ite_eq_right (by unfold mB; omega), ite_eq_right (by unfold mB; omega),
    ite_eq_right (by unfold mB; omega), ite_eq_right (by omega),
    show mB n p r + q - mB n p r = q by omega]
  have hfr := AddrP.bL_frame (L := Prm.L n p) (m := fieldDeg n) (d₀ := Prm.d₀ n) (W := PrmB.Wh n p)
    (Dτ := Prm.Dτ n p) (s := Prm.s n) (Kf := PrmB.Kf n) (eS := PrmB.eS n p) (Prm.J n) 0
    (Nat.zero_le _)
  have hin0 : ChainC.inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) 0 =
      2 * (Prm.d₀ n * Prm.d₀ n) := by simp [ChainC.inCh, dimR]
  have hnil : (ChainC.chP (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
      (PrmB.Kf n) (PrmB.eS n p) 0).length = 0 := rfl
  have hq' : q < 2 * (Prm.d₀ n * Prm.d₀ n) := hq
  rw [WireP.G_chain a hA _ (by unfold AddrP.nCh AddrP.chainP b0 AddrT.b0; omega)]
  show ChainC.chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
    (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (AddrP.Mtop n p Uin) (OW.zAt a) (b0 n p + q) = _
  rw [AddrS.chV_desc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
    (PrmB.Kf n) (PrmB.eS n p) (OW.zAt a) (Prm.J n) (AddrP.Mtop n p Uin) 0 (Nat.zero_le _) q]
  simp only [ChainC.chV, ChainC.chIn, Nat.zero_mul, Nat.not_lt_zero, ite_false, Nat.sub_zero]
  rfl

end Values

/-! ### The words before the block and the register number -/

section Block

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- The column number of the address. -/
abbrev Xv : ℕ := OW.fieldV a (OW.pX n p r) (Prm.K₁ n p)

/-- The column read by the block: the column number when it is a column, else `0`. -/
def Xc : ℕ := if Xv a ≤ dT n + Prm.L n p - 1 then Xv a else 0

/-- **The register number read by the block**: column, offset, little-endian label word. -/
def rW : ℕ := Xc a * 2 ^ eSc n p + (OW.offW a : ℕ) + 2 ^ Prm.qQ n p * bitsNat (OW.labW a)

theorem GT_pre {u : ℕ} (hu : u < 4) :
    GT n p r Uin a (nT n p r + u) = (preW n p r u).eval (GT n p r Uin a) := by
  have h := GT_fix (Uin := Uin) a
  unfold progT at h
  generalize blkT n p r = B at h
  exact (xIsFix_ofFn.1 (xIsFix_append.1 h).1) ⟨u, hu⟩

theorem GT_blkFix : XIsFix (blkT n p r) (GT n p r Uin a) (oTm n p r) := by
  have h := GT_fix (Uin := Uin) a
  unfold progT at h
  generalize blkT n p r = B at h ⊢
  have h2 := (xIsFix_append.1 h).2
  rw [List.length_ofFn] at h2
  exact (xIsFix_append.1 h2).1

theorem GT_fin : GT n p r Uin a (outT n p r) = (finW n p r).eval (GT n p r Uin a) := by
  have h := GT_fix (Uin := Uin) a
  unfold progT at h
  have hlen : (blkT n p r).length = TmW.nTW (T n p r) (Prm.qQ n p) (Prm.bB n p) :=
    TmW.TermW_length _ _ _ _ _ _ _ _ _ _ _ _
  generalize blkT n p r = B at h hlen
  have h2 := (xIsFix_append.1 h).2
  rw [List.length_ofFn] at h2
  have h3 := (xIsFix_append.1 h2).2
  rw [hlen] at h3
  have := h3 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at this
  exact this

theorem dL_le : dT n + Prm.L n p ≤ 2 ^ Prm.K₁ n p := AddrT.dL_le

theorem d_pos : 1 ≤ dT n := AddrT.d_pos

theorem WT_ge : aT n p + Prm.qQ n p + 4 < WT n p r - 1 := by unfold WT; omega

/-- `v_X = [X ≤ d₀ + L - 1]`. -/
theorem GT_vX (hA : AddrP.Adm n p Uin) :
    GT n p r Uin a (nT n p r) = if Xv a ≤ dT n + Prm.L n p - 1 then 1 else 0 := by
  have h := GT_pre (Uin := Uin) a (u := 0) (by norm_num)
  rw [add_zero] at h
  rw [h, preW, ite_eq_left rfl]
  have hX : Xv a < 2 ^ Prm.K₁ n p := OW.fieldV_lt a _ _
  have hdL := dL_le (n := n) (p := p)
  have hd := d_pos (n := n)
  have hW := WT_ge (n := n) (p := p) (r := r)
  have hev : (sub (cst ((dT n + Prm.L n p - 1 : ℕ) : ℤ)) (var (KMt n p r + 4))).eval
      (GT n p r Uin a) = ((dT n + Prm.L n p - 1 : ℕ) : ℤ) - Xv a := by
    simp only [WExp.eval, GT_X a hA]
  have hR : InRange (WT n p r) ((sub (cst ((dT n + Prm.L n p - 1 : ℕ) : ℤ))
      (var (KMt n p r + 4))).eval (GT n p r Uin a)) := by
    rw [hev]
    refine CfB.inR2 (K := Prm.K₁ n p) ?_ (by unfold aT eSc at hW; omega)
    have h1 : (Xv a : ℤ) < 2 ^ Prm.K₁ n p := by exact_mod_cast hX
    have h2 : ((dT n + Prm.L n p - 1 : ℕ) : ℤ) ≤ 2 ^ Prm.K₁ n p := by
      exact_mod_cast (show dT n + Prm.L n p - 1 ≤ 2 ^ Prm.K₁ n p by omega)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (Xv a),
      Nat.cast_nonneg (α := ℤ) (dT n + Prm.L n p - 1)]
  by_cases hc : Xv a ≤ dT n + Prm.L n p - 1
  · rw [ite_eq_left hc]
    have : (Xv a : ℤ) ≤ ((dT n + Prm.L n p - 1 : ℕ) : ℤ) := by exact_mod_cast hc
    exact AngC.geZ_one hR (by rw [hev]; linarith)
  · rw [ite_eq_right hc]
    have : ((dT n + Prm.L n p - 1 : ℕ) : ℤ) < Xv a := by exact_mod_cast (not_le.1 hc)
    exact AngC.geZ_zero hR (by rw [hev]; linarith)

theorem GT_Xc (hA : AddrP.Adm n p Uin) : GT n p r Uin a (nT n p r + 1) = (Xc a : ℤ) := by
  rw [GT_pre a (by norm_num), preW, ite_eq_right (by norm_num), ite_eq_left rfl]
  simp only [WExp.eval]
  rw [GT_vX a hA, GT_X a hA, Xc]
  split_ifs <;> simp

theorem GT_N : GT n p r Uin a (nT n p r + 2) = (bitsNat (OW.labW a) : ℤ) := by
  rw [GT_pre a (by norm_num), preW, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl,
    sumF_eval, bitsNat_eq_sum, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => (WExp.mul (cst (2 ^ i)) (var (KMt n p r + 5 + i))).eval
      (GT n p r Uin a)) (Prm.K₁ n p)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [WExp.eval]
  rw [GT_lab a i.2]
  push_cast; ring

theorem GT_r (hA : AddrP.Adm n p Uin) : GT n p r Uin a (pr n p r) = (rW a : ℤ) := by
  show GT n p r Uin a (nT n p r + 3) = _
  rw [GT_pre a (by norm_num), preW, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num)]
  simp only [WExp.eval]
  rw [GT_Xc a hA, GT_off a hA, GT_N a, rW]
  push_cast; ring

theorem Xc_lt : Xc a < dT n + Prm.L n p := by
  have hd := d_pos (n := n)
  unfold Xc; split_ifs <;> omega

theorem scr_lt : (OW.offW a : ℕ) + 2 ^ Prm.qQ n p * bitsNat (OW.labW a) < 2 ^ eSc n p := by
  have h1 := (OW.offW a).2
  have h2 := bitsNat_lt (OW.labW a)
  have e : 2 ^ eSc n p = 2 ^ Prm.qQ n p * 2 ^ Prm.K₁ n p := by rw [eSc, pow_add]
  rw [e]
  have : 2 ^ Prm.qQ n p * bitsNat (OW.labW a) + 2 ^ Prm.qQ n p ≤
      2 ^ Prm.qQ n p * 2 ^ Prm.K₁ n p := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
  have hQ : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := h1
  omega

theorem rW_lt_cR : rW a < (dT n + Prm.L n p) * 2 ^ eSc n p := by
  have h1 := Xc_lt a
  have h2 := scr_lt a
  unfold rW
  have : (Xc a + 1) * 2 ^ eSc n p ≤ (dT n + Prm.L n p) * 2 ^ eSc n p := Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at this
  omega

theorem rW_lt : rW a < 2 ^ aT n p := lt_of_lt_of_le (rW_lt_cR a) AddrT.cR_le

/-- **The fields of the register number** read by the block. -/
theorem rW_fields :
    (T n p r).cOf (rW a) = Xc a ∧ (T n p r).tOf (rW a) = (OW.offW a : ℕ) ∧
      (T n p r).lbOf (rW a) = bitsNat (OW.labW a) := by
  have hv : (T n p r).vOf (rW a) = rW a := Nat.mod_eq_of_lt (rW_lt_cR a)
  have hs := scr_lt a
  have hpos : 0 < 2 ^ eSc n p := Nat.two_pow_pos _
  have hoff : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
  have hsc : (T n p r).scOf (rW a) = (OW.offW a : ℕ) + 2 ^ Prm.qQ n p * bitsNat (OW.labW a) := by
    show (T n p r).vOf (rW a) % 2 ^ eSc n p = _
    rw [hv, rW, Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  refine ⟨?_, ?_, ?_⟩
  · show (T n p r).vOf (rW a) / 2 ^ eSc n p = _
    rw [hv, rW, Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hs,
      zero_add]
  · show (T n p r).scOf (rW a) % 2 ^ Prm.qQ n p = _
    rw [hsc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]
  · show (T n p r).scOf (rW a) / 2 ^ Prm.qQ n p = _
    rw [hsc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hoff, zero_add]

/-- The real parts of the matrix of level `0` read by the block. -/
noncomputable def XnT (i c : ℕ) : ℤ := GT n p r Uin a (mB n p r + (i * dT n + c))
/-- The imaginary parts. -/
noncomputable def YnT (i c : ℕ) : ℤ := GT n p r Uin a (mB n p r + (dT n * dT n + (i * dT n + c)))

theorem Mh_inv (hA : AddrP.Adm n p Uin) {l : ℕ} (hl : l ≤ Prm.J n) :
    AddrS.Inv (PrmB.eS n p) (Prm.τ₀ n p) l (WireP.Mh n p r Uin a l) := by
  obtain ⟨U, hU⟩ := hA
  have hin := (AddrP.chain_at n p U Uin hU (OW.zAt a)).2.2.2.2
  have h := Prm.ok n p
  have heS : ∀ l < Prm.J n, PrmB.eS n p l = stepBits (dimR (Prm.d₀ n) (Prm.s n) l)
      (Prm.s n (l + 1)) (Prm.Dτ n p + 5 * (l + 1)) := fun l hl => by
    unfold PrmB.eS; rw [ite_eq_left hl]
  exact AddrS.hist_inv (Kf := PrmB.Kf n) rfl h.hτ1 (OW.zAt a) (Prm.J n) h.hstep heS _ hin l hl

theorem Mh0_facts (hA : AddrP.Adm n p Uin) :
    (∀ x y, DenC (2 ^ eT n p) (WireP.Mh n p r Uin a 0 x y)) ∧
      ‖cm (WireP.Mh n p r Uin a 0)‖ ≤ 17 / 16 := by
  obtain ⟨hden, Uc, hUc, hUe⟩ := Mh_inv a hA (l := 0) (Nat.zero_le _)
  refine ⟨hden, ?_⟩
  have h1 : ‖Uc‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hUc
  have hτ := (Prm.ok n p).hτ1
  have h2 : ‖cm (WireP.Mh n p r Uin a 0)‖ ≤ ‖cm (WireP.Mh n p r Uin a 0) - Uc‖ + ‖Uc‖ := by
    have := norm_add_le (cm (WireP.Mh n p r Uin a 0) - Uc) Uc
    rwa [sub_add_cancel] at this
  simp only [pow_zero, mul_one] at hUe
  linarith

theorem XnT_eq (hA : AddrP.Adm n p Uin) (i c : Fin (dT n)) :
    XnT (Uin := Uin) a i c = numQ (eT n p) (WireP.Mh n p r Uin a 0 i c).re := by
  have hq : (i : ℕ) * dT n + c < 2 * (dT n * dT n) := by
    have : ((i : ℕ) + 1) * dT n ≤ dT n * dT n := Nat.mul_le_mul_right _ i.2
    nlinarith [c.2]
  unfold XnT
  rw [GT_mat a hA hq]
  exact AddrT.matIn_re (d := Prm.d₀ n) _ i c

theorem YnT_eq (hA : AddrP.Adm n p Uin) (i c : Fin (dT n)) :
    YnT (Uin := Uin) a i c = numQ (eT n p) (WireP.Mh n p r Uin a 0 i c).im := by
  have hq : dT n * dT n + ((i : ℕ) * dT n + c) < 2 * (dT n * dT n) := by
    have : ((i : ℕ) + 1) * dT n ≤ dT n * dT n := Nat.mul_le_mul_right _ i.2
    nlinarith [c.2]
  unfold YnT
  rw [GT_mat a hA hq]
  exact AddrT.matIn_im (d := Prm.d₀ n) _ i c

/-- **The numerators read by the block** are those of the matrix of level `0`. -/
theorem repT (hA : AddrP.Adm n p Uin) (i c : Fin (dT n)) :
    ((XnT (Uin := Uin) a i c : ℤ) : ℚ) = (WireP.Mh n p r Uin a 0 i c).re * 2 ^ eT n p ∧
      ((YnT (Uin := Uin) a i c : ℤ) : ℚ) = (WireP.Mh n p r Uin a 0 i c).im * 2 ^ eT n p := by
  obtain ⟨hden, -⟩ := Mh0_facts a hA
  rw [XnT_eq a hA, YnT_eq a hA]
  exact ⟨numQ_eq (hden i c).1, numQ_eq (hden i c).2⟩

theorem XnT_bd (hA : AddrP.Adm n p Uin) (i c : Fin (dT n)) :
    (XnT (Uin := Uin) a i c).natAbs ≤ 2 ^ (eT n p + 1) ∧
      (YnT (Uin := Uin) a i c).natAbs ≤ 2 ^ (eT n p + 1) := by
  obtain ⟨-, hn⟩ := Mh0_facts a hA
  obtain ⟨h1, h2⟩ := repT a hA i c
  exact ⟨Prm.num_bd hn i c (q := 0) (by norm_num) (by rw [h1]; rfl),
    Prm.num_bd hn i c (q := 1) (by norm_num) (by rw [h2]; rfl)⟩

end Block

/-! ### The inputs of the terminal block -/

section TIn

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem msrc_even {i c : ℕ} (hi : i < dT n) (hc : c < dT n) :
    msrc n p r (2 * (i * dT n + c)) = var (mB n p r + (i * dT n + c)) := by
  have hq : i * dT n + c < dT n * dT n := by
    have : (i + 1) * dT n ≤ dT n * dT n := Nat.mul_le_mul_right _ hi
    nlinarith
  unfold msrc
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  congr 2
  omega

theorem msrc_odd {i c : ℕ} (hi : i < dT n) (hc : c < dT n) :
    msrc n p r (2 * (i * dT n + c) + 1) = var (mB n p r + (dT n * dT n + (i * dT n + c))) := by
  have hq : i * dT n + c < dT n * dT n := by
    have : (i + 1) * dT n ≤ dT n * dT n := Nat.mul_le_mul_right _ hi
    nlinarith
  unfold msrc
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  congr 2
  omega

theorem WT_facts : aT n p + Prm.qQ n p + 4 < WT n p r - 1 ∧
    2 * (eT n p + 1) + (Prm.prec n p + 3) * (Prm.bB n p + 1) + 8 < WT n p r - 1 ∧
    3 * GtC.Ks (Prm.qQ n p) 1 + (GtC.pF 1 + 3) * (1 + 1) + 8 < WT n p r - 1 ∧
    41 * (tP n p r 0).V0 + dT n + Prm.K₁ n p + (KRq n p + CoefR.KF r - 1) + Prm.Kh n p + 1 + 10 <
      WT n p r - 1 ∧
    4 * CfB.bP r (Prm.bB n p) + 2 * r + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 60 < WT n p r - 1 := by
  unfold WT; omega

theorem jW_le_aT : OW.jW n ≤ aT n p := by
  have hJ := (Prm.ok n p).hJ
  have hD : 94 ≤ Prm.D n p := by unfold Prm.D; omega
  have hq : 2 * Prm.D n p ≤ Prm.qQ n p := by unfold Prm.qQ; omega
  have hK := Bin.n_le_K₁ n p
  have h1 : OW.jW n ≤ n + 9 := by
    unfold OW.jW; rw [Nat.size_le]
    have : n < 2 ^ n := Nat.lt_two_pow_self
    have e : 2 ^ (n + 9) = 512 * 2 ^ n := by rw [pow_add]; ring
    omega
  unfold aT eSc; omega

theorem GT_matB (hA : AddrP.Adm n p Uin) {q : ℕ} (hq : q < dT n * dT n) :
    (GT n p r Uin a (mB n p r + q)).natAbs ≤ 2 ^ (eT n p + 1) ∧
      (GT n p r Uin a (mB n p r + (dT n * dT n + q))).natAbs ≤ 2 ^ (eT n p + 1) := by
  have hd : 0 < dT n := d_pos
  have hi : q / dT n < dT n := Nat.div_lt_of_lt_mul hq
  have hc : q % dT n < dT n := Nat.mod_lt _ hd
  have e : q = q / dT n * dT n + q % dT n := (Nat.div_add_mod' q (dT n)).symm
  have h := XnT_bd (Uin := Uin) a hA ⟨q / dT n, hi⟩ ⟨q % dT n, hc⟩
  unfold XnT YnT at h
  simp only at h
  rw [← e] at h
  exact h

/-- **The inputs of the terminal block along an address.** -/
theorem tInW (hA : AddrP.Adm n p Uin) :
    (T n p r).TIn (pr n p r) (KMt n p r + 1) (KMt n p r + 2) (msrc n p r) (oTm n p r)
      (GT n p r Uin a) (rW a) (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) := by
  have hd := d_pos (n := n)
  have hK1 : Prm.K₁ n p ≤ aT n p := by unfold aT; omega
  have hdK : dT n ≤ 2 ^ Prm.K₁ n p := by have := dL_le (n := n) (p := p); omega
  have hKA : 2 ^ Prm.K₁ n p ≤ 2 ^ aT n p := Nat.pow_le_pow_right (by norm_num) hK1
  obtain ⟨-, hn⟩ := Mh0_facts a hA
  have hA8 : 8 ≤ 2 ^ aT n p := (AddrT.aT_ge (n := n) (p := p)).1
  obtain ⟨w1, w2, w3, w4, -⟩ := WT_facts (n := n) (p := p) (r := r)
  have hmk := mask_eq n p r
  have hjA : 2 ^ OW.jW n ≤ 2 ^ aT n p := Nat.pow_le_pow_right (by norm_num) jW_le_aT
  refine
    { fix := TmW.TermW_fix_term _ _ _ _ _ _ _ (GT_blkFix a)
      hr := GT_r a hA
      hrA := rW_lt a
      hcR := by show 0 < (dT n + Prm.L n p) * 2 ^ eSc n p; positivity
      hcRA := AddrT.cR_le
      hcT := Nat.two_pow_pos _
      hcTA := Nat.pow_le_pow_right (by norm_num) (show eSc n p ≤ aT n p by unfold aT; omega)
      hdA := le_trans hdK hKA
      hd := hd
      hX := fun i c hi hc => by
        show (msrc n p r (2 * (i * dT n + c))).eval (GT n p r Uin a) = XnT a i c
        rw [msrc_even hi hc]; simp only [WExp.eval, XnT]
      hY := fun i c hi hc => by
        show (msrc n p r (2 * (i * dT n + c) + 1)).eval (GT n p r Uin a) = YnT a i c
        rw [msrc_odd hi hc]; simp only [WExp.eval, YnT]
      hXb := fun i c hi hc => (XnT_bd a hA ⟨i, hi⟩ ⟨c, hc⟩).1
      hYb := fun i c hi hc => (XnT_bd a hA ⟨i, hi⟩ ⟨c, hc⟩).2
      hS := AddrT.FF_leG (T n p r) (AddrT.msG_sum_leG (T n p r)
        (Uq := WireP.Mh n p r Uin a 0) hn (fun i c => repT a hA i c))
      hWa := w1
      hprec := by show 7 ≤ Prm.prec n p; unfold Prm.prec; omega
      hbB := T_bB n p r
      hWang := w2
      hbF := le_rfl
      hWgate := w3
      hp1 := by
        rw [GT_depth a hA]
        have := WireP.depth_lt a
        exact ⟨by positivity, by exact_mod_cast (show OW.depthW a ≤ 2 ^ aT n p by omega)⟩
      hp2 := by
        rw [GT_kind a hA]
        have : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
        exact ⟨by positivity, by exact_mod_cast (show (OW.kindW a : ℕ) ≤ 2 ^ aT n p by omega)⟩
      hmask := fun m hm => by
        have hm' : m < KMt n p r := by rw [← hmk]; exact hm
        rw [GT_mask a hm']
        have := ZMod.val_lt (OW.bitAt a m)
        omega
      hmC := fun j hj => by
        have hj' : j < 2 * (dT n * dT n) := hj
        unfold msrc
        rw [ite_eq_left hj']
        have hj2 : j / 2 < dT n * dT n := by omega
        split_ifs with h2
        · exact (GT_matB a hA hj2).1
        · exact (GT_matB a hA hj2).2
      hmS := fun j => by unfold msrc; split_ifs <;> simp [WExp.size]
      hWc := by
        show 41 * (T n p r).V0 + dT n + Prm.K₁ n p + (KRq n p + CoefR.KF r - 1) + Prm.Kh n p + 1 +
          10 < WT n p r - 1
        rw [V0_eq]; exact w4 }

theorem qQ_lt_Kh : Prm.qQ n p < 2 ^ Prm.Kh n p := by
  unfold Prm.Kh
  have := Nat.le_pow_clog (show 1 < 2 by norm_num) (Prm.qQ n p + 1)
  omega

/-- **The inputs of the terminal block with binary coefficient records along an address.** -/
theorem twInW (hA : AddrP.Adm n p Uin) :
    TmW.TWIn (T n p r) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (wrR n p r) (wiR n p r)
      (pr n p r) (KMt n p r + 1) (KMt n p r + 2) (msrc n p r) (oTm n p r) (GT n p r Uin a) (rW a)
      (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) where
  fix := GT_blkFix a
  tin := tInW a hA
  hq := rfl
  hβ := rfl
  hK := by
    show (KRq n p + CoefR.KF r - 1) + Prm.Kh n p + 1 =
      TmW.KR (Prm.qQ n p) (Prm.bB n p) + (Prm.Kh n p + CoefR.KF r)
    have := KF_pos r
    unfold KRq; omega
  hw := ⟨(CfB.dy_rootQ _ _).1.floor_eq, (CfB.dy_rootQ _ _).2.floor_eq⟩
  hKh := qQ_lt_Kh
  hWc := (WT_facts (n := n) (p := p) (r := r)).2.2.2.2

end TIn

/-! ### The words of the oracle at the terminal register -/

section Bridge

/-- **The parity of a binary coefficient record word** with a mask: the label code, the record
fields `l`, `d`, `k`, and the coefficient fields. -/
theorem dot_cw {K₁ q Kh r β : ℕ} (c : ℕ) (ρ : RecT (2 ^ q) (2 ^ β))
    (y : Fin (K₁ + CoefW.KW q Kh r β) → ZMod 2) (G : ℕ → ℤ)
    (hG : ∀ (m : ℕ) (hm : m < K₁ + CoefW.KW q Kh r β), G m = ((y ⟨m, hm⟩).val : ℤ)) :
    ((dot (Fin.append (natBits K₁ c) (CoefW.cwW q Kh r β ρ)) y).val : ℤ) =
      (TmC.TPar.bsum G c 0 K₁ + TmC.TPar.bsum G ρ.1 K₁ (q + 1) +
        TmC.TPar.bsum G ρ.2.1 (K₁ + (q + 1)) (q + 1) +
        TmC.TPar.bsum G ρ.2.2 (K₁ + (q + 1) + (q + 1)) β +
        CfB.dotI (CoefR.coefFields Kh r β ρ.2.1 ρ.2.2) G (K₁ + TmW.KR q β)) % 2 := by
  have hKW : CoefW.KW q Kh r β = ((q + 1) + ((q + 1) + β)) + CoefR.KC Kh r := rfl
  have hKR : CoefW.KR q β = (q + 1) + ((q + 1) + β) := rfl
  have hKR' : TmW.KR q β = (q + 1) + ((q + 1) + β) := rfl
  have hy : ∀ j : Fin (K₁ + CoefW.KW q Kh r β), ((y j).val : ℤ) = G j :=
    fun j => (hG j.1 j.2).symm
  unfold dot
  rw [Prm.val_sum_mul_zmod2]
  congr 1
  rw [Fin.sum_univ_add (a := K₁) (b := CoefW.KW q Kh r β)]
  simp only [Fin.append_left, Fin.append_right]
  unfold CoefW.cwW
  rw [Fin.sum_univ_add (a := CoefW.KR q β) (b := CoefR.KC Kh r)]
  simp only [Fin.append_left, Fin.append_right]
  unfold CoefW.recW
  rw [Fin.sum_univ_add (a := q + 1) (b := (q + 1) + β)]
  simp only [Fin.append_left, Fin.append_right]
  rw [Fin.sum_univ_add (a := q + 1) (b := β)]
  simp only [Fin.append_left, Fin.append_right]
  rw [Prm.sum_natBits K₁ c 0 G _ (fun m => by rw [hy]; simp),
    Prm.sum_natBits (q + 1) ρ.1 K₁ G _ (fun m => by rw [hy]; simp),
    Prm.sum_natBits (q + 1) ρ.2.1 (K₁ + (q + 1)) G _ (fun m => by rw [hy]; simp [Nat.add_assoc]),
    Prm.sum_natBits β ρ.2.2 (K₁ + (q + 1) + (q + 1)) G _ (fun m => by
      rw [hy]; simp [Nat.add_assoc])]
  unfold CfB.dotI
  have e : ∑ i : Fin (CoefR.KC Kh r), ((CoefR.coefFields Kh r β ρ.2.1 ρ.2.2 i).val : ℤ) *
      ((y (Fin.natAdd K₁ (Fin.natAdd (CoefW.KR q β) i))).val : ℤ) =
      ∑ i : Fin (CoefR.KC Kh r), ((CoefR.coefFields Kh r β ρ.2.1 ρ.2.2 i).val : ℤ) *
        G (K₁ + TmW.KR q β + i) :=
    Finset.sum_congr rfl fun i _ => by
      rw [hy]
      have hv : ((Fin.natAdd K₁ (Fin.natAdd (CoefW.KR q β) i) : Fin _) : ℕ) =
          K₁ + TmW.KR q β + i := by
        simp only [Fin.val_natAdd]; omega
      rw [hv]
  rw [e]
  ring

/-- `dot_cw` with the fields of the record given as numbers. -/
theorem dot_cw' {K₁ q Kh r β : ℕ} (c : ℕ) (ρ : RecT (2 ^ q) (2 ^ β)) {l d k : ℕ}
    (hl : (ρ.1 : ℕ) = l) (hd : (ρ.2.1 : ℕ) = d) (hk : (ρ.2.2 : ℕ) = k)
    (y : Fin (K₁ + CoefW.KW q Kh r β) → ZMod 2) (G : ℕ → ℤ)
    (hG : ∀ (m : ℕ) (hm : m < K₁ + CoefW.KW q Kh r β), G m = ((y ⟨m, hm⟩).val : ℤ)) :
    ((dot (Fin.append (natBits K₁ c) (CoefW.cwW q Kh r β ρ)) y).val : ℤ) =
      (TmC.TPar.bsum G c 0 K₁ + TmC.TPar.bsum G l K₁ (q + 1) +
        TmC.TPar.bsum G d (K₁ + (q + 1)) (q + 1) +
        TmC.TPar.bsum G k (K₁ + (q + 1) + (q + 1)) β +
        CfB.dotI (CoefR.coefFields Kh r β d k) G (K₁ + TmW.KR q β)) % 2 := by
  subst hl hd hk
  exact dot_cw c ρ y G hG

/-- The first lookup's word of a family at an offset in the interval of the label `x`. -/
theorem wordF₁_term {d K₁ KW Q B : ℕ} [NeZero d] [NeZero Q] [NeZero B] (F : PrepFam KW Q B)
    {ms : Fin d → ℚ} (hm : ∀ i, 0 ≤ ms i) (ph : Fin d → ℕ) (hS : TermS.cumF Q ms d ≤ Q)
    (t : Fin Q) (x : Fin d ⊕ Unit) (hx1 : TermS.leftOf Q ms x ≤ t)
    (hx2 : (t : ℕ) < TermS.leftOf Q ms x + TermS.lenOf Q ms x) :
    wordF₁ F (codeT (d := d) (K₁ := K₁)) (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph) lgT t =
      Fin.append (natBits K₁ (TermS.codeOf x))
        (F.cw (recOfR Q B (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph) x)) := by
  unfold wordF₁
  rw [dite_eq_left (TermS.ampRecs_sum Q hm ph hS)]
  have hl : ivLabel Enum.equiv (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph).len
      (TermS.ampRecs_sum Q hm ph hS) t = x :=
    TermS.ivLabel_eq _ _ _ t x (by rw [TermS.ampRecs_left Q hm]; exact hx1)
      (by rw [TermS.ampRecs_left Q hm, TermS.ampRecs_len]; exact hx2)
  rw [hl, TermS.codeT_lgT]

/-- The fields of the record of a label. -/
theorem recOfR_amp {d Q B : ℕ} [NeZero d] [NeZero B] {ms : Fin d → ℚ} (hm : ∀ i, 0 ≤ ms i)
    {ph : Fin d → ℕ} (hph : ∀ i, ph i < B) (hS : TermS.cumF Q ms d ≤ Q) (x : Fin d ⊕ Unit) :
    ((recOfR Q B (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph) x).1 : ℕ) = TermS.leftOf Q ms x ∧
      ((recOfR Q B (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph) x).2.1 : ℕ) =
        TermS.lenOf Q ms x ∧
      ((recOfR Q B (ampRecs Q (Enum.labels (Fin d ⊕ Unit)) ms ph) x).2.2 : ℕ) =
        TermS.phOf ph x := by
  have hpx : TermS.phOf ph x < B := by
    rcases x with i | u
    · exact hph i
    · exact NeZero.pos B
  simp only [recOfR, Fin.val_ofNat]
  rw [TermS.ampRecs_left Q hm, TermS.ampRecs_len, TermS.ampRecs_ph]
  exact ⟨Nat.mod_eq_of_lt (Nat.lt_succ_of_le (TermS.leftOf_le Q hm hS x)),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (TermS.lenOf_le Q hm hS x)), Nat.mod_eq_of_lt hpx⟩

theorem enum_colOf {d L x : ℕ} (h : x < d + L) :
    ((Enum.equiv (OW.colOf d L x h) : Fin _) : ℕ) = x := by
  unfold OW.colOf
  split_ifs with h1
  · rfl
  · show d + (x - d) = x; omega

end Bridge

/-! ### The output of the stage -/

section Output

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

instance instNeZero_dT : NeZero (dT n) := ⟨by have := d_pos (n := n); omega⟩

/-- The matrix of level `0` along the history of the address. -/
noncomputable abbrev U0 : Matrix (Fin (dT n)) (Fin (dT n)) QC := WireP.Mh n p r Uin a 0

/-- The masses of the column selected by the block. -/
noncomputable abbrev msT : Fin (dT n) → ℚ :=
  (T n p r).msG (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)

/-- The phase residues of the column selected by the block. -/
noncomputable abbrev phT : Fin (dT n) → ℕ :=
  (T n p r).phG (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)

theorem msT_nonneg (i : Fin (dT n)) : 0 ≤ msT (Uin := Uin) a i := by
  unfold msT TmC.TPar.msG; positivity

theorem phT_lt (hA : AddrP.Adm n p Uin) (i : Fin (dT n)) : phT (Uin := Uin) a i < Prm.B n p :=
  (twInW a hA).phOf_lt' (Sum.inl i)

theorem hS_T (hA : AddrP.Adm n p Uin) :
    TermS.cumF (Prm.Q n p) (msT (Uin := Uin) a) (dT n) ≤ Prm.Q n p :=
  (tInW a hA).hS

/-- The column of the address is the column read by the block. -/
theorem colOf_cOf (hx : Xv a < dT n + Prm.L n p) :
    ((Enum.equiv (OW.colOf (dT n) (Prm.L n p) (Xv a) hx) : Fin _) : ℕ) = (T n p r).cOf (rW a) := by
  rw [enum_colOf hx, (rW_fields a).1, Xc, ite_eq_left (by omega)]

/-- **The records of the column of the address** are the records read by the block. -/
theorem recs_col (hA : AddrP.Adm n p Uin) (hx : Xv a < dT n + Prm.L n p) :
    termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
        (OW.colOf (dT n) (Prm.L n p) (Xv a) hx) =
      ampRecs (Prm.Q n p) (Enum.labels (Fin (dT n) ⊕ Unit)) (msT (Uin := Uin) a)
        (phT (Uin := Uin) a) := by
  rw [TermS.termRecsQ_col]
  exact congrArg₂ _ (AddrT.colMs_eqG (T n p r) (Uq := U0 (Uin := Uin) a) (repT a hA) _
      (colOf_cOf a hx))
    (AddrT.colPh_eqG (T n p r) (Uq := U0 (Uin := Uin) a) (repT a hA) _ (colOf_cOf a hx))

/-- **The first lookup's word** at the terminal register of the address. -/
theorem word0 (hA : AddrP.Adm n p Uin) (hx : Xv a < dT n + Prm.L n p) :
    wordF₁ (OW.famW n p r) (codeT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)) lgT (OW.offW a) =
      Fin.append (natBits (Prm.K₁ n p) (TermS.codeOf ((T n p r).lab
          ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)))))
        (CoefW.cwW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3)
          (recOfR (Prm.Q n p) (Prm.B n p) (ampRecs (Prm.Q n p) (Enum.labels (Fin (dT n) ⊕ Unit))
            (msT (Uin := Uin) a) (phT (Uin := Uin) a))
            ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))))) := by
  obtain ⟨-, e2, -⟩ := rW_fields a
  rw [recs_col a hA hx]
  have hm := msT_nonneg (Uin := Uin) a
  have hS' := hS_T a hA
  obtain ⟨hk, hk1, hk2⟩ := (T n p r).k1_spec (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)
    (by rw [e2]; exact (OW.offW a).2)
  have hl := (T n p r).leftOf_lab (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a) hk
  have hn := (T n p r).lenOf_lab (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a) hk
  have hx1 : TermS.leftOf (Prm.Q n p) (msT (Uin := Uin) a)
      ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) ≤
        ((OW.offW a : Fin _) : ℕ) :=
    le_of_le_of_eq (hl.trans_le hk1) e2
  have hx2 : ((OW.offW a : Fin _) : ℕ) <
      TermS.leftOf (Prm.Q n p) (msT (Uin := Uin) a)
        ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) +
      TermS.lenOf (Prm.Q n p) (msT (Uin := Uin) a)
        ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) := by
    have h1 : TermS.leftOf (2 ^ (T n p r).qQ)
          ((T n p r).msG (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))
          ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) +
        TermS.lenOf (2 ^ (T n p r).qQ)
          ((T n p r).msG (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))
          ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) =
        (T n p r).FN (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)
          ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)) := by
      rw [hl, hn]; omega
    exact (lt_of_eq_of_lt e2.symm hk2).trans_eq h1.symm
  exact wordF₁_term (OW.famW n p r) hm (phT (Uin := Uin) a) hS' (OW.offW a) _ hx1 hx2

/-- **The second lookup's word** at the terminal register of the address. -/
theorem word1 (hA : AddrP.Adm n p Uin) (hx : Xv a < dT n + Prm.L n p) :
    wordF₂ (OW.famW n p r) (decT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)) (OW.labW a) =
      Fin.append (natBits (Prm.K₁ n p) 0)
        (CoefW.cwW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3)
          (recOfR (Prm.Q n p) (Prm.B n p) (ampRecs (Prm.Q n p) (Enum.labels (Fin (dT n) ⊕ Unit))
            (msT (Uin := Uin) a) (phT (Uin := Uin) a)) ((T n p r).lab ((T n p r).k2 (rW a))))) := by
  obtain ⟨-, -, e3⟩ := rW_fields a
  have hdec : decT (d := dT n) (K₁ := Prm.K₁ n p) (OW.labW a) =
      (T n p r).lab ((T n p r).k2 (rW a)) :=
    @AddrT.decT_labG (T n p r) (Prm.K₁ n p) instNeZero_dT (rW a) _ e3.symm
  rw [recs_col a hA hx, wordF₂, natBits_zero_word, hdec]
  rfl

/-- The mask read by the block is the mask of the address. -/
theorem mask_hG : ∀ (m : ℕ)
    (hm : m < Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3)),
    GT n p r Uin a m = ((OW.maskW a ⟨m, hm⟩).val : ℤ) := fun m hm => by
  rw [GT_mask a (show m < KMt n p r from hm)]
  have hw : m < OW.width n p r := lt_of_lt_of_le hm (Nat.le_add_right _ _)
  unfold OW.bitAt OW.maskW
  rw [dite_eq_left hw]
  rfl

/-- The parity of the first lookup's word with the mask is the first parity of the block. -/
theorem par0 (hA : AddrP.Adm n p Uin) (hx : Xv a < dT n + Prm.L n p) :
    ((dot (wordF₁ (OW.famW n p r) (codeT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)) lgT (OW.offW a)) (OW.maskW a)).val : ℤ) =
      GT n p r Uin a (TmW.oPW (T n p r) (Prm.qQ n p) (Prm.bB n p) (oTm n p r)) % 2 := by
  rw [word0 a hA hx]
  obtain ⟨h1, h2, h3⟩ := recOfR_amp (msT_nonneg (Uin := Uin) a) (phT_lt a hA) (hS_T a hA)
    ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)))
  refine (dot_cw' (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r)
    (β := Prm.D n p + 3) _ _ h1 h2 h3 (OW.maskW a) (GT n p r Uin a) (mask_hG a)).trans ?_
  rw [(twInW a hA).P1W_val]
  rfl

/-- The parity of the second lookup's word with the mask is the second parity of the block. -/
theorem par1 (hA : AddrP.Adm n p Uin) (hx : Xv a < dT n + Prm.L n p) :
    ((dot (wordF₂ (OW.famW n p r) (decT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)) (OW.labW a)) (OW.maskW a)).val : ℤ) =
      GT n p r Uin a (TmW.oPW (T n p r) (Prm.qQ n p) (Prm.bB n p) (oTm n p r) + 1) % 2 := by
  rw [word1 a hA hx]
  obtain ⟨h1, h2, h3⟩ := recOfR_amp (msT_nonneg (Uin := Uin) a) (phT_lt a hA) (hS_T a hA)
    ((T n p r).lab ((T n p r).k2 (rW a)))
  refine (dot_cw' (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r)
    (β := Prm.D n p + 3) _ _ h1 h2 h3 (OW.maskW a) (GT n p r Uin a) (mask_hG a)).trans ?_
  rw [(twInW a hA).P2W_val, Prm.bsum_zero, zero_add]
  rfl

/-- **The output word of the stage**: validity, `v_X` and the tag selection of the block. -/
theorem GT_out_val (hA : AddrP.Adm n p Uin) :
    GT n p r Uin a (outT n p r) =
      (if OW.depthW a ≤ Prm.J n then 1 else 0) * (if Xv a ≤ dT n + Prm.L n p - 1 then 1 else 0) *
        ((if (OW.depthW a : ℤ) = 0 then 1 else 0) *
          ((if ((OW.kindW a : ℕ) : ℤ) = 0 then 1 else 0) *
              GT n p r Uin a (TmW.oPW (T n p r) (Prm.qQ n p) (Prm.bB n p) (oTm n p r)) +
            (if ((OW.kindW a : ℕ) : ℤ) = 1 then 1 else 0) *
              GT n p r Uin a (TmW.oPW (T n p r) (Prm.qQ n p) (Prm.bB n p) (oTm n p r) + 1))) := by
  rw [GT_fin a, finW]
  simp only [WExp.eval]
  rw [GT_valid a hA, GT_vX a hA, (twInW a hA).sel_val, GT_depth a hA, GT_kind a hA]

/-- The oracle at a terminal address of kind `0` and column number `X < d₀ + L`. -/
theorem oracle_k0 (h0 : OW.depthW a = 0) (hx : Xv a < dT n + Prm.L n p)
    (hk : OW.kindW a = 0) :
    OW.oracleBitWire n p r Uin a =
      dot (wordF₁ (OW.famW n p r) (codeT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)) lgT (OW.offW a)) (OW.maskW a) := by
  rw [OW.oracleBitWire_term Uin a h0, hk]
  unfold OW.termW
  rw [dite_eq_left hx]
  unfold termWordRF
  rw [ite_eq_left rfl]
  rfl

/-- The oracle at a terminal address of kind `1` and column number `X < d₀ + L`. -/
theorem oracle_k1 (h0 : OW.depthW a = 0) (hx : Xv a < dT n + Prm.L n p)
    (hk : OW.kindW a = 1) :
    OW.oracleBitWire n p r Uin a =
      dot (wordF₂ (OW.famW n p r) (decT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)) (OW.labW a)) (OW.maskW a) := by
  rw [OW.oracleBitWire_term Uin a h0, hk]
  unfold OW.termW
  rw [dite_eq_left hx]
  unfold termWordRF
  rw [ite_eq_right (by decide), ite_eq_left rfl]
  rfl

/-- The oracle at a terminal address of a kind other than the two lookups is `0`. -/
theorem oracle_k2 (h0 : OW.depthW a = 0) (hk : 2 ≤ (OW.kindW a : ℕ)) :
    OW.oracleBitWire n p r Uin a = 0 := by
  rw [OW.oracleBitWire_term Uin a h0]
  unfold OW.termW
  split_ifs with hx
  · unfold termWordRF
    have h0' : OW.kindW a ≠ 0 := fun h => by rw [h] at hk; exact absurd hk (by decide)
    have h1' : OW.kindW a ≠ 1 := fun h => by rw [h] at hk; exact absurd hk (by decide)
    rw [ite_eq_right h0', ite_eq_right h1', dot_zero_left]
  · exact dot_zero_left _

/-- The oracle at a terminal address of column number `X ≥ d₀ + L` is `0`. -/
theorem oracle_X (h0 : OW.depthW a = 0) (hx : ¬ Xv a < dT n + Prm.L n p) :
    OW.oracleBitWire n p r Uin a = 0 := by
  rw [OW.oracleBitWire_term Uin a h0]
  unfold OW.termW
  rw [dite_eq_right hx]
  exact dot_zero_left _

theorem cast_mod2 (x : ℤ) : ((x % 2 : ℤ) : ZMod 2) = (x : ZMod 2) := by
  exact_mod_cast ZMod.intCast_mod x 2

/-- **At every terminal address the stage outputs the bit of the wire oracle**, for every mask:
the two lookups at the columns `X < d₀ + L`, and `0` at the empty column numbers `X ≥ d₀ + L` and
at the kinds other than the two lookups. -/
theorem term_bit (hA : AddrP.Adm n p Uin) (h0 : OW.depthW a = 0) :
    OW.oracleBitWire n p r Uin a = ((GT n p r Uin a (outT n p r) : ℤ) : ZMod 2) := by
  rw [GT_out_val a hA, h0, ite_eq_left (Nat.zero_le _), Nat.cast_zero, ite_eq_left rfl, one_mul,
    one_mul]
  by_cases hx : Xv a < dT n + Prm.L n p
  · rw [ite_eq_left (show Xv a ≤ dT n + Prm.L n p - 1 by omega), one_mul]
    rcases (show (OW.kindW a : ℕ) = 0 ∨ (OW.kindW a : ℕ) = 1 ∨ 2 ≤ (OW.kindW a : ℕ) by omega)
      with hk | hk | hk
    · rw [hk, Nat.cast_zero, ite_eq_left rfl, ite_eq_right (by norm_num), one_mul, zero_mul,
        add_zero, oracle_k0 a h0 hx (Fin.ext hk), ← cast_mod2, ← par0 a hA hx, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    · rw [hk, Nat.cast_one, ite_eq_right (by norm_num), ite_eq_left rfl, zero_mul, one_mul,
        zero_add, oracle_k1 a h0 hx (Fin.ext hk), ← cast_mod2, ← par1 a hA hx, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    · rw [ite_eq_right (show ¬ ((OW.kindW a : ℕ) : ℤ) = 0 by omega),
        ite_eq_right (show ¬ ((OW.kindW a : ℕ) : ℤ) = 1 by omega), oracle_k2 a h0 hk]
      simp
  · have hd := d_pos (n := n)
    rw [ite_eq_right (show ¬ Xv a ≤ dT n + Prm.L n p - 1 by omega), zero_mul, oracle_X a h0 hx]
    simp

/-- **Away from the terminal addresses** the stage outputs `0`. -/
theorem term_zero (hA : AddrP.Adm n p Uin) (h0 : OW.depthW a ≠ 0) :
    GT n p r Uin a (outT n p r) = 0 := by
  rw [GT_out_val a hA, ite_eq_right (show ¬ ((OW.depthW a : ℕ) : ℤ) = 0 by exact_mod_cast h0)]
  ring

end Output

/-! ### The Boolean circuit of the stage -/

section Compiled

variable (n p r : ℕ)

/-- The compiled word circuit of the stage. -/
def circT : List Gt := xwcirc (WT n p r) (nT n p r) (xletsProg (nT n p r) (progT n p r))

/-- The word of a variable of the stage. -/
def outW (u : ℕ) : List ℕ :=
  xwout (WT n p r) (nT n p r) (xletsProg (nT n p r) (progT n p r))
    (xletsReg (nT n p r) (progT n p r) u)

end Compiled

section Circuit

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem bit01 (z : ZMod 2) : ((z.val : ℤ) = 0 ∨ (z.val : ℤ) = 1) := by
  have := ZMod.val_lt z; omega

/-- **The input words of the stage lie in the range of its word length.** -/
theorem in_range (hA : AddrP.Adm n p Uin) {u : ℕ} (hu : u < nT n p r) :
    InRange (WT n p r) (GT n p r Uin a u) := by
  obtain ⟨-, w2, -, -, -⟩ := WT_facts (n := n) (p := p) (r := r)
  have hW := WT_ge (n := n) (p := p) (r := r)
  unfold aT eSc at hW
  have hb01 : ∀ {x : ℤ}, x = 0 ∨ x = 1 → InRange (WT n p r) x := fun h =>
    CfB.inR2 (CfB.abs01 h) (by omega)
  have hnn : ∀ {x : ℤ} {K : ℕ}, 0 ≤ x → x ≤ 2 ^ K → K < WT n p r - 1 →
      InRange (WT n p r) x :=
    fun h0 h1 hK => CfB.inR2 (by rw [abs_of_nonneg h0]; exact h1) hK
  by_cases h1 : u < KMt n p r
  · rw [GT_mask a h1]; exact hb01 (bit01 _)
  by_cases h2 : u = KMt n p r
  · subst h2; rw [GT_valid a hA]; exact hb01 (by split_ifs <;> simp)
  by_cases h3 : u = KMt n p r + 1
  · subst h3; rw [GT_depth a hA]
    have hd := WireP.depth_lt a
    have hj := jW_le_aT (n := n) (p := p)
    unfold aT eSc at hj
    exact hnn (by positivity) (by exact_mod_cast hd.le) (by omega)
  by_cases h4 : u = KMt n p r + 2
  · subst h4; rw [GT_kind a hA]
    have hk : (OW.kindW a : ℕ) < 2 ^ 3 := (OW.kindW a).2
    exact hnn (by positivity) (by exact_mod_cast hk.le) (by omega)
  by_cases h5 : u = KMt n p r + 3
  · subst h5; rw [GT_off a hA]
    have hk : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
    exact hnn (by positivity) (by exact_mod_cast hk.le) (by omega)
  by_cases h6 : u = KMt n p r + 4
  · subst h6; rw [GT_X a hA]
    have hk := OW.fieldV_lt a (OW.pX n p r) (Prm.K₁ n p)
    exact hnn (by positivity) (by exact_mod_cast hk.le) (by omega)
  by_cases h7 : u < mB n p r
  · obtain ⟨i, rfl⟩ : ∃ i, u = KMt n p r + 5 + i := ⟨u - (KMt n p r + 5), by omega⟩
    rw [GT_lab a (show i < Prm.K₁ n p by unfold mB at h7; omega)]
    exact hb01 (bit01 _)
  obtain ⟨q, rfl⟩ : ∃ q, u = mB n p r + q := ⟨u - mB n p r, by omega⟩
  have hq : q < 2 * (dT n * dT n) := by unfold nT mB at hu; omega
  have hab : ∀ {x : ℤ}, x.natAbs ≤ 2 ^ (eT n p + 1) → InRange (WT n p r) x := fun h =>
    CfB.inR2 (K := eT n p + 1) (by rw [Int.abs_eq_natAbs]; exact_mod_cast h) (by omega)
  by_cases hq1 : q < dT n * dT n
  · exact hab (GT_matB a hA hq1).1
  · obtain ⟨q', rfl⟩ : ∃ q', q = dT n * dT n + q' := ⟨q - dT n * dT n, by omega⟩
    exact hab (GT_matB a hA (show q' < dT n * dT n by omega)).2

/-- The words before the block lie in the range of the word length. -/
theorem preW_allIn (hA : AddrP.Adm n p Uin) (u : Fin 4) :
    (preW n p r u).AllIn (WT n p r) (GT n p r Uin a) := by
  have hW := WT_ge (n := n) (p := p) (r := r)
  unfold aT eSc at hW
  have hX : |GT n p r Uin a (KMt n p r + 4)| ≤ 2 ^ Prm.K₁ n p := by
    rw [GT_X a hA, abs_of_nonneg (by positivity)]
    exact_mod_cast (OW.fieldV_lt a _ _).le
  have hv : |GT n p r Uin a (nT n p r)| ≤ 2 ^ Prm.K₁ n p := by
    have h1 : (1 : ℤ) ≤ 2 ^ Prm.K₁ n p := one_le_pow₀ (by norm_num)
    rw [GT_vX a hA]
    split_ifs
    · rw [abs_one]; exact h1
    · rw [abs_zero]; exact le_trans zero_le_one h1
  have heSc : eSc n p = Prm.qQ n p + Prm.K₁ n p := rfl
  have hKe : 2 ^ Prm.K₁ n p ≤ 2 ^ eSc n p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQe : 2 ^ Prm.qQ n p ≤ 2 ^ eSc n p := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases u with ⟨u, hu⟩
  unfold preW
  split_ifs with h0 h1 h2
  · have hdL := dL_le (n := n) (p := p)
    have hc : |((dT n + Prm.L n p - 1 : ℕ) : ℤ)| ≤ 2 ^ Prm.K₁ n p := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (show dT n + Prm.L n p - 1 ≤ 2 ^ Prm.K₁ n p by omega)
    exact (CfB.BV.gz (CfB.BV.sb (CfB.BV.ct hc) (CfB.BV.vr hX))).allIn (by omega)
  · exact (CfB.BV.ml (CfB.BV.vr hv) (CfB.BV.vr hX)).allIn (by omega)
  · exact WireP.fldE_allIn (o := KMt n p r + 5) (K := Prm.K₁ n p) (by omega)
      fun i hi => by rw [GT_lab a hi]; exact bit01 _
  · have hXc : |GT n p r Uin a (nT n p r + 1)| ≤ 2 ^ eSc n p := by
      rw [GT_Xc a hA, abs_of_nonneg (by positivity)]
      have h1 := Xc_lt a
      have h2 := dL_le (n := n) (p := p)
      exact_mod_cast (show Xc a ≤ 2 ^ eSc n p by omega)
    have hO : |GT n p r Uin a (KMt n p r + 3)| ≤ 2 ^ eSc n p := by
      rw [GT_off a hA, abs_of_nonneg (by positivity)]
      have h1 : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
      exact_mod_cast (show (OW.offW a : ℕ) ≤ 2 ^ eSc n p by omega)
    have hN : |GT n p r Uin a (nT n p r + 2)| ≤ 2 ^ eSc n p := by
      rw [GT_N a, abs_of_nonneg (by positivity)]
      have h1 := bitsNat_lt (OW.labW a)
      exact_mod_cast (show bitsNat (OW.labW a) ≤ 2 ^ eSc n p by omega)
    exact (CfB.BV.ad (CfB.BV.ml (CfB.BV.vr hXc) (CfB.BV.ct (CfB.abs_pow2 (eSc n p))))
      (CfB.BV.ad (CfB.BV.vr hO)
        (CfB.BV.ml (CfB.BV.ct (CfB.abs_pow2 (Prm.qQ n p))) (CfB.BV.vr hN)))).allIn
      (by unfold eSc; omega)

/-- The output word lies in the range of the word length. -/
theorem finW_allIn (hA : AddrP.Adm n p Uin) :
    (finW n p r).AllIn (WT n p r) (GT n p r Uin a) := by
  have hW := WT_ge (n := n) (p := p) (r := r)
  have hb01 : ∀ {x : ℤ}, x = 0 ∨ x = 1 → InRange (WT n p r) x := fun h =>
    CfB.inR2 (CfB.abs01 h) (by omega)
  have h1 : GT n p r Uin a (KMt n p r) = 0 ∨ GT n p r Uin a (KMt n p r) = 1 := by
    rw [GT_valid a hA]; split_ifs <;> simp
  have h2 : GT n p r Uin a (nT n p r) = 0 ∨ GT n p r Uin a (nT n p r) = 1 := by
    rw [GT_vX a hA]; split_ifs <;> simp
  have hs : InRange (WT n p r) (GT n p r Uin a (selT n p r)) := by
    have := wexp_inRange ((twInW a hA).pW_allIn (u := 2) (by norm_num))
    rwa [← (twInW a hA).fixP 2 (by norm_num)] at this
  have h12 : GT n p r Uin a (KMt n p r) * GT n p r Uin a (nT n p r) = 0 ∨
      GT n p r Uin a (KMt n p r) * GT n p r Uin a (nT n p r) = 1 := by
    rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h']
  unfold finW
  simp only [WExp.AllIn, WExp.eval]
  refine ⟨⟨hb01 h1, hb01 h2, hb01 h12⟩, hs, ?_⟩
  rcases h12 with h | h <;> rw [h]
  · rw [zero_mul]; exact inRange_zero
  · rw [one_mul]; exact hs

/-- **Every word of the program lies in the range of the word length**, and the preconditions
hold. -/
theorem progT_allIn (hA : AddrP.Adm n p Uin) :
    ∀ y ∈ progT n p r, y.AllIn (WT n p r) (GT n p r Uin a) ∧ y.Pre (GT n p r Uin a) := by
  have hblk : ∀ y ∈ blkT n p r, y.AllIn (WT n p r) (GT n p r Uin a) ∧ y.Pre (GT n p r Uin a) :=
    (twInW a hA).allIn_pre
  intro y hy
  unfold progT at hy
  generalize blkT n p r = B at hy hblk
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with h | h | rfl
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h
    exact ⟨preW_allIn a hA u, trivial⟩
  · exact hblk y h
  · exact ⟨finW_allIn a hA, trivial⟩

/-- **The Boolean circuit of the terminal stage**, on the words read from the first stage: well
formed, every word holds the value of the run and lies below the end of the circuit, and at most
`2 + 32 W_T² · size` gates. -/
theorem stage_circuit (hA : AddrP.Adm n p Uin) :
    WF (nT n p r * WT n p r) (circT n p r) ∧
      (∀ u < nT n p r + (progT n p r).length,
        Holds (run (inBits (WT n p r) (nT n p r) (GT n p r Uin a)) (nT n p r * WT n p r)
            (circT n p r)) (outW n p r u) (WT n p r) (GT n p r Uin a u)) ∧
      (∀ u < nT n p r + (progT n p r).length,
        Below (nT n p r * WT n p r + (circT n p r).length) (outW n p r u)) ∧
      (circT n p r).length ≤ 2 + 32 * WT n p r ^ 2 * xletsSize (progT n p r) := by
  have hW1 : 1 ≤ WT n p r := by have := WT_ge (n := n) (p := p) (r := r); omega
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW1 (progT_ok n p r) (x := GT n p r Uin a)
    (fun _ _ => rfl) (fun u hu => in_range a hA hu) (GT_fix a) (progT_allIn a hA)
  exact ⟨c1, c2, xletCirc_below hW1 (progT_ok n p r) (fun u hu => in_range a hA hu) (GT_fix a)
    (progT_allIn a hA), c3⟩

end Circuit

/-! ### The size of the program -/

section Size

variable (n p r : ℕ)

theorem size_preW (u : ℕ) : (preW n p r u).size ≤ 3 * Prm.K₁ n p + 6 := by
  unfold preW
  split_ifs with h0 h1 h2
  · simp only [geZ, WExp.size]; omega
  · simp only [WExp.size]; omega
  · rw [sumF_size]
    have : ∑ i ∈ Finset.range (Prm.K₁ n p),
        ((WExp.mul (cst (2 ^ i)) (var (KMt n p r + 5 + i))).size + 1) =
        ∑ _i ∈ Finset.range (Prm.K₁ n p), 3 := Finset.sum_congr rfl fun i _ => by
      simp only [WExp.size]
    rw [this, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · simp only [WExp.size]; omega

theorem size_msrc (u : ℕ) : (msrc n p r u).size ≤ 1 := by
  unfold msrc; split_ifs <;> simp [WExp.size]

/-- The size bound of the terminal block with binary coefficient records. -/
def termWB : ℕ :=
  ((T n p r).nPre + 5) * (T n p r).S0 + 2 * ((3 * Prm.bB n p + 8) * (3 * Prm.bB n p + 20)) +
    2 * ((Prm.qQ n p + 7) * (3 * Prm.qQ n p + 7) + 15 * (Prm.qQ n p + 2 * 1 + 12) +
      (3 * 1 + 8) * (3 * 1 + 20) + 2) +
    2 * (43 * Prm.qQ n p + 49 * Prm.bB n p + 7 * Prm.Kh n p + 28 * r + 232) +
    21 * (Prm.K₁ n p + KRq n p) + 115

/-- **The size of the program of the terminal stage.** -/
theorem progT_size : xletsSize (progT n p r) ≤ 4 * (3 * Prm.K₁ n p + 6) + termWB n p r + 2 := by
  have h2 : xletsSize (blkT n p r) ≤
      letsSize ((T n p r).Term (pr n p r) (KMt n p r + 1) (KMt n p r + 2) (msrc n p r) (oTm n p r)) +
        2 * (43 * Prm.qQ n p + 49 * Prm.bB n p + 7 * Prm.Kh n p + 28 * r + 232) +
        21 * ((T n p r).K₁ + TmW.KR (Prm.qQ n p) (Prm.bB n p)) + 115 :=
    TmW.TermW_size (T n p r) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (wrR n p r)
      (wiR n p r) (pr n p r) (KMt n p r + 1) (KMt n p r + 2) (msrc n p r) (oTm n p r)
  have h3 := (T n p r).letsSize_Term (pr := pr n p r) (p1 := KMt n p r + 1)
    (p2 := KMt n p r + 2) (o := oTm n p r) (size_msrc n p r) (d_pos (n := n))
  have h1 : xletsSize (List.ofFn fun u : Fin 4 => XE.e (preW n p r u)) ≤
      4 * (3 * Prm.K₁ n p + 6) := by
    rw [xletsSize_ofFn]
    calc ∑ u : Fin 4, (XE.e (preW n p r u)).size ≤ ∑ _u : Fin 4, (3 * Prm.K₁ n p + 6) :=
          Finset.sum_le_sum fun u _ => size_preW n p r u
      _ = 4 * (3 * Prm.K₁ n p + 6) := by simp
  have h4 : xletsSize [XE.e (finW n p r)] = 2 := by
    simp [xletsSize, XE.size, finW, WExp.size]
  have e : ((T n p r).nPre + 5) * (T n p r).S0 +
      2 * ((3 * (T n p r).bB + 8) * (3 * (T n p r).bB + 20)) +
      2 * (((T n p r).qQ + 7) * (3 * (T n p r).qQ + 7) +
        15 * ((T n p r).qQ + 2 * (T n p r).bF + 12) +
        (3 * (T n p r).bF + 8) * (3 * (T n p r).bF + 20) + 2) +
      2 * (43 * Prm.qQ n p + 49 * Prm.bB n p + 7 * Prm.Kh n p + 28 * r + 232) +
      21 * ((T n p r).K₁ + TmW.KR (Prm.qQ n p) (Prm.bB n p)) + 115 = termWB n p r := rfl
  unfold progT
  rw [xletsSize_append, xletsSize_append]
  omega

end Size

end WireT

end Refined

end LinearQuerySynthesis
