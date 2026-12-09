/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireMainT
import LinearQuerySynthesis.Refined.ColW
import LinearQuerySynthesis.Refined.ColStageR

/-!
# The column stage on wire addresses: the program

A word program read from the values of the wire first stage (`WireP.prog`): the mask bits, the
validity bit, the depth, kind, offset and column-number words, the label bits of the address, and
for every level `i + 1 ≤ J` the numerators of the permuted matrix `P_π⁻¹ V` of the level and the
bits of the phase exponents `c_j` (both from the chain of the first stage). It computes the
little-endian label number `N` and the register number `2^{e_S + 1} (t + 2^{q + K₂ + K₁} N)` once,
and for every level the bit `v_X = [X ≤ d + L - 1]` of the column number, the padded index
`v_X X`, the column-word block with binary coefficient records `ClW.ColW`, and the selection of its
parity by the depth and the kind. The output is the validity bit times the sum of the selections.

The block of a level is run with the parameters of `ClC.CPar` in which the record width `K₂` is
`K_R + K_F - 1` and the flag precision is `1`, so that its mask is the mask of the wire oracle.

* `WireC.cP`: the block of level `i + 1`; `WireC.WW`: the word length of the stage;
* `WireC.progC`: the program on `nC` input words; `progC_ok`.
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireC

open SLC SLC.WExp XC Exec FbC Bin

section Params

variable (n p r : ℕ)

/-- The mask width `K₁ + K_W`. -/
abbrev KMc : ℕ := OW.KM n p r
/-- The record width of the block. -/
abbrev K2w : ℕ := TmW.KR (Prm.qQ n p) (Prm.bB n p) + CoefR.KF r - 1
/-- `log₂` of the scratch values of the block: offset, records, label word. -/
abbrev eScW : ℕ := Prm.qQ n p + K2w n p r + 2 * Prm.K₁ n p
/-- The bound exponent of the register fields. -/
abbrev AW : ℕ := 2 * eScW n p r + 2

/-- **The column-word block of level `i + 1`** at word length `W`. -/
def cP (W i : ℕ) : ClC.CPar where
  W := W
  k := AddrC.kL n i
  s := AddrC.sL n i
  L := Prm.L n p
  K := AddrC.eK n p
  eV := PrmB.eS n p (i + 1)
  bZ := PrmB.bZ n p
  bR := Prm.bR n p
  qQ := Prm.qQ n p
  bB := Prm.bB n p
  prec := Prm.prec n p
  K₁ := Prm.K₁ n p
  K₂ := K2w n p r
  Kh := Prm.Kh n p
  bF := 1
  eSc := eScW n p r
  Ps := AddrC.eK n p

/-- The crude bound exponent of the block words. -/
def VW : ℕ :=
  AW n p r + PrmB.eP n p + 2 * PrmB.bZ n p + 2 * Prm.K₁ n p + 2 * Prm.bR n p + eScW n p r +
    Prm.qQ n p + K2w n p r + Prm.bB n p + 1 + Prm.Kh n p + 10

/-- **The word length of the column stage.** -/
def WW : ℕ :=
  PrmB.Wh n p + 20 * VW n p r + 2 * (Prm.bR n p + 1) + (Prm.prec n p + 3) * (Prm.bB n p + 1) +
    3 * GtC.Ks (Prm.qQ n p) 1 + (GtC.pF 1 + 3) * (1 + 1) + 2 * Prm.J n + 4 * OW.jW n +
    (4 * CfB.bP r (Prm.bB n p) + 2 * r + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 62) + 64

/-! ### The layout -/

/-- The number of matrix words of level `i + 1`. -/
abbrev nWL (i : ℕ) : ℕ := AddrC.nWL n i

/-- The number of input words of level `i + 1`: the matrix words and the bits of the phase
exponents. -/
abbrev nB (i : ℕ) : ℕ := nWL n i + AddrC.sL n i * AddrC.eK n p

/-- The first input word of level `i + 1`. -/
def iB : ℕ → ℕ
  | 0 => KMc n p r + 5 + Prm.K₁ n p
  | i + 1 => iB i + nB n p i

/-- The number of input words. -/
abbrev nC : ℕ := iB n p r (Prm.J n)

/-- The label number and the register number. -/
abbrev pN : ℕ := nC n p r
abbrev pq : ℕ := nC n p r + 1

/-- The matrix words and the bits of level `i + 1`. -/
abbrev pW (i : ℕ) : ℕ := iB n p r i
abbrev pB (i : ℕ) : ℕ := iB n p r i + nWL n i

/-- The number of words of the block of level `i + 1`. -/
abbrev nCWL (i : ℕ) : ℕ := ClW.nCW (cP n p r 0 i) (Prm.qQ n p) (Prm.bB n p)

/-- The number of entries of level `i + 1`. -/
abbrev nE (i : ℕ) : ℕ := 2 + nCWL n p r i + 1

/-- The first entry of level `i + 1`. -/
def oc : ℕ → ℕ
  | 0 => nC n p r + 2
  | i + 1 => oc i + nE n p r i

/-- The column bit, the padded index, the block and the selection word of level `i + 1`. -/
abbrev pv (i : ℕ) : ℕ := oc n p r i
abbrev pρ (i : ℕ) : ℕ := oc n p r i + 1
abbrev oCo (i : ℕ) : ℕ := oc n p r i + 2
abbrev pSel (i : ℕ) : ℕ := oCo n p r i + nCWL n p r i

/-- The output word. -/
abbrev outC : ℕ := oc n p r (Prm.J n)

/-! ### The entries -/

/-- The little-endian label number `N`. -/
def preN : WExp := sumF (Prm.K₁ n p) fun b => mul (cst (2 ^ b)) (var (KMc n p r + 5 + b))

/-- The register number `2^{e_S + 1} (t + 2^{q + K₂ + K₁} N)`. -/
def preQ : WExp :=
  mul (cst (2 ^ (eScW n p r + 1)))
    (add (var (KMc n p r + 3))
      (mul (cst (2 ^ (Prm.qQ n p + K2w n p r + Prm.K₁ n p))) (var (pN n p r))))

/-- The column bit `[X ≤ d + L - 1]` of level `i + 1`. -/
def vxE (W i : ℕ) : WExp :=
  geZ W (sub (cst ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ)) (var (KMc n p r + 4)))

/-- The padded index `v_X X` of level `i + 1`. -/
def rhoE (i : ℕ) : WExp := mul (var (pv n p r i)) (var (KMc n p r + 4))

/-- The kinds of the first and the second column word. -/
def kd1 (W : ℕ) : WExp :=
  add (eqE W (var (KMc n p r + 2)) (cst 0)) (eqE W (var (KMc n p r + 2)) (cst 4))
def kd2 (W : ℕ) : WExp :=
  add (eqE W (var (KMc n p r + 2)) (cst 1)) (eqE W (var (KMc n p r + 2)) (cst 5))

/-- The selection word of level `i + 1`. -/
def selE (W i : ℕ) : WExp :=
  mul (mul (eqE W (var (KMc n p r + 1)) (cst ((i + 1 : ℕ) : ℤ))) (var (pv n p r i)))
    (add (mul (kd1 n p r W) (var (ClW.oPW (cP n p r W i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i))))
      (mul (kd2 n p r W)
        (var (ClW.oPW (cP n p r W i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i) + 1))))

/-- **The block of level `i + 1`.** -/
def blkW (W i : ℕ) : List XE :=
  [XE.e (vxE n p r W i), XE.e (rhoE n p r i)] ++
    (ClW.ColW (cP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
      (WireT.wiR n p r) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i) (pB n p r i)
      (oCo n p r i) ++ [XE.e (selE n p r W i)])

/-- The blocks of the levels below `i`. -/
def blksW (W : ℕ) : ℕ → List XE
  | 0 => []
  | i + 1 => blksW W i ++ blkW n p r W i

/-- The output: the validity bit times the sum of the selection words. -/
def finE : WExp := mul (var (KMc n p r)) (sumF (Prm.J n) fun i => var (pSel n p r i))

/-- **The program of the column stage.** -/
def progC : List XE :=
  [XE.e (preN n p r), XE.e (preQ n p r)] ++ (blksW n p r (WW n p r) (Prm.J n) ++ [XE.e (finE n p r)])

/-! ### Lengths and positions -/

theorem nCol_eq (W i : ℕ) : (cP n p r W i).nCol = (cP n p r 0 i).nCol := rfl

theorem nCW_eq (W i : ℕ) :
    ClW.nCW (cP n p r W i) (Prm.qQ n p) (Prm.bB n p) = nCWL n p r i := rfl

theorem oPW_add (W i o : ℕ) :
    ClW.oPW (cP n p r W i) (Prm.qQ n p) (Prm.bB n p) o + 2 = o + nCWL n p r i := by
  simp only [ClW.oPW, ClW.oC2, ClW.oC1, ClW.oK, nCWL, ClW.nCW]
  rw [nCol_eq n p r W i]
  omega

theorem blkW_length (W i : ℕ) : (blkW n p r W i).length = nE n p r i := by
  simp only [blkW, List.length_append, List.length_cons, List.length_nil, ClW.ColW_length,
    nCW_eq]
  unfold nE; omega

theorem blksW_length (W : ℕ) : ∀ i, nC n p r + 2 + (blksW n p r W i).length = oc n p r i
  | 0 => by simp [blksW, oc]
  | i + 1 => by
    simp only [blksW, List.length_append, blkW_length, oc]
    have := blksW_length W i
    omega

theorem progC_length : nC n p r + (progC n p r).length = outC n p r + 1 := by
  simp only [progC, List.length_append, List.length_cons, List.length_nil]
  have := blksW_length n p r (WW n p r) (Prm.J n)
  unfold outC; omega

theorem iB_mono : ∀ {i j : ℕ}, i ≤ j → iB n p r i ≤ iB n p r j
  | i, 0, h => by obtain rfl : i = 0 := by omega
                  exact le_rfl
  | i, j + 1, h => by
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := iB_mono (i := i) (j := j) (by omega)
      simp only [iB]; omega
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

theorem iB_le {i : ℕ} (hi : i < Prm.J n) : iB n p r i + nB n p i ≤ nC n p r := by
  have := iB_mono n p r (i := i + 1) (j := Prm.J n) (by omega)
  simpa only [iB] using this

theorem iB_ge (i : ℕ) : KMc n p r + 5 + Prm.K₁ n p ≤ iB n p r i := by
  have := iB_mono n p r (i := 0) (j := i) (Nat.zero_le _)
  simpa only [iB] using this

theorem oc_mono : ∀ {i j : ℕ}, i ≤ j → oc n p r i ≤ oc n p r j
  | i, 0, h => by obtain rfl : i = 0 := by omega
                  exact le_rfl
  | i, j + 1, h => by
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := oc_mono (i := i) (j := j) (by omega)
      simp only [oc]; omega
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

theorem oc_ge (i : ℕ) : nC n p r + 2 ≤ oc n p r i := by
  have := oc_mono n p r (i := 0) (j := i) (Nat.zero_le _)
  simpa only [oc] using this

theorem pSel_lt {i : ℕ} (hi : i < Prm.J n) : pSel n p r i < outC n p r := by
  have := oc_mono n p r (i := i + 1) (j := Prm.J n) (by omega)
  simp only [oc] at this
  unfold pSel oCo outC nE at *; omega

/-! ### Well-formedness -/

theorem K2w_eq : K2w n p r + Prm.Kh n p + 1 =
    TmW.KR (Prm.qQ n p) (Prm.bB n p) + (Prm.Kh n p + CoefR.KF r) := by
  have := WireT.KF_pos r
  unfold K2w; omega

theorem mask_eq : (cP n p r 0 0).K₁ + K2w n p r + Prm.Kh n p + 1 = KMc n p r := by
  show Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1 = _
  have := K2w_eq n p r
  have hbB : Prm.bB n p = Prm.D n p + 3 := rfl
  rw [KMc, OW.KM, OW.KWW]
  simp only [CoefW.KW, CoefW.KR, CoefR.KC, TmW.KR] at this ⊢
  omega

theorem preN_vars : (preN n p r).VarsLt (nC n p r) := by
  have := iB_ge n p r (Prm.J n)
  have hnC : nC n p r = iB n p r (Prm.J n) := rfl
  exact sumF_varsLt _ _ fun b hb => ⟨trivial, show KMc n p r + 5 + b < nC n p r by omega⟩

theorem preQ_vars : (preQ n p r).VarsLt (nC n p r + 1) := by
  have := iB_ge n p r (Prm.J n)
  have hnC : nC n p r = iB n p r (Prm.J n) := rfl
  exact ⟨trivial, ⟨show KMc n p r + 3 < nC n p r + 1 by omega,
    ⟨trivial, show pN n p r < nC n p r + 1 by unfold pN; omega⟩⟩⟩

theorem kd_vars (W t : ℕ) (ht : KMc n p r + 2 < t) :
    (kd1 n p r W).VarsLt t ∧ (kd2 n p r W).VarsLt t := by
  have hv : (var (KMc n p r + 2)).VarsLt t := ht
  exact ⟨⟨eqE_varsLt hv trivial, eqE_varsLt hv trivial⟩, ⟨eqE_varsLt hv trivial,
    eqE_varsLt hv trivial⟩⟩

theorem selE_vars (W i : ℕ) : (selE n p r W i).VarsLt (pSel n p r i) := by
  have hge := oc_ge n p r i
  have hKM := iB_ge n p r (Prm.J n)
  have hnC : nC n p r = iB n p r (Prm.J n) := rfl
  have hoCo : oCo n p r i = oc n p r i + 2 := rfl
  have hpS : pSel n p r i = oCo n p r i + nCWL n p r i := rfl
  have hT := oPW_add n p r W i (oCo n p r i)
  obtain ⟨k1, k2⟩ := kd_vars n p r W (pSel n p r i) (by unfold pSel oCo; omega)
  refine ⟨⟨eqE_varsLt (show (var (KMc n p r + 1)).VarsLt (pSel n p r i) by
      show _ < _; unfold pSel oCo; omega) trivial, show pv n p r i < pSel n p r i by
      unfold pSel oCo pv; omega⟩, ⟨k1, show _ < _ by unfold pSel; omega⟩,
    ⟨k2, show _ < _ by unfold pSel; omega⟩⟩

theorem colW_ok (W : ℕ) {i : ℕ} (hi : i < Prm.J n) :
    XLetsOK (ClW.ColW (cP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
      (WireT.wiR n p r) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i) (pB n p r i)
      (oCo n p r i)) (oCo n p r i) := by
  have hnC : nC n p r = iB n p r (Prm.J n) := rfl
  have hoCo : oCo n p r i = oc n p r i + 2 := rfl
  have h1 := iB_le n p r hi
  have h2 := oc_ge n p r i
  have hKM := iB_ge n p r (Prm.J n)
  have hKMi := iB_ge n p r i
  have hmk := mask_eq n p r
  have hK2 := K2w_eq n p r
  refine ClW.ColW_ok (cP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
    (WireT.wiR n p r) (by unfold pq oCo; omega) (by unfold pρ oCo; omega)
    (by unfold oCo; omega) (fun p' hp c hc q' hq => ?_) (fun j hj b hb => ?_) ?_
    (show 1 ≤ (cP n p r W i).bF from le_rfl) ?_
  · show iB n p r i + (2 * (p' * AddrC.dL n i + c) + q') < oCo n p r i
    have hp' : p' < AddrC.dL n i := hp
    have hc' : c < AddrC.dL n i := hc
    have : 2 * (p' * AddrC.dL n i + c) + q' < 2 * (AddrC.dL n i * AddrC.dL n i) := by
      have h3 : (p' + 1) * AddrC.dL n i ≤ AddrC.dL n i * AddrC.dL n i :=
        Nat.mul_le_mul_right _ hp'
      rw [Nat.succ_mul] at h3
      omega
    unfold nB nWL AddrC.nWL at h1; unfold oCo; omega
  · show iB n p r i + nWL n i + (j * AddrC.eK n p + b) < oCo n p r i
    have hj' : j < AddrC.sL n i := hj
    have hb' : b < AddrC.eK n p := hb
    have : j * AddrC.eK n p + b < AddrC.sL n i * AddrC.eK n p := by
      have h3 : (j + 1) * AddrC.eK n p ≤ AddrC.sL n i * AddrC.eK n p :=
        Nat.mul_le_mul_right _ hj'
      rw [Nat.succ_mul] at h3
      omega
    unfold nB at h1; unfold oCo; omega
  · show Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1 ≤ oCo n p r i
    have : Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1 = KMc n p r := hmk
    unfold oCo; omega
  · show Prm.K₁ n p + TmW.KR (Prm.qQ n p) (Prm.bB n p) + (Prm.Kh n p + CoefR.KF r) ≤
      oCo n p r i
    have : Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1 = KMc n p r := hmk
    unfold oCo; omega

theorem blkW_ok (W : ℕ) {i : ℕ} (hi : i < Prm.J n) : XLetsOK (blkW n p r W i) (oc n p r i) := by
  have hnC : nC n p r = iB n p r (Prm.J n) := rfl
  have h2 := oc_ge n p r i
  have hKM := iB_ge n p r (Prm.J n)
  have hcol := colW_ok n p r W hi
  have hlen := ClW.ColW_length (cP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
    (pB n p r i) (oCo n p r i)
  have hsel := selE_vars n p r W i
  rw [nCW_eq] at hlen
  unfold blkW
  generalize ClW.ColW (cP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
    (WireT.wiR n p r) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i) (pB n p r i)
    (oCo n p r i) = B at hcol hlen ⊢
  refine xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · show (vxE n p r W i).VarsLt (oc n p r i + 0)
      exact ⟨trivial, ⟨trivial, show KMc n p r + 4 < oc n p r i + 0 by omega⟩⟩
    · show (rhoE n p r i).VarsLt (oc n p r i + 1)
      exact ⟨show pv n p r i < oc n p r i + 1 by unfold pv; omega,
        show KMc n p r + 4 < oc n p r i + 1 by omega⟩
  · have e : oc n p r i + [XE.e (vxE n p r W i), XE.e (rhoE n p r i)].length = oCo n p r i := rfl
    rw [e]; exact hcol
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    have e : oc n p r i + [XE.e (vxE n p r W i), XE.e (rhoE n p r i)].length + B.length + 0 =
        pSel n p r i := by
      rw [hlen]; rfl
    rw [e]
    exact hsel

theorem blksW_ok (W : ℕ) : ∀ i ≤ Prm.J n, XLetsOK (blksW n p r W i) (nC n p r + 2)
  | 0, _ => fun j hj => absurd hj (by simp [blksW])
  | i + 1, hi => by
    simp only [blksW]
    refine xLetsOK_append.2 ⟨blksW_ok W i (by omega), ?_⟩
    rw [blksW_length]
    exact blkW_ok n p r W (by omega)

theorem finE_vars : (finE n p r).VarsLt (outC n p r) := by
  have hKM := iB_ge n p r (Prm.J n)
  have hnC : nC n p r = iB n p r (Prm.J n) := rfl
  have hout : outC n p r = oc n p r (Prm.J n) := rfl
  have hge := oc_ge n p r (Prm.J n)
  refine ⟨show _ < _ by unfold outC; omega, sumF_varsLt _ _ fun i hi => ?_⟩
  exact pSel_lt n p r hi

theorem progC_ok : XLetsOK (progC n p r) (nC n p r) := by
  have hb := blksW_ok n p r (WW n p r) (Prm.J n) le_rfl
  have hlen := blksW_length n p r (WW n p r) (Prm.J n)
  have hf := finE_vars n p r
  unfold progC
  generalize blksW n p r (WW n p r) (Prm.J n) = B at hb hlen ⊢
  refine xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact preN_vars n p r
    · exact preQ_vars n p r
  · have e : nC n p r + [XE.e (preN n p r), XE.e (preQ n p r)].length = nC n p r + 2 := rfl
    rw [e]; exact hb
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    have e : nC n p r + [XE.e (preN n p r), XE.e (preQ n p r)].length + B.length + 0 =
        outC n p r := by
      have e2 : [XE.e (preN n p r), XE.e (preQ n p r)].length = 2 := rfl
      rw [e2, Nat.add_zero, hlen]
    rw [e]
    exact hf

end Params

end WireC

end Refined

end LinearQuerySynthesis
