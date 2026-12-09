/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireColZ
import LinearQuerySynthesis.Refined.RowW
import LinearQuerySynthesis.Refined.RowStageR

/-!
# The row stage on wire addresses: the program

A word program read from the values of the wire first stage (`WireP.prog`): the mask bits, the
validity bit, the depth, kind and offset words, the bits of the label word, of the degree field
`m` and of the index field `a` of the address, and for every level `i + 1 ≤ J` the grid words of
the grid point `z_{i+1}` of the history (from the first stage). It computes the label number `N`,
the degree `m` and the index `a` once, and for every level the bit `v_R = [m ≤ L][a ≤ k - 1]`
of the target, the clamped target `(v_R m, v_R a)`, the register number
`c_WB (v_R m k + v_R a) + 2 (t + 2^{q + K₂ + K₁} N)` of the row-word block, the decoder
`DecC.DPar.Lev` of the grid point (that of the generator, `AddrR.dP`), the row-word block with
binary coefficient records `RwW.RowW`, and the selection of its parity by the depth, the kind and
`v_R`. The output is the validity bit times the sum of the selections.

The block of a level is run with the parameters of `RwC.RPar` in which the record width `K₂` is
`K_R + K_F - 1` and the flag precision is `1`, so that its mask is the mask of the wire oracle.

* `WireR.rP`: the row-word block of level `i + 1`; `WireR.WWr`: the word length of the stage;
* `WireR.progR`: the program on `nIn` input words; `progR_ok`.
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireR

open SLC SLC.WExp XC Exec FbC Bin

section Params

variable (n p r : ℕ)

/-- The mask width. -/
abbrev KMr : ℕ := OW.KM n p r
/-- The record width of the block. -/
abbrev K2r : ℕ := WireC.K2w n p r

/-- The bound exponent of the words of the row-word blocks. -/
def Aqw : ℕ := Prm.qQ n p + K2r n p r + 3 * Prm.K₁ n p + Prm.L n p + fieldDeg n + 2

/-- The shift of the divisions of the row-word blocks. -/
def tDw : ℕ := 2 * Aqw n p r + 2

/-- The radix of the scratch part of the register number. -/
def cWBw : ℕ := 2 ^ (1 + Prm.qQ n p + K2r n p r + 2 * Prm.K₁ n p)

/-- **The word length of the row stage.** -/
def WWr : ℕ :=
  tDw n p r * (11 * Prm.L n p + 26) + 3 * GtC.Ks (Prm.qQ n p) 1 + (GtC.pF 1 + 3) * (1 + 1) +
    2 * Prm.J n + 4 * OW.jW n +
    (4 * CfB.bP r (Prm.bB n p) + 2 * r + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 62) + 64

/-- **The row-word block of level `i + 1`** at word length `W`. -/
def rP (W i : ℕ) : RwC.RPar where
  W := W
  k := AddrC.kL n i
  s := AddrC.sL n i
  L := Prm.L n p
  qQ := Prm.qQ n p
  B := Prm.B n p
  K₁ := Prm.K₁ n p
  K₂ := K2r n p r
  Kh := Prm.Kh n p
  bF := 1
  cWB := cWBw n p r
  cWc := 1
  cMA := (Prm.L n p + 1) * AddrC.kL n i
  tD := tDw n p r

/-! ### The layout -/

/-- The number of grid words of a level. -/
abbrev nZ : ℕ := WireP.nZ n p

/-- The bits of the label word, of the degree field and of the index field. -/
abbrev pLb : ℕ := KMr n p r + 4
abbrev pMb : ℕ := KMr n p r + 4 + Prm.K₁ n p
abbrev pAb : ℕ := KMr n p r + 4 + 2 * Prm.K₁ n p

/-- The first grid word of level `i + 1`. -/
def gB (i : ℕ) : ℕ := KMr n p r + 4 + 3 * Prm.K₁ n p + i * nZ n p

/-- The number of input words. -/
abbrev nIn : ℕ := gB n p r (Prm.J n)

/-- The label number, the degree and the index. -/
abbrev pN : ℕ := nIn n p r
abbrev pmV : ℕ := nIn n p r + 1
abbrev paV : ℕ := nIn n p r + 2

/-- The number of words of the row-word block of level `i + 1`. -/
abbrev nRWL (i : ℕ) : ℕ := RwW.nRW (rP n p r 0 i) (Prm.qQ n p) (Prm.bB n p)

/-- The number of entries of the block of level `i + 1`. -/
abbrev nE (i : ℕ) : ℕ := 4 + (AddrR.dP n p 0 i).nLev + nRWL n p r i + 1

/-- The first entry of the block of level `i + 1`. -/
def oc : ℕ → ℕ
  | 0 => nIn n p r + 3
  | i + 1 => oc i + nE n p r i

/-- The bit of the target, the clamped target, the register number, the decoder, the row-word
block and the selection word of level `i + 1`. -/
abbrev pv (i : ℕ) : ℕ := oc n p r i
abbrev pmR (i : ℕ) : ℕ := oc n p r i + 1
abbrev paR (i : ℕ) : ℕ := oc n p r i + 2
abbrev pq (i : ℕ) : ℕ := oc n p r i + 3
abbrev oDe (i : ℕ) : ℕ := oc n p r i + 4
abbrev oRw (i : ℕ) : ℕ := oDe n p r i + (AddrR.dP n p 0 i).nLev
abbrev pSel (i : ℕ) : ℕ := oRw n p r i + nRWL n p r i

/-- The output word. -/
abbrev outR : ℕ := oc n p r (Prm.J n)

/-! ### The entries -/

/-- The label number, the degree and the index of the address. -/
def preN : WExp := WireP.fldE (pLb n p r) (Prm.K₁ n p)
def preM : WExp := WireP.fldE (pMb n p r) (Prm.K₁ n p)
def preA : WExp := WireP.fldE (pAb n p r) (Prm.K₁ n p)

/-- The bit `[m ≤ L][a ≤ k - 1]` of the target of level `i + 1`. -/
def vrE (W i : ℕ) : WExp :=
  mul (geZ W (sub (cst (Prm.L n p : ℤ)) (var (pmV n p r))))
    (geZ W (sub (cst ((AddrC.kL n i - 1 : ℕ) : ℤ)) (var (paV n p r))))

/-- The clamped target `(v_R m, v_R a)`. -/
def mrE (i : ℕ) : WExp := mul (var (pv n p r i)) (var (pmV n p r))
def arE (i : ℕ) : WExp := mul (var (pv n p r i)) (var (paV n p r))

/-- The register number `c_WB (m k + a) + 2 (t + 2^{q + K₂ + K₁} N)` of the clamped target. -/
def qrE (i : ℕ) : WExp :=
  add (mul (cst (cWBw n p r : ℤ))
      (add (mul (var (pmR n p r i)) (cst (AddrC.kL n i : ℤ))) (var (paR n p r i))))
    (mul (cst 2) (add (var (KMr n p r + 3))
      (mul (cst (2 ^ (Prm.qQ n p + K2r n p r + Prm.K₁ n p))) (var (pN n p r)))))

/-- The kinds of the first and the second row word. -/
def kd2 (W : ℕ) : WExp := eqE W (var (KMr n p r + 2)) (cst 2)
def kd3 (W : ℕ) : WExp := eqE W (var (KMr n p r + 2)) (cst 3)

/-- The selection word of level `i + 1`. -/
def selE (W i : ℕ) : WExp :=
  mul (mul (eqE W (var (KMr n p r + 1)) (cst ((i + 1 : ℕ) : ℤ))) (var (pv n p r i)))
    (add (mul (kd2 n p r W)
        (var (RwW.oPW (rP n p r W i) (Prm.qQ n p) (Prm.bB n p) (oRw n p r i))))
      (mul (kd3 n p r W)
        (var (RwW.oPW (rP n p r W i) (Prm.qQ n p) (Prm.bB n p) (oRw n p r i) + 1))))

/-- **The row-word block with binary coefficient records of level `i + 1`.** -/
abbrev rowB (W i : ℕ) : List XE :=
  RwW.RowW (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
    (WireT.wiR n p r) (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
    ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i)) (oRw n p r i)

/-- **The block of level `i + 1`.** -/
def blkW (W i : ℕ) : List XE :=
  [XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i), XE.e (qrE n p r i)] ++
    (((AddrR.dP n p W i).Lev (gB n p r i) (oDe n p r i)).map XE.e ++
      (rowB n p r W i ++ [XE.e (selE n p r W i)]))

/-- The blocks of the levels below `i`. -/
def blksW (W : ℕ) : ℕ → List XE
  | 0 => []
  | i + 1 => blksW W i ++ blkW n p r W i

/-- The output: the validity bit times the sum of the selection words. -/
def finE : WExp := mul (var (KMr n p r)) (sumF (Prm.J n) fun i => var (pSel n p r i))

/-- **The program of the row stage.** -/
def progR : List XE :=
  [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)] ++
    (blksW n p r (WWr n p r) (Prm.J n) ++ [XE.e (finE n p r)])

/-! ### Lengths and positions -/

theorem nRow_eq (W i : ℕ) : (rP n p r W i).nRow = (rP n p r 0 i).nRow := rfl

theorem nRW_eq (W i : ℕ) : RwW.nRW (rP n p r W i) (Prm.qQ n p) (Prm.bB n p) = nRWL n p r i := rfl

theorem oPW_add (W i o : ℕ) :
    RwW.oPW (rP n p r W i) (Prm.qQ n p) (Prm.bB n p) o + 2 = o + nRWL n p r i := by
  simp only [RwW.oPW, RwW.oC2, RwW.oC1, RwW.oK, nRWL, RwW.nRW]
  rw [nRow_eq n p r W i]
  omega

theorem blkW_length (W i : ℕ) : (blkW n p r W i).length = nE n p r i := by
  simp only [blkW, rowB, List.length_append, List.length_cons, List.length_nil, List.length_map,
    DecC.DPar.Lev_length, RwW.RowW_length, nRW_eq, AddrR.nLev_eq]
  unfold nE; omega

theorem blksW_length (W : ℕ) : ∀ i, nIn n p r + 3 + (blksW n p r W i).length = oc n p r i
  | 0 => by simp [blksW, oc]
  | i + 1 => by
    simp only [blksW, List.length_append, blkW_length, oc]
    have := blksW_length W i
    omega

theorem progR_length : nIn n p r + (progR n p r).length = outR n p r + 1 := by
  simp only [progR, List.length_append, List.length_cons, List.length_nil]
  have := blksW_length n p r (WWr n p r) (Prm.J n)
  unfold outR; omega

theorem gB_le {i : ℕ} (hi : i < Prm.J n) : gB n p r i + nZ n p ≤ nIn n p r := by
  unfold nIn gB
  have : (i + 1) * nZ n p ≤ Prm.J n * nZ n p := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at this
  omega

theorem gB_ge (i : ℕ) : KMr n p r + 4 + 3 * Prm.K₁ n p ≤ gB n p r i := by unfold gB; omega

theorem nIn_ge : KMr n p r + 4 + 3 * Prm.K₁ n p ≤ nIn n p r := gB_ge n p r _

theorem oc_mono : ∀ {i j : ℕ}, i ≤ j → oc n p r i ≤ oc n p r j
  | i, 0, h => by obtain rfl : i = 0 := by omega
                  exact le_rfl
  | i, j + 1, h => by
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := oc_mono (i := i) (j := j) (by omega)
      simp only [oc]; omega
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

theorem oc_ge (i : ℕ) : nIn n p r + 3 ≤ oc n p r i := by
  have := oc_mono n p r (i := 0) (j := i) (Nat.zero_le _)
  simpa only [oc] using this

theorem pSel_lt {i : ℕ} (hi : i < Prm.J n) : pSel n p r i < outR n p r := by
  have := oc_mono n p r (i := i + 1) (j := Prm.J n) (by omega)
  simp only [oc] at this
  unfold pSel oRw oDe outR nE at *; omega

/-! ### Well-formedness -/

theorem mask_eq : Prm.K₁ n p + K2r n p r + Prm.Kh n p + 1 = KMr n p r :=
  WireC.mask_eq n p r

theorem preN_vars : (preN n p r).VarsLt (nIn n p r) :=
  WireP.fldE_vars (by have := nIn_ge n p r; unfold pLb; omega)

theorem preM_vars : (preM n p r).VarsLt (nIn n p r + 1) :=
  WireP.fldE_vars (by have := nIn_ge n p r; unfold pMb; omega)

theorem preA_vars : (preA n p r).VarsLt (nIn n p r + 2) :=
  WireP.fldE_vars (by have := nIn_ge n p r; unfold pAb; omega)

theorem kd_vars (W t : ℕ) (ht : KMr n p r + 2 < t) :
    (kd2 n p r W).VarsLt t ∧ (kd3 n p r W).VarsLt t := by
  have hv : (var (KMr n p r + 2)).VarsLt t := ht
  exact ⟨eqE_varsLt hv trivial, eqE_varsLt hv trivial⟩

theorem selE_vars (W i : ℕ) : (selE n p r W i).VarsLt (pSel n p r i) := by
  have hge := oc_ge n p r i
  have hKM := nIn_ge n p r
  have hT := oPW_add n p r W i (oRw n p r i)
  obtain ⟨k1, k2⟩ := kd_vars n p r W (pSel n p r i) (by unfold pSel oRw oDe; omega)
  refine ⟨⟨eqE_varsLt (show (var (KMr n p r + 1)).VarsLt (pSel n p r i) by
      show _ < _; unfold pSel oRw oDe; omega) trivial, show pv n p r i < pSel n p r i by
      unfold pSel oRw oDe pv; omega⟩, ⟨k1, show _ < _ by unfold pSel; omega⟩,
    ⟨k2, show _ < _ by unfold pSel; omega⟩⟩

theorem rowB_ok (W : ℕ) (i : ℕ) :
    XLetsOK (rowB n p r W i) (oRw n p r i) := by
  have h2 := oc_ge n p r i
  have hKM := nIn_ge n p r
  have hmk := mask_eq n p r
  have hK2 := WireC.K2w_eq n p r
  obtain ⟨d1, d2, d3⟩ := AddrR.dec_pos n p W i (oDe n p r i)
  have hs : AddrR.sL n i = AddrC.sL n i := rfl
  refine RwW.RowW_ok (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
    (WireT.wiR n p r) (by unfold pq oRw oDe; omega) (by unfold oRw; exact d1)
    (by show _ + AddrC.sL n i ≤ _; unfold oRw; omega) (by unfold oRw; exact d2) ?_
    (show 1 ≤ (rP n p r W i).bF from le_rfl) ?_
  · show Prm.K₁ n p + K2r n p r + Prm.Kh n p + 1 ≤ oRw n p r i
    unfold oRw oDe; omega
  · show Prm.K₁ n p + RwW.KR (Prm.qQ n p) (Prm.bB n p) + (Prm.Kh n p + CoefR.KF r) ≤ oRw n p r i
    have hc := WireC.mask_eq n p r
    have e3 : (WireC.cP n p r 0 0).K₁ = Prm.K₁ n p := rfl
    have e4 : RwW.KR (Prm.qQ n p) (Prm.bB n p) = TmW.KR (Prm.qQ n p) (Prm.bB n p) := rfl
    have e5 : KMr n p r = WireC.KMc n p r := rfl
    unfold oRw oDe; omega

theorem blkW_ok (W : ℕ) {i : ℕ} (hi : i < Prm.J n) : XLetsOK (blkW n p r W i) (oc n p r i) := by
  have h1 := gB_le n p r hi
  have h2 := oc_ge n p r i
  have hKM := nIn_ge n p r
  have hm := one_le_fieldDeg n
  have hrow := rowB_ok n p r W i
  have hlen := RwW.RowW_length (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
    ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i)) (oRw n p r i)
  have hsel := selE_vars n p r W i
  have hdec : LetsOK ((AddrR.dP n p W i).Lev (gB n p r i) (oDe n p r i)) (oDe n p r i) := by
    refine DecC.DPar.Lev_ok (one_le_fieldDeg n) ?_
    show gB n p r i + 1 + Prm.L n p * fieldDeg n ≤ oDe n p r i
    unfold nZ WireP.nZ at h1; unfold oDe; omega
  have hdl := DecC.DPar.Lev_length (AddrR.dP n p W i) (gB n p r i) (oDe n p r i)
  rw [nRW_eq] at hlen
  unfold blkW
  rw [show rowB n p r W i = RwW.RowW (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
      (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
      ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i))
      (oRw n p r i) from rfl] at hrow ⊢
  generalize RwW.RowW (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
    ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i))
    (oRw n p r i) = B at hrow hlen ⊢
  generalize (AddrR.dP n p W i).Lev (gB n p r i) (oDe n p r i) = Dl at hdec hdl ⊢
  refine xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩⟩
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · show (vrE n p r W i).VarsLt (oc n p r i + 0)
      exact ⟨⟨trivial, ⟨trivial, show pmV n p r < oc n p r i + 0 by unfold pmV; omega⟩⟩,
        ⟨trivial, ⟨trivial, show paV n p r < oc n p r i + 0 by unfold paV; omega⟩⟩⟩
    · show (mrE n p r i).VarsLt (oc n p r i + 1)
      exact ⟨show pv n p r i < oc n p r i + 1 by unfold pv; omega,
        show pmV n p r < oc n p r i + 1 by unfold pmV; omega⟩
    · show (arE n p r i).VarsLt (oc n p r i + 2)
      exact ⟨show pv n p r i < oc n p r i + 2 by unfold pv; omega,
        show paV n p r < oc n p r i + 2 by unfold paV; omega⟩
    · show (qrE n p r i).VarsLt (oc n p r i + 3)
      exact ⟨⟨trivial, ⟨⟨show pmR n p r i < oc n p r i + 3 by unfold pmR; omega, trivial⟩,
        show paR n p r i < oc n p r i + 3 by unfold paR; omega⟩⟩,
        ⟨trivial, ⟨show KMr n p r + 3 < oc n p r i + 3 by omega,
          ⟨trivial, show pN n p r < oc n p r i + 3 by unfold pN; omega⟩⟩⟩⟩
  · have e : oc n p r i + [XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
        XE.e (qrE n p r i)].length = oDe n p r i := rfl
    rw [e]
    intro j hj
    have hj' : j < Dl.length := by rwa [List.length_map] at hj
    simp only [List.getElem_map]
    exact hdec j hj'
  · have e : oc n p r i + [XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
        XE.e (qrE n p r i)].length + (Dl.map XE.e).length = oRw n p r i := by
      rw [List.length_map, hdl, AddrR.nLev_eq]; rfl
    rw [e]; exact hrow
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    have e : oc n p r i + [XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
        XE.e (qrE n p r i)].length + (Dl.map XE.e).length + B.length + 0 = pSel n p r i := by
      rw [List.length_map, hdl, AddrR.nLev_eq, hlen]; rfl
    rw [e]
    exact hsel

theorem blksW_ok (W : ℕ) : ∀ i ≤ Prm.J n, XLetsOK (blksW n p r W i) (nIn n p r + 3)
  | 0, _ => fun j hj => absurd hj (by simp [blksW])
  | i + 1, hi => by
    simp only [blksW]
    refine xLetsOK_append.2 ⟨blksW_ok W i (by omega), ?_⟩
    rw [blksW_length]
    exact blkW_ok n p r W (by omega)

theorem finE_vars : (finE n p r).VarsLt (outR n p r) := by
  have hKM := nIn_ge n p r
  have hge := oc_ge n p r (Prm.J n)
  refine ⟨show _ < _ by unfold outR; omega, sumF_varsLt _ _ fun i hi => ?_⟩
  exact pSel_lt n p r hi

theorem progR_ok : XLetsOK (progR n p r) (nIn n p r) := by
  have hb := blksW_ok n p r (WWr n p r) (Prm.J n) le_rfl
  have hlen := blksW_length n p r (WWr n p r) (Prm.J n)
  have hf := finE_vars n p r
  unfold progR
  generalize blksW n p r (WWr n p r) (Prm.J n) = B at hb hlen ⊢
  refine xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact preN_vars n p r
    · exact preM_vars n p r
    · exact preA_vars n p r
  · have e : nIn n p r + [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].length =
        nIn n p r + 3 := rfl
    rw [e]; exact hb
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    have e : nIn n p r + [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].length +
        B.length + 0 = outR n p r := by
      have e2 : [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].length = 3 := rfl
      rw [e2, Nat.add_zero, hlen]
    rw [e]
    exact hf

end Params

end WireR

end Refined

end LinearQuerySynthesis
