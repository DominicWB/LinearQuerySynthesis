/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrMainC
import LinearQuerySynthesis.Refined.RowSemB
import LinearQuerySynthesis.Refined.DecRange
import LinearQuerySynthesis.Refined.DecOK

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The erasure stage of the raw-address circuit: the program

A word program read from the values of the first stage (`AddrP.prog`). For every level
`i + 1 ≤ J` it reads the offset, the label word, the retained index `a` and the degree `m` of the
encoder register of the level and the words of its grid point `z`, rebuilds the register number
of the row-word block `RwC.RPar.Row`, runs the decoder `DecC.DPar.Lev` of the grid point (the
acceptance `[decodeB (-z) ≠ none]`, the size `∑ d_i` and the memberships `[d_i ≠ 0]`), feeds its
outputs to the row-word block, and selects the parity of the block by the level and kind digits
of the tag. The output is the validity bit times the sum of the selections.

* `AddrR.rP`, `AddrR.dP`: the row-word block and the decoder of level `i + 1`; `AddrR.WR`: the word
  length of the stage;
* `AddrR.progR`: the program on `nIn` input words; `progR_ok`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrR

open SLC SLC.WExp XC Exec FbC Bin

section Params

variable (n p : ℕ)

/-- The mask width `K₁ + K_W`. -/
abbrev KMr : ℕ := Prm.K₁ n p + Prm.KW n p
/-- The dimensions of the transition to level `i + 1`. -/
abbrev kL (i : ℕ) : ℕ := dimR (Prm.d₀ n) (Prm.s n) i
abbrev sL (i : ℕ) : ℕ := Prm.s n (i + 1)
/-- The number of grid words of a level. -/
abbrev nZ : ℕ := 1 + Prm.L n p * fieldDeg n

/-- The bound exponent of the words of the row-word blocks. -/
def Aq : ℕ := Prm.qQ n p + Prm.K₂ n p + 3 * Prm.K₁ n p + Prm.L n p + fieldDeg n + 2

/-- The shift of the divisions of the row-word blocks. -/
def tD : ℕ := 2 * Aq n p + 2

/-- The radix of the scratch part of the register number. -/
def cWBr : ℕ := 2 ^ (1 + Prm.qQ n p + Prm.K₂ n p + 2 * Prm.K₁ n p)

/-- **The word length of the erasure stage.** -/
def WR : ℕ :=
  tD n p * (11 * Prm.L n p + 26) + 3 * GtC.Ks (Prm.qQ n p) (Prm.bF n p) +
    (GtC.pF (Prm.bF n p) + 3) * (Prm.bF n p + 1) + 2 * Prm.J n + 64

/-- **The row-word block of level `i + 1`.** -/
def rP (W i : ℕ) : RwC.RPar where
  W := W
  k := kL n i
  s := sL n i
  L := Prm.L n p
  qQ := Prm.qQ n p
  B := Prm.B n p
  K₁ := Prm.K₁ n p
  K₂ := Prm.K₂ n p
  Kh := Prm.Kh n p
  bF := Prm.bF n p
  cWB := cWBr n p
  cWc := 1
  cMA := (Prm.L n p + 1) * kL n i
  tD := tD n p

/-- **The decoder of level `i + 1`**: the labels `1, …, s_{i+1}` of `𝔽_{2^m}`. -/
def dP (W i : ℕ) : DecC.DPar where
  W := W
  s := sL n i
  L := Prm.L n p
  m := fieldDeg n
  bn := fun u h j => GFB.bz n (DecC.lab n j ^ (2 * u + 1)) h
  rt := fun u v h => GFB.rt n u v h
  ca := fun j k h => GFB.bz n (DecC.lab n j ^ k) h
  cm := fun j b v h => GFB.bz n (DecC.lab n j ^ b * GFB.e n v) h
  eu := fun u => Refined.eu (Prm.L n p) (u + 1)
  es := estar (Prm.L n p)

/-! ### The layout -/

/-- The number of input words of a level: the offset, the label word, `a`, `m` and the grid
words. -/
abbrev nB : ℕ := 4 + nZ n p

/-- The first input word of level `i + 1`. -/
def iB (i : ℕ) : ℕ := KMr n p + 3 + i * nB n p

/-- The number of input words. -/
abbrev nIn : ℕ := iB n p (Prm.J n)

/-- The number of entries of the block of level `i + 1`. -/
abbrev nE (i : ℕ) : ℕ := Prm.K₁ n p + 2 + (dP n p 0 i).nLev + (rP n p 0 i).nRow + 1

/-- The first entry of the block of level `i + 1`. -/
def oc : ℕ → ℕ
  | 0 => nIn n p
  | i + 1 => oc i + nE n p i

/-- The register number, the decoder, the row-word block and the selection word of level
`i + 1`. -/
abbrev pq (i : ℕ) : ℕ := oc n p i + Prm.K₁ n p + 1
abbrev oDe (i : ℕ) : ℕ := oc n p i + Prm.K₁ n p + 2
abbrev oRw (i : ℕ) : ℕ := oDe n p i + (dP n p 0 i).nLev
abbrev pSel (i : ℕ) : ℕ := oRw n p i + (rP n p 0 i).nRow

/-- The output word. -/
abbrev outR : ℕ := oc n p (Prm.J n)

/-! ### The entries -/

/-- The words before the decoder: the bits of the label word (from the top), its little-endian
value `N`, and the register number `c_WB (m k + a) + 2 (t + 2^{q + K₂ + K₁} N)`. -/
def preR (i u : ℕ) : WExp :=
  if u < Prm.K₁ n p then XC.bitE (var (iB n p i + 1)) (Prm.K₁ n p - 1 - u)
  else if u = Prm.K₁ n p then sumF (Prm.K₁ n p) fun b => mul (cst (2 ^ b)) (var (oc n p i + b))
  else add (mul (cst (cWBr n p : ℤ))
      (add (mul (var (iB n p i + 3)) (cst (kL n i : ℤ))) (var (iB n p i + 2))))
    (mul (cst 2) (add (var (iB n p i))
      (mul (cst (2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p))) (var (oc n p i + Prm.K₁ n p)))))

/-- The kinds of the first and the second row word. -/
def kd2 (W : ℕ) : WExp := eqE W (var (KMr n p + 2)) (cst 2)
def kd3 (W : ℕ) : WExp := eqE W (var (KMr n p + 2)) (cst 3)

/-- The selection word of level `i + 1`. -/
def selR (W i : ℕ) : WExp :=
  mul (eqE W (var (KMr n p + 1)) (cst ((i + 1 : ℕ) : ℤ)))
    (add (mul (kd2 n p W) (var ((rP n p W i).oP (oRw n p i))))
      (mul (kd3 n p W) (var ((rP n p W i).oP (oRw n p i) + 1))))

/-- **The block of level `i + 1`.** -/
def blkR (W i : ℕ) : List WExp :=
  List.ofFn (fun u : Fin (Prm.K₁ n p + 2) => preR n p i u) ++
    ((dP n p W i).Lev (iB n p i + 4) (oDe n p i) ++
      ((rP n p W i).Row (pq n p i) ((dP n p W i).pSd (oDe n p i)) ((dP n p W i).oU (oDe n p i))
        ((dP n p W i).pOk (oDe n p i)) (oRw n p i) ++ [selR n p W i]))

/-- The blocks of the levels below `i`. -/
def blksR (W : ℕ) : ℕ → List WExp
  | 0 => []
  | i + 1 => blksR W i ++ blkR n p W i

/-- The output: the validity bit times the sum of the selection words. -/
def finR : WExp := mul (var (KMr n p)) (sumF (Prm.J n) fun i => var (pSel n p i))

/-- **The program of the erasure stage.** -/
def progW (W : ℕ) : List WExp := blksR n p W (Prm.J n) ++ [finR n p]

/-- The program as an extended let-program. -/
def progR : List XE := (progW n p (WR n p)).map XE.e

/-! ### Lengths and positions -/

theorem oRd_eq (W i : ℕ) : ∀ j, (dP n p W i).oRd j = (dP n p 0 i).oRd j
  | 0 => rfl
  | j + 1 => by simp only [DecC.DPar.oRd]; rw [oRd_eq W i j]; rfl

theorem nLev_eq (W i : ℕ) : (dP n p W i).nLev = (dP n p 0 i).nLev := by
  simp only [DecC.DPar.nLev, oRd_eq n p W i]; rfl

theorem nRow_eq (W i : ℕ) : (rP n p W i).nRow = (rP n p 0 i).nRow := rfl

theorem oP_eq (W i o : ℕ) : (rP n p W i).oP o = (rP n p 0 i).oP o := rfl

theorem pSd_eq (W i o : ℕ) : (dP n p W i).pSd o = (dP n p 0 i).pSd o := by
  simp only [DecC.DPar.pSd, DecC.DPar.oFi, oRd_eq n p W i]; rfl

theorem oU_eq (W i o : ℕ) : (dP n p W i).oU o = (dP n p 0 i).oU o := by
  simp only [DecC.DPar.oU, DecC.DPar.pOk, DecC.DPar.oCu, DecC.DPar.oFi, oRd_eq n p W i]; rfl

theorem pOk_eq (W i o : ℕ) : (dP n p W i).pOk o = (dP n p 0 i).pOk o := by
  simp only [DecC.DPar.pOk, DecC.DPar.oCu, DecC.DPar.oFi, oRd_eq n p W i]; rfl

theorem oP_add (W i o : ℕ) : (rP n p W i).oP o + 2 = o + (rP n p 0 i).nRow := by
  rw [← nRow_eq n p W i]
  simp only [RwC.RPar.oP, RwC.RPar.oG2, RwC.RPar.oG1, RwC.RPar.nRow]; omega

/-- The last words of the decoder. -/
theorem dec_pos (W i o : ℕ) :
    (dP n p W i).pSd o < o + (dP n p 0 i).nLev ∧ (dP n p W i).pOk o < o + (dP n p 0 i).nLev ∧
      (dP n p W i).oU o + sL n i = o + (dP n p 0 i).nLev := by
  rw [← nLev_eq n p W i]
  have hs : (dP n p W i).s = sL n i := rfl
  simp only [DecC.DPar.pSd, DecC.DPar.pOk, DecC.DPar.oU, DecC.DPar.oCu, DecC.DPar.oFi,
    DecC.DPar.oR0, DecC.DPar.nLev, hs]
  omega

theorem blkR_length (W i : ℕ) : (blkR n p W i).length = nE n p i := by
  simp only [blkR, List.length_append, List.length_ofFn, DecC.DPar.Lev_length,
    RwC.RPar.Row_length, List.length_singleton, nLev_eq n p W i, nRow_eq n p W i]
  unfold nE; omega

theorem blksR_length (W : ℕ) : ∀ i, nIn n p + (blksR n p W i).length = oc n p i
  | 0 => by simp [blksR, oc]
  | i + 1 => by
    simp only [blksR, List.length_append, blkR_length, oc]
    have := blksR_length W i
    omega

theorem progW_length (W : ℕ) : nIn n p + (progW n p W).length = outR n p + 1 := by
  simp only [progW, List.length_append, List.length_singleton]
  have := blksR_length n p W (Prm.J n)
  unfold outR; omega

theorem progR_length : nIn n p + (progR n p).length = outR n p + 1 := by
  rw [progR, List.length_map, progW_length]

theorem iB_le {i : ℕ} (hi : i < Prm.J n) : iB n p i + nB n p ≤ nIn n p := by
  unfold nIn iB
  have : (i + 1) * nB n p ≤ Prm.J n * nB n p := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at this
  omega

theorem iB_ge (i : ℕ) : KMr n p + 3 ≤ iB n p i := by unfold iB; omega

theorem nIn_ge : KMr n p + 3 ≤ nIn n p := iB_ge n p _

theorem oc_mono : ∀ {i j : ℕ}, i ≤ j → oc n p i ≤ oc n p j
  | i, 0, h => by obtain rfl : i = 0 := by omega
                  exact le_rfl
  | i, j + 1, h => by
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := oc_mono (i := i) (j := j) (by omega)
      simp only [oc]; omega
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

theorem oc_ge (i : ℕ) : nIn n p ≤ oc n p i := by
  have := oc_mono n p (i := 0) (j := i) (Nat.zero_le _)
  simpa only [oc] using this

theorem pSel_lt {i : ℕ} (hi : i < Prm.J n) : pSel n p i < outR n p := by
  have := oc_mono n p (i := i + 1) (j := Prm.J n) (by omega)
  simp only [oc] at this
  unfold pSel oRw oDe outR nE at *; omega

/-! ### Well-formedness -/

theorem preR_vars (i : ℕ) (hi : i < Prm.J n) {u : ℕ} (hu : u < Prm.K₁ n p + 2) :
    (preR n p i u).VarsLt (oc n p i + u) := by
  have h1 := iB_le n p hi
  have h2 := oc_ge n p i
  unfold preR
  split_ifs with ha hb
  · exact XC.bitE_varsLt (show (var (iB n p i + 1)).VarsLt (oc n p i + u) by
      show _ < _; unfold nB at h1; omega) _
  · subst hb
    exact sumF_varsLt _ _ fun b hb => ⟨trivial, show oc n p i + b < oc n p i + Prm.K₁ n p by omega⟩
  · refine ⟨⟨trivial, ⟨⟨show _ < _ by unfold nB at h1; omega, trivial⟩,
      show _ < _ by unfold nB at h1; omega⟩⟩,
      ⟨trivial, ⟨show _ < _ by unfold nB at h1; omega, ⟨trivial, show _ < _ by omega⟩⟩⟩⟩

theorem kd_vars (W t : ℕ) (ht : KMr n p + 2 < t) :
    (kd2 n p W).VarsLt t ∧ (kd3 n p W).VarsLt t := by
  have hv : (var (KMr n p + 2)).VarsLt t := ht
  exact ⟨eqE_varsLt hv trivial, eqE_varsLt hv trivial⟩

theorem selR_vars (W i : ℕ) : (selR n p W i).VarsLt (pSel n p i) := by
  have hge := oc_ge n p i
  have hKM := nIn_ge n p
  have hT := oP_add n p W i (oRw n p i)
  obtain ⟨k1, k2⟩ := kd_vars n p W (pSel n p i) (by unfold pSel oRw oDe; omega)
  refine ⟨eqE_varsLt (show (var (KMr n p + 1)).VarsLt (pSel n p i) by
      show _ < _; unfold pSel oRw oDe; omega) trivial, ⟨k1, show _ < _ by unfold pSel; omega⟩,
    ⟨k2, show _ < _ by unfold pSel; omega⟩⟩

theorem fieldDeg_pos : 0 < fieldDeg n := one_le_fieldDeg n

theorem blkR_ok (W : ℕ) {i : ℕ} (hi : i < Prm.J n) : LetsOK (blkR n p W i) (oc n p i) := by
  have h1 := iB_le n p hi
  have h2 := oc_ge n p i
  have hKM : KMr n p + 3 ≤ iB n p i := iB_ge n p i
  have hbF : 1 ≤ Prm.bF n p := by unfold Prm.bF; omega
  obtain ⟨d1, d2, d3⟩ := dec_pos n p W i (oDe n p i)
  unfold blkR
  refine LetsOK_append (letsOK_ofFn fun u => preR_vars n p i hi u.2) (LetsOK_append ?_ ?_)
  · rw [List.length_ofFn]
    refine FPar.letsOK_eq (DecC.DPar.Lev_ok (fieldDeg_pos n) ?_) (by unfold oDe; omega)
    show iB n p i + 4 + 1 + Prm.L n p * fieldDeg n ≤ oDe n p i
    unfold nB nZ at h1; unfold oDe; omega
  · rw [List.length_ofFn, DecC.DPar.Lev_length]
    refine LetsOK_append (FPar.letsOK_eq ((rP n p W i).Row_ok (by unfold pq oRw oDe; omega)
      (by unfold oRw; exact d1) (by show _ + sL n i ≤ _; unfold oRw; omega)
      (by unfold oRw; exact d2) ?_ hbF) (by rw [nLev_eq]; unfold oRw oDe; omega)) ?_
    · show Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p ≤ oRw n p i
      unfold KMr Prm.KW at hKM; unfold oRw oDe; omega
    · rw [RwC.RPar.Row_length]
      intro j hj
      simp only [List.length_singleton] at hj
      obtain rfl : j = 0 := by omega
      simp only [List.getElem_singleton]
      have := selR_vars n p W i
      rw [nLev_eq n p W i, nRow_eq n p W i]
      unfold pSel oRw oDe at this
      convert this using 1

theorem blksR_ok (W : ℕ) : ∀ i ≤ Prm.J n, LetsOK (blksR n p W i) (nIn n p)
  | 0, _ => fun j hj => absurd hj (by simp [blksR])
  | i + 1, hi => by
    simp only [blksR]
    refine LetsOK_append (blksR_ok W i (by omega)) ?_
    rw [blksR_length]
    exact blkR_ok n p W (by omega)

theorem finR_vars : (finR n p).VarsLt (outR n p) := by
  have hKM := nIn_ge n p
  have hge := oc_ge n p (Prm.J n)
  refine ⟨show _ < _ by unfold outR; omega, sumF_varsLt _ _ fun i hi => ?_⟩
  exact pSel_lt n p hi

theorem progW_ok (W : ℕ) : LetsOK (progW n p W) (nIn n p) := by
  unfold progW
  refine LetsOK_append (blksR_ok n p W _ le_rfl) ?_
  rw [blksR_length]
  intro j hj
  simp only [List.length_singleton] at hj
  obtain rfl : j = 0 := by omega
  simpa using finR_vars n p

theorem progR_ok : XLetsOK (progR n p) (nIn n p) := by
  intro j hj
  have hj' : j < (progW n p (WR n p)).length := by rwa [progR, List.length_map] at hj
  simp only [progR, List.getElem_map]
  exact progW_ok n p _ j hj'

end Params

end AddrR

end Refined

end LinearQuerySynthesis
