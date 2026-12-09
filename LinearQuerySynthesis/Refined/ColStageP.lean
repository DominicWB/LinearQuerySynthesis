/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrMainT
import LinearQuerySynthesis.Refined.ColSem
import LinearQuerySynthesis.Refined.ColRangeZ
import LinearQuerySynthesis.FbCirc.ColOracle

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The column stage of the raw-address circuit: the program

A word program read from the values of the first stage (`AddrP.prog`). For every level
`i + 1 ≤ J` it reads the label `ρ`, the offset and the label word of the encoder register of the
level, the numerators of the permuted matrix `P_π⁻¹ V` of the level (the input words of the stage
block of the first stage) and the bits of the phase exponents `c_j` (computed by the phase block of
the first stage), rebuilds the register number of the column-word block `ClC.CPar.Col` (offset and
the little-endian value of the label word), runs that block, and selects its parity by the level
and kind digits of the tag. The output is the validity bit times the sum of the selections.

* `AddrC.cP`: the block of level `i + 1`; `AddrC.WC`: the word length of the stage;
* `AddrC.progC`: the program on `nC` input words; `progC_ok`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrC

open SLC SLC.WExp XC Exec FbC Bin

section Params

variable (n p : ℕ)

/-- The mask width `K₁ + K_W`. -/
abbrev KMc : ℕ := Prm.K₁ n p + Prm.KW n p
/-- The dimensions of the transition to level `i + 1`. -/
abbrev kL (i : ℕ) : ℕ := dimR (Prm.d₀ n) (Prm.s n) i
abbrev sL (i : ℕ) : ℕ := Prm.s n (i + 1)
abbrev dL (i : ℕ) : ℕ := kL n i + sL n i
/-- The bits of the phase exponents. -/
abbrev eK : ℕ := estar (Prm.L n p)
/-- `log₂` of the scratch values of the block: offset, records, label word. -/
abbrev eScC : ℕ := Prm.qQ n p + Prm.K₂ n p + 2 * Prm.K₁ n p
/-- The bound exponent of the register fields. -/
abbrev AC : ℕ := 2 * eScC n p + 2

/-- **The column-word block of level `i + 1`.** -/
def cP (W i : ℕ) : ClC.CPar where
  W := W
  k := kL n i
  s := sL n i
  L := Prm.L n p
  K := eK n p
  eV := PrmB.eS n p (i + 1)
  bZ := PrmB.bZ n p
  bR := Prm.bR n p
  qQ := Prm.qQ n p
  bB := Prm.bB n p
  prec := Prm.prec n p
  K₁ := Prm.K₁ n p
  K₂ := Prm.K₂ n p
  Kh := Prm.Kh n p
  bF := Prm.bF n p
  eSc := eScC n p
  Ps := eK n p

/-- The crude bound exponent of the block words. -/
def VC : ℕ :=
  AC n p + PrmB.eP n p + 2 * PrmB.bZ n p + 2 * Prm.K₁ n p + 2 * Prm.bR n p + eScC n p +
    Prm.qQ n p + Prm.K₂ n p + Prm.bB n p + Prm.bF n p + Prm.Kh n p + 10

/-- **The word length of the column stage.** -/
def WC : ℕ :=
  PrmB.Wh n p + 20 * VC n p + 2 * (Prm.bR n p + 1) + (Prm.prec n p + 3) * (Prm.bB n p + 1) +
    3 * GtC.Ks (Prm.qQ n p) (Prm.bF n p) + (GtC.pF (Prm.bF n p) + 3) * (Prm.bF n p + 1) +
    2 * Prm.J n + 64

/-! ### The layout -/

/-- The number of matrix words of level `i + 1`. -/
abbrev nWL (i : ℕ) : ℕ := 2 * (dL n i * dL n i)

/-- The number of input words of level `i + 1`: the label `ρ`, the offset, the label word, the
matrix words and the bits of the phase exponents. -/
abbrev nB (i : ℕ) : ℕ := 3 + nWL n i + sL n i * eK n p

/-- The first input word of level `i + 1`. -/
def iB : ℕ → ℕ
  | 0 => KMc n p + 3
  | i + 1 => iB i + nB n p i

/-- The number of input words. -/
abbrev nC : ℕ := iB n p (Prm.J n)

/-- The matrix words and the bits of level `i + 1`. -/
abbrev pW (i : ℕ) : ℕ := iB n p i + 3
abbrev pB (i : ℕ) : ℕ := iB n p i + 3 + nWL n i

/-- The number of entries of the block of level `i + 1`. -/
abbrev nE (i : ℕ) : ℕ := Prm.K₁ n p + 3 + (cP n p 0 i).nCol

/-- The first entry of the block of level `i + 1`. -/
def oc : ℕ → ℕ
  | 0 => nC n p
  | i + 1 => oc i + nE n p i

/-- The register number, the column-word block and the selection word of level `i + 1`. -/
abbrev pq (i : ℕ) : ℕ := oc n p i + Prm.K₁ n p + 1
abbrev oCo (i : ℕ) : ℕ := oc n p i + Prm.K₁ n p + 2
abbrev pSel (i : ℕ) : ℕ := oCo n p i + (cP n p 0 i).nCol

/-- The output word. -/
abbrev outC : ℕ := oc n p (Prm.J n)

/-! ### The entries -/

/-- The words before the block: the bits of the label word (from the top), its little-endian value,
the register number `2^{e_S + 1} (t + 2^{q + K₂ + K₁} N)`. -/
def preC (i u : ℕ) : WExp :=
  if u < Prm.K₁ n p then XC.bitE (var (iB n p i + 2)) (Prm.K₁ n p - 1 - u)
  else if u = Prm.K₁ n p then sumF (Prm.K₁ n p) fun b => mul (cst (2 ^ b)) (var (oc n p i + b))
  else mul (cst (2 ^ (eScC n p + 1)))
    (add (var (iB n p i + 1))
      (mul (cst (2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p))) (var (oc n p i + Prm.K₁ n p))))

/-- The kinds of the first and the second column word. -/
def kd1 (W : ℕ) : WExp :=
  add (eqE W (var (KMc n p + 2)) (cst 0)) (eqE W (var (KMc n p + 2)) (cst 4))
def kd2 (W : ℕ) : WExp :=
  add (eqE W (var (KMc n p + 2)) (cst 1)) (eqE W (var (KMc n p + 2)) (cst 5))

/-- The selection word of level `i + 1`. -/
def selE (W i : ℕ) : WExp :=
  mul (eqE W (var (KMc n p + 1)) (cst ((i + 1 : ℕ) : ℤ)))
    (add (mul (kd1 n p W) (var ((cP n p W i).oT (oCo n p i))))
      (mul (kd2 n p W) (var ((cP n p W i).oT (oCo n p i) + 1))))

/-- **The block of level `i + 1`.** -/
def blkW (W i : ℕ) : List WExp :=
  List.ofFn (fun u : Fin (Prm.K₁ n p + 2) => preC n p i u) ++
    ((cP n p W i).Col (pq n p i) (iB n p i) (KMc n p + 2) (pW n p i) (pB n p i) (oCo n p i) ++
      [selE n p W i])

/-- The blocks of the levels below `i`. -/
def blksW (W : ℕ) : ℕ → List WExp
  | 0 => []
  | i + 1 => blksW W i ++ blkW n p W i

/-- The output: the validity bit times the sum of the selection words. -/
def finE : WExp := mul (var (KMc n p)) (sumF (Prm.J n) fun i => var (pSel n p i))

/-- **The program of the column stage.** -/
def progW (W : ℕ) : List WExp := blksW n p W (Prm.J n) ++ [finE n p]

/-- The program as an extended let-program. -/
def progC : List XE := (progW n p (WC n p)).map XE.e

/-! ### Lengths and positions -/

theorem nCol_eq (W i : ℕ) : (cP n p W i).nCol = (cP n p 0 i).nCol := rfl

theorem oT_eq (W i o : ℕ) : (cP n p W i).oT o = (cP n p 0 i).oT o := rfl

theorem oT_add (W i o : ℕ) : (cP n p W i).oT o + 2 = o + (cP n p 0 i).nCol := by
  rw [← nCol_eq n p W i]
  simp only [ClC.CPar.oT, ClC.CPar.oG2, ClC.CPar.oG1, ClC.CPar.oR, ClC.CPar.nCol]; omega

theorem blkW_length (W i : ℕ) : (blkW n p W i).length = nE n p i := by
  simp only [blkW, List.length_append, List.length_ofFn, ClC.CPar.Col_length,
    List.length_singleton, nCol_eq n p W i]
  unfold nE; omega

theorem blksW_length (W : ℕ) : ∀ i, nC n p + (blksW n p W i).length = oc n p i
  | 0 => by simp [blksW, oc]
  | i + 1 => by
    simp only [blksW, List.length_append, blkW_length, oc]
    have := blksW_length W i
    omega

theorem progW_length (W : ℕ) : nC n p + (progW n p W).length = outC n p + 1 := by
  simp only [progW, List.length_append, List.length_singleton]
  have := blksW_length n p W (Prm.J n)
  unfold outC; omega

theorem progC_length : nC n p + (progC n p).length = outC n p + 1 := by
  rw [progC, List.length_map, progW_length]

theorem iB_mono : ∀ {i j : ℕ}, i ≤ j → iB n p i ≤ iB n p j
  | i, 0, h => by obtain rfl : i = 0 := by omega
                  exact le_rfl
  | i, j + 1, h => by
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := iB_mono (i := i) (j := j) (by omega)
      simp only [iB]; omega
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

theorem iB_le {i : ℕ} (hi : i < Prm.J n) : iB n p i + nB n p i ≤ nC n p := by
  have := iB_mono n p (i := i + 1) (j := Prm.J n) (by omega)
  simpa only [iB] using this

theorem iB_ge (i : ℕ) : KMc n p + 3 ≤ iB n p i := by
  have := iB_mono n p (i := 0) (j := i) (Nat.zero_le _)
  simpa only [iB] using this

theorem oc_mono : ∀ {i j : ℕ}, i ≤ j → oc n p i ≤ oc n p j
  | i, 0, h => by obtain rfl : i = 0 := by omega
                  exact le_rfl
  | i, j + 1, h => by
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := oc_mono (i := i) (j := j) (by omega)
      simp only [oc]; omega
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

theorem oc_ge (i : ℕ) : nC n p ≤ oc n p i := by
  have := oc_mono n p (i := 0) (j := i) (Nat.zero_le _)
  simpa only [oc] using this

theorem pSel_lt {i : ℕ} (hi : i < Prm.J n) : pSel n p i < outC n p := by
  have := oc_mono n p (i := i + 1) (j := Prm.J n) (by omega)
  simp only [oc] at this
  unfold pSel oCo outC nE at *; omega

/-! ### Well-formedness -/

theorem preC_vars (i : ℕ) (hi : i < Prm.J n) {u : ℕ} (hu : u < Prm.K₁ n p + 2) :
    (preC n p i u).VarsLt (oc n p i + u) := by
  have h1 := iB_le n p hi
  have h2 := oc_ge n p i
  unfold preC
  split_ifs with ha hb
  · exact XC.bitE_varsLt (show (var (iB n p i + 2)).VarsLt (oc n p i + u) by
      show _ < _; unfold nB at h1; omega) _
  · subst hb
    exact sumF_varsLt _ _ fun b hb => ⟨trivial, show oc n p i + b < oc n p i + Prm.K₁ n p by omega⟩
  · refine ⟨trivial, ⟨show _ < _ by unfold nB at h1; omega, trivial, show _ < _ by omega⟩⟩

theorem kd_vars (W t : ℕ) (ht : KMc n p + 2 < t) :
    (kd1 n p W).VarsLt t ∧ (kd2 n p W).VarsLt t := by
  have hv : (var (KMc n p + 2)).VarsLt t := ht
  refine ⟨⟨eqE_varsLt hv trivial, eqE_varsLt hv trivial⟩, ⟨eqE_varsLt hv trivial, eqE_varsLt hv trivial⟩⟩

theorem selE_vars (W i : ℕ) : (selE n p W i).VarsLt (pSel n p i) := by
  have hge := oc_ge n p i
  have hKM : KMc n p + 3 ≤ nC n p := iB_ge n p _
  have hT := oT_add n p W i (oCo n p i)
  obtain ⟨k1, k2⟩ := kd_vars n p W (pSel n p i) (by unfold pSel oCo; omega)
  refine ⟨eqE_varsLt (show (var (KMc n p + 1)).VarsLt (pSel n p i) by
      show _ < _; unfold pSel oCo; omega) trivial, ⟨k1, show _ < _ by unfold pSel; omega⟩,
    ⟨k2, show _ < _ by unfold pSel; omega⟩⟩

theorem blkW_ok (W : ℕ) {i : ℕ} (hi : i < Prm.J n) : LetsOK (blkW n p W i) (oc n p i) := by
  have h1 := iB_le n p hi
  have h2 := oc_ge n p i
  have hKM : KMc n p + 3 ≤ iB n p i := iB_ge n p i
  have hbF : 1 ≤ Prm.bF n p := by unfold Prm.bF; omega
  unfold blkW
  refine LetsOK_append (letsOK_ofFn fun u => preC_vars n p i hi u.2) (LetsOK_append ?_ ?_)
  · rw [List.length_ofFn]
    refine FPar.letsOK_eq ((cP n p W i).Col_ok (by unfold pq oCo; omega) (by unfold oCo; omega)
      (by unfold oCo; omega) (fun p' hp c hc q hq => ?_) (fun j hj b hb => ?_) ?_ hbF) (by
        unfold oCo; omega)
    · show iB n p i + 3 + (2 * (p' * dL n i + c) + q) < oCo n p i
      have hp' : p' < dL n i := hp
      have hc' : c < dL n i := hc
      have : 2 * (p' * dL n i + c) + q < 2 * (dL n i * dL n i) := by
        have : p' * dL n i + c < dL n i * dL n i := by nlinarith
        omega
      unfold nB nWL at h1; unfold oCo; omega
    · show iB n p i + 3 + nWL n i + (j * eK n p + b) < oCo n p i
      have hj' : j < sL n i := hj
      have hb' : b < eK n p := hb
      have : j * eK n p + b < sL n i * eK n p := by nlinarith
      unfold nB at h1; unfold oCo; omega
    · show Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p ≤ oCo n p i
      unfold KMc Prm.KW at hKM; unfold oCo; omega
  · rw [List.length_ofFn, ClC.CPar.Col_length]
    intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    simp only [List.getElem_singleton]
    have := selE_vars n p W i
    rw [nCol_eq n p W i]
    unfold pSel oCo at this
    convert this using 1

theorem blksW_ok (W : ℕ) : ∀ i ≤ Prm.J n, LetsOK (blksW n p W i) (nC n p)
  | 0, _ => fun j hj => absurd hj (by simp [blksW])
  | i + 1, hi => by
    simp only [blksW]
    refine LetsOK_append (blksW_ok W i (by omega)) ?_
    rw [blksW_length]
    exact blkW_ok n p W (by omega)

theorem finE_vars : (finE n p).VarsLt (outC n p) := by
  have hKM : KMc n p + 3 ≤ nC n p := iB_ge n p _
  have hge := oc_ge n p (Prm.J n)
  refine ⟨show _ < _ by unfold outC; omega, sumF_varsLt _ _ fun i hi => ?_⟩
  exact pSel_lt n p hi

theorem progW_ok (W : ℕ) : LetsOK (progW n p W) (nC n p) := by
  unfold progW
  refine LetsOK_append (blksW_ok n p W _ le_rfl) ?_
  rw [blksW_length]
  intro j hj
  simp only [List.length_singleton] at hj
  obtain rfl : j = 0 := by omega
  simpa using finE_vars n p

theorem progC_ok : XLetsOK (progC n p) (nC n p) := by
  intro j hj
  have hj' : j < (progW n p (WC n p)).length := by rwa [progC, List.length_map] at hj
  simp only [progC, List.getElem_map]
  exact progW_ok n p _ j hj'

end Params

end AddrC

end Refined

end LinearQuerySynthesis
