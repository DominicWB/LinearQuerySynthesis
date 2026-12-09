/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.RowStageR
import LinearQuerySynthesis.Refined.DecSize

set_option autoImplicit false

/-!
# The size of the program of the erasure stage

* `XC.xletsSize_map_e`: the size of a word program as an extended let-program;
* **`AddrR.progR_size`**: the program of the erasure stage has size at most the sum over the
  levels of the bound of a block (the words before the decoder, the decoder `letsSize_Lev`, the
  row-word block `RwC.RPar.letsSize_Row` and the selection), plus `J + 2`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace XC

open SLC

theorem xletsSize_map_e (l : List WExp) : xletsSize (l.map XE.e) = letsSize l := by
  simp only [xletsSize, letsSize, List.map_map]
  rfl

end XC

namespace AddrR

open SLC SLC.WExp XC FbC

variable (n p : ℕ)

theorem size_preR (i u : ℕ) : (preR n p i u).size ≤ 3 * Prm.K₁ n p + 11 := by
  unfold preR
  split_ifs with h1 h2
  · rw [DecC.size_bitE]; simp [WExp.size]
  · rw [DecC.size_sumF_const (c := 2) (fun _ => by simp [WExp.size])]; omega
  · simp [WExp.size]

/-- The size bound of the row-word block of level `i + 1`. -/
def rowB (i : ℕ) : ℕ :=
  (rP n p 0 i).nPre * (11 * Prm.L n p + 3 * (rP n p 0 i).X + sL n i + 30) +
    2 * ((Prm.qQ n p + 7) * (3 * Prm.qQ n p + 7) + 15 * (Prm.qQ n p + 2 * Prm.bF n p + 12) +
      (3 * Prm.bF n p + 8) * (3 * Prm.bF n p + 20) + 2) +
    2 * (7 * (Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p) + 7)

/-- The size bound of the decoder of level `i + 1`. -/
def decB (i : ℕ) : ℕ :=
  460 * ((sL n i + 1) * (Prm.L n p + 1) * (Prm.L n p + fieldDeg n + 1) ^ 7)

/-- The size bound of the block of level `i + 1`. -/
def blkB (i : ℕ) : ℕ :=
  (Prm.K₁ n p + 2) * (3 * Prm.K₁ n p + 11) + decB n p i + rowB n p i + 28

theorem letsSize_blkR (W i : ℕ) : letsSize (blkR n p W i) ≤ blkB n p i := by
  unfold blkR
  simp only [letsSize_append]
  have h1 : letsSize (List.ofFn fun u : Fin (Prm.K₁ n p + 2) => preR n p i u) ≤
      (Prm.K₁ n p + 2) * (3 * Prm.K₁ n p + 11) := letsSize_ofFn_le fun u => size_preR n p i u
  have h2 := (dP n p W i).letsSize_Lev (iB n p i + 4) (oDe n p i)
  have h3 := (rP n p W i).letsSize_Row (pq n p i) ((dP n p W i).pSd (oDe n p i))
    ((dP n p W i).oU (oDe n p i)) ((dP n p W i).pOk (oDe n p i)) (oRw n p i)
  have h4 : letsSize [selR n p W i] = 28 := by
    simp [letsSize, selR, kd2, kd3, DecC.size_eqE, WExp.size]
  have e2 : 460 * (((dP n p W i).s + 1) * ((dP n p W i).L + 1) *
      ((dP n p W i).L + (dP n p W i).m + 1) ^ 7) = decB n p i := rfl
  have e3 : (rP n p W i).nPre * (11 * (rP n p W i).L + 3 * (rP n p W i).X + (rP n p W i).s + 30) +
      2 * (((rP n p W i).qQ + 7) * (3 * (rP n p W i).qQ + 7) +
        15 * ((rP n p W i).qQ + 2 * (rP n p W i).bF + 12) +
        (3 * (rP n p W i).bF + 8) * (3 * (rP n p W i).bF + 20) + 2) +
      2 * (7 * ((rP n p W i).K₁ + (rP n p W i).K₂ + (rP n p W i).Kh + (rP n p W i).bF) + 7) =
      rowB n p i := rfl
  unfold blkB
  omega

theorem letsSize_blksR (W : ℕ) : ∀ j, letsSize (blksR n p W j) ≤ ∑ i ∈ Finset.range j, blkB n p i
  | 0 => by simp [blksR, letsSize]
  | j + 1 => by
    rw [blksR, letsSize_append, Finset.sum_range_succ]
    have := letsSize_blksR W j
    have := letsSize_blkR n p W j
    omega

/-- **The size of the program of the erasure stage.** -/
theorem progR_size :
    xletsSize (progR n p) ≤ ∑ i ∈ Finset.range (Prm.J n), blkB n p i + (Prm.J n + 2) := by
  rw [progR, xletsSize_map_e, progW, letsSize_append]
  have h1 := letsSize_blksR n p (WR n p) (Prm.J n)
  have h2 : letsSize [finR n p] = Prm.J n + 2 := by
    simp only [letsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, finR, WExp.size]
    rw [DecC.size_sumF_const (c := 0) (fun _ => rfl)]
    ring
  omega

end AddrR

end Refined

end LinearQuerySynthesis
