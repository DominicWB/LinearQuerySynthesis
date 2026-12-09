/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ColStageR
import LinearQuerySynthesis.Refined.RowSize

set_option autoImplicit false

/-!
# The size of the program of the column stage

* `ClC.CPar.letsSize_Col'`: a sharper bound on the column-word block than `letsSize_Col`: the
  words before the angle blocks have size at most `14` except the path rows and the outputs (at
  most `4 s + 2` each, `2 L (s + k)` of them) and the thirteen selections (at most `3 D + 10`), so
  the block has size `O(n_pre + L s (s + k) + D)`, quadratic in the dimension;
* **`AddrC.progC_size`**: the program of the column stage has size at most the sum over the
  levels of the bound of a block, plus `J + 2`.
-/

namespace LinearQuerySynthesis

namespace ClC

open SLC SLC.WExp Exec FbC

/-- A sum of the indicator of an interval. -/
theorem sum_ind_le (n a b c : ℕ) :
    ∑ u ∈ Finset.range n, (if a ≤ u ∧ u < b then c else 0) ≤ (b - a) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  apply Nat.mul_le_mul_right
  calc (Finset.filter (fun u => a ≤ u ∧ u < b) (Finset.range n)).card ≤ (Finset.Ico a b).card :=
        Finset.card_le_card fun u hu => by
          simp only [Finset.mem_filter, Finset.mem_range] at hu
          simp only [Finset.mem_Ico]; omega
    _ = b - a := Nat.card_Ico a b

theorem letsSize_ofFn_eq {n : ℕ} (f : Fin n → WExp) :
    letsSize (List.ofFn f) = ∑ u ∈ Finset.range n, (if h : u < n then (f ⟨u, h⟩).size else 0) := by
  rw [letsSize, List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [u.2]

namespace CPar

variable (C : CPar)

theorem size_preE_ind (pq pρ pκ pW pB o u : ℕ) :
    (C.preE pq pρ pκ pW pB o u).size ≤ 14 + (if C.oU ≤ u ∧ u < C.oG then 4 * C.s + 2 else 0) +
      (if C.oG ≤ u ∧ u < C.oM then 4 * C.s + 2 else 0) +
      (if C.oS ≤ u ∧ u < C.oS + 13 then 3 * C.D + 10 else 0) +
      (if C.oS + 13 ≤ u then 3 * C.D + 10 else 0) := by
  unfold preE
  have h1 := C.size_aE pq pρ pκ o u
  have h2 : (C.dsE pW o (u - C.oDs)).size ≤ 6 := by unfold dsE; exact size_mixE _ _ _ _
  have h3 : (C.csE pW o (u - C.oCs)).size ≤ 6 := by unfold csE; exact size_mixE _ _ _ _
  have h4 := C.size_zE pB o (u - C.oZ)
  have h5 : (C.xE o (u - C.oX)).size ≤ 3 := by unfold xE; exact size_cmulE _ _ _ _ _
  have h6 := C.size_uE o (u - C.oU)
  have h7 := C.size_gE o (u - C.oG)
  have h8 := C.size_mE o (u - C.oM)
  have h9 : (C.pE o (u - C.oP)).size ≤ 2 := by unfold pE; split_ifs <;> simp [size]
  have h10 : (C.fE o (u - C.oF)).size ≤ 2 := by unfold fE shE; split_ifs <;> simp [size]
  have h11 := C.size_eE o (u - C.oE)
  have h12 := C.size_e2E o (u - C.oE2)
  have h13 := C.size_sE o (u - C.oS)
  have l1 : C.nA ≤ C.oCs := by comega
  have l2 : C.oCs ≤ C.oZ := by comega
  have l3 : C.oZ ≤ C.oX := by comega
  have l4 : C.oX ≤ C.oU := by comega
  have l5 : C.oU ≤ C.oG := by comega
  have l6 : C.oG ≤ C.oM := by comega
  have l7 : C.oM ≤ C.oP := by comega
  have l8 : C.oP ≤ C.oF := by comega
  have l9 : C.oF ≤ C.oE := by comega
  have l10 : C.oE ≤ C.oE2 := by comega
  have l11 : C.oE2 ≤ C.oS := by comega
  by_cases c1 : u < C.nA
  · rw [ite_eq_left c1]; split_ifs <;> omega
  rw [ite_eq_right c1]
  by_cases c2 : u < C.oCs
  · rw [ite_eq_left c2]; split_ifs <;> omega
  rw [ite_eq_right c2]
  by_cases c3 : u < C.oZ
  · rw [ite_eq_left c3]; split_ifs <;> omega
  rw [ite_eq_right c3]
  by_cases c4 : u < C.oX
  · rw [ite_eq_left c4]; split_ifs <;> omega
  rw [ite_eq_right c4]
  by_cases c5 : u < C.oU
  · rw [ite_eq_left c5]; split_ifs <;> omega
  rw [ite_eq_right c5]
  by_cases c6 : u < C.oG
  · rw [ite_eq_left c6]; split_ifs <;> omega
  rw [ite_eq_right c6]
  by_cases c7 : u < C.oM
  · rw [ite_eq_left c7]; split_ifs <;> omega
  rw [ite_eq_right c7]
  by_cases c8 : u < C.oP
  · rw [ite_eq_left c8]; split_ifs <;> omega
  rw [ite_eq_right c8]
  by_cases c9 : u < C.oF
  · rw [ite_eq_left c9]; split_ifs <;> omega
  rw [ite_eq_right c9]
  by_cases c10 : u < C.oE
  · rw [ite_eq_left c10]; split_ifs <;> omega
  rw [ite_eq_right c10]
  by_cases c11 : u < C.oE2
  · rw [ite_eq_left c11]; split_ifs <;> omega
  rw [ite_eq_right c11]
  by_cases c12 : u < C.oS
  · rw [ite_eq_left c12]; split_ifs <;> omega
  rw [ite_eq_right c12]; split_ifs <;> omega

/-- **The size of the words before the angle blocks**, by groups. -/
theorem letsSize_pre' (pq pρ pκ pW pB o : ℕ) :
    letsSize (List.ofFn fun u : Fin C.nPre => C.preE pq pρ pκ pW pB o u) ≤
      14 * C.nPre + 2 * (C.L * C.s) * (4 * C.s + 2) + 2 * (C.L * C.k) * (4 * C.s + 2) +
        13 * (3 * C.D + 10) := by
  rw [letsSize_ofFn_eq]
  have hb : ∀ u ∈ Finset.range C.nPre,
      (if h : u < C.nPre then (C.preE pq pρ pκ pW pB o (⟨u, h⟩ : Fin C.nPre)).size else 0) ≤
      14 + (if C.oU ≤ u ∧ u < C.oG then 4 * C.s + 2 else 0) +
        (if C.oG ≤ u ∧ u < C.oM then 4 * C.s + 2 else 0) +
        (if C.oS ≤ u ∧ u < C.oS + 13 then 3 * C.D + 10 else 0) +
        (if C.oS + 13 ≤ u then 3 * C.D + 10 else 0) := fun u hu => by
    rw [dite_eq_left (Finset.mem_range.1 hu)]
    exact C.size_preE_ind pq pρ pκ pW pB o u
  refine (Finset.sum_le_sum hb).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have s1 := sum_ind_le C.nPre C.oU C.oG (4 * C.s + 2)
  have s2 := sum_ind_le C.nPre C.oG C.oM (4 * C.s + 2)
  have s3 := sum_ind_le C.nPre C.oS (C.oS + 13) (3 * C.D + 10)
  have s4 : ∑ u ∈ Finset.range C.nPre, (if C.oS + 13 ≤ u then 3 * C.D + 10 else 0) = 0 :=
    Finset.sum_eq_zero fun u hu => by
      have := Finset.mem_range.1 hu
      rw [ite_eq_right (by unfold nPre at this; omega)]
  have e1 : C.oG - C.oU = 2 * (C.L * C.s) := by comega
  have e2 : C.oM - C.oG = 2 * (C.L * C.k) := by comega
  rw [e1] at s1
  rw [e2] at s2
  rw [show C.oS + 13 - C.oS = 13 by omega] at s3
  omega

/-- **A sharper bound on the size of the column-word block.** -/
theorem letsSize_Col' (pq pρ pκ pW pB o : ℕ) :
    letsSize (C.Col pq pρ pκ pW pB o) ≤ 14 * C.nPre + 2 * (C.L * C.s) * (4 * C.s + 2) +
      2 * (C.L * C.k) * (4 * C.s + 2) + 13 * (3 * C.D + 10) +
      2 * ((3 * C.bB + 8) * (3 * C.bB + 20)) + 2 * 10 +
      2 * ((C.qQ + 7) * (3 * C.qQ + 7) + 15 * (C.qQ + 2 * C.bF + 12) +
        (3 * C.bF + 8) * (3 * C.bF + 20) + 2) + 2 * (7 * (C.K₁ + C.K₂ + C.Kh + C.bF) + 7) := by
  unfold Col
  rw [letsSize_append, letsSize_append, letsSize_append, letsSize_append, letsSize_append,
    letsSize_append]
  have h1 := C.letsSize_pre' pq pρ pκ pW pB o
  have h2 := AngC.letsSize_Ang C.W C.prec C.bB (C.sP o 4) (C.sP o 5) (C.oA1 o)
  have h3 := AngC.letsSize_Ang C.W C.prec C.bB (C.sP o 10) (C.sP o 11) (C.oA2 o)
  have h4 := letsSize_ofFn_le (f := fun u : Fin 2 => C.rE o u) fun u => C.size_rE o u
  have h5 := GtC.letsSize_Gate C.W C.qQ C.bF (C.sP o 3) (C.oG1 o)
  have h6 := GtC.letsSize_Gate C.W C.qQ C.bF (C.sP o 9) (C.oG2 o)
  have h7 := letsSize_ofFn_le (f := fun u : Fin 2 => C.tE o u) fun u => C.size_tE o u
  omega

end CPar

end ClC

namespace Refined

namespace AddrC

open SLC SLC.WExp XC FbC

variable (n p : ℕ)

theorem size_preC (i u : ℕ) : (preC n p i u).size ≤ 3 * Prm.K₁ n p + 5 := by
  unfold preC
  split_ifs with h1 h2
  · rw [DecC.size_bitE]; simp [WExp.size]
  · rw [DecC.size_sumF_const (c := 2) (fun _ => by simp [WExp.size])]; omega
  · simp [WExp.size]

/-- The size bound of the column-word block of level `i + 1`. -/
def colB (i : ℕ) : ℕ :=
  14 * (cP n p 0 i).nPre + 2 * (Prm.L n p * sL n i) * (4 * sL n i + 2) +
    2 * (Prm.L n p * kL n i) * (4 * sL n i + 2) + 13 * (3 * (cP n p 0 i).D + 10) +
    2 * ((3 * Prm.bB n p + 8) * (3 * Prm.bB n p + 20)) + 2 * 10 +
    2 * ((Prm.qQ n p + 7) * (3 * Prm.qQ n p + 7) + 15 * (Prm.qQ n p + 2 * Prm.bF n p + 12) +
      (3 * Prm.bF n p + 8) * (3 * Prm.bF n p + 20) + 2) +
    2 * (7 * (Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p) + 7)

/-- The size bound of the block of level `i + 1`. -/
def blkCB (i : ℕ) : ℕ := (Prm.K₁ n p + 2) * (3 * Prm.K₁ n p + 5) + colB n p i + 46

theorem letsSize_blkW (W i : ℕ) : letsSize (blkW n p W i) ≤ blkCB n p i := by
  unfold blkW
  simp only [letsSize_append]
  have h1 : letsSize (List.ofFn fun u : Fin (Prm.K₁ n p + 2) => preC n p i u) ≤
      (Prm.K₁ n p + 2) * (3 * Prm.K₁ n p + 5) := letsSize_ofFn_le fun u => size_preC n p i u
  have h2 := (cP n p W i).letsSize_Col' (pq n p i) (iB n p i) (KMc n p + 2) (pW n p i) (pB n p i)
    (oCo n p i)
  have h3 : letsSize [selE n p W i] = 46 := by
    simp [letsSize, selE, kd1, kd2, DecC.size_eqE, WExp.size]
  have e2 : 14 * (cP n p W i).nPre + 2 * ((cP n p W i).L * (cP n p W i).s) * (4 * (cP n p W i).s + 2) +
      2 * ((cP n p W i).L * (cP n p W i).k) * (4 * (cP n p W i).s + 2) +
      13 * (3 * (cP n p W i).D + 10) +
      2 * ((3 * (cP n p W i).bB + 8) * (3 * (cP n p W i).bB + 20)) + 2 * 10 +
      2 * (((cP n p W i).qQ + 7) * (3 * (cP n p W i).qQ + 7) +
        15 * ((cP n p W i).qQ + 2 * (cP n p W i).bF + 12) +
        (3 * (cP n p W i).bF + 8) * (3 * (cP n p W i).bF + 20) + 2) +
      2 * (7 * ((cP n p W i).K₁ + (cP n p W i).K₂ + (cP n p W i).Kh + (cP n p W i).bF) + 7) =
      colB n p i := rfl
  unfold blkCB
  omega

theorem letsSize_blksW (W : ℕ) : ∀ j, letsSize (blksW n p W j) ≤ ∑ i ∈ Finset.range j, blkCB n p i
  | 0 => by simp [blksW, letsSize]
  | j + 1 => by
    rw [blksW, letsSize_append, Finset.sum_range_succ]
    have := letsSize_blksW W j
    have := letsSize_blkW n p W j
    omega

/-- **The size of the program of the column stage.** -/
theorem progC_size :
    xletsSize (progC n p) ≤ ∑ i ∈ Finset.range (Prm.J n), blkCB n p i + (Prm.J n + 2) := by
  rw [progC, xletsSize_map_e, progW, letsSize_append]
  have h1 := letsSize_blksW n p (WC n p) (Prm.J n)
  have h2 : letsSize [finE n p] = Prm.J n + 2 := by
    simp only [letsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, finE, WExp.size]
    rw [DecC.size_sumF_const (c := 0) (fun _ => rfl)]
    ring
  omega

end AddrC

end Refined

end LinearQuerySynthesis
