/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireRowR
import LinearQuerySynthesis.Refined.WireColZ

set_option linter.unusedSectionVars false

/-!
# The row stage on wire addresses: the size of the program and the word length

With `N = 2^n`, `U = 16384 (n + p + 1)` and `V = U + r`:

* `progR_size`: the program of the row stage has size at most the sum of the block bounds (the
  target words, the decoder `AddrR.decB`, the row-word block with binary coefficient records and
  the selection);
* **`SRW_le`**: the program has size at most `8193 V⁹ N²`;
* **`WWr_le`**: the word length of the stage is at most `256 V²`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WireR

open SLC SLC.WExp XC Exec FbC Bin

section Size

variable (n p r : ℕ)

/-- The size bound of the row-word block with binary coefficient records of level `i + 1`. -/
def rowWB (i : ℕ) : ℕ :=
  (rP n p r 0 i).nPre * (11 * Prm.L n p + 3 * (rP n p r 0 i).X + AddrC.sL n i + 30) +
    2 * ((Prm.qQ n p + 7) * (3 * Prm.qQ n p + 7) + 15 * (Prm.qQ n p + 2 * 1 + 12) +
      (3 * 1 + 8) * (3 * 1 + 20) + 2) +
    2 * (7 * (Prm.K₁ n p + K2r n p r + Prm.Kh n p + 1) + 7) +
    2 * (43 * Prm.qQ n p + 49 * Prm.bB n p + 7 * Prm.Kh n p + 28 * r + 232) +
    14 * (Prm.K₁ n p + RwW.KR (Prm.qQ n p) (Prm.bB n p)) + 78

/-- The size bound of the block of level `i + 1`. -/
def blkWB (i : ℕ) : ℕ := 128 + AddrR.decB n p i + rowWB n p r i

theorem size_selR (W i : ℕ) : (selE n p r W i).size ≤ 64 := by
  simp only [selE, kd2, kd3, DecC.size_eqE, WExp.size]
  omega

theorem xletsSize_blkW (W i : ℕ) : xletsSize (blkW n p r W i) ≤ blkWB n p r i := by
  unfold blkW
  rw [xletsSize_append, xletsSize_append, xletsSize_append]
  have h0 : xletsSize [XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
      XE.e (qrE n p r i)] ≤ 64 := by
    simp [xletsSize, XE.size, vrE, mrE, arE, qrE, geZ, WExp.size]
  have h1 : xletsSize (((AddrR.dP n p W i).Lev (gB n p r i) (oDe n p r i)).map XE.e) ≤
      AddrR.decB n p i := by
    rw [XC.xletsSize_map_e]
    exact (AddrR.dP n p W i).letsSize_Lev (gB n p r i) (oDe n p r i)
  have h2 : xletsSize (rowB n p r W i) ≤
      letsSize ((rP n p r W i).Row (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
        ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i))
        (oRw n p r i)) +
      2 * (43 * Prm.qQ n p + 49 * Prm.bB n p + 7 * Prm.Kh n p + 28 * r + 232) +
      14 * ((rP n p r W i).K₁ + RwW.KR (Prm.qQ n p) (Prm.bB n p)) + 78 :=
    RwW.RowW_size (rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r)
      (WireT.wiR n p r) (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
      ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i)) (oRw n p r i)
  have h3 := (rP n p r W i).letsSize_Row (pq n p r i) ((AddrR.dP n p W i).pSd (oDe n p r i))
    ((AddrR.dP n p W i).oU (oDe n p r i)) ((AddrR.dP n p W i).pOk (oDe n p r i)) (oRw n p r i)
  have h4 : xletsSize [XE.e (selE n p r W i)] ≤ 64 := by
    have := size_selR n p r W i
    simp only [xletsSize, XE.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have e3 : (rP n p r W i).nPre * (11 * (rP n p r W i).L + 3 * (rP n p r W i).X +
        (rP n p r W i).s + 30) +
      2 * (((rP n p r W i).qQ + 7) * (3 * (rP n p r W i).qQ + 7) +
        15 * ((rP n p r W i).qQ + 2 * (rP n p r W i).bF + 12) +
        (3 * (rP n p r W i).bF + 8) * (3 * (rP n p r W i).bF + 20) + 2) +
      2 * (7 * ((rP n p r W i).K₁ + (rP n p r W i).K₂ + (rP n p r W i).Kh + (rP n p r W i).bF) +
        7) +
      2 * (43 * Prm.qQ n p + 49 * Prm.bB n p + 7 * Prm.Kh n p + 28 * r + 232) +
      14 * ((rP n p r W i).K₁ + RwW.KR (Prm.qQ n p) (Prm.bB n p)) + 78 = rowWB n p r i := rfl
  unfold blkWB
  omega

theorem xletsSize_blksW (W : ℕ) :
    ∀ j, xletsSize (blksW n p r W j) ≤ ∑ i ∈ Finset.range j, blkWB n p r i
  | 0 => by simp [blksW, xletsSize]
  | j + 1 => by
    rw [blksW, xletsSize_append, Finset.sum_range_succ]
    have := xletsSize_blksW W j
    have := xletsSize_blkW n p r W j
    omega

/-- **The size of the program of the row stage.** -/
theorem progR_size :
    xletsSize (progR n p r) ≤
      3 * (3 * Prm.K₁ n p + 1) + ∑ i ∈ Finset.range (Prm.J n), blkWB n p r i + (Prm.J n + 2) := by
  unfold progR
  rw [xletsSize_append, xletsSize_append]
  have h0 : xletsSize [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)] =
      3 * (3 * Prm.K₁ n p + 1) := by
    have e1 : preN n p r = WireP.fldE (pLb n p r) (Prm.K₁ n p) := rfl
    have e2 : preM n p r = WireP.fldE (pMb n p r) (Prm.K₁ n p) := rfl
    have e3 : preA n p r = WireP.fldE (pAb n p r) (Prm.K₁ n p) := rfl
    simp only [xletsSize, XE.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1,
      e2, e3, WireM.fldE_size]
    omega
  have h1 := xletsSize_blksW n p r (WWr n p r) (Prm.J n)
  have h2 : xletsSize [XE.e (finE n p r)] = Prm.J n + 2 := by
    simp only [xletsSize, XE.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, finE,
      WExp.size]
    rw [DecC.size_sumF_const (c := 0) (fun _ => rfl)]
    ring
  omega

end Size

/-! ### The envelopes -/

section Envelope

variable (n p r : ℕ)

theorem rowWB_le {i : ℕ} (hi : i < Prm.J n) :
    rowWB n p r i ≤ 4096 * (WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n)) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hVb := WireM.V_big n p r
  have hU := GateX.U_big n p
  have hK2 := WireC.K2w_le n p r
  have hK2r : K2r n p r = WireC.K2w n p r := rfl
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hks : AddrC.kL n i + AddrC.sL n i ≤ 2 ^ n := AddrR.kL_le n hi
  have hk : AddrC.kL n i ≤ 2 ^ n := by omega
  have hs : AddrC.sL n i ≤ 2 ^ n := by omega
  have hL' : Prm.L n p ≤ WireM.V n p r := by omega
  have hqQ' : Prm.qQ n p ≤ WireM.V n p r := by omega
  have hNN : 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.le_mul_self _
  have huu : WireM.V n p r ≤ WireM.V n p r * WireM.V n p r := Nat.le_mul_self _
  have hTUU : WireM.V n p r * WireM.V n p r ≤
      WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hTNN : 2 ^ n * 2 ^ n ≤ WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hTUNN : WireM.V n p r * (2 ^ n * 2 ^ n) ≤ WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n) :=
    Nat.mul_le_mul_right _ huu
  have hTUN : WireM.V n p r * 2 ^ n ≤ WireM.V n p r * (2 ^ n * 2 ^ n) :=
    Nat.mul_le_mul_left _ hNN
  have p1 : AddrC.sL n i * AddrC.sL n i ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hs hs
  have p2 : AddrC.sL n i * AddrC.kL n i ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hs hk
  have p3 : AddrC.kL n i * AddrC.kL n i ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hk hk
  have p4 : Prm.L n p * AddrC.sL n i ≤ WireM.V n p r * 2 ^ n := Nat.mul_le_mul hL' hs
  have p5 : Prm.L n p * AddrC.kL n i ≤ WireM.V n p r * 2 ^ n := Nat.mul_le_mul hL' hk
  have p6 : Prm.L n p * Prm.L n p ≤ WireM.V n p r * WireM.V n p r := Nat.mul_le_mul hL' hL'
  have p9 : Prm.qQ n p * Prm.qQ n p ≤ WireM.V n p r * WireM.V n p r := Nat.mul_le_mul hqQ' hqQ'
  unfold rowWB
  simp only [RwC.RPar.nPre, RwC.RPar.oD, RwC.RPar.oC, RwC.RPar.oB, RwC.RPar.nA, RwC.RPar.X, rP,
    RwW.KR]
  linarith

theorem blkWB_le {i : ℕ} (hi : i < Prm.J n) :
    blkWB n p r i ≤ 8192 * (WireM.V n p r ^ 8 * (2 ^ n * 2 ^ n)) := by
  have h1 := rowWB_le n p r hi
  have h2 := GateX.decB_le n p hi
  have hUV : GateX.U n p ≤ WireM.V n p r := by unfold WireM.V; omega
  have h3 : GateX.U n p ^ 8 * (2 ^ n * 2 ^ n) ≤ WireM.V n p r ^ 8 * (2 ^ n * 2 ^ n) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hUV 8)
  have hVb := WireM.V_big n p r
  have h4 : WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n) ≤
      WireM.V n p r ^ 8 * (2 ^ n * 2 ^ n) := by
    apply Nat.mul_le_mul_right
    rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h5 : WireM.V n p r * WireM.V n p r ≤ WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have h6 : 16384 ≤ WireM.V n p r * WireM.V n p r := le_trans hVb (Nat.le_mul_self _)
  unfold blkWB
  omega

/-- **The row program has size at most `8193 V⁹ N²`.** -/
theorem SRW_le : xletsSize (progR n p r) ≤
    8193 * (WireM.V n p r * (WireM.V n p r ^ 8 * (2 ^ n * 2 ^ n))) := by
  have h0 := progR_size n p r
  have h1 : ∑ i ∈ Finset.range (Prm.J n), blkWB n p r i ≤
      ∑ _i ∈ Finset.range (Prm.J n), 8192 * (WireM.V n p r ^ 8 * (2 ^ n * 2 ^ n)) :=
    Finset.sum_le_sum fun i hi => blkWB_le n p r (Finset.mem_range.mp hi)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hVb := WireM.V_big n p r
  have hT : 16384 ≤ WireM.V n p r ^ 8 * (2 ^ n * 2 ^ n) :=
    le_trans hVb (le_trans (Nat.le_self_pow (by norm_num) _)
      (Nat.le_mul_of_pos_right _ (by positivity)))
  have h2 : Prm.J n * (8192 * (WireM.V n p r ^ 8 * (2 ^ n * 2 ^ n))) ≤
      WireM.V n p r * (8192 * (WireM.V n p r ^ 8 * (2 ^ n * 2 ^ n))) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : WireM.V n p r * 16384 ≤ WireM.V n p r * (WireM.V n p r ^ 8 * (2 ^ n * 2 ^ n)) :=
    Nat.mul_le_mul_left _ hT
  have e1 : WireM.V n p r * (8192 * (WireM.V n p r ^ 8 * (2 ^ n * 2 ^ n))) =
      8192 * (WireM.V n p r * (WireM.V n p r ^ 8 * (2 ^ n * 2 ^ n))) := by ring
  omega

/-- **The word length of the row stage is at most `256 V²`.** -/
theorem WWr_le : WWr n p r ≤ 256 * (WireM.V n p r * WireM.V n p r) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hjw := WireP.jW_le (n := n)
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hVb := WireM.V_big n p r
  have hK2 := WireC.K2w_le n p r
  have hK2r : K2r n p r = WireC.K2w n p r := rfl
  have hVV : 16384 * WireM.V n p r ≤ WireM.V n p r * WireM.V n p r := Nat.mul_le_mul_right _ hVb
  have ht : tDw n p r ≤ 20 * WireM.V n p r + 6 := by unfold tDw Aqw; omega
  have h1 : tDw n p r * (11 * Prm.L n p + 26) ≤
      (20 * WireM.V n p r + 6) * (11 * WireM.V n p r + 26) :=
    Nat.mul_le_mul ht (by omega)
  have e1 : (20 * WireM.V n p r + 6) * (11 * WireM.V n p r + 26) =
      220 * (WireM.V n p r * WireM.V n p r) + 586 * WireM.V n p r + 156 := by ring
  unfold WWr
  simp only [GtC.Ks, GtC.sF, GtC.pF, CfB.bP, CoefR.phPrec]
  omega

end Envelope

end WireR

end Refined

end LinearQuerySynthesis
