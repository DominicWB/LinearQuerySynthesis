/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireColR

set_option linter.unusedSectionVars false

/-!
# The column stage on wire addresses: the size of the program and the word length

With `N = 2^n`, `U = 16384 (n + p + 1)` and `V = U + r`:

* `progC_size`: the program of the column stage has size at most the sum of the block bounds;
* **`SCW_le`**: the program has size at most `8193 V³ N²`;
* **`WWW_le`**: the word length of the stage is at most `256 V²`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WireC

open SLC SLC.WExp XC Exec FbC Bin

section Size

variable (n p r : ℕ)

/-- The size bound of the column-word block of level `i + 1` (without the coefficient fields). -/
def colWB (i : ℕ) : ℕ :=
  14 * (cP n p r 0 i).nPre + 2 * (Prm.L n p * AddrC.sL n i) * (4 * AddrC.sL n i + 2) +
    2 * (Prm.L n p * AddrC.kL n i) * (4 * AddrC.sL n i + 2) + 13 * (3 * (cP n p r 0 i).D + 10) +
    2 * ((3 * Prm.bB n p + 8) * (3 * Prm.bB n p + 20)) + 2 * 10 +
    2 * ((Prm.qQ n p + 7) * (3 * Prm.qQ n p + 7) + 15 * (Prm.qQ n p + 2 * 1 + 12) +
      (3 * 1 + 8) * (3 * 1 + 20) + 2) +
    2 * (7 * (Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1) + 7)

/-- The size bound of the block of level `i + 1`. -/
def blkWB (i : ℕ) : ℕ :=
  colWB n p r i + 2 * (43 * Prm.qQ n p + 49 * Prm.bB n p + 7 * Prm.Kh n p + 28 * r + 232) +
    14 * (Prm.K₁ n p + TmW.KR (Prm.qQ n p) (Prm.bB n p)) + 78 + 70

theorem size_sel (W i : ℕ) : (selE n p r W i).size ≤ 64 := by
  simp only [selE, kd1, kd2, DecC.size_eqE, WExp.size]
  omega

theorem xletsSize_blkW (W i : ℕ) : xletsSize (blkW n p r W i) ≤ blkWB n p r i := by
  unfold blkW
  rw [xletsSize_append, xletsSize_append]
  have h1 := ClW.ColW_size (cP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
    (pB n p r i) (oCo n p r i)
  have h2 := (cP n p r W i).letsSize_Col' (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
    (pB n p r i) (oCo n p r i)
  have h3 : xletsSize [XE.e (vxE n p r W i), XE.e (rhoE n p r i)] = 6 := by
    simp [xletsSize, XE.size, vxE, rhoE, geZ, WExp.size]
  have h4 : xletsSize [XE.e (selE n p r W i)] ≤ 64 := by
    have := size_sel n p r W i
    simp only [xletsSize, XE.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have e2 : 14 * (cP n p r W i).nPre + 2 * ((cP n p r W i).L * (cP n p r W i).s) *
      (4 * (cP n p r W i).s + 2) +
      2 * ((cP n p r W i).L * (cP n p r W i).k) * (4 * (cP n p r W i).s + 2) +
      13 * (3 * (cP n p r W i).D + 10) +
      2 * ((3 * (cP n p r W i).bB + 8) * (3 * (cP n p r W i).bB + 20)) + 2 * 10 +
      2 * (((cP n p r W i).qQ + 7) * (3 * (cP n p r W i).qQ + 7) +
        15 * ((cP n p r W i).qQ + 2 * (cP n p r W i).bF + 12) +
        (3 * (cP n p r W i).bF + 8) * (3 * (cP n p r W i).bF + 20) + 2) +
      2 * (7 * ((cP n p r W i).K₁ + (cP n p r W i).K₂ + (cP n p r W i).Kh + (cP n p r W i).bF) +
        7) = colWB n p r i := rfl
  have e3 : (cP n p r W i).K₁ + ClW.KR (Prm.qQ n p) (Prm.bB n p) =
      Prm.K₁ n p + TmW.KR (Prm.qQ n p) (Prm.bB n p) := rfl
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

/-- **The size of the program of the column stage.** -/
theorem progC_size :
    xletsSize (progC n p r) ≤
      (3 * Prm.K₁ n p + 1) + 5 + ∑ i ∈ Finset.range (Prm.J n), blkWB n p r i + (Prm.J n + 2) := by
  unfold progC
  rw [xletsSize_append, xletsSize_append]
  have h0 : xletsSize [XE.e (preN n p r), XE.e (preQ n p r)] = (3 * Prm.K₁ n p + 1) + 5 := by
    have e : preN n p r = WireP.fldE (KMc n p r + 5) (Prm.K₁ n p) := rfl
    simp only [xletsSize, XE.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e,
      WireM.fldE_size, preQ, WExp.size]
    omega
  have h1 := xletsSize_blksW n p r (WW n p r) (Prm.J n)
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

theorem K2w_le : K2w n p r ≤ 4 * WireM.V n p r := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hU := GateX.U_big n p
  simp only [K2w, TmW.KR, CoefR.KF, CoefR.SW]
  omega

theorem colWB_le {i : ℕ} (hi : i < Prm.J n) :
    colWB n p r i ≤ 4096 * (WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n)) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hVb := WireM.V_big n p r
  have hU := GateX.U_big n p
  have hK2 := K2w_le n p r
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hks : AddrC.kL n i + AddrC.sL n i ≤ 2 ^ n := AddrR.kL_le n hi
  have hk : AddrC.kL n i ≤ 2 ^ n := by omega
  have hs : AddrC.sL n i ≤ 2 ^ n := by omega
  have hK : AddrC.eK n p ≤ WireM.V n p r := by show estar (Prm.L n p) ≤ _; omega
  have hL' : Prm.L n p ≤ WireM.V n p r := by omega
  have hbB' : Prm.bB n p ≤ WireM.V n p r := by omega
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
  have p3 : AddrC.sL n i * AddrC.eK n p ≤ 2 ^ n * WireM.V n p r := Nat.mul_le_mul hs hK
  have p4 : Prm.L n p * AddrC.sL n i ≤ WireM.V n p r * 2 ^ n := Nat.mul_le_mul hL' hs
  have p5 : Prm.L n p * AddrC.kL n i ≤ WireM.V n p r * 2 ^ n := Nat.mul_le_mul hL' hk
  have p6 : Prm.L n p * AddrC.sL n i * AddrC.sL n i ≤ WireM.V n p r * 2 ^ n * 2 ^ n :=
    Nat.mul_le_mul p4 hs
  have p7 : Prm.L n p * AddrC.kL n i * AddrC.sL n i ≤ WireM.V n p r * 2 ^ n * 2 ^ n :=
    Nat.mul_le_mul p5 hs
  have p8 : Prm.bB n p * Prm.bB n p ≤ WireM.V n p r * WireM.V n p r := Nat.mul_le_mul hbB' hbB'
  have p9 : Prm.qQ n p * Prm.qQ n p ≤ WireM.V n p r * WireM.V n p r := Nat.mul_le_mul hqQ' hqQ'
  unfold colWB
  simp only [ClC.CPar.nPre, ClC.CPar.oS, ClC.CPar.oE2, ClC.CPar.oE, ClC.CPar.oF, ClC.CPar.oP,
    ClC.CPar.oM, ClC.CPar.oG, ClC.CPar.oU, ClC.CPar.oX, ClC.CPar.oZ, ClC.CPar.oCs, ClC.CPar.oDs,
    ClC.CPar.nA, ClC.CPar.d, ClC.CPar.D, ClC.CPar.nZ, cP]
  linarith

theorem blkWB_le {i : ℕ} (hi : i < Prm.J n) :
    blkWB n p r i ≤ 8192 * (WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n)) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have h := colWB_le n p r hi
  have hVb := WireM.V_big n p r
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hT : WireM.V n p r * WireM.V n p r ≤ WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hVV : 16384 * WireM.V n p r ≤ WireM.V n p r * WireM.V n p r :=
    Nat.mul_le_mul_right _ hVb
  unfold blkWB
  simp only [TmW.KR]
  omega

/-- **The column program has size at most `8193 V³ N²`.** -/
theorem SCW_le : xletsSize (progC n p r) ≤
    8193 * (WireM.V n p r * (WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n))) := by
  have h0 := progC_size n p r
  have h1 : ∑ i ∈ Finset.range (Prm.J n), blkWB n p r i ≤
      ∑ _i ∈ Finset.range (Prm.J n), 8192 * (WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n)) :=
    Finset.sum_le_sum fun i hi => blkWB_le n p r (Finset.mem_range.mp hi)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hVb := WireM.V_big n p r
  have hT : 16384 ≤ WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n) :=
    le_trans hVb (le_trans (Nat.le_mul_self _) (Nat.le_mul_of_pos_right _ (by positivity)))
  have h2 : Prm.J n * (8192 * (WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n))) ≤
      WireM.V n p r * (8192 * (WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n))) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : WireM.V n p r * 16384 ≤
      WireM.V n p r * (WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n)) :=
    Nat.mul_le_mul_left _ hT
  have e1 : WireM.V n p r * (8192 * (WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n))) =
      8192 * (WireM.V n p r * (WireM.V n p r * WireM.V n p r * (2 ^ n * 2 ^ n))) := by ring
  omega

/-- **The word length of the column stage is at most `256 V²`.** -/
theorem WWW_le : WW n p r ≤ 256 * (WireM.V n p r * WireM.V n p r) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hjw := WireP.jW_le (n := n)
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hVb := WireM.V_big n p r
  have hVV : 16384 * WireM.V n p r ≤ WireM.V n p r * WireM.V n p r := Nat.mul_le_mul_right _ hVb
  have h3 : (Prm.prec n p + 3) * (Prm.bB n p + 1) ≤ (2 * WireM.V n p r) * (2 * WireM.V n p r) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e3 : 2 * WireM.V n p r * (2 * WireM.V n p r) = 4 * (WireM.V n p r * WireM.V n p r) := by
    ring
  unfold WW VW
  simp only [AW, eScW, K2w, TmW.KR, GtC.Ks, GtC.sF, GtC.pF, CfB.bP, CoefR.phPrec, CoefR.KF,
    CoefR.SW, Nat.reduceMul, Nat.reduceAdd]
  omega

end Envelope

end WireC

end Refined

end LinearQuerySynthesis
