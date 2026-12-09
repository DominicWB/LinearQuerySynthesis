/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrMainR
import LinearQuerySynthesis.Refined.RowSize

set_option autoImplicit false

/-!
# The size of the program of the first stage

* `AddrP.cRTop_le`: the number of register values is at most `2^w`, so the address number has at
  most `⌈log₂(8(J+1)+1)⌉ + n + w` bits (`AN_le`);
* **`AddrP.prog_size`**: the program of the first stage has size at most
  `15 A_N F_D + 3 (A_N + 1) + n_ch + 415552 N³ + 38 N (2 + L m + e_*) + J B_sz (3N + 7K₁ + 8) + 13 J + 74`:
  the mixed-radix decoding, the validity test, the inputs of the chain, the chain of levels
  (`PrmB.history_sum_le`), the permutation blocks and the selection.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace XC

theorem xletsSize_ofFn_le {n c : ℕ} {g : Fin n → XE} (h : ∀ q, (g q).size ≤ c) :
    xletsSize (List.ofFn g) ≤ n * c := by
  rw [xletsSize_ofFn]
  calc ∑ q, (g q).size ≤ ∑ _q : Fin n, c := Finset.sum_le_sum fun q _ => h q
    _ = n * c := by simp

end XC

namespace AddrP

open SLC SLC.WExp XC Exec Bin ChainC

variable (n p : ℕ)

theorem cRTop_le : PrmB.cRTop n p ≤ 2 ^ PrmB.w n p := by
  obtain ⟨R, RW, iR, jR, iW, jW, idxEq, rw₀, c, wd, encR, h0, -⟩ := refined_chain_top n p
  have := Fintype.card_congr encR
  rw [Fintype.card_fin] at this
  omega

/-- The bits of the address number. -/
theorem AN_le : AN n p ≤ Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n + PrmB.w n p := by
  have e1 := addrW_le (J := Prm.J n) (m := n) (cRTop_le n p)
  rw [Nat.mul_comm (Prm.J n + 1) 8] at e1
  exact e1

theorem FD_eq' : FD n p = 12 + Prm.J n * (Prm.L n p * fieldDeg n + 16) := by
  rw [FD_eq, fU_eq]; ring

theorem valP_size : xletsSize (valP n p) ≤ (AN n p + 1) * 3 :=
  xletsSize_ofFn_le fun k => by
    unfold valEnt
    split_ifs <;> simp [XE.size, WExp.size, orV_size]

theorem adP_size (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) : xletsSize (adP n p M) ≤ nCh n p * 1 :=
  xletsSize_ofFn_le fun q => by
    unfold adEnt
    split_ifs <;> simp [XE.size, WExp.size]

theorem size_pbEnt {i r : ℕ} (hi : i < Prm.J n) :
    (pbEnt n p i r).size ≤ 3 * 2 ^ n + 7 * Prm.K₁ n p + 8 := by
  have hnl := nl_le n hi
  have hN : Nm n = 2 ^ n := rfl
  unfold pbEnt
  simp only []
  by_cases c1 : r < Nm n
  · rw [ite_eq_left c1]; split_ifs <;> simp [XE.size, eqE, WExp.size]
  rw [ite_eq_right c1]
  by_cases c2 : r < 2 * Nm n
  · rw [ite_eq_left c2]; split_ifs <;> simp [XE.size, eqE, WExp.size]
  rw [ite_eq_right c2]
  by_cases c3 : r = 2 * Nm n
  · rw [ite_eq_left c3]; simp only [XE.size]
    rw [DecC.size_sumF_const (c := 0) (fun _ => rfl)]; omega
  rw [ite_eq_right c3]
  by_cases c4 : r = 2 * Nm n + 1
  · rw [ite_eq_left c4]; simp only [XE.size, WExp.size]
    rw [DecC.size_sumF_const (c := 2) (fun _ => rfl)]; omega
  rw [ite_eq_right c4]
  by_cases c5 : r = 2 * Nm n + 2
  · rw [ite_eq_left c5]; simp only [XE.size, WExp.size]
    rw [DecC.size_sumF_const (c := 1) (fun _ => rfl)]; omega
  rw [ite_eq_right c5]
  have hb : ∀ (x : WExp) (b : ℕ), (mul (bitE x b) (var b)).size = 2 * x.size + 6 := fun x b => by
    simp only [bitE, WExp.size]; ring
  split_ifs
  · simp only [XE.size]
    rw [DecC.size_sumF_const (c := 6) (fun b => by rw [hb]; rfl)]; omega
  · simp only [XE.size]
    rw [DecC.size_sumF_const (c := 6) (fun b => by rw [hb]; rfl)]; omega

theorem permP_size : xletsSize (permP n p) ≤
    (Prm.J n * Bsz n) * (3 * 2 ^ n + 7 * Prm.K₁ n p + 8) :=
  xletsSize_ofFn_le fun q => by
    have hi : (q : ℕ) / Bsz n < Prm.J n :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq q.2 (Nat.mul_comm _ _))
    exact size_pbEnt n p hi

theorem finP_size : xletsSize (finP n p) ≤ 13 * Prm.J n + 74 := by
  rw [finP, xletsSize_ofFn]
  rw [Fin.sum_univ_castSucc]
  have h1 : ∑ q : Fin (Prm.J n + 9), (finEnt n p (Fin.castSucc q : ℕ)).size ≤ (Prm.J n + 9) * 8 := by
    calc ∑ q : Fin (Prm.J n + 9), (finEnt n p (Fin.castSucc q : ℕ)).size
        ≤ ∑ _q : Fin (Prm.J n + 9), 8 := Finset.sum_le_sum fun q _ => by
          have hq := q.2
          unfold finEnt
          simp only [Fin.val_castSucc]
          split_ifs <;> simp [XE.size, eqE, WExp.size]
      _ = (Prm.J n + 9) * 8 := by simp
  have h2 : (finEnt n p (Fin.last (Prm.J n + 9) : ℕ)).size = 5 * Prm.J n + 2 := by
    unfold finEnt
    simp only [Fin.val_last]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [XE.size, WExp.size]
    rw [DecC.size_sumF_const (c := 4) (fun _ => rfl)]
    ring
  omega

/-- **The size of the program of the first stage.** -/
theorem prog_size (M : Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) :
    xletsSize (prog n p M) ≤ 15 * AN n p * FD n p + (AN n p + 1) * 3 + nCh n p * 1 +
      (415552 * (2 ^ n) ^ 3 + 38 * 2 ^ n * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1)) +
      (Prm.J n * Bsz n) * (3 * 2 ^ n + 7 * Prm.K₁ n p + 8) + (13 * Prm.J n + 74) := by
  unfold prog
  simp only [xletsSize_append, xletsSize_map_shift]
  have h1 := DivC.mixP_size (PrmB.Wh n p) (AN n p) (nIn n p) (Dig.radF (rads n p))
    (fun k => KM n p + k) (FD n p)
  have h2 := valP_size n p
  have h3 := adP_size n p M
  have h4 : xletsSize (chainP n p) ≤
      415552 * (2 ^ n) ^ 3 + 38 * 2 ^ n * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1) :=
    (ChainC.chain_size (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
      (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n)).trans (PrmB.history_sum_le n p)
  have h5 := permP_size n p
  have h6 := finP_size n p
  unfold decP
  omega

end AddrP

end Refined

end LinearQuerySynthesis
