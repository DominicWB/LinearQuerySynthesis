/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WirePermR

set_option linter.unusedSectionVars false

/-!
# The permutation stage on wire addresses: the size of the program and the word length

With `N = 2^n`, `U = 16384 (n + p + 1)` and `V = U + r`:

* `progQ_size`: the program of the permutation stage has size at most `J · blkQB + J + 2`;
* **`SQW_le`**: the program has size at most `257 V² N²`;
* **`WqW_le`**: the word length of the stage (that of the first stage) is at most `V`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WireQ

open SLC SLC.WExp XC Exec Bin

section Size

variable (n p : ℕ)

/-- The size bound of a block. -/
def blkQB : ℕ := (2 * AddrP.Nm n + 5) * (3 * AddrP.Nm n + 7 * Prm.K₁ n p + 8) + 128

theorem size_vx (i : ℕ) : (vxE n p i).size ≤ 16 := by
  simp [vxE, geZ, WExp.size]

theorem size_selQ (i : ℕ) : (selE n p i).size ≤ 64 := by
  simp only [selE, kd6, kd7, DecC.size_eqE, WExp.size]
  omega

theorem xletsSize_blkQ {i : ℕ} (hi : i < Prm.J n) : xletsSize (blkQ n p i) ≤ blkQB n p := by
  unfold blkQ
  rw [xletsSize_append]
  have h1 : xletsSize (pblk n p i) ≤
      (2 * AddrP.Nm n + 5) * (3 * AddrP.Nm n + 7 * Prm.K₁ n p + 8) :=
    PermG.blk_size (Wq n p) (AddrP.Nm n) (nlq n i) (Prm.K₁ n p) (obq n p i) (pxq n p)
      (pPq n p i) (AddrP.nl_le n hi)
  have h2 : xletsSize [XE.e (vxE n p i), XE.e (selE n p i)] ≤ 128 := by
    have := size_vx n p i
    have := size_selQ n p i
    simp only [xletsSize, XE.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  unfold blkQB
  omega

theorem xletsSize_blksQ : ∀ j ≤ Prm.J n, xletsSize (blksQ n p j) ≤ j * blkQB n p
  | 0, _ => by simp [blksQ, xletsSize]
  | j + 1, hj => by
    rw [blksQ, xletsSize_append, Nat.succ_mul]
    have := xletsSize_blksQ j (by omega)
    have := xletsSize_blkQ n p (i := j) (by omega)
    omega

/-- **The size of the program of the permutation stage.** -/
theorem progQ_size : xletsSize (progQ n p) ≤ Prm.J n * blkQB n p + (Prm.J n + 2) := by
  unfold progQ
  rw [xletsSize_append]
  have h1 := xletsSize_blksQ n p (Prm.J n) le_rfl
  have h2 : xletsSize [XE.e (finE n p)] = Prm.J n + 2 := by
    simp only [xletsSize, XE.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, finE,
      WExp.size]
    rw [DecC.size_sumF_const (c := 0) (fun _ => rfl)]
    ring
  omega

end Size

/-! ### The envelopes -/

section Envelope

variable (n p r : ℕ)

theorem blkQB_le : blkQB n p ≤ 256 * (WireM.V n p r * (2 ^ n * 2 ^ n)) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hVb := WireM.V_big n p r
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hNm : AddrP.Nm n = 2 ^ n := rfl
  have h1 : 2 * AddrP.Nm n + 5 ≤ 7 * 2 ^ n := by omega
  have hV1 : WireM.V n p r ≤ WireM.V n p r * 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
  have hN1 : 2 ^ n ≤ WireM.V n p r * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 3 * AddrP.Nm n + 7 * Prm.K₁ n p + 8 ≤ 18 * (WireM.V n p r * 2 ^ n) := by omega
  have h3 := Nat.mul_le_mul h1 h2
  have e : 7 * 2 ^ n * (18 * (WireM.V n p r * 2 ^ n)) =
      126 * (WireM.V n p r * (2 ^ n * 2 ^ n)) := by ring
  have h4 : WireM.V n p r ≤ WireM.V n p r * (2 ^ n * 2 ^ n) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  unfold blkQB
  omega

/-- **The permutation program has size at most `257 V² N²`.** -/
theorem SQW_le : xletsSize (progQ n p) ≤
    257 * (WireM.V n p r * (WireM.V n p r * (2 ^ n * 2 ^ n))) := by
  have h0 := progQ_size n p
  have h1 := blkQB_le n p r
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hVb := WireM.V_big n p r
  have hT : 16384 ≤ WireM.V n p r * (2 ^ n * 2 ^ n) :=
    le_trans hVb (Nat.le_mul_of_pos_right _ (by positivity))
  have h2 : Prm.J n * blkQB n p ≤ WireM.V n p r * (256 * (WireM.V n p r * (2 ^ n * 2 ^ n))) :=
    Nat.mul_le_mul (by omega) h1
  have h3 : WireM.V n p r * 16384 ≤ WireM.V n p r * (WireM.V n p r * (2 ^ n * 2 ^ n)) :=
    Nat.mul_le_mul_left _ hT
  have e1 : WireM.V n p r * (256 * (WireM.V n p r * (2 ^ n * 2 ^ n))) =
      256 * (WireM.V n p r * (WireM.V n p r * (2 ^ n * 2 ^ n))) := by ring
  omega

/-- **The word length of the permutation stage is at most `V`.** -/
theorem WqW_le : Wq n p ≤ WireM.V n p r := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  show PrmB.Wh n p ≤ _
  omega

end Envelope

end WireQ

end Refined

end LinearQuerySynthesis
