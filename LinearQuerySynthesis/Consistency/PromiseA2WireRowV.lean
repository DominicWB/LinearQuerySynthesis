import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.WireRowV
import LinearQuerySynthesis.Consistency.PromiseA2WireProg

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/WireRowV.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.WireRowV` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireR

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

section Source

variable (n p r : ℕ)

variable (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
  (a : Fin (OW.width n p r) → ZMod 2)

variable {n p r Uin}

theorem GR_valid_w (hA : AddrP.AdmW n p Uin) :
    GR n p r Uin a (KMr n p r) = if OW.depthW a ≤ Prm.J n then 1 else 0 := by
  have := nIn_ge n p r
  rw [GR_inp a (by omega), srcR, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  exact WireP.G_valid_w a hA

theorem GR_depth_w (hA : AddrP.AdmW n p Uin) :
    GR n p r Uin a (KMr n p r + 1) = (OW.depthW a : ℤ) := by
  have := nIn_ge n p r
  rw [GR_inp a (by omega), srcR, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_depth_w a hA

theorem GR_kind_w (hA : AddrP.AdmW n p Uin) :
    GR n p r Uin a (KMr n p r + 2) = ((OW.kindW a : ℕ) : ℤ) := by
  have := nIn_ge n p r
  rw [GR_inp a (by omega), srcR, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_kind_w a hA

theorem GR_off_w (hA : AddrP.AdmW n p Uin) :
    GR n p r Uin a (KMr n p r + 3) = ((OW.offW a : ℕ) : ℤ) := by
  have := nIn_ge n p r
  rw [GR_inp a (by omega), srcR, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_off_w a hA

/-- **The grid words of the history** in the values of the first stage. -/
theorem G_grid_w (hA : AddrP.AdmW n p Uin) {i t : ℕ} (hi : i < Prm.J n) (ht : t < nZ n p) :
    WireP.G n p r Uin a (WireP.oA n p r + (i * nZ n p + t)) =
      PhaseC.gridWord (OW.zAt a (i + 1)) t := by
  have hz := WireP.nZ_pos n p
  have hJ : i * nZ n p + t < Prm.J n * nZ n p := by
    have : (i + 1) * nZ n p ≤ Prm.J n * nZ n p := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this; omega
  have hq : i * nZ n p + t < AddrP.nCh n p := by
    show _ < ChainC.inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n)
    unfold ChainC.inCh
    have : nZ n p = 1 + Prm.L n p * fieldDeg n := rfl
    rw [← this]; omega
  rw [WireP.G_adP_w a hA hq, ChainC.chIn, ite_eq_left (show i * nZ n p + t < Prm.J n *
    (1 + Prm.L n p * fieldDeg n) from hJ), ChainC.zIn]
  have e1 : (i * nZ n p + t) / (1 + Prm.L n p * fieldDeg n) = i := by
    show (i * nZ n p + t) / nZ n p = i
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hz, Nat.div_eq_of_lt ht, zero_add]
  have e2 : (i * nZ n p + t) % (1 + Prm.L n p * fieldDeg n) = t := by
    show (i * nZ n p + t) % nZ n p = t
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [e1, e2]

/-- **The grid words of level `i + 1`.** -/
theorem GR_grid_w (hA : AddrP.AdmW n p Uin) {i t : ℕ} (hi : i < Prm.J n) (ht : t < nZ n p) :
    GR n p r Uin a (gB n p r i + t) = PhaseC.gridWord (OW.zAt a (i + 1)) t := by
  have := gB_le n p r hi
  rw [GR_inp a (by omega), srcR_grid n p r i, G_grid_w a hA hi ht]

end Source

end WireR

end Refined

end LinearQuerySynthesis
