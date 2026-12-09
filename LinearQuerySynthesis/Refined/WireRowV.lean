/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireRowP

set_option linter.unusedSectionVars false

/-!
# The row stage on wire addresses: the inputs

* `WireR.srcR`: the variable of the wire first stage read by an input word of the row stage;
* `WireR.GR`: the values of the row stage at an address;
* the input words: the mask, the validity bit, the depth, kind and offset words, the bits of the
  label word, the degree field and the index field, and the grid words of the grid point of every
  level (`GR_grid`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WireR

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

section Source

variable (n p r : ℕ)

/-- **The variable of the first stage read by the input word `q`.** -/
def srcR (q : ℕ) : ℕ :=
  if q < KMr n p r then q
  else if q = KMr n p r then WireP.nIn n p r + 4
  else if q = KMr n p r + 1 then WireP.nIn n p r
  else if q = KMr n p r + 2 then WireP.nIn n p r + 1
  else if q = KMr n p r + 3 then WireP.nIn n p r + 3
  else if q < pMb n p r then OW.pLb n p r + (q - pLb n p r)
  else if q < pAb n p r then OW.pM n p r + (q - pMb n p r)
  else if q < KMr n p r + 4 + 3 * Prm.K₁ n p then OW.pA n p r + (q - pAb n p r)
  else WireP.oA n p r + (q - (KMr n p r + 4 + 3 * Prm.K₁ n p))

theorem srcR_grid (i : ℕ) {t : ℕ} :
    srcR n p r (gB n p r i + t) = WireP.oA n p r + (i * nZ n p + t) := by
  have e : gB n p r i = KMr n p r + 4 + 3 * Prm.K₁ n p + i * nZ n p := rfl
  unfold srcR
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by unfold pMb; omega), ite_eq_right (by unfold pAb; omega),
    ite_eq_right (by omega)]
  congr 1; omega

variable (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
  (a : Fin (OW.width n p r) → ZMod 2)

/-- The input words of the stage. -/
noncomputable def xR (q : ℕ) : ℤ :=
  if q < nIn n p r then WireP.G n p r Uin a (srcR n p r q) else 0

/-- **The values of the row stage.** -/
noncomputable def GR : ℕ → ℤ := xletsEval (progR n p r) (xR n p r Uin a) (nIn n p r)

variable {n p r Uin}

theorem GR_fix : XIsFix (progR n p r) (GR n p r Uin a) (nIn n p r) :=
  fix_xletsEval _ _ _ (progR_ok n p r)

theorem GR_inp {q : ℕ} (hq : q < nIn n p r) :
    GR n p r Uin a q = WireP.G n p r Uin a (srcR n p r q) := by
  rw [GR, xletsEval_lt _ _ _ hq, xR, ite_eq_left hq]

theorem GR_mask {b : ℕ} (hb : b < KMr n p r) :
    GR n p r Uin a b = ((OW.bitAt a b).val : ℤ) := by
  have := nIn_ge n p r
  rw [GR_inp a (by omega), srcR, ite_eq_left hb]
  exact WireP.G_bit a (by unfold WireP.nIn OW.width; unfold KMr at hb; omega)

theorem GR_valid (hA : AddrP.Adm n p Uin) :
    GR n p r Uin a (KMr n p r) = if OW.depthW a ≤ Prm.J n then 1 else 0 := by
  have := nIn_ge n p r
  rw [GR_inp a (by omega), srcR, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  exact WireP.G_valid a hA

theorem GR_depth (hA : AddrP.Adm n p Uin) :
    GR n p r Uin a (KMr n p r + 1) = (OW.depthW a : ℤ) := by
  have := nIn_ge n p r
  rw [GR_inp a (by omega), srcR, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_depth a hA

theorem GR_kind (hA : AddrP.Adm n p Uin) :
    GR n p r Uin a (KMr n p r + 2) = ((OW.kindW a : ℕ) : ℤ) := by
  have := nIn_ge n p r
  rw [GR_inp a (by omega), srcR, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_kind a hA

theorem GR_off (hA : AddrP.Adm n p Uin) :
    GR n p r Uin a (KMr n p r + 3) = ((OW.offW a : ℕ) : ℤ) := by
  have := nIn_ge n p r
  rw [GR_inp a (by omega), srcR, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_off a hA

theorem lab_fit : OW.pA n p r + Prm.K₁ n p ≤ WireP.nIn n p r ∧
    OW.pM n p r + Prm.K₁ n p ≤ WireP.nIn n p r ∧ OW.pLb n p r + Prm.K₁ n p ≤ WireP.nIn n p r := by
  simp only [WireP.nIn, OW.width, OW.pLb, OW.pO, OW.pA, OW.pM, OW.pX, OW.pC, OW.pJ, OW.locW]
  omega

theorem GR_lab {b : ℕ} (hb : b < Prm.K₁ n p) :
    GR n p r Uin a (pLb n p r + b) = ((OW.labW a ⟨b, hb⟩).val : ℤ) := by
  have := nIn_ge n p r
  have hf := (lab_fit (n := n) (p := p) (r := r)).2.2
  rw [GR_inp a (by unfold pLb; omega), srcR, ite_eq_right (by unfold pLb; omega),
    ite_eq_right (by unfold pLb; omega), ite_eq_right (by unfold pLb; omega),
    ite_eq_right (by unfold pLb; omega), ite_eq_right (by unfold pLb; omega),
    ite_eq_left (by unfold pLb pMb; omega), show pLb n p r + b - pLb n p r = b by omega]
  rw [WireP.G_bit a (by omega)]
  rfl

theorem GR_mbit {b : ℕ} (hb : b < Prm.K₁ n p) :
    GR n p r Uin a (pMb n p r + b) = ((OW.bitAt a (OW.pM n p r + b)).val : ℤ) := by
  have := nIn_ge n p r
  have hf := (lab_fit (n := n) (p := p) (r := r)).2.1
  rw [GR_inp a (by unfold pMb; omega), srcR, ite_eq_right (by unfold pMb; omega),
    ite_eq_right (by unfold pMb; omega), ite_eq_right (by unfold pMb; omega),
    ite_eq_right (by unfold pMb; omega), ite_eq_right (by unfold pMb; omega),
    ite_eq_right (by unfold pMb; omega), ite_eq_left (by unfold pMb pAb; omega),
    show pMb n p r + b - pMb n p r = b by omega]
  exact WireP.G_bit a (by omega)

theorem GR_abit {b : ℕ} (hb : b < Prm.K₁ n p) :
    GR n p r Uin a (pAb n p r + b) = ((OW.bitAt a (OW.pA n p r + b)).val : ℤ) := by
  have := nIn_ge n p r
  have hf := (lab_fit (n := n) (p := p) (r := r)).1
  rw [GR_inp a (by unfold pAb; omega), srcR, ite_eq_right (by unfold pAb; omega),
    ite_eq_right (by unfold pAb; omega), ite_eq_right (by unfold pAb; omega),
    ite_eq_right (by unfold pAb; omega), ite_eq_right (by unfold pAb; omega),
    ite_eq_right (by unfold pAb pMb; omega), ite_eq_right (by unfold pAb; omega),
    ite_eq_left (by unfold pAb; omega), show pAb n p r + b - pAb n p r = b by omega]
  exact WireP.G_bit a (by omega)

/-- **The grid words of the history** in the values of the first stage. -/
theorem G_grid (hA : AddrP.Adm n p Uin) {i t : ℕ} (hi : i < Prm.J n) (ht : t < nZ n p) :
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
  rw [WireP.G_adP a hA hq, ChainC.chIn, ite_eq_left (show i * nZ n p + t < Prm.J n *
    (1 + Prm.L n p * fieldDeg n) from hJ), ChainC.zIn]
  have e1 : (i * nZ n p + t) / (1 + Prm.L n p * fieldDeg n) = i := by
    show (i * nZ n p + t) / nZ n p = i
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hz, Nat.div_eq_of_lt ht, zero_add]
  have e2 : (i * nZ n p + t) % (1 + Prm.L n p * fieldDeg n) = t := by
    show (i * nZ n p + t) % nZ n p = t
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [e1, e2]

/-- **The grid words of level `i + 1`.** -/
theorem GR_grid (hA : AddrP.Adm n p Uin) {i t : ℕ} (hi : i < Prm.J n) (ht : t < nZ n p) :
    GR n p r Uin a (gB n p r i + t) = PhaseC.gridWord (OW.zAt a (i + 1)) t := by
  have := gB_le n p r hi
  rw [GR_inp a (by omega), srcR_grid n p r i, G_grid a hA hi ht]

end Source

end WireR

end Refined

end LinearQuerySynthesis
