/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.RowStageP

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The erasure stage of the raw-address circuit: the inputs

* `AddrR.srcR`: the variable of the first stage read by an input word of the erasure stage;
* `AddrR.GR`: the values of the erasure stage at an address;
* the input words: the mask, the validity bit, the level and kind digits, and for every level
  `i + 1 ≤ J` the offset (`GR_off`), the label word (`GR_lab`), the retained index (`GR_a`) and
  the degree (`GR_m`) of the encoder register, and the words of its grid point (`GR_grid`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrR

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

section Source

variable (n p : ℕ)

/-- **The variable of the first stage read by the input word `r` of level `i + 1`**: the digits of
the offset, the label word, the retained index and the degree of the encoder register, and the
digits of its grid point. -/
def srcL (i r : ℕ) : ℕ :=
  if r = 0 then AddrP.dg n p (AddrP.lbase n p (i + 1) + 2)
  else if r = 1 then AddrP.dg n p (AddrP.lbase n p (i + 1) + 5)
  else if r = 2 then AddrP.dg n p (AddrP.lbase n p (i + 1) + 12)
  else if r = 3 then AddrP.dg n p (AddrP.lbase n p (i + 1) + 13)
  else AddrP.dg n p (AddrP.lbase n p (i + 1) + AddrP.gq n p (r - 4))

/-- **The variable of the first stage read by the input word `q`.** -/
def srcR (q : ℕ) : ℕ :=
  if q < KMr n p then q
  else if q = KMr n p then AddrP.oV n p + AddrP.AN n p
  else if q = KMr n p + 1 then AddrP.dg n p (AddrP.fU n p + 2)
  else if q = KMr n p + 2 then AddrP.dg n p (AddrP.fU n p + 1)
  else srcL n p ((q - (KMr n p + 3)) / nB n p) ((q - (KMr n p + 3)) % nB n p)

theorem srcR_at {i r : ℕ} (hr : r < nB n p) : srcR n p (iB n p i + r) = srcL n p i r := by
  have hge := iB_ge n p i
  rw [srcR, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  have e : iB n p i + r - (KMr n p + 3) = r + nB n p * i := by unfold iB; rw [Nat.mul_comm]; omega
  rw [e, Nat.add_mul_div_left _ _ (by unfold nB; omega), Nat.div_eq_of_lt hr, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

variable (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- The input words of the stage. -/
noncomputable def xR (q : ℕ) : ℤ := if q < nIn n p then AddrP.G n p Uin a (srcR n p q) else 0

/-- **The values of the erasure stage.** -/
noncomputable def GR : ℕ → ℤ := xletsEval (progR n p) (xR n p Uin a) (nIn n p)

variable {n p Uin}

theorem GR_fix : XIsFix (progR n p) (GR n p Uin a) (nIn n p) :=
  fix_xletsEval _ _ _ (progR_ok n p)

theorem GR_inp {q : ℕ} (hq : q < nIn n p) : GR n p Uin a q = AddrP.G n p Uin a (srcR n p q) := by
  rw [GR, xletsEval_lt _ _ _ hq, xR, ite_eq_left hq]

theorem GR_mask {b : ℕ} (hb : b < KMr n p) :
    GR n p Uin a b = ((a ⟨b, by
      have e : KMr n p = AddrP.KM n p := rfl
      show b < AddrP.KM n p + AddrP.AN n p; omega⟩).val : ℤ) := by
  have e : KMr n p = AddrP.KM n p := rfl
  have := nIn_ge n p
  rw [GR_inp a (by omega), srcR, ite_eq_left hb]
  exact AddrP.G_mask a (by omega)

theorem GR_valid (hA : AddrP.Adm n p Uin) :
    GR n p Uin a (KMr n p) = if AddrP.τv n p a < (Prm.J n + 1) * 8 then 1 else 0 := by
  have := nIn_ge n p
  rw [GR_inp a (by omega), srcR, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  exact AddrP.valid_eq a hA

theorem GR_level (hA : AddrP.Adm n p Uin) : GR n p Uin a (KMr n p + 1) = AddrP.jdv n p a := by
  have := nIn_ge n p
  rw [GR_inp a (by omega), srcR, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
    AddrP.G_dg a hA (AddrP.radOK n p) (by rw [AddrP.FD_eq]; omega), AddrP.digits_tag]
  rfl

theorem GR_kind (hA : AddrP.Adm n p Uin) : GR n p Uin a (KMr n p + 2) = AddrP.kdv n p a := by
  have := nIn_ge n p
  rw [GR_inp a (by omega), srcR, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl,
    AddrP.G_dg a hA (AddrP.radOK n p) (by rw [AddrP.FD_eq]; omega), AddrP.digits_tag]
  rfl

theorem GR_lvl {i r : ℕ} (hi : i < Prm.J n) (hr : r < nB n p) :
    GR n p Uin a (iB n p i + r) = AddrP.G n p Uin a (srcL n p i r) := by
  have := iB_le n p hi
  rw [GR_inp a (by omega), srcR_at n p hr]

/-- The offset of the second scratch (the row offset) of the encoder register of level `i + 1`. -/
theorem GR_off (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GR n p Uin a (iB n p i) = (((AddrC.yE n p a i).2.2.1.2.1 : ℕ) : ℤ) := by
  have h := GR_lvl (Uin := Uin) a hi (r := 0) (by unfold nB; omega)
  rw [Nat.add_zero] at h
  rw [h, srcL, ite_eq_left rfl, AddrP.G_dg a hA (AddrP.radOK n p) (AddrC.dg_enc hi (by omega)),
    AddrP.digits_encAt _ hi (by omega), (Dig.encD_small _).1]

/-- The label word of the second scratch of the encoder register of level `i + 1`. -/
theorem GR_lab (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GR n p Uin a (iB n p i + 1) = (((Enum.equiv (AddrC.yE n p a i).2.2.1.1.1 : Fin _) : ℕ) : ℤ) := by
  rw [GR_lvl a hi (by unfold nB; omega), srcL, ite_eq_right (by omega), ite_eq_left rfl,
    AddrP.G_dg a hA (AddrP.radOK n p) (AddrC.dg_enc hi (by omega)),
    AddrP.digits_encAt _ hi (by omega), (Dig.encD_small _).2.1]

/-- The retained index of the encoder register of level `i + 1`. -/
theorem GR_a (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GR n p Uin a (iB n p i + 2) = (((AddrC.yE n p a i).2.1.1.2.2 : ℕ) : ℤ) := by
  rw [GR_lvl a hi (by unfold nB; omega), srcL, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl, AddrP.G_dg a hA (AddrP.radOK n p) (AddrC.dg_enc hi (by omega)),
    AddrP.digits_encAt _ hi (by omega), (Dig.encD_small _).2.2.2.2.1]

/-- The degree of the encoder register of level `i + 1`. -/
theorem GR_m (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GR n p Uin a (iB n p i + 3) = (((AddrC.yE n p a i).2.1.1.2.1 : ℕ) : ℤ) := by
  rw [GR_lvl a hi (by unfold nB; omega), srcL, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl,
    AddrP.G_dg a hA (AddrP.radOK n p) (AddrC.dg_enc hi (by omega)),
    AddrP.digits_encAt _ hi (by omega), (Dig.encD_small _).2.2.2.2.2]

/-- **The grid words** of the encoder register of level `i + 1`. -/
theorem GR_grid (hA : AddrP.Adm n p Uin) {i r : ℕ} (hi : i < Prm.J n) (hr : r < nZ n p) :
    GR n p Uin a (iB n p i + 4 + r) = PhaseC.gridWord (AddrC.yE n p a i).2.1.1.1 r := by
  rw [show iB n p i + 4 + r = iB n p i + (4 + r) by omega, GR_lvl a hi (by unfold nB; omega), srcL,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), show 4 + r - 4 = r by omega,
    AddrP.G_dg a hA (AddrP.radOK n p) (AddrC.dg_enc hi (AddrP.gq_lt n p r)),
    AddrP.digits_grid _ hi hr, AddrP.zOf_eq]

end Source

end AddrR

end Refined

end LinearQuerySynthesis
