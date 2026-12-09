import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.WireColV
import LinearQuerySynthesis.Consistency.PromiseA2WireProg

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/WireColV.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.WireColV` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace WireC

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

section Source

variable (n p r : ℕ)

variable (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
  (a : Fin (OW.width n p r) → ZMod 2)

variable {n p r Uin}

theorem GC_valid_w (hA : AddrP.AdmW n p Uin) :
    GC n p r Uin a (KMc n p r) = if OW.depthW a ≤ Prm.J n then 1 else 0 := by
  have := nC_ge (n := n) (p := p) (r := r)
  rw [GC_inp a (by omega), srcC, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  exact WireP.G_valid_w a hA

theorem GC_depth_w (hA : AddrP.AdmW n p Uin) :
    GC n p r Uin a (KMc n p r + 1) = (OW.depthW a : ℤ) := by
  have := nC_ge (n := n) (p := p) (r := r)
  rw [GC_inp a (by omega), srcC, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_depth_w a hA

theorem GC_kind_w (hA : AddrP.AdmW n p Uin) :
    GC n p r Uin a (KMc n p r + 2) = ((OW.kindW a : ℕ) : ℤ) := by
  have := nC_ge (n := n) (p := p) (r := r)
  rw [GC_inp a (by omega), srcC, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_kind_w a hA

theorem GC_off_w (hA : AddrP.AdmW n p Uin) :
    GC n p r Uin a (KMc n p r + 3) = ((OW.offW a : ℕ) : ℤ) := by
  have := nC_ge (n := n) (p := p) (r := r)
  rw [GC_inp a (by omega), srcC, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_off_w a hA

theorem GC_X_w (hA : AddrP.AdmW n p Uin) :
    GC n p r Uin a (KMc n p r + 4) = (OW.fieldV a (OW.pX n p r) (Prm.K₁ n p) : ℤ) := by
  have := nC_ge (n := n) (p := p) (r := r)
  rw [GC_inp a (by omega), srcC, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_X_w a hA

end Source

section Frame

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The values of the stage block of level `i + 1`** in the first stage: the values `stV` of the
stage program on the permuted matrix and the grid point of the level. -/
theorem G_stage_w (hA : AddrP.AdmW n p Uin) {i v : ℕ} (hi : i < Prm.J n)
    (hv : v < StageC.nIn0 (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) +
      PhaseC.nPh (AddrC.sL n i) (AddrC.eK n p)) :
    WireP.G n p r Uin a (sB n p r i + v) =
      LevelC.lvVal (AddrC.kL n i) (AddrC.sL n i) (Prm.L n p) (fieldDeg n) (Prm.Dτ n p + 5 * (i + 1))
        (PrmB.eS n p (i + 1)) (PrmB.Wh n p) (PrmB.Kf n (AddrC.sL n i)) (VL n p r Uin a i)
        (OW.zAt a (i + 1)) (LevelC.oB (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) + v) := by
  have h2 := AddrP.bL_frame (L := Prm.L n p) (m := fieldDeg n) (d₀ := Prm.d₀ n) (W := PrmB.Wh n p)
    (Dτ := Prm.Dτ n p) (s := Prm.s n) (Kf := PrmB.Kf n) (eS := PrmB.eS n p) (Prm.J n) (i + 1)
    (by omega)
  have h3 := AddrP.chP_succ_length (L := Prm.L n p) (m := fieldDeg n) (d₀ := Prm.d₀ n)
    (W := PrmB.Wh n p) (Dτ := Prm.Dτ n p) (s := Prm.s n) (Kf := PrmB.Kf n) (eS := PrmB.eS n p) i
  have hPL : (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
      (PrmB.Kf n) (PrmB.eS n p) i).length =
      (LevelC.selPL (AddrC.kL n i) (AddrC.sL n i) (PrmB.eS n p (i + 1)) (PrmB.Wh n p)).length +
        (StageC.nIn0 (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) +
        (LevelC.stPL (AddrC.kL n i) (AddrC.sL n i) (Prm.L n p) (fieldDeg n)
          (Prm.Dτ n p + 5 * (i + 1)) (PrmB.eS n p (i + 1)) (PrmB.Wh n p)
          (PrmB.Kf n (AddrC.sL n i))).length) := by
    show (LevelC.lvP (AddrC.kL n i) (AddrC.sL n i) (Prm.L n p) (fieldDeg n)
      (Prm.Dτ n p + 5 * (i + 1)) (PrmB.eS n p (i + 1)) (PrmB.Wh n p)
      (PrmB.Kf n (AddrC.sL n i))).length = _
    simp [LevelC.lvP, LevelC.lvProg]
  have hsel := SelC.selProg_length (k := AddrC.kL n i) (s := AddrC.sL n i)
    (e := PrmB.eS n p (i + 1)) (bs := onePassSelBits (AddrC.kL n i + AddrC.sL n i))
    (b := onePassMeshBits (AddrC.kL n i + AddrC.sL n i) (AddrC.sL n i)) (W := PrmB.Wh n p)
    (B := SelC.selB (AddrC.kL n i) (AddrC.sL n i))
  have hst := StageC.stProg_length (k := AddrC.kL n i) (s := AddrC.sL n i)
    (nZ := AddrC.nZL n p) (K := AddrC.eK n p)
    (q := phaseBits (AddrC.sL n i) (AddrC.eK n p) (Prm.Dτ n p + 5 * (i + 1)))
    (a := PhaseC.codeCoef (L := Prm.L n p) (PrmB.Kf n (AddrC.sL n i)))
    (wr := PhaseC.rootRe (phaseBits (AddrC.sL n i) (AddrC.eK n p) (Prm.Dτ n p + 5 * (i + 1)))
      (AddrC.eK n p))
    (wi := PhaseC.rootIm (phaseBits (AddrC.sL n i) (AddrC.eK n p) (Prm.Dτ n p + 5 * (i + 1)))
      (AddrC.eK n p))
    (e := PrmB.eS n p (i + 1)) (f := cholBits (AddrC.kL n i) (AddrC.sL n i) (Prm.Dτ n p + 5 * (i + 1)))
    (b := stepBits (AddrC.kL n i) (AddrC.sL n i) (Prm.Dτ n p + 5 * (i + 1))) (w := PrmB.Wh n p)
  have hstL : (LevelC.stPL (AddrC.kL n i) (AddrC.sL n i) (Prm.L n p) (fieldDeg n)
      (Prm.Dτ n p + 5 * (i + 1)) (PrmB.eS n p (i + 1)) (PrmB.Wh n p)
      (PrmB.Kf n (AddrC.sL n i))).length =
      PhaseC.nPh (AddrC.sL n i) (AddrC.eK n p) + ChildC.nI (AddrC.kL n i) (AddrC.sL n i) +
        (ChildC.childProg (AddrC.kL n i) (AddrC.sL n i) (PrmB.eS n p (i + 1))
          (phaseBits (AddrC.sL n i) (AddrC.eK n p) (Prm.Dτ n p + 5 * (i + 1)))
          (cholBits (AddrC.kL n i) (AddrC.sL n i) (Prm.Dτ n p + 5 * (i + 1)))
          (stepBits (AddrC.kL n i) (AddrC.sL n i) (Prm.Dτ n p + 5 * (i + 1)))
          (PrmB.Wh n p)).length := hst
  have hselL : (LevelC.selPL (AddrC.kL n i) (AddrC.sL n i) (PrmB.eS n p (i + 1))
      (PrmB.Wh n p)).length =
      SelC.oO (AddrC.kL n i) (AddrC.sL n i) +
        2 * ((AddrC.kL n i + AddrC.sL n i) * (AddrC.kL n i + AddrC.sL n i)) -
        StageC.nW (AddrC.kL n i) (AddrC.sL n i) := hsel
  have hnW : StageC.nW (AddrC.kL n i) (AddrC.sL n i) =
      2 * ((AddrC.kL n i + AddrC.sL n i) * (AddrC.kL n i + AddrC.sL n i)) := rfl
  have hin : inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1) =
      (i + 1) * AddrC.nZL n p + 2 * ((AddrC.kL n i + AddrC.sL n i) *
        (AddrC.kL n i + AddrC.sL n i)) := rfl
  have hoB : LevelC.oB (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) =
      AddrC.nZL n p + (SelC.oO (AddrC.kL n i) (AddrC.sL n i) +
        2 * ((AddrC.kL n i + AddrC.sL n i) * (AddrC.kL n i + AddrC.sL n i))) := rfl
  have hnIn : StageC.nIn0 (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) =
      StageC.nW (AddrC.kL n i) (AddrC.sL n i) + AddrC.nZL n p := rfl
  have hx : i * AddrC.nZL n p + (LevelC.oB (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) + v) <
      inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1) +
        (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
          (PrmB.eS n p) i).length := by
    have hlen : (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
        (PrmB.Kf n) (PrmB.eS n p) i).length =
        (SelC.oO (AddrC.kL n i) (AddrC.sL n i) +
          2 * ((AddrC.kL n i + AddrC.sL n i) * (AddrC.kL n i + AddrC.sL n i)) -
          StageC.nW (AddrC.kL n i) (AddrC.sL n i)) +
          (StageC.nIn0 (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) +
          (PhaseC.nPh (AddrC.sL n i) (AddrC.eK n p) + ChildC.nI (AddrC.kL n i) (AddrC.sL n i) +
            (ChildC.childProg (AddrC.kL n i) (AddrC.sL n i) (PrmB.eS n p (i + 1))
              (phaseBits (AddrC.sL n i) (AddrC.eK n p) (Prm.Dτ n p + 5 * (i + 1)))
              (cholBits (AddrC.kL n i) (AddrC.sL n i) (Prm.Dτ n p + 5 * (i + 1)))
              (stepBits (AddrC.kL n i) (AddrC.sL n i) (Prm.Dτ n p + 5 * (i + 1)))
              (PrmB.Wh n p)).length)) := by
      rw [hPL, hselL, hstL]
    have hq : (i + 1) * AddrC.nZL n p = i * AddrC.nZL n p + AddrC.nZL n p := Nat.succ_mul _ _
    rw [hnIn] at hv
    omega
  have e : sB n p r i + v = WireP.oA n p r + (AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n)
      (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
        (i * AddrC.nZL n p + (LevelC.oB (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) + v))) := by
    unfold sB; ring
  have hlt : AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
      (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
        (i * AddrC.nZL n p + (LevelC.oB (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) + v)) <
      AddrP.nCh n p + (AddrP.chainP n p).length := by
    have h4 : (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
        (PrmB.Kf n) (PrmB.eS n p) i).length ≤ (chP (Prm.L n p) (fieldDeg n) (Prm.d₀ n)
        (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (i + 1)).length := by
      rw [h3]; exact Nat.le_add_right _ _
    calc _ < AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
          (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
          (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1) +
            (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
              (PrmB.Kf n) (PrmB.eS n p) i).length) := Nat.add_lt_add_left hx _
      _ ≤ AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
          (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
          (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1) +
            (chP (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
              (PrmB.Kf n) (PrmB.eS n p) (i + 1)).length) := by
          have := Nat.add_le_add_left h4 (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1))
          exact Nat.add_le_add_left this _
      _ ≤ _ := h2
  rw [e, WireP.G_chain_w a hA _ hlt]
  show chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
    (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (AddrP.Mtop n p Uin) (OW.zAt a) _ = _
  rw [AddrS.chV_desc _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
  show seqV (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1) +
    (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
      (PrmB.eS n p) i).length) _ _ _ = _
  have hz : i * (1 + Prm.L n p * fieldDeg n) = i * AddrC.nZL n p := rfl
  rw [seqV, ite_eq_left hx, FAv, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- **The matrix words of the stage block of level `i + 1`**: the numerators of the permuted
matrix. -/
theorem G_mat_w (hA : AddrP.AdmW n p Uin) {i x y : ℕ} (hi : i < Prm.J n) (hx : x < AddrC.dL n i)
    (hy : y < AddrC.dL n i) :
    WireP.G n p r Uin a (sB n p r i + (x * AddrC.dL n i + y)) =
        StageC.vrOf (PrmB.eS n p (i + 1)) (WpL n p r Uin a i) x y ∧
      WireP.G n p r Uin a (sB n p r i + (AddrC.dL n i * AddrC.dL n i + (x * AddrC.dL n i + y))) =
        StageC.viOf (PrmB.eS n p (i + 1)) (WpL n p r Uin a i) x y := by
  unfold AddrC.dL at hx hy ⊢
  have h1 := CholC.lt_block hx hy
  have hnIn : StageC.nIn0 (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) =
      StageC.nW (AddrC.kL n i) (AddrC.sL n i) + AddrC.nZL n p := rfl
  have hnW : StageC.nW (AddrC.kL n i) (AddrC.sL n i) =
      2 * ((AddrC.kL n i + AddrC.sL n i) * (AddrC.kL n i + AddrC.sL n i)) := rfl
  have hv1 : x * (AddrC.kL n i + AddrC.sL n i) + y <
      StageC.nIn0 (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) +
        PhaseC.nPh (AddrC.sL n i) (AddrC.eK n p) := by
    rw [hnIn, hnW]; omega
  have hv2 : (AddrC.kL n i + AddrC.sL n i) * (AddrC.kL n i + AddrC.sL n i) +
      (x * (AddrC.kL n i + AddrC.sL n i) + y) <
      StageC.nIn0 (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) +
        PhaseC.nPh (AddrC.sL n i) (AddrC.eK n p) := by
    rw [hnIn, hnW]; omega
  constructor
  · rw [G_stage_w a hA hi hv1, AddrC.lvVal_oB, StageC.stV_lt_nW (by rw [hnW]; omega), ChildC.inpC,
      ite_eq_left h1, (CholC.div_mod_block hy).1, (CholC.div_mod_block hy).2]
  · rw [G_stage_w a hA hi hv2, AddrC.lvVal_oB, StageC.stV_lt_nW (by rw [hnW]; omega), ChildC.inpC,
      ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left, (CholC.div_mod_block hy).1, (CholC.div_mod_block hy).2]

/-- **The bits of the phase exponents of level `i + 1`** in the stage block. -/
theorem G_bit_w (hA : AddrP.AdmW n p Uin) {i j b : ℕ} (hi : i < Prm.J n) (hj : j < AddrC.sL n i)
    (hb : b < AddrC.eK n p) :
    WireP.G n p r Uin a (sB n p r i + (StageC.nW (AddrC.kL n i) (AddrC.sL n i) +
        PhaseC.bI (AddrC.nZL n p) (AddrC.sL n i) (AddrC.eK n p) j b)) =
      ((czL n p r a i j / 2 ^ b % 2 : ℕ) : ℤ) := by
  have hnIn : StageC.nIn0 (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) =
      StageC.nW (AddrC.kL n i) (AddrC.sL n i) + AddrC.nZL n p := rfl
  have h1 := CholC.lt_block hj hb
  have hbI : PhaseC.bI (AddrC.nZL n p) (AddrC.sL n i) (AddrC.eK n p) j b <
      AddrC.nZL n p + PhaseC.nPh (AddrC.sL n i) (AddrC.eK n p) := by
    unfold PhaseC.bI PhaseC.nPh; omega
  rw [G_stage_w a hA hi (by rw [hnIn]; omega), AddrC.lvVal_oB,
    Nat.add_comm (StageC.nW _ _), StageC.stV_ph hbI, PhaseC.phV_b hj hb, PhaseC.bV]
  have hc := StageC.cV_code (L := Prm.L n p) (PrmB.Kf n (AddrC.sL n i)) (OW.zAt a (i + 1)) ⟨j, hj⟩
  have h0 : 0 ≤ PhaseC.cV (AddrC.nZL n p) (AddrC.eK n p)
      (PhaseC.codeCoef (L := Prm.L n p) (PrmB.Kf n (AddrC.sL n i)))
      (PhaseC.gridWord (OW.zAt a (i + 1))) j :=
    Int.emod_nonneg _ (by positivity)
  have e : PhaseC.cV (AddrC.nZL n p) (AddrC.eK n p)
      (PhaseC.codeCoef (L := Prm.L n p) (PrmB.Kf n (AddrC.sL n i)))
      (PhaseC.gridWord (OW.zAt a (i + 1))) j = ((czL n p r a i j : ℕ) : ℤ) := by
    rw [← Int.toNat_of_nonneg h0]
    congr 1
    rw [czL, dite_eq_left hj]
    exact hc
  rw [e]
  push_cast
  rfl

end Frame

end WireC

end Refined

end LinearQuerySynthesis
