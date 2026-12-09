import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.WireRowS
import LinearQuerySynthesis.Consistency.PromiseA2WireRowV

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/WireRowS.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.WireRowS` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireR

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC Decoder

section ParamFacts

variable (n p r : ℕ)

end ParamFacts

section Blocks

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem GR_q_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GR n p r Uin a (pq n p r i) = (qRv a i : ℤ) := by
  rw [(GR_blkParts (Uin := Uin) a hi).2.2.2.1, qrE]
  simp only [WExp.eval]
  rw [GR_mR (Uin := Uin) a hi, GR_aR (Uin := Uin) a hi, GR_off_w a hA, GR_N a, qRv]
  push_cast; ring

end Blocks

section Dec

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The inputs of the decoder of level `i + 1`**: the grid point `z_{i+1}` of the history. -/
theorem dec_LIn_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (AddrR.dP n p (WWr n p r) i).LIn n (gB n p r i) (oDe n p r i) (GR n p r Uin a)
      (OW.zAt a (i + 1)) where
  lok := { fok := ⟨rfl, fun _ _ _ => rfl⟩, hbn := fun _ _ _ => rfl, hca := fun _ _ _ => rfl,
           hcm := fun _ _ _ _ => rfl }
  fix := (GR_blkParts (Uin := Uin) a hi).2.2.2.2.1
  hz0 := by
    have := GR_grid_w a hA hi (t := 0) (WireP.nZ_pos n p)
    rw [Nat.add_zero] at this
    rw [this, AddrR.gridWord_zero (n := n) (p := p)]
    rfl
  hz := fun u h => by
    have hm := one_le_fieldDeg n
    have hlt : 1 + ((u : ℕ) * fieldDeg n + h) < nZ n p := by
      have : ((u : ℕ) + 1) * fieldDeg n ≤ Prm.L n p * fieldDeg n := Nat.mul_le_mul_right _ u.2
      rw [Nat.succ_mul] at this; unfold nZ WireP.nZ; have := h.2; omega
    have := GR_grid_w a hA hi hlt
    rw [show gB n p r i + (1 + ((u : ℕ) * fieldDeg n + h)) =
      gB n p r i + 1 + ((u : ℕ) * (AddrR.dP n p (WWr n p r) i).m + h) by
        show _ = gB n p r i + 1 + ((u : ℕ) * fieldDeg n + h); omega] at this
    exact this.trans (AddrR.gridWord_succ (n := n) (p := p) (OW.zAt a (i + 1)) u h)
  heu := fun _ => rfl
  hes := rfl
  hEu := fun u hu => eu_le_estar (by omega) (by show u + 1 ≤ Prm.L n p; exact hu)
  hW := by
    have h := Rl_lt (n := n) (p := p) (r := r) hi
    have h1 : (AddrR.dP n p (WWr n p r) i).XL * (AddrR.dP n p (WWr n p r) i).XL ≤
        DecC.DPar.LIn.Rl (AddrR.dP n p (WWr n p r) i) := by
      unfold DecC.DPar.LIn.Rl; nlinarith
    exact_mod_cast lt_of_le_of_lt h1 h

end Dec

section Row

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The inputs of the row-word block of level `i + 1`**: the register number and the decoder
outputs. -/
theorem row_RIn_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (rP n p r (WWr n p r) i).RIn (pq n p r i) ((AddrR.dP n p (WWr n p r) i).pSd (oDe n p r i))
      ((AddrR.dP n p (WWr n p r) i).oU (oDe n p r i))
      ((AddrR.dP n p (WWr n p r) i).pOk (oDe n p r i)) (oRw n p r i)
      (GR n p r Uin a) (qRv a i) (m0R a i) (Aqw n p r) (uR a i) (okR a i) where
  fix := RwW.RowW_fix_row _ _ _ _ _ _ _ (GR_blkParts (Uin := Uin) a hi).2.2.2.2.2.1
  hq := GR_q_w a hA hi
  hqA := qR_lt a hi
  hm0 := by
    rw [(dec_LIn_w a hA hi).sd_val]; unfold m0R; push_cast; rfl
  hm0A := m0R_lt a hi
  hu := fun j hj => by
    have hj' : j < AddrR.sL n i := hj
    have h := (dec_LIn_w a hA hi).u_val (i := j) hj
    have e : uR a i j = if (dFR a i).get ⟨j, hj'⟩ = 0 then 0 else 1 := by
      unfold uR; rw [dite_eq_left hj']
    refine ⟨?_, ?_⟩
    · rw [h, e]; simp only [Nat.cast_ite, Nat.cast_zero, Nat.cast_one]; rfl
    · rw [e]; split_ifs <;> omega
  hok := by
    refine ⟨?_, ?_⟩
    · rw [(dec_LIn_w a hA hi).ok_val]; simp only [okR, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
      rfl
    · unfold okR; split_ifs <;> omega
  hcWB := ⟨cWBw_pos n p r, cWBw_le n p r⟩
  hcWc := ⟨Nat.one_pos, Nat.one_le_two_pow⟩
  hcMA := by
    have h1 := AddrR.Lk_le n p hi
    have h2 : 2 ^ Prm.K₁ n p ≤ 2 ^ Aqw n p r := pow_Aq n p r (by unfold Aqw; omega)
    exact ⟨Nat.mul_pos (by omega) (kL_pos (n := n) i), h1.trans h2⟩
  hcMA' := rfl
  hk := kL_pos (n := n) i
  hX := by
    show 2 ^ Prm.qQ n p * (AddrR.kL n i + AddrR.sL n i + Prm.L n p + 1) +
      (AddrR.kL n i + AddrR.sL n i + Prm.L n p) + Prm.L n p + AddrR.sL n i ≤ 2 ^ Aqw n p r
    have h1 := AddrR.X_le n p hi
    have h2 : 2 ^ Prm.qQ n p * 2 ^ Prm.K₁ n p * 8 ≤ 2 ^ Aqw n p r := by
      rw [← pow_add, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
      exact pow_Aq n p r (by unfold Aqw; have := AddrR.L_pos n p; omega)
    have h3 : 1 ≤ 2 ^ Prm.qQ n p := Nat.one_le_two_pow
    have h4 : 2 ^ Prm.qQ n p * (AddrR.kL n i + AddrR.sL n i + Prm.L n p + 1) ≤
        2 ^ Prm.qQ n p * (2 ^ Prm.K₁ n p + 1) := Nat.mul_le_mul_left _ (by omega)
    have h5 : 1 ≤ 2 ^ Prm.K₁ n p := Nat.one_le_two_pow
    nlinarith
  htD := by
    show 2 ^ Aqw n p r * 2 ^ Aqw n p r ≤ 2 ^ tDw n p r
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by unfold tDw; omega)
  hW := by
    have := WWr_big n p r
    show Aqw n p r + 4 < WWr n p r - 1
    omega
  hbF := le_rfl
  hWg := by
    show 3 * GtC.Ks (Prm.qQ n p) 1 + (GtC.pF 1 + 3) * 2 + 8 < WWr n p r - 1
    unfold WWr; omega

/-- **The setting of the row-word block of level `i + 1`** along an address: the inputs of the
block with binary coefficient records. -/
theorem row_setup_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    RwW.RWIn (rP n p r (WWr n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
      (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i)
      ((AddrR.dP n p (WWr n p r) i).pSd (oDe n p r i))
      ((AddrR.dP n p (WWr n p r) i).oU (oDe n p r i))
      ((AddrR.dP n p (WWr n p r) i).pOk (oDe n p r i)) (oRw n p r i)
      (GR n p r Uin a) (qRv a i) (m0R a i) (Aqw n p r) (uR a i) (okR a i) where
  fix := (GR_blkParts (Uin := Uin) a hi).2.2.2.2.2.1
  rin := row_RIn_w a hA hi
  hq := rfl
  hK := by
    show K2r n p r + Prm.Kh n p + 1 = _
    exact WireC.K2w_eq n p r
  hm01 := fun m hm => by
    have hmk := mask_eq n p r
    have hm' : m < KMr n p r := by
      have : m < Prm.K₁ n p + K2r n p r + Prm.Kh n p + 1 := hm
      omega
    rw [GR_mask a hm']
    exact WireT.bit01 _
  hw := ⟨(CfB.dy_rootQ _ _).1.floor_eq, (CfB.dy_rootQ _ _).2.floor_eq⟩
  hKh := WireT.qQ_lt_Kh
  hWc := by
    show 4 * CfB.bP r (Prm.bB n p) + 2 * r + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 60 <
      WWr n p r - 1
    unfold WWr; omega

end Row

end WireR

end Refined

end LinearQuerySynthesis
