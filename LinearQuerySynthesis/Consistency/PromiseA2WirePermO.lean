import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.WirePermO
import LinearQuerySynthesis.Consistency.PromiseA2WirePermV

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/WirePermO.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.WirePermO` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

namespace OW

section StagePerm

variable {KW Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) (L m K₁ : ℕ) {d s' : ℕ}
  [NeZero d] (o : StageOut L m d s')
  (rr : BGrid L m × (Fin (L + 1) × Fin d) → Recs (TgR L s' (Fin d))) (z : BGrid L m)
  (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2)

end StagePerm

end OW

end Bin

namespace WireQ

open SLC SLC.WExp XC Exec Bin ChainC

section Index

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The index of `π(x)` is held by the block.** -/
theorem idx6_eq_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n)
    (y : TgR (Prm.L n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)))
    (hy : ((Enum.equiv y : Fin _) : ℕ) = Xq n p r a) :
    GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 1)) =
      ((Enum.equiv (Equiv.sumCongr (πW n p r Uin a i) (Equiv.refl (Fin (Prm.L n p))) y) :
        Fin _) : ℕ) := by
  rw [(blkH_w a hA hi).idx6.1, AddrS.equiv_sumCongr]
  obtain ⟨hpt, hperm⟩ := lvl_selW_w a hA hi
  rw [← hy]
  by_cases hρ : ((Enum.equiv y : Fin _) : ℕ) < nlq n i
  · rw [dite_eq_left hρ, ite_eq_left hρ, add_zero, (hperm _ hρ).1]
  · rw [dite_eq_right hρ, ite_eq_right hρ]
    have : ∑ u ∈ Finset.range (nlq n i), (u : ℤ) *
        (if ptW n p r Uin a i u = (((Enum.equiv y : Fin _) : ℕ) : ℤ) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have h1 := ((hpt u (Finset.mem_range.1 hu)).2)
      have h2 : ptW n p r Uin a i u ≠ (((Enum.equiv y : Fin _) : ℕ) : ℤ) := by
        intro h; rw [h] at h1; exact hρ (by exact_mod_cast h1)
      rw [ite_eq_right h2, mul_zero]
    rw [this, zero_add]

/-- **The index of `π⁻¹(x)` is held by the block.** -/
theorem idx7_eq_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n)
    (y : TgR (Prm.L n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)))
    (hy : ((Enum.equiv y : Fin _) : ℕ) = Xq n p r a) :
    GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 2)) =
      ((Enum.equiv ((Equiv.sumCongr (πW n p r Uin a i) (Equiv.refl (Fin (Prm.L n p)))).symm y) :
        Fin _) : ℕ) := by
  rw [(blkH_w a hA hi).idx7.1, AddrS.equiv_sumCongr_symm]
  obtain ⟨-, hperm⟩ := lvl_selW_w a hA hi
  rw [← hy]
  by_cases hρ : ((Enum.equiv y : Fin _) : ℕ) < nlq n i
  · rw [dite_eq_left hρ, ite_eq_left hρ, ite_eq_left hρ, add_zero, (hperm _ hρ).2]
  · rw [dite_eq_right hρ, ite_eq_right hρ, ite_eq_right hρ, zero_add]

end Index

section Output

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The bit of the column number of level `i + 1`.** -/
theorem GQ_vx_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GQ n p r Uin a (vxq n p i) = if Xq n p r a ≤ nlq n i + Prm.L n p - 1 then 1 else 0 := by
  have hK := AddrP.K₁_le_Wh n p
  have hX := AddrR.X_le n p hi
  have hks : AddrR.kL n i + AddrR.sL n i = nlq n i := rfl
  have hx : Xq n p r a < 2 ^ Prm.K₁ n p := OW.fieldV_lt a _ _
  have e1 : (sub (cst ((nlq n i + Prm.L n p - 1 : ℕ) : ℤ)) (var (pxq n p))).eval
      (GQ n p r Uin a) = ((nlq n i + Prm.L n p - 1 : ℕ) : ℤ) - (Xq n p r a : ℤ) := by
    simp only [WExp.eval, GQ_X_w a hA]
  have b1 : |(sub (cst ((nlq n i + Prm.L n p - 1 : ℕ) : ℤ)) (var (pxq n p))).eval
      (GQ n p r Uin a)| ≤ 2 ^ Prm.K₁ n p := by
    rw [e1, abs_le]
    have h1 : (Xq n p r a : ℤ) < 2 ^ Prm.K₁ n p := by exact_mod_cast hx
    have h2 : ((nlq n i + Prm.L n p - 1 : ℕ) : ℤ) ≤ 2 ^ Prm.K₁ n p := by
      exact_mod_cast (show nlq n i + Prm.L n p - 1 ≤ 2 ^ Prm.K₁ n p by omega)
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (Xq n p r a),
      Nat.cast_nonneg (α := ℤ) (nlq n i + Prm.L n p - 1)]
  rw [(GQ_blkParts a hi).2.1, vxE,
    WireR.geZ_val (K := Prm.K₁ n p) (by show _ < PrmB.Wh n p - 1; omega) b1, e1]
  by_cases h : Xq n p r a ≤ nlq n i + Prm.L n p - 1
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- **The selection word of level `i + 1`**: the depth indicator, the bit of the column number,
and the two parity words of the block selected by the kind. -/
theorem GQ_selv_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GQ n p r Uin a (selq n p i) =
      (if (OW.depthW a : ℤ) = ((i + 1 : ℕ) : ℤ) then 1 else 0) * GQ n p r Uin a (vxq n p i) *
        ((if ((OW.kindW a : ℕ) : ℤ) = 6 then 1 else 0) *
            GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 3)) +
          (if ((OW.kindW a : ℕ) : ℤ) = 7 then 1 else 0) *
            GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 4))) := by
  have hd : OW.depthW a < 2 ^ OW.jW n := OW.fieldV_lt a _ _
  have hJ := WireP.J_lt_jW (n := n)
  have hk8 : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
  have hl := GQ_depth_w a hA
  have hκ := GQ_kind_w a hA
  have hXd : (1 : ℤ) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hd0 : 0 ≤ GQ n p r Uin a (pdq n p) := by rw [hl]; positivity
  have hd1 : GQ n p r Uin a (pdq n p) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by
    rw [hl]; exact_mod_cast hd.le
  have hk0 : 0 ≤ GQ n p r Uin a (pkq n p) := by rw [hκ]; positivity
  have hk1 : GQ n p r Uin a (pkq n p) ≤ ((8 : ℕ) : ℤ) := by
    rw [hκ]; exact_mod_cast hk8.le
  obtain ⟨e1, -⟩ := AddrC.eqE_vc (W := Wq n p) (c := ((i + 1 : ℕ) : ℤ)) hd0 hd1 (by positivity)
    (by exact_mod_cast (show i + 1 ≤ 2 ^ OW.jW n by omega)) hXd (jW_sqQ (n := n) (p := p))
  obtain ⟨e6, -⟩ := AddrC.eqE_vc (W := Wq n p) (c := 6) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) (h8Q (n := n) (p := p))
  obtain ⟨e7, -⟩ := AddrC.eqE_vc (W := Wq n p) (c := 7) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) (h8Q (n := n) (p := p))
  rw [(GQ_blkParts (Uin := Uin) a hi).2.2]
  simp only [selE, kd6, kd7, WExp.eval]
  rw [e1, e6, e7, hl, hκ]

/-- The output word at an address of depth `i + 1 ≤ J`. -/
theorem GQ_out_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) (hd : OW.depthW a = i + 1) :
    GQ n p r Uin a (outq n p) =
      GQ n p r Uin a (vxq n p i) *
        ((if ((OW.kindW a : ℕ) : ℤ) = 6 then 1 else 0) *
            GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 3)) +
          (if ((OW.kindW a : ℕ) : ℤ) = 7 then 1 else 0) *
            GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 4))) := by
  rw [GQ_finv a, GQ_valid_w a hA, ite_eq_left (by omega), one_mul, Finset.sum_eq_single i]
  · rw [GQ_selv_w a hA hi, hd, ite_eq_left rfl, one_mul]
  · intro j hj' hne
    rw [GQ_selv_w a hA (Finset.mem_range.1 hj'), hd, ite_eq_right (by push_cast; omega), zero_mul,
      zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

set_option maxHeartbeats 1000000 in
/-- **At the permutation sites the stage outputs the bit of the wire oracle**: at depth
`i + 1 ≤ J` and kind `6` or `7`, for every mask, the output word is `oracleBitWire` modulo `2`; at
the column numbers that are not indices of the level both are `0`. -/
theorem perm_bit_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) (hd : OW.depthW a = i + 1)
    (hc : (OW.kindW a : ℕ) = 6 ∨ (OW.kindW a : ℕ) = 7) :
    OW.oracleBitWire n p r Uin a = ((GQ n p r Uin a (outq n p) : ℤ) : ZMod 2) := by
  have : NeZero (AddrC.kL n i) := ⟨by have := WireR.kL_pos (n := n) i; omega⟩
  have hks : nlq n i = AddrC.kL n i + AddrC.sL n i := rfl
  have hk1 := WireR.kL_pos (n := n) i
  have hout := GQ_out_w a hA hi hd
  rw [OW.oracleBitWire_stage Uin a hi hd]
  by_cases hx : Xq n p r a < AddrC.kL n i + AddrC.sL n i + Prm.L n p
  · rw [GQ_vx_w a hA hi, ite_eq_left (by omega), one_mul] at hout
    have hye : ((Enum.equiv (OW.idxOf (AddrC.kL n i) (AddrC.sL n i) (Prm.L n p) (Xq n p r a) hx) :
        Fin _) : ℕ) = Xq n p r a := WireC.enum_idxOf hx
    obtain ⟨⟨p6, -⟩, ⟨p7, -⟩⟩ := (blkH_w a hA hi).par
    rcases hc with hk | hk
    · have hk' : OW.kindW a = 6 := Fin.ext hk
      have hout' : GQ n p r Uin a (outq n p) =
          GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 3)) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OW.stageW_c6 _ _ _ _ _ _ _ _ _ _ _ _ hx, p6, idx6_eq_w a hA hi _ hye]
      unfold codePerm enumCode
      exact par_cast a (AddrP.idx_lt (n := n) (p := p) hi _)
    · have hk' : OW.kindW a = 7 := Fin.ext hk
      have hout' : GQ n p r Uin a (outq n p) =
          GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 4)) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OW.stageW_c7 _ _ _ _ _ _ _ _ _ _ _ _ hx, p7, idx7_eq_w a hA hi _ hye]
      unfold codePerm enumCode
      exact par_cast a (AddrP.idx_lt (n := n) (p := p) hi _)
  · rw [GQ_vx_w a hA hi, ite_eq_right (by omega), zero_mul] at hout
    have hc2 : OW.kindW a ≠ 2 ∧ OW.kindW a ≠ 3 :=
      ⟨fun h => by rw [h] at hc; simp at hc, fun h => by rw [h] at hc; simp at hc⟩
    rw [hout, OW.stageW_cX _ _ _ _ _ _ _ _ _ _ _ _ hc2 hx, dot_zero_left, Int.cast_zero]

/-- **Away from the permutation sites** the output word of the stage is `0`. -/
theorem perm_zero_w (hA : AddrP.AdmW n p Uin)
    (h : ¬ (1 ≤ OW.depthW a ∧ OW.depthW a ≤ Prm.J n ∧
      ((OW.kindW a : ℕ) = 6 ∨ (OW.kindW a : ℕ) = 7))) :
    GQ n p r Uin a (outq n p) = 0 := by
  rw [GQ_finv a, GQ_valid_w a hA]
  by_cases hv : OW.depthW a ≤ Prm.J n
  · rw [ite_eq_left hv, one_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [GQ_selv_w a hA (Finset.mem_range.1 hi)]
    by_cases hj : (OW.depthW a : ℤ) = ((i + 1 : ℕ) : ℤ)
    · have hj' : OW.depthW a = i + 1 := by exact_mod_cast hj
      have hk : ¬ ((OW.kindW a : ℕ) = 6 ∨ (OW.kindW a : ℕ) = 7) := fun hk => h ⟨by omega, hv, hk⟩
      rw [ite_eq_right (show ¬ (((OW.kindW a : ℕ) : ℤ) = 6) by omega),
        ite_eq_right (show ¬ (((OW.kindW a : ℕ) : ℤ) = 7) by omega)]
      ring
    · rw [ite_eq_right hj, zero_mul, zero_mul]
  · rw [ite_eq_right hv, zero_mul]

end Output

end WireQ

end Refined

end LinearQuerySynthesis
