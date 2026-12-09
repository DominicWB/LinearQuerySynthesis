/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WirePermV

set_option linter.unusedSectionVars false

/-!
# The permutation stage on wire addresses: the output

* `OW.stageW_c6`, `OW.stageW_c7`: the stage words of the permutation kinds, the codes of `π(x)`
  and `π⁻¹(x)` for the index of the column number `x`, followed by zeros;
* `idx6_eq`, `idx7_eq`: the indices held by the permutation block of level `i + 1` are the label
  indices of `π(x)` and `π⁻¹(x)` for the one-pass permutation along the history;
* `par_cast`: the parity of a code word with the mask, mod `2`;
* **`perm_bit`**: at the permutation sites (depth `i + 1 ≤ J`, kind `6` or `7`) the output word of
  the stage is the wire oracle bit modulo `2`, for every mask; at the column numbers that are not
  indices of the level both are `0`;
* **`perm_zero`**: at every other address the output word is `0`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

namespace OW

/-! ### The stage words of the permutation kinds -/

section StagePerm

variable {KW Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) (L m K₁ : ℕ) {d s' : ℕ}
  [NeZero d] (o : StageOut L m d s')
  (rr : BGrid L m × (Fin (L + 1) × Fin d) → Recs (TgR L s' (Fin d))) (z : BGrid L m)
  (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2)

theorem stageW_c6 (hx : x < d + s' + L) :
    stageW F L m K₁ o rr z x mm aa off lab 6 =
      Fin.append (codePerm (K₁ := K₁) (Equiv.sumCongr o.perm (Equiv.refl (Fin L))
        (idxOf d s' L x hx))) 0 := by
  simp only [stageW, show ¬((6 : Fin 8) = 2 ∨ (6 : Fin 8) = 3) from by decide, ite_false, hx,
    ↓reduceDIte]
  simp only [stageWordRF, id, show ¬((6 : Fin 8) = 0) from by decide,
    show ¬((6 : Fin 8) = 1) from by decide, show ¬((6 : Fin 8) = 2) from by decide,
    show ¬((6 : Fin 8) = 3) from by decide, show ¬((6 : Fin 8) = 4) from by decide,
    show ¬((6 : Fin 8) = 5) from by decide, ite_false, ite_true]

theorem stageW_c7 (hx : x < d + s' + L) :
    stageW F L m K₁ o rr z x mm aa off lab 7 =
      Fin.append (codePerm (K₁ := K₁) ((Equiv.sumCongr o.perm (Equiv.refl (Fin L))).symm
        (idxOf d s' L x hx))) 0 := by
  simp only [stageW, show ¬((7 : Fin 8) = 2 ∨ (7 : Fin 8) = 3) from by decide, ite_false, hx,
    ↓reduceDIte]
  simp only [stageWordRF, id, show ¬((7 : Fin 8) = 0) from by decide,
    show ¬((7 : Fin 8) = 1) from by decide, show ¬((7 : Fin 8) = 2) from by decide,
    show ¬((7 : Fin 8) = 3) from by decide, show ¬((7 : Fin 8) = 4) from by decide,
    show ¬((7 : Fin 8) = 5) from by decide, show ¬((7 : Fin 8) = 6) from by decide, ite_false,
    ite_true]

end StagePerm

end OW

end Bin

namespace WireQ

open SLC SLC.WExp XC Exec Bin ChainC

/-! ### The indices of the permuted labels -/

section Index

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The index of `π(x)` is held by the block.** -/
theorem idx6_eq (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n)
    (y : TgR (Prm.L n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)))
    (hy : ((Enum.equiv y : Fin _) : ℕ) = Xq n p r a) :
    GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 1)) =
      ((Enum.equiv (Equiv.sumCongr (πW n p r Uin a i) (Equiv.refl (Fin (Prm.L n p))) y) :
        Fin _) : ℕ) := by
  rw [(blkH a hA hi).idx6.1, AddrS.equiv_sumCongr]
  obtain ⟨hpt, hperm⟩ := lvl_selW a hA hi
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
theorem idx7_eq (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n)
    (y : TgR (Prm.L n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)))
    (hy : ((Enum.equiv y : Fin _) : ℕ) = Xq n p r a) :
    GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 2)) =
      ((Enum.equiv ((Equiv.sumCongr (πW n p r Uin a i) (Equiv.refl (Fin (Prm.L n p)))).symm y) :
        Fin _) : ℕ) := by
  rw [(blkH a hA hi).idx7.1, AddrS.equiv_sumCongr_symm]
  obtain ⟨-, hperm⟩ := lvl_selW a hA hi
  rw [← hy]
  by_cases hρ : ((Enum.equiv y : Fin _) : ℕ) < nlq n i
  · rw [dite_eq_left hρ, ite_eq_left hρ, ite_eq_left hρ, add_zero, (hperm _ hρ).2]
  · rw [dite_eq_right hρ, ite_eq_right hρ, ite_eq_right hρ, zero_add]

/-- **The parity of a code word with the mask**, mod `2`. -/
theorem par_cast {x : ℕ} (hx : x < 2 ^ Prm.K₁ n p) :
    dot (Fin.append (natBits (Prm.K₁ n p) x) (0 : Fin (OW.KWW n p r) → ZMod 2)) (OW.maskW a) =
      (((∑ b ∈ Finset.range (Prm.K₁ n p), ((x : ℤ) / 2 ^ b % 2) * GQ n p r Uin a b : ℤ)) :
        ZMod 2) := by
  rw [AddrP.dot_code hx, Int.cast_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' := Finset.mem_range.1 hb
  have hw : b < OW.width n p r := by
    have := K1_lt_nIn (n := n) (p := p) (r := r)
    show b < WireP.nIn n p r
    omega
  rw [dite_eq_left hb', Int.cast_mul, AddrP.cast_bit, GQ_mask a hb', Int.cast_natCast,
    ZMod.natCast_zmod_val]
  unfold OW.maskW OW.bitAt
  rw [dite_eq_left hw]
  rfl

end Index

/-! ### The output of the stage -/

section Output

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem jW_sqQ : ((2 ^ OW.jW n : ℕ) : ℤ) * ((2 ^ OW.jW n : ℕ) : ℤ) < 2 ^ (Wq n p - 1) := by
  have hW := AddrP.K₁_le_Wh n p
  have hjw := WireP.jW_le (n := n)
  have h3 : 2 ^ OW.jW n * 2 ^ OW.jW n < 2 ^ (Wq n p - 1) := by
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by norm_num) (by show _ < PrmB.Wh n p - 1; omega)
  exact_mod_cast h3

theorem h8Q : ((8 : ℕ) : ℤ) * ((8 : ℕ) : ℤ) < 2 ^ (Wq n p - 1) := by
  have hW := AddrP.K₁_le_Wh n p
  have h : (2 : ℤ) ^ 7 ≤ 2 ^ (Wq n p - 1) :=
    pow_le_pow_right₀ (by norm_num) (by show 7 ≤ PrmB.Wh n p - 1; omega)
  push_cast; linarith

/-- **The bit of the column number of level `i + 1`.** -/
theorem GQ_vx (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GQ n p r Uin a (vxq n p i) = if Xq n p r a ≤ nlq n i + Prm.L n p - 1 then 1 else 0 := by
  have hK := AddrP.K₁_le_Wh n p
  have hX := AddrR.X_le n p hi
  have hks : AddrR.kL n i + AddrR.sL n i = nlq n i := rfl
  have hx : Xq n p r a < 2 ^ Prm.K₁ n p := OW.fieldV_lt a _ _
  have e1 : (sub (cst ((nlq n i + Prm.L n p - 1 : ℕ) : ℤ)) (var (pxq n p))).eval
      (GQ n p r Uin a) = ((nlq n i + Prm.L n p - 1 : ℕ) : ℤ) - (Xq n p r a : ℤ) := by
    simp only [WExp.eval, GQ_X a hA]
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
theorem GQ_selv (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GQ n p r Uin a (selq n p i) =
      (if (OW.depthW a : ℤ) = ((i + 1 : ℕ) : ℤ) then 1 else 0) * GQ n p r Uin a (vxq n p i) *
        ((if ((OW.kindW a : ℕ) : ℤ) = 6 then 1 else 0) *
            GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 3)) +
          (if ((OW.kindW a : ℕ) : ℤ) = 7 then 1 else 0) *
            GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 4))) := by
  have hd : OW.depthW a < 2 ^ OW.jW n := OW.fieldV_lt a _ _
  have hJ := WireP.J_lt_jW (n := n)
  have hk8 : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
  have hl := GQ_depth a hA
  have hκ := GQ_kind a hA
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

/-- **The output word**: the validity bit times the sum of the selection words. -/
theorem GQ_finv : GQ n p r Uin a (outq n p) =
    GQ n p r Uin a (pvq n p) * ∑ i ∈ Finset.range (Prm.J n), GQ n p r Uin a (selq n p i) := by
  rw [(GQ_parts (Uin := Uin) a).2]
  simp only [finE, WExp.eval, sumF_eval]

/-- The output word at an address of depth `i + 1 ≤ J`. -/
theorem GQ_out (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) (hd : OW.depthW a = i + 1) :
    GQ n p r Uin a (outq n p) =
      GQ n p r Uin a (vxq n p i) *
        ((if ((OW.kindW a : ℕ) : ℤ) = 6 then 1 else 0) *
            GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 3)) +
          (if ((OW.kindW a : ℕ) : ℤ) = 7 then 1 else 0) *
            GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 4))) := by
  rw [GQ_finv a, GQ_valid a hA, ite_eq_left (by omega), one_mul, Finset.sum_eq_single i]
  · rw [GQ_selv a hA hi, hd, ite_eq_left rfl, one_mul]
  · intro j hj' hne
    rw [GQ_selv a hA (Finset.mem_range.1 hj'), hd, ite_eq_right (by push_cast; omega), zero_mul,
      zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

set_option maxHeartbeats 1000000 in
/-- **At the permutation sites the stage outputs the bit of the wire oracle**: at depth
`i + 1 ≤ J` and kind `6` or `7`, for every mask, the output word is `oracleBitWire` modulo `2`; at
the column numbers that are not indices of the level both are `0`. -/
theorem perm_bit (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) (hd : OW.depthW a = i + 1)
    (hc : (OW.kindW a : ℕ) = 6 ∨ (OW.kindW a : ℕ) = 7) :
    OW.oracleBitWire n p r Uin a = ((GQ n p r Uin a (outq n p) : ℤ) : ZMod 2) := by
  have : NeZero (AddrC.kL n i) := ⟨by have := WireR.kL_pos (n := n) i; omega⟩
  have hks : nlq n i = AddrC.kL n i + AddrC.sL n i := rfl
  have hk1 := WireR.kL_pos (n := n) i
  have hout := GQ_out a hA hi hd
  rw [OW.oracleBitWire_stage Uin a hi hd]
  by_cases hx : Xq n p r a < AddrC.kL n i + AddrC.sL n i + Prm.L n p
  · rw [GQ_vx a hA hi, ite_eq_left (by omega), one_mul] at hout
    have hye : ((Enum.equiv (OW.idxOf (AddrC.kL n i) (AddrC.sL n i) (Prm.L n p) (Xq n p r a) hx) :
        Fin _) : ℕ) = Xq n p r a := WireC.enum_idxOf hx
    obtain ⟨⟨p6, -⟩, ⟨p7, -⟩⟩ := (blkH a hA hi).par
    rcases hc with hk | hk
    · have hk' : OW.kindW a = 6 := Fin.ext hk
      have hout' : GQ n p r Uin a (outq n p) =
          GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 3)) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OW.stageW_c6 _ _ _ _ _ _ _ _ _ _ _ _ hx, p6, idx6_eq a hA hi _ hye]
      unfold codePerm enumCode
      exact par_cast a (AddrP.idx_lt (n := n) (p := p) hi _)
    · have hk' : OW.kindW a = 7 := Fin.ext hk
      have hout' : GQ n p r Uin a (outq n p) =
          GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 4)) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OW.stageW_c7 _ _ _ _ _ _ _ _ _ _ _ _ hx, p7, idx7_eq a hA hi _ hye]
      unfold codePerm enumCode
      exact par_cast a (AddrP.idx_lt (n := n) (p := p) hi _)
  · rw [GQ_vx a hA hi, ite_eq_right (by omega), zero_mul] at hout
    have hc2 : OW.kindW a ≠ 2 ∧ OW.kindW a ≠ 3 :=
      ⟨fun h => by rw [h] at hc; simp at hc, fun h => by rw [h] at hc; simp at hc⟩
    rw [hout, OW.stageW_cX _ _ _ _ _ _ _ _ _ _ _ _ hc2 hx, dot_zero_left, Int.cast_zero]

/-- **Away from the permutation sites** the output word of the stage is `0`. -/
theorem perm_zero (hA : AddrP.Adm n p Uin)
    (h : ¬ (1 ≤ OW.depthW a ∧ OW.depthW a ≤ Prm.J n ∧
      ((OW.kindW a : ℕ) = 6 ∨ (OW.kindW a : ℕ) = 7))) :
    GQ n p r Uin a (outq n p) = 0 := by
  rw [GQ_finv a, GQ_valid a hA]
  by_cases hv : OW.depthW a ≤ Prm.J n
  · rw [ite_eq_left hv, one_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [GQ_selv a hA (Finset.mem_range.1 hi)]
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
