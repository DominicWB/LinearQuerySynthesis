import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.WireColO
import LinearQuerySynthesis.Consistency.PromiseA2WireColS
import LinearQuerySynthesis.Consistency.PromiseA2WireColT
import LinearQuerySynthesis.Consistency.PromiseA2WireColV

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/WireColO.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.WireColO` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

namespace OW

section StageCol

variable {KW Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) (L m K₁ : ℕ) {d s' : ℕ}
  [NeZero d] (o : StageOut L m d s')
  (rr : BGrid L m × (Fin (L + 1) × Fin d) → Recs (TgR L s' (Fin d))) (z : BGrid L m)
  (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2)

end StageCol

variable {n p r : ℕ}

end OW

end Bin

namespace WireC

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

section Bridge

open ColS

variable {L k K₁ KW Q B : ℕ} [NeZero B]

variable [NeZero k] [NeZero Q]

end Bridge

section Parity

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

set_option maxHeartbeats 1000000 in
/-- **The first parity word of the block of level `i + 1`** is the parity of the mask with the
first column word of the wire oracle. -/
theorem par_col1_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) [NeZero (AddrC.kL n i)] :
    ((dot (wordF₁ (OW.famW n p r) (codeCol (L := Prm.L n p) (K₁ := Prm.K₁ n p)
        (0 : Fin (AddrC.kL n i))) (recsC (Uin := Uin) a i) (lgC (0 : Fin (AddrC.kL n i)))
        (OW.offW a)) (OW.maskW a)).val : ℤ) =
      GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i)) %
        2 := by
  obtain ⟨S, T, hsum, -⟩ := col_setup_w a hA hi
  have hm : ∀ y, 0 ≤ msC (Uin := Uin) a i y := ColZ.cMassZ_nonneg _ _ _ _
  have hph : ∀ y, phC (Uin := Uin) a i y < Prm.B n p := ColZ.cPhZ_lt _ _ _ _ _ _
  have hS : ∑ y, msC (Uin := Uin) a i y ≤ 1 := hsum
  obtain ⟨hk1D, hk1a, hk1b⟩ := ClC.CPar.k1N_spec (C := cP n p r (WW n p r) i) (ρ := Xc a i)
    (gv := S.cin.gW) S.cin.tQ
  have hk1c : S.cin.k1 < Enum.card ((Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) ⊕ Unit) :=
    Nat.lt_succ_of_le hk1D
  have hx₁ : ((Enum.equiv (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩ :
      (Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) ⊕ Unit) : Fin _) : ℕ) = S.cin.k1 := by
    rw [Equiv.apply_symm_apply]
  have hFN : (cP n p r (WW n p r) i).FN (Xc a i) S.cin.gW S.cin.k1 =
      ColS.Fc (Prm.Q n p) (msC (Uin := Uin) a i) S.cin.k1 := T.FN_Fc hk1D
  have hFR : (cP n p r (WW n p r) i).FRN (Xc a i) S.cin.gW S.cin.k1 =
      ColS.Fc (Prm.Q n p) (msC (Uin := Uin) a i) (S.cin.k1 + 1) := T.FRN_Fc hk1D
  have ht : ((OW.offW a : Fin _) : ℕ) = (cP n p r (WW n p r) i).tN (qW a) :=
    (qW_fields a _ _).1.symm
  have h1 : ColS.Fc (Prm.Q n p) (msC (Uin := Uin) a i)
      (Enum.equiv (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩ :
        (Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) ⊕ Unit)) ≤ (OW.offW a : ℕ) := by
    rw [hx₁, ← hFN, ht]; exact hk1a
  have h2 : ((OW.offW a : Fin _) : ℕ) < ColS.Fc (Prm.Q n p) (msC (Uin := Uin) a i)
      ((Enum.equiv (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩ :
        (Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) ⊕ Unit) : ℕ) + 1) := by
    rw [hx₁, ← hFR, ht]; exact hk1b
  obtain ⟨r1, r2, r3⟩ := recOfR_col (Q := Prm.Q n p) (B := Prm.B n p) hm hS hph
    (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩)
  rw [hx₁, ← hFN] at r1
  rw [hx₁, ← hFR, ← hFN] at r2
  have r3' := r3.trans (T.ph_phX hk1D S.cin.X1_val S.cin.Y1_val hk1c).symm
  have hw : wordF₁ (OW.famW n p r) (codeCol (L := Prm.L n p) (K₁ := Prm.K₁ n p)
        (0 : Fin (AddrC.kL n i))) (recsC (Uin := Uin) a i) (lgC (0 : Fin (AddrC.kL n i)))
        (OW.offW a) =
      Fin.append (natBits (Prm.K₁ n p) (ColS.codeV ((Prm.L n p + 1) * AddrC.kL n i) S.cin.k1))
        ((OW.famW n p r).cw (recOfR (Prm.Q n p) (Prm.B n p) (recsC (Uin := Uin) a i)
          (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩))) := by
    have := wordF₁_col (K₁ := Prm.K₁ n p) (OW.famW n p r) hm hS (phC (Uin := Uin) a i)
      (OW.offW a) (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩) h1 h2
    rw [hx₁] at this
    exact this
  rw [hw]
  refine (WireT.dot_cw' (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r)
    (β := Prm.D n p + 3) _ _ r1 r2 r3' (OW.maskW a) (GC n p r Uin a) (mask_hC a)).trans ?_
  rw [S.P1W_val]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The second parity word of the block of level `i + 1`** is the parity of the mask with the
second column word of the wire oracle. -/
theorem par_col2_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) [NeZero (AddrC.kL n i)] :
    ((dot (wordF₂ (OW.famW n p r) (decCol (L := Prm.L n p) (K₁ := Prm.K₁ n p)
        (0 : Fin (AddrC.kL n i))) (recsC (Uin := Uin) a i) (OW.labW a)) (OW.maskW a)).val : ℤ) =
      GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i) +
        1) % 2 := by
  obtain ⟨S, T, hsum, -⟩ := col_setup_w a hA hi
  have hm : ∀ y, 0 ≤ msC (Uin := Uin) a i y := ColZ.cMassZ_nonneg _ _ _ _
  have hph : ∀ y, phC (Uin := Uin) a i y < Prm.B n p := ColZ.cPhZ_lt _ _ _ _ _ _
  have hS : ∑ y, msC (Uin := Uin) a i y ≤ 1 := hsum
  have hk2D : S.cin.k2 ≤ (cP n p r (WW n p r) i).D := ClC.CPar.x2N_le (qW a)
  have hk2c : S.cin.k2 < Enum.card ((Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) ⊕ Unit) :=
    Nat.lt_succ_of_le hk2D
  have hlb : bitsNat (OW.labW a) = (cP n p r (WW n p r) i).NN (qW a) := (qW_fields a _ _).2.symm
  have hx2 : ColS.x2V ((Prm.L n p + 1) * AddrC.kL n i) (bitsNat (OW.labW a)) = S.cin.k2 := by
    rw [hlb]; rfl
  have hdec : decCol (L := Prm.L n p) (K₁ := Prm.K₁ n p) (0 : Fin (AddrC.kL n i)) (OW.labW a) =
      Enum.equiv.symm ⟨S.cin.k2, hk2c⟩ := by
    rw [Equiv.eq_symm_apply]; apply Fin.ext; rw [ColS.decCol_idx, hx2]
  have hx₂ : ((Enum.equiv (Enum.equiv.symm ⟨S.cin.k2, hk2c⟩ :
      (Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) ⊕ Unit) : Fin _) : ℕ) = S.cin.k2 := by
    rw [Equiv.apply_symm_apply]
  have hFN : (cP n p r (WW n p r) i).FN (Xc a i) S.cin.gW S.cin.k2 =
      ColS.Fc (Prm.Q n p) (msC (Uin := Uin) a i) S.cin.k2 := T.FN_Fc hk2D
  have hFR : (cP n p r (WW n p r) i).FRN (Xc a i) S.cin.gW S.cin.k2 =
      ColS.Fc (Prm.Q n p) (msC (Uin := Uin) a i) (S.cin.k2 + 1) := T.FRN_Fc hk2D
  obtain ⟨r1, r2, r3⟩ := recOfR_col (Q := Prm.Q n p) (B := Prm.B n p) hm hS hph
    (Enum.equiv.symm ⟨S.cin.k2, hk2c⟩)
  rw [hx₂, ← hFN] at r1
  rw [hx₂, ← hFR, ← hFN] at r2
  have r3' := r3.trans (T.ph_phX hk2D S.cin.X2_val S.cin.Y2_val hk2c).symm
  have hw : wordF₂ (OW.famW n p r) (decCol (L := Prm.L n p) (K₁ := Prm.K₁ n p)
        (0 : Fin (AddrC.kL n i))) (recsC (Uin := Uin) a i) (OW.labW a) =
      Fin.append (natBits (Prm.K₁ n p) 0)
        ((OW.famW n p r).cw (recOfR (Prm.Q n p) (Prm.B n p) (recsC (Uin := Uin) a i)
          (Enum.equiv.symm ⟨S.cin.k2, hk2c⟩))) := by
    rw [wordF₂, natBits_zero_word, hdec]
  rw [hw]
  refine (WireT.dot_cw' (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r)
    (β := Prm.D n p + 3) _ _ r1 r2 r3' (OW.maskW a) (GC n p r Uin a) (mask_hC a)).trans ?_
  rw [S.P2W_val, Prm.bsum_zero, zero_add]
  rfl

end Parity

section Output

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The selection word of level `i + 1`**: the depth indicator, the column bit, and the two
parity words of the block selected by the kind. -/
theorem GC_selv_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GC n p r Uin a (pSel n p r i) =
      (if (OW.depthW a : ℤ) = ((i + 1 : ℕ) : ℤ) then 1 else 0) * GC n p r Uin a (pv n p r i) *
        (((if ((OW.kindW a : ℕ) : ℤ) = 0 then 1 else 0) +
            (if ((OW.kindW a : ℕ) : ℤ) = 4 then 1 else 0)) *
            GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i)) +
          ((if ((OW.kindW a : ℕ) : ℤ) = 1 then 1 else 0) +
            (if ((OW.kindW a : ℕ) : ℤ) = 5 then 1 else 0)) *
            GC n p r Uin a
              (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i) + 1)) := by
  have hW := WW_ge (n := n) (p := p) (r := r)
  have hd : OW.depthW a < 2 ^ OW.jW n := OW.fieldV_lt a _ _
  have hJ := WireP.J_lt_jW (n := n)
  have hk8 : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
  have hl := GC_depth_w a hA
  have hκ := GC_kind_w a hA
  have hXd : (1 : ℤ) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hd0 : 0 ≤ GC n p r Uin a (KMc n p r + 1) := by rw [hl]; positivity
  have hd1 : GC n p r Uin a (KMc n p r + 1) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by
    rw [hl]; exact_mod_cast hd.le
  have hk0 : 0 ≤ GC n p r Uin a (KMc n p r + 2) := by rw [hκ]; positivity
  have hk1 : GC n p r Uin a (KMc n p r + 2) ≤ ((8 : ℕ) : ℤ) := by
    rw [hκ]; exact_mod_cast hk8.le
  have h8 : ((8 : ℕ) : ℤ) * ((8 : ℕ) : ℤ) < 2 ^ (WW n p r - 1) := by
    have h : (2 : ℤ) ^ 7 ≤ 2 ^ (WW n p r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast; linarith
  obtain ⟨e1, -⟩ := AddrC.eqE_vc (W := WW n p r) (c := ((i + 1 : ℕ) : ℤ)) hd0 hd1 (by positivity)
    (by exact_mod_cast (show i + 1 ≤ 2 ^ OW.jW n by omega)) hXd (jW_sq (n := n) (p := p) (r := r))
  obtain ⟨e0, -⟩ := AddrC.eqE_vc (W := WW n p r) (c := 0) hk0 hk1 le_rfl (by norm_num)
    (by norm_num) h8
  obtain ⟨e4, -⟩ := AddrC.eqE_vc (W := WW n p r) (c := 4) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  obtain ⟨e1', -⟩ := AddrC.eqE_vc (W := WW n p r) (c := 1) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  obtain ⟨e5, -⟩ := AddrC.eqE_vc (W := WW n p r) (c := 5) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  rw [(GC_blkParts (Uin := Uin) a hi).2.2.2]
  simp only [selE, kd1, kd2, WExp.eval]
  rw [e1, e0, e4, e1', e5, hl, hκ]

/-- The output word at an address of depth `i + 1 ≤ J`. -/
theorem GC_out_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) (hd : OW.depthW a = i + 1) :
    GC n p r Uin a (outC n p r) =
      (if Xv a ≤ AddrC.dL n i + Prm.L n p - 1 then 1 else 0) *
        (((if ((OW.kindW a : ℕ) : ℤ) = 0 then 1 else 0) +
            (if ((OW.kindW a : ℕ) : ℤ) = 4 then 1 else 0)) *
            GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i)) +
          ((if ((OW.kindW a : ℕ) : ℤ) = 1 then 1 else 0) +
            (if ((OW.kindW a : ℕ) : ℤ) = 5 then 1 else 0)) *
            GC n p r Uin a
              (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i) + 1)) := by
  rw [GC_finv a, GC_valid_w a hA, ite_eq_left (by omega), one_mul, Finset.sum_eq_single i]
  · rw [GC_selv_w a hA hi, hd, ite_eq_left rfl, one_mul, GC_vX_w a hA hi]
  · intro j hj' hne
    rw [GC_selv_w a hA (Finset.mem_range.1 hj'), hd, ite_eq_right (by push_cast; omega), zero_mul,
      zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

set_option maxHeartbeats 1000000 in
/-- **At the column sites the stage outputs the bit of the wire oracle**: at depth `i + 1 ≤ J`
and kind `0`, `1`, `4` or `5`, for every mask, the output word is `oracleBitWire` modulo `2`; at
the column numbers that are not indices of the level both are `0`. -/
theorem col_bit_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) (hd : OW.depthW a = i + 1)
    (hc : (OW.kindW a : ℕ) = 0 ∨ (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨
      (OW.kindW a : ℕ) = 5) :
    OW.oracleBitWire n p r Uin a = ((GC n p r Uin a (outC n p r) : ℤ) : ZMod 2) := by
  have : NeZero (AddrC.kL n i) := ⟨(kL_pos (n := n) i).ne'⟩
  have hout := GC_out_w a hA hi hd
  rw [OW.oracleBitWire_stage Uin a hi hd]
  by_cases hx : Xv a < AddrC.kL n i + AddrC.sL n i + Prm.L n p
  · rw [ite_eq_left (show Xv a ≤ AddrC.dL n i + Prm.L n p - 1 by unfold AddrC.dL; omega),
      one_mul] at hout
    rcases hc with hk | hk | hk | hk
    · have hk' : OW.kindW a = 0 := Fin.ext hk
      have hV : VsC (Uin := Uin) a i = WpL n p r Uin a i := by
        show (cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i) = _
        rw [hk]; exact ite_eq_left (by decide)
      have hout' : GC n p r Uin a (outC n p r) =
          GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p)
            (oCo n p r i)) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OW.stageW_c0 _ _ _ _ _ _ _ _ _ _ _ _ hx, stage_colIn a hx, ← hV,
        ← WireT.cast_mod2, ← par_col1_w a hA hi, Int.cast_natCast, ZMod.natCast_zmod_val]
    · have hk' : OW.kindW a = 1 := Fin.ext hk
      have hV : VsC (Uin := Uin) a i = WpL n p r Uin a i := by
        show (cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i) = _
        rw [hk]; exact ite_eq_left (by decide)
      have hout' : GC n p r Uin a (outC n p r) =
          GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p)
            (oCo n p r i) + 1) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OW.stageW_c1 _ _ _ _ _ _ _ _ _ _ _ _ hx, stage_colIn a hx, ← hV,
        ← WireT.cast_mod2, ← par_col2_w a hA hi, Int.cast_natCast, ZMod.natCast_zmod_val]
    · have hk' : OW.kindW a = 4 := Fin.ext hk
      have hV : VsC (Uin := Uin) a i = (WpL n p r Uin a i)ᴴ := by
        show (cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i) = _
        rw [hk]; exact ite_eq_right (by decide)
      have hout' : GC n p r Uin a (outC n p r) =
          GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p)
            (oCo n p r i)) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OW.stageW_c4 _ _ _ _ _ _ _ _ _ _ _ _ hx, stage_colOut a hx, ← hV,
        ← WireT.cast_mod2, ← par_col1_w a hA hi, Int.cast_natCast, ZMod.natCast_zmod_val]
    · have hk' : OW.kindW a = 5 := Fin.ext hk
      have hV : VsC (Uin := Uin) a i = (WpL n p r Uin a i)ᴴ := by
        show (cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i) = _
        rw [hk]; exact ite_eq_right (by decide)
      have hout' : GC n p r Uin a (outC n p r) =
          GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p)
            (oCo n p r i) + 1) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OW.stageW_c5 _ _ _ _ _ _ _ _ _ _ _ _ hx, stage_colOut a hx, ← hV,
        ← WireT.cast_mod2, ← par_col2_w a hA hi, Int.cast_natCast, ZMod.natCast_zmod_val]
  · have hd' : 0 < AddrC.kL n i := kL_pos (n := n) i
    rw [ite_eq_right (show ¬ Xv a ≤ AddrC.dL n i + Prm.L n p - 1 by unfold AddrC.dL; omega),
      zero_mul] at hout
    have hc2 : OW.kindW a ≠ 2 ∧ OW.kindW a ≠ 3 :=
      ⟨fun h => by rw [h] at hc; simp at hc, fun h => by rw [h] at hc; simp at hc⟩
    rw [hout, OW.stageW_cX _ _ _ _ _ _ _ _ _ _ _ _ hc2 hx, dot_zero_left, Int.cast_zero]

/-- **Away from the column sites** the output word of the stage is `0`. -/
theorem col_zero_w (hA : AddrP.AdmW n p Uin)
    (h : ¬ (1 ≤ OW.depthW a ∧ OW.depthW a ≤ Prm.J n ∧ ((OW.kindW a : ℕ) = 0 ∨
      (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨ (OW.kindW a : ℕ) = 5))) :
    GC n p r Uin a (outC n p r) = 0 := by
  rw [GC_finv a, GC_valid_w a hA]
  by_cases hv : OW.depthW a ≤ Prm.J n
  · rw [ite_eq_left hv, one_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [GC_selv_w a hA (Finset.mem_range.1 hi)]
    by_cases hj : (OW.depthW a : ℤ) = ((i + 1 : ℕ) : ℤ)
    · have hj' : OW.depthW a = i + 1 := by exact_mod_cast hj
      have hk : ¬ ((OW.kindW a : ℕ) = 0 ∨ (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨
          (OW.kindW a : ℕ) = 5) := fun hk => h ⟨by omega, hv, hk⟩
      rw [ite_eq_right (show ¬ (((OW.kindW a : ℕ) : ℤ) = 0) by omega),
        ite_eq_right (show ¬ (((OW.kindW a : ℕ) : ℤ) = 4) by omega),
        ite_eq_right (show ¬ (((OW.kindW a : ℕ) : ℤ) = 1) by omega),
        ite_eq_right (show ¬ (((OW.kindW a : ℕ) : ℤ) = 5) by omega)]
      ring
    · rw [ite_eq_right hj, zero_mul, zero_mul]
  · rw [ite_eq_right hv, zero_mul]

end Output

end WireC

end Refined

end LinearQuerySynthesis
