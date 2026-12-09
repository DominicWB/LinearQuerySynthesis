/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireColT

set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The column stage on wire addresses: the output

* `OW.oracleBitWire_stage`: at depth `i + 1 ≤ J` the wire oracle is the parity of the mask with
  the stage word `stageW` of the level-`(i + 1)` output of the evaluator's tree, for the matrix
  reached along the history of the address; `stageW_c0`, `stageW_c1`, `stageW_c4`, `stageW_c5`,
  `stageW_cX`: the stage words of the column kinds.
* `wordF₁_col`, `recOfR_col`: the first column word of a family and the fields of the record of
  a column label.
* `par_col1`, `par_col2`: the two parity words of the column-word block of level `i + 1` are the
  parities of the mask with the two column words of `oracleBitWire` (binary record fields and
  coefficient fields), for the selected matrix `W` or `W†`, the index of the column number and the
  grid point of the level.
* **`col_bit`**: at the column sites (depth `i + 1 ≤ J`, kind `0`, `1`, `4` or `5`) the output word
  of the stage is the wire oracle bit modulo `2`, for every mask; this includes the column numbers
  that are not indices of the level, where both are `0`.
* **`col_zero`**: at every other address the output word of the stage is `0`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

namespace OW

/-! ### The stage words of the column kinds -/

section StageCol

variable {KW Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) (L m K₁ : ℕ) {d s' : ℕ}
  [NeZero d] (o : StageOut L m d s')
  (rr : BGrid L m × (Fin (L + 1) × Fin d) → Recs (TgR L s' (Fin d))) (z : BGrid L m)
  (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2)

theorem stageW_c0 (hx : x < d + s' + L) :
    stageW F L m K₁ o rr z x mm aa off lab 0 =
      wordF₁ F (codeCol (L := L) (K₁ := K₁) (0 : Fin d)) (o.colIn (idxOf d s' L x hx) z) (lgC 0)
        off := by
  simp only [stageW, show ¬((0 : Fin 8) = 2 ∨ (0 : Fin 8) = 3) from by decide, ite_false,
    dite_eq_left hx]
  simp only [stageWordRF, id, ite_true]
  rfl

theorem stageW_c1 (hx : x < d + s' + L) :
    stageW F L m K₁ o rr z x mm aa off lab 1 =
      wordF₂ F (decCol (L := L) (K₁ := K₁) (0 : Fin d)) (o.colIn (idxOf d s' L x hx) z) lab := by
  simp only [stageW, show ¬((1 : Fin 8) = 2 ∨ (1 : Fin 8) = 3) from by decide, ite_false,
    dite_eq_left hx]
  simp only [stageWordRF, id, show ¬((1 : Fin 8) = 0) from by decide, ite_false, ite_true]
  rfl

theorem stageW_c4 (hx : x < d + s' + L) :
    stageW F L m K₁ o rr z x mm aa off lab 4 =
      wordF₁ F (codeCol (L := L) (K₁ := K₁) (0 : Fin d)) (o.colOut (idxOf d s' L x hx) z) (lgC 0)
        off := by
  simp only [stageW, show ¬((4 : Fin 8) = 2 ∨ (4 : Fin 8) = 3) from by decide, ite_false,
    dite_eq_left hx]
  simp only [stageWordRF, id, show ¬((4 : Fin 8) = 0) from by decide,
    show ¬((4 : Fin 8) = 1) from by decide, show ¬((4 : Fin 8) = 2) from by decide,
    show ¬((4 : Fin 8) = 3) from by decide, ite_false, ite_true]
  rfl

theorem stageW_c5 (hx : x < d + s' + L) :
    stageW F L m K₁ o rr z x mm aa off lab 5 =
      wordF₂ F (decCol (L := L) (K₁ := K₁) (0 : Fin d)) (o.colOut (idxOf d s' L x hx) z) lab := by
  simp only [stageW, show ¬((5 : Fin 8) = 2 ∨ (5 : Fin 8) = 3) from by decide, ite_false,
    dite_eq_left hx]
  simp only [stageWordRF, id, show ¬((5 : Fin 8) = 0) from by decide,
    show ¬((5 : Fin 8) = 1) from by decide, show ¬((5 : Fin 8) = 2) from by decide,
    show ¬((5 : Fin 8) = 3) from by decide, show ¬((5 : Fin 8) = 4) from by decide, ite_false,
    ite_true]
  rfl

/-- The stage word of a kind that reads the index is `0` when the column number is not an index. -/
theorem stageW_cX {c : Fin 8} (hc : c ≠ 2 ∧ c ≠ 3) (hx : ¬ x < d + s' + L) :
    stageW F L m K₁ o rr z x mm aa off lab c = 0 := by
  simp only [stageW, show ¬(c = 2 ∨ c = 3) from fun h => h.elim hc.1 hc.2, ite_false, dite_eq_right hx]

end StageCol

/-! ### The oracle at the stage addresses -/

variable {n p r : ℕ}

/-- **The oracle at a stage address**: at depth `i + 1 ≤ J` the bit is the parity of the mask with
the stage word of the level-`(i + 1)` output of the evaluator's tree for the matrix reached along
the history of the address. -/
theorem oracleBitWire_stage (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (width n p r) → ZMod 2) {i : ℕ} (hi : i < Prm.J n) (hd : depthW a = i + 1)
    [NeZero (dimR (Prm.d₀ n) (Prm.s n) i)] :
    oracleBitWire n p r Uin a =
      dot (stageW (famW n p r) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)
        (qTreeB (L := Prm.L n p) Exec.RowSelector.onePass (Prm.Q n p) (Prm.prec n p) (Prm.bB n p)
          (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0
          (Prm.s n) (i + 1)
          (AddrS.histM (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
            (zAt a) (Prm.J n) (Prm.toTopQ n (Prm.inQC n p Uin)) (i + 1))).1
        (PrmB.RR n p (Prm.s n (i + 1)) (dimR (Prm.d₀ n) (Prm.s n) i)) (zAt a (i + 1))
        (fieldV a (pX n p r) (Prm.K₁ n p)) (fieldV a (pM n p r) (Prm.K₁ n p))
        (fieldV a (pA n p r) (Prm.K₁ n p)) (offW a) (labW a) (kindW a)) (maskW a) := by
  unfold oracleBitWire wordAt
  rw [ite_eq_left (by omega)]
  congr 1
  rw [PrmB.qEval, hd, wordW_qTreeB (PrmB.Kf n) (Prm.ok n p).hd0 (famW n p r) (PrmB.RR n p)
    (zAt a) _ _ _ _ _ _ (i + 1) (Prm.J n) (by omega)]
  simp only [wordW, ↓reduceIte]

end OW

end Bin

namespace WireC

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

/-! ### The column words of a family -/

section Bridge

open ColS

variable {L k K₁ KW Q B : ℕ} [NeZero B]

/-- The fields of the record of a column label. -/
theorem recOfR_col {mass : Fin (L + 1) × Fin k → ℚ} (hm : ∀ y, 0 ≤ mass y)
    (hS : ∑ y, mass y ≤ 1) {ph : Fin (L + 1) × Fin k → ℕ} (hph : ∀ y, ph y < B)
    (x : (Fin (L + 1) × Fin k) ⊕ Unit) :
    ((recOfR Q B (ampRecs Q (colLabels L k) mass ph) x).1 : ℕ) = Fc Q mass (Enum.equiv x) ∧
      ((recOfR Q B (ampRecs Q (colLabels L k) mass ph) x).2.1 : ℕ) =
        Fc Q mass ((Enum.equiv x : ℕ) + 1) - Fc Q mass (Enum.equiv x) ∧
      ((recOfR Q B (ampRecs Q (colLabels L k) mass ph) x).2.2 : ℕ) = phX ph x := by
  have hx : ((Enum.equiv x : Fin (Enum.card ((Fin (L + 1) × Fin k) ⊕ Unit))) : ℕ) <
      (L + 1) * k + 1 := (Enum.equiv x).2
  have hpx : phX ph x < B := by
    rcases x with y | u
    · exact hph y
    · exact NeZero.pos B
  simp only [recOfR, Fin.val_ofNat]
  rw [ColS.col_left hm hS, ColS.col_len]
  exact ⟨Nat.mod_eq_of_lt (Nat.lt_succ_of_le (ColS.Fc_le hm hS hx.le)),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (ColS.Fc_le hm hS (by omega)))),
    Nat.mod_eq_of_lt hpx⟩

variable [NeZero k] [NeZero Q]

/-- **The first column word of a family** at an offset in the interval of the label `x`. -/
theorem wordF₁_col (F : PrepFam KW Q B) {mass : Fin (L + 1) × Fin k → ℚ} (hm : ∀ y, 0 ≤ mass y)
    (hS : ∑ y, mass y ≤ 1) (ph : Fin (L + 1) × Fin k → ℕ) (t : Fin Q)
    (x : (Fin (L + 1) × Fin k) ⊕ Unit) (h1 : Fc Q mass (Enum.equiv x) ≤ t)
    (h2 : (t : ℕ) < Fc Q mass ((Enum.equiv x : ℕ) + 1)) :
    wordF₁ F (codeCol (L := L) (K₁ := K₁) (0 : Fin k)) (ampRecs Q (colLabels L k) mass ph)
        (lgC 0) t =
      Fin.append (natBits K₁ (codeV ((L + 1) * k) (Enum.equiv x : ℕ)))
        (F.cw (recOfR Q B (ampRecs Q (colLabels L k) mass ph) x)) := by
  unfold wordF₁
  rw [dite_eq_left (ColS.col_sum hm hS ph)]
  have hl : ivLabel Enum.equiv (ampRecs Q (colLabels L k) mass ph).len (ColS.col_sum hm hS ph) t =
      x :=
    TermS.ivLabel_eq _ _ _ t x (by rw [ColS.col_left hm hS]; exact h1)
      (by rw [ColS.col_left hm hS, ColS.col_len]; omega)
  rw [hl, ColS.codeCol_lgC]

end Bridge

/-! ### The parity words of the blocks -/

section Parity

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- The matrix selected by the block of level `i + 1`: `W` for the kinds below `4`, else `W†`. -/
noncomputable abbrev VsC (i : ℕ) :
    Matrix (Fin (AddrC.kL n i) ⊕ Fin (AddrC.sL n i)) (Fin (AddrC.kL n i) ⊕ Fin (AddrC.sL n i)) QC :=
  (cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i)

/-- The masses of the column records read by the block of level `i + 1`. -/
noncomputable abbrev msC (i : ℕ) : Fin (Prm.L n p + 1) × Fin (AddrC.kL n i) → ℚ :=
  ColZ.cMassZ (k := AddrC.kL n i) (s := AddrC.sL n i) (L := Prm.L n p) (Prm.bR n p) (ZtL a i)
    (VsC (Uin := Uin) a i) (xL a i)

/-- The phase residues of the column records read by the block of level `i + 1`. -/
noncomputable abbrev phC (i : ℕ) : Fin (Prm.L n p + 1) × Fin (AddrC.kL n i) → ℕ :=
  ColZ.cPhZ (k := AddrC.kL n i) (s := AddrC.sL n i) (L := Prm.L n p) (Prm.prec n p) (Prm.bB n p)
    (Prm.bR n p) (ZtL a i) (VsC (Uin := Uin) a i) (xL a i)

/-- **The column records read by the block of level `i + 1`.** -/
noncomputable abbrev recsC (i : ℕ) : Recs ((Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) ⊕ Unit) :=
  ColZ.colRecsZ (k := AddrC.kL n i) (s := AddrC.sL n i) (L := Prm.L n p) (Prm.Q n p)
    (Prm.prec n p) (Prm.bB n p) (Prm.bR n p) (ZtL a i) (VsC (Uin := Uin) a i) (xL a i)

/-- The mask read by the blocks is the mask of the address. -/
theorem mask_hC : ∀ (m : ℕ)
    (hm : m < Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3)),
    GC n p r Uin a m = ((OW.maskW a ⟨m, hm⟩).val : ℤ) := fun m hm => by
  rw [GC_mask a (show m < KMc n p r from hm)]
  have hw : m < OW.width n p r := lt_of_lt_of_le hm (Nat.le_add_right _ _)
  unfold OW.bitAt OW.maskW
  rw [dite_eq_left hw]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The first parity word of the block of level `i + 1`** is the parity of the mask with the
first column word of the wire oracle. -/
theorem par_col1 (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) [NeZero (AddrC.kL n i)] :
    ((dot (wordF₁ (OW.famW n p r) (codeCol (L := Prm.L n p) (K₁ := Prm.K₁ n p)
        (0 : Fin (AddrC.kL n i))) (recsC (Uin := Uin) a i) (lgC (0 : Fin (AddrC.kL n i)))
        (OW.offW a)) (OW.maskW a)).val : ℤ) =
      GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i)) %
        2 := by
  obtain ⟨S, T, hsum, -⟩ := col_setup a hA hi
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
theorem par_col2 (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) [NeZero (AddrC.kL n i)] :
    ((dot (wordF₂ (OW.famW n p r) (decCol (L := Prm.L n p) (K₁ := Prm.K₁ n p)
        (0 : Fin (AddrC.kL n i))) (recsC (Uin := Uin) a i) (OW.labW a)) (OW.maskW a)).val : ℤ) =
      GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i) +
        1) % 2 := by
  obtain ⟨S, T, hsum, -⟩ := col_setup a hA hi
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

/-! ### The output of the stage -/

section Output

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem jW_sq : ((2 ^ OW.jW n : ℕ) : ℤ) * ((2 ^ OW.jW n : ℕ) : ℤ) < 2 ^ (WW n p r - 1) := by
  have hW := WW_ge (n := n) (p := p) (r := r)
  have h3 : 2 ^ OW.jW n * 2 ^ OW.jW n < 2 ^ (WW n p r - 1) := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact_mod_cast h3

/-- **The selection word of level `i + 1`**: the depth indicator, the column bit, and the two
parity words of the block selected by the kind. -/
theorem GC_selv (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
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
  have hl := GC_depth a hA
  have hκ := GC_kind a hA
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

/-- **The output word**: the validity bit times the sum of the selection words. -/
theorem GC_finv : GC n p r Uin a (outC n p r) =
    GC n p r Uin a (KMc n p r) * ∑ i ∈ Finset.range (Prm.J n), GC n p r Uin a (pSel n p r i) := by
  rw [GC_fin a]
  simp only [finE, WExp.eval, sumF_eval]

/-- The output word at an address of depth `i + 1 ≤ J`. -/
theorem GC_out (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) (hd : OW.depthW a = i + 1) :
    GC n p r Uin a (outC n p r) =
      (if Xv a ≤ AddrC.dL n i + Prm.L n p - 1 then 1 else 0) *
        (((if ((OW.kindW a : ℕ) : ℤ) = 0 then 1 else 0) +
            (if ((OW.kindW a : ℕ) : ℤ) = 4 then 1 else 0)) *
            GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i)) +
          ((if ((OW.kindW a : ℕ) : ℤ) = 1 then 1 else 0) +
            (if ((OW.kindW a : ℕ) : ℤ) = 5 then 1 else 0)) *
            GC n p r Uin a
              (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i) + 1)) := by
  rw [GC_finv a, GC_valid a hA, ite_eq_left (by omega), one_mul, Finset.sum_eq_single i]
  · rw [GC_selv a hA hi, hd, ite_eq_left rfl, one_mul, GC_vX a hA hi]
  · intro j hj' hne
    rw [GC_selv a hA (Finset.mem_range.1 hj'), hd, ite_eq_right (by push_cast; omega), zero_mul,
      zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

/-- The column records read by the oracle at a column site are the records read by the block. -/
theorem stage_colIn {i : ℕ} (hx : Xv a < AddrC.kL n i + AddrC.sL n i + Prm.L n p)
    [NeZero (AddrC.kL n i)] :
    (qTreeB (L := Prm.L n p) Exec.RowSelector.onePass (Prm.Q n p) (Prm.prec n p) (Prm.bB n p)
        (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n)
        (i + 1) (WireP.Mh n p r Uin a (i + 1))).1.colIn
        (OW.idxOf (AddrC.kL n i) (AddrC.sL n i) (Prm.L n p) (Xv a) hx) (OW.zAt a (i + 1)) =
      ColZ.colRecsZ (k := AddrC.kL n i) (s := AddrC.sL n i) (L := Prm.L n p) (Prm.Q n p)
        (Prm.prec n p) (Prm.bB n p) (Prm.bR n p) (ZtL a i) (WpL n p r Uin a i) (xL a i) := by
  rw [show xL a i = OW.idxOf (AddrC.kL n i) (AddrC.sL n i) (Prm.L n p) (Xv a) hx from
    dite_eq_left hx, ← ColB.colRecsQB_eq]
  rfl

/-- The column records of the adjoint read by the oracle at a column site. -/
theorem stage_colOut {i : ℕ} (hx : Xv a < AddrC.kL n i + AddrC.sL n i + Prm.L n p)
    [NeZero (AddrC.kL n i)] :
    (qTreeB (L := Prm.L n p) Exec.RowSelector.onePass (Prm.Q n p) (Prm.prec n p) (Prm.bB n p)
        (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n)
        (i + 1) (WireP.Mh n p r Uin a (i + 1))).1.colOut
        (OW.idxOf (AddrC.kL n i) (AddrC.sL n i) (Prm.L n p) (Xv a) hx) (OW.zAt a (i + 1)) =
      ColZ.colRecsZ (k := AddrC.kL n i) (s := AddrC.sL n i) (L := Prm.L n p) (Prm.Q n p)
        (Prm.prec n p) (Prm.bB n p) (Prm.bR n p) (ZtL a i) (WpL n p r Uin a i)ᴴ (xL a i) := by
  rw [show xL a i = OW.idxOf (AddrC.kL n i) (AddrC.sL n i) (Prm.L n p) (Xv a) hx from
    dite_eq_left hx, ← ColB.colRecsQB_eq]
  rfl

set_option maxHeartbeats 1000000 in
/-- **At the column sites the stage outputs the bit of the wire oracle**: at depth `i + 1 ≤ J`
and kind `0`, `1`, `4` or `5`, for every mask, the output word is `oracleBitWire` modulo `2`; at
the column numbers that are not indices of the level both are `0`. -/
theorem col_bit (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) (hd : OW.depthW a = i + 1)
    (hc : (OW.kindW a : ℕ) = 0 ∨ (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨
      (OW.kindW a : ℕ) = 5) :
    OW.oracleBitWire n p r Uin a = ((GC n p r Uin a (outC n p r) : ℤ) : ZMod 2) := by
  have : NeZero (AddrC.kL n i) := ⟨(kL_pos (n := n) i).ne'⟩
  have hout := GC_out a hA hi hd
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
        ← WireT.cast_mod2, ← par_col1 a hA hi, Int.cast_natCast, ZMod.natCast_zmod_val]
    · have hk' : OW.kindW a = 1 := Fin.ext hk
      have hV : VsC (Uin := Uin) a i = WpL n p r Uin a i := by
        show (cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i) = _
        rw [hk]; exact ite_eq_left (by decide)
      have hout' : GC n p r Uin a (outC n p r) =
          GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p)
            (oCo n p r i) + 1) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OW.stageW_c1 _ _ _ _ _ _ _ _ _ _ _ _ hx, stage_colIn a hx, ← hV,
        ← WireT.cast_mod2, ← par_col2 a hA hi, Int.cast_natCast, ZMod.natCast_zmod_val]
    · have hk' : OW.kindW a = 4 := Fin.ext hk
      have hV : VsC (Uin := Uin) a i = (WpL n p r Uin a i)ᴴ := by
        show (cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i) = _
        rw [hk]; exact ite_eq_right (by decide)
      have hout' : GC n p r Uin a (outC n p r) =
          GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p)
            (oCo n p r i)) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OW.stageW_c4 _ _ _ _ _ _ _ _ _ _ _ _ hx, stage_colOut a hx, ← hV,
        ← WireT.cast_mod2, ← par_col1 a hA hi, Int.cast_natCast, ZMod.natCast_zmod_val]
    · have hk' : OW.kindW a = 5 := Fin.ext hk
      have hV : VsC (Uin := Uin) a i = (WpL n p r Uin a i)ᴴ := by
        show (cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i) = _
        rw [hk]; exact ite_eq_right (by decide)
      have hout' : GC n p r Uin a (outC n p r) =
          GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p)
            (oCo n p r i) + 1) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OW.stageW_c5 _ _ _ _ _ _ _ _ _ _ _ _ hx, stage_colOut a hx, ← hV,
        ← WireT.cast_mod2, ← par_col2 a hA hi, Int.cast_natCast, ZMod.natCast_zmod_val]
  · have hd' : 0 < AddrC.kL n i := kL_pos (n := n) i
    rw [ite_eq_right (show ¬ Xv a ≤ AddrC.dL n i + Prm.L n p - 1 by unfold AddrC.dL; omega),
      zero_mul] at hout
    have hc2 : OW.kindW a ≠ 2 ∧ OW.kindW a ≠ 3 :=
      ⟨fun h => by rw [h] at hc; simp at hc, fun h => by rw [h] at hc; simp at hc⟩
    rw [hout, OW.stageW_cX _ _ _ _ _ _ _ _ _ _ _ _ hc2 hx, dot_zero_left, Int.cast_zero]

/-- **Away from the column sites** the output word of the stage is `0`. -/
theorem col_zero (hA : AddrP.Adm n p Uin)
    (h : ¬ (1 ≤ OW.depthW a ∧ OW.depthW a ≤ Prm.J n ∧ ((OW.kindW a : ℕ) = 0 ∨
      (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨ (OW.kindW a : ℕ) = 5))) :
    GC n p r Uin a (outC n p r) = 0 := by
  rw [GC_finv a, GC_valid a hA]
  by_cases hv : OW.depthW a ≤ Prm.J n
  · rw [ite_eq_left hv, one_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [GC_selv a hA (Finset.mem_range.1 hi)]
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
