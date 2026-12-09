/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireRowS
import LinearQuerySynthesis.Refined.WireColO

set_option linter.unusedSectionVars false

/-!
# The row stage on wire addresses: the output

* `OW.stageW_c2`, `OW.stageW_c3`, `OW.stageW_rX`: the stage words of the row kinds; they read the
  target `(m, a)` of the address, and are `0` when it is out of range.
* `recOfR_row`, `wordF₁_row`: the fields of the record of a row label, and the first row word of a
  family.
* `par_row1`, `par_row2`: the two parity words of the row-word block of level `i + 1` are the
  parities of the mask with the two row words of `oracleBitWire` (binary record fields and
  coefficient fields) of the erasure records of the clamped target.
* **`row_bit`**: at the row sites (depth `i + 1 ≤ J`, kind `2` or `3`) the output word of the stage
  is the wire oracle bit modulo `2`, for every mask; this includes the targets out of range, where
  both are `0`.
* **`row_zero`**: at every other address the output word of the stage is `0`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

namespace OW

/-! ### The stage words of the row kinds -/

section StageRow

variable {KW Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) (L m K₁ : ℕ) {d s' : ℕ}
  [NeZero d] (o : StageOut L m d s')
  (rr : BGrid L m × (Fin (L + 1) × Fin d) → Recs (TgR L s' (Fin d))) (z : BGrid L m)
  (x mm aa : ℕ) (off : Fin Q) (lab : Fin K₁ → ZMod 2)

theorem stageW_c2 (hm : mm < L + 1) (ha : aa < d) :
    stageW F L m K₁ o rr z x mm aa off lab 2 =
      wordF₁ F (codeRow (L := L) (s := s') (K₁ := K₁) (0 : Fin d)) (rr (z, (⟨mm, hm⟩, ⟨aa, ha⟩)))
        id off := by
  simp only [stageW, show (mm < L + 1 ∧ aa < d) from ⟨hm, ha⟩]
  simp only [stageWordRF, id, show ¬((2 : Fin 8) = 0) from by decide,
    show ¬((2 : Fin 8) = 1) from by decide, ite_false, ite_true]
  rfl

theorem stageW_c3 (hm : mm < L + 1) (ha : aa < d) :
    stageW F L m K₁ o rr z x mm aa off lab 3 =
      wordF₂ F (decRow (L := L) (s := s') (K₁ := K₁) (0 : Fin d)) (rr (z, (⟨mm, hm⟩, ⟨aa, ha⟩)))
        lab := by
  simp only [stageW, show (mm < L + 1 ∧ aa < d) from ⟨hm, ha⟩]
  simp only [stageWordRF, id, show ¬((3 : Fin 8) = 0) from by decide,
    show ¬((3 : Fin 8) = 1) from by decide, show ¬((3 : Fin 8) = 2) from by decide, ite_false,
    ite_true]
  rfl

/-- The stage word of a row kind is `0` when the target is out of range. -/
theorem stageW_rX {c : Fin 8} (hc : c = 2 ∨ c = 3) (h : ¬ (mm < L + 1 ∧ aa < d)) :
    stageW F L m K₁ o rr z x mm aa off lab c = 0 := by
  simp only [stageW, hc, h, ite_true, ite_false]

end StageRow

end OW

end Bin

namespace WireR

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

/-! ### The row words of a family -/

section Bridge

variable {L nR s k K₁ KW Q B : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] (Kc : Code 𝔽 s nR)
  [NeZero k] [NeZero B]

/-- The fields of the record of a row label: the floor, the length and the phase residue `0`. -/
theorem recOfR_row (t : BGrid L nR × (Fin (L + 1) × Fin k)) (x : TgR L s (Fin k)) :
    ((recOfR Q B (rowRecsB Kc Q t) x).1 : ℕ) = RowSB.Fl Kc Q t (Enum.equiv x) ∧
      ((recOfR Q B (rowRecsB Kc Q t) x).2.1 : ℕ) =
        RowSB.Fl Kc Q t ((Enum.equiv x : ℕ) + 1) - RowSB.Fl Kc Q t (Enum.equiv x) ∧
      ((recOfR Q B (rowRecsB Kc Q t) x).2.2 : ℕ) = 0 := by
  have hx : ((Enum.equiv x : Fin (Enum.card (TgR L s (Fin k)))) : ℕ) < k + s + L :=
    (Enum.equiv x).2
  have hl : RowSB.Fl Kc Q t (Enum.equiv x) ≤ Q := RowSB.flI_le Kc t Q hx.le
  have hr : RowSB.Fl Kc Q t ((Enum.equiv x : ℕ) + 1) ≤ Q := RowSB.flI_le Kc t Q (by omega)
  simp only [recOfR, Fin.val_ofNat]
  rw [RowSB.row_left, RowSB.row_len]
  exact ⟨Nat.mod_eq_of_lt (Nat.lt_succ_of_le hl),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans hr)), Nat.zero_mod _⟩

variable [NeZero Q]

/-- **The first row word of a family** at an offset in the interval of the label `x`. -/
theorem wordF₁_row (F : PrepFam KW Q B) (t : BGrid L nR × (Fin (L + 1) × Fin k)) (off : Fin Q)
    (x : TgR L s (Fin k)) (h1 : RowSB.Fl Kc Q t (Enum.equiv x) ≤ off)
    (h2 : (off : ℕ) < RowSB.Fl Kc Q t ((Enum.equiv x : ℕ) + 1)) :
    wordF₁ F (codeRow (L := L) (s := s) (K₁ := K₁) (0 : Fin k)) (rowRecsB Kc Q t) id off =
      Fin.append (natBits K₁ (Enum.equiv x : ℕ)) (F.cw (recOfR Q B (rowRecsB Kc Q t) x)) := by
  unfold wordF₁
  rw [dite_eq_left (RowSB.row_sum Kc t)]
  have hl : ivLabel Enum.equiv (rowRecsB Kc Q t).len (RowSB.row_sum Kc t) off = x :=
    TermS.ivLabel_eq _ _ _ off x (by rw [RowSB.row_left]; exact h1)
      (by rw [RowSB.row_left, RowSB.row_len]; omega)
  rw [hl]
  simp only [id, RowS.codeRow_zero]

end Bridge

/-! ### The parity words of the blocks -/

section Parity

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- The mask read by the blocks is the mask of the address. -/
theorem mask_hR : ∀ (m : ℕ)
    (hm : m < Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3)),
    GR n p r Uin a m = ((OW.maskW a ⟨m, hm⟩).val : ℤ) := fun m hm => by
  rw [GR_mask a (show m < KMr n p r from hm)]
  have hw : m < OW.width n p r := lt_of_lt_of_le hm (Nat.le_add_right _ _)
  unfold OW.bitAt OW.maskW
  rw [dite_eq_left hw]
  rfl

/-- The erasure records of the clamped target of level `i + 1`. -/
noncomputable abbrev recsR (i : ℕ) : Recs (TgR (Prm.L n p) (AddrR.sL n i) (Fin (AddrC.kL n i))) :=
  rowRecsB (PrmB.Kf n (AddrR.sL n i)) (Prm.Q n p) (tW a i)

set_option maxHeartbeats 1000000 in
/-- **The first parity word of the block of level `i + 1`** is the parity of the mask with the
first row word of the wire oracle. -/
theorem par_row1 (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) [NeZero (AddrC.kL n i)] :
    ((dot (wordF₁ (OW.famW n p r) (codeRow (L := Prm.L n p) (s := AddrR.sL n i)
        (K₁ := Prm.K₁ n p) (0 : Fin (AddrC.kL n i))) (recsR a i) id (OW.offW a))
        (OW.maskW a)).val : ℤ) =
      GR n p r Uin a (RwW.oPW (rP n p r (WWr n p r) i) (Prm.qQ n p) (Prm.bB n p) (oRw n p r i)) %
        2 := by
  have S := row_setup a hA hi
  obtain ⟨x₁, V⟩ := row_valid a i (WWr n p r)
  obtain ⟨-, -, hoff, -⟩ := qR_fields a (WWr n p r) i
  have hP := S.row1W V.hx₁ V.hsel (V.hFQ _ V.hx₁)
  have hsel := (V.hsel x₁ V.hx₁).2 rfl
  simp only [row_FN a i] at hP hsel
  have hX : (rP n p r (WWr n p r) i).X = AddrC.kL n i + AddrR.sL n i + Prm.L n p := rfl
  have hx₁ : x₁ < Enum.card (TgR (Prm.L n p) (AddrR.sL n i) (Fin (AddrC.kL n i))) := by
    rw [RowS.card_tgR, ← hX]; exact V.hx₁
  have hxe : ((Enum.equiv (Enum.equiv.symm ⟨x₁, hx₁⟩ :
      TgR (Prm.L n p) (AddrR.sL n i) (Fin (AddrC.kL n i))) : Fin _) : ℕ) = x₁ := by
    rw [Equiv.apply_symm_apply]
  have h1 : RowSB.Fl (PrmB.Kf n (AddrR.sL n i)) (Prm.Q n p) (tW a i)
      (Enum.equiv (Enum.equiv.symm ⟨x₁, hx₁⟩ :
        TgR (Prm.L n p) (AddrR.sL n i) (Fin (AddrC.kL n i)))) ≤ (OW.offW a : ℕ) := by
    rw [hxe, ← hoff]; exact hsel.1
  have h2 : ((OW.offW a : Fin _) : ℕ) < RowSB.Fl (PrmB.Kf n (AddrR.sL n i)) (Prm.Q n p) (tW a i)
      ((Enum.equiv (Enum.equiv.symm ⟨x₁, hx₁⟩ :
        TgR (Prm.L n p) (AddrR.sL n i) (Fin (AddrC.kL n i))) : ℕ) + 1) := by
    rw [hxe, ← hoff]; exact hsel.2
  have hw := wordF₁_row (K₁ := Prm.K₁ n p) (PrmB.Kf n (AddrR.sL n i)) (OW.famW n p r) (tW a i)
    (OW.offW a) _ h1 h2
  rw [hxe] at hw
  obtain ⟨r1, r2, r3⟩ := recOfR_row (Q := Prm.Q n p) (B := Prm.B n p) (PrmB.Kf n (AddrR.sL n i))
    (tW a i) (Enum.equiv.symm ⟨x₁, hx₁⟩)
  rw [hxe] at r1 r2
  rw [recsR, hw]
  refine (WireT.dot_cw' (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r)
    (β := Prm.D n p + 3) _ _ r1 r2 r3 (OW.maskW a) (GR n p r Uin a) (mask_hR a)).trans ?_
  rw [hP, Prm.bsum_zero, add_zero]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The second parity word of the block of level `i + 1`** is the parity of the mask with the
second row word of the wire oracle. -/
theorem par_row2 (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) [NeZero (AddrC.kL n i)] :
    ((dot (wordF₂ (OW.famW n p r) (decRow (L := Prm.L n p) (s := AddrR.sL n i)
        (K₁ := Prm.K₁ n p) (0 : Fin (AddrC.kL n i))) (recsR a i) (OW.labW a))
        (OW.maskW a)).val : ℤ) =
      GR n p r Uin a (RwW.oPW (rP n p r (WWr n p r) i) (Prm.qQ n p) (Prm.bB n p) (oRw n p r i) +
        1) % 2 := by
  have S := row_setup a hA hi
  obtain ⟨x₁, V⟩ := row_valid a i (WWr n p r)
  obtain ⟨-, -, -, hlb⟩ := qR_fields a (WWr n p r) i
  have hP := S.row2W V.hm2 (V.hFQ _ S.rin.x2_lt)
  simp only [row_FN a i] at hP
  have hk0 : 0 < AddrC.kL n i := kL_pos (n := n) i
  have hX : (rP n p r (WWr n p r) i).X = AddrC.kL n i + AddrR.sL n i + Prm.L n p := rfl
  have hx2 : RwC.RPar.x2N (rP n p r (WWr n p r) i) (qRv a i) =
      if bitsNat (OW.labW a) < AddrC.kL n i + AddrR.sL n i + Prm.L n p then bitsNat (OW.labW a)
      else 0 := by
    unfold RwC.RPar.x2N
    rw [hlb, hX]
    split_ifs <;> first | rfl | omega
  rw [hx2] at hP
  have hdec : ((Enum.equiv (decRow (L := Prm.L n p) (s := AddrR.sL n i) (K₁ := Prm.K₁ n p)
      (0 : Fin (AddrC.kL n i)) (OW.labW a)) : Fin _) : ℕ) =
      if bitsNat (OW.labW a) < AddrC.kL n i + AddrR.sL n i + Prm.L n p then bitsNat (OW.labW a)
      else 0 := RowS.decRow_zero _
  obtain ⟨r1, r2, r3⟩ := recOfR_row (Q := Prm.Q n p) (B := Prm.B n p) (PrmB.Kf n (AddrR.sL n i))
    (tW a i) (decRow (L := Prm.L n p) (s := AddrR.sL n i) (K₁ := Prm.K₁ n p)
      (0 : Fin (AddrC.kL n i)) (OW.labW a))
  rw [hdec] at r1 r2
  have hw : wordF₂ (OW.famW n p r) (decRow (L := Prm.L n p) (s := AddrR.sL n i)
        (K₁ := Prm.K₁ n p) (0 : Fin (AddrC.kL n i))) (recsR a i) (OW.labW a) =
      Fin.append (natBits (Prm.K₁ n p) 0)
        ((OW.famW n p r).cw (recOfR (Prm.Q n p) (Prm.B n p) (recsR a i)
          (decRow (L := Prm.L n p) (s := AddrR.sL n i) (K₁ := Prm.K₁ n p)
            (0 : Fin (AddrC.kL n i)) (OW.labW a)))) := by
    rw [wordF₂, natBits_zero_word]
  rw [hw]
  refine (WireT.dot_cw' (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r)
    (β := Prm.D n p + 3) _ _ r1 r2 r3 (OW.maskW a) (GR n p r Uin a) (mask_hR a)).trans ?_
  rw [hP]
  simp only [Prm.bsum_zero, zero_add, add_zero]
  rfl

end Parity

/-! ### The output of the stage -/

section Output

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem jW_sqR : ((2 ^ OW.jW n : ℕ) : ℤ) * ((2 ^ OW.jW n : ℕ) : ℤ) < 2 ^ (WWr n p r - 1) := by
  have hW := WWr_ge n p r
  have h3 : 2 ^ OW.jW n * 2 ^ OW.jW n < 2 ^ (WWr n p r - 1) := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact_mod_cast h3

/-- **The selection word of level `i + 1`**: the depth indicator, the bit of the target, and the
two parity words of the block selected by the kind. -/
theorem GR_selv (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GR n p r Uin a (pSel n p r i) =
      (if (OW.depthW a : ℤ) = ((i + 1 : ℕ) : ℤ) then 1 else 0) * GR n p r Uin a (pv n p r i) *
        ((if ((OW.kindW a : ℕ) : ℤ) = 2 then 1 else 0) *
            GR n p r Uin a (RwW.oPW (rP n p r (WWr n p r) i) (Prm.qQ n p) (Prm.bB n p)
              (oRw n p r i)) +
          (if ((OW.kindW a : ℕ) : ℤ) = 3 then 1 else 0) *
            GR n p r Uin a (RwW.oPW (rP n p r (WWr n p r) i) (Prm.qQ n p) (Prm.bB n p)
              (oRw n p r i) + 1)) := by
  have hW := WWr_ge n p r
  have hd : OW.depthW a < 2 ^ OW.jW n := OW.fieldV_lt a _ _
  have hJ := WireP.J_lt_jW (n := n)
  have hk8 : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
  have hl := GR_depth a hA
  have hκ := GR_kind a hA
  have hXd : (1 : ℤ) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hd0 : 0 ≤ GR n p r Uin a (KMr n p r + 1) := by rw [hl]; positivity
  have hd1 : GR n p r Uin a (KMr n p r + 1) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by
    rw [hl]; exact_mod_cast hd.le
  have hk0 : 0 ≤ GR n p r Uin a (KMr n p r + 2) := by rw [hκ]; positivity
  have hk1 : GR n p r Uin a (KMr n p r + 2) ≤ ((8 : ℕ) : ℤ) := by
    rw [hκ]; exact_mod_cast hk8.le
  have h8 : ((8 : ℕ) : ℤ) * ((8 : ℕ) : ℤ) < 2 ^ (WWr n p r - 1) := by
    have h : (2 : ℤ) ^ 7 ≤ 2 ^ (WWr n p r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast; linarith
  obtain ⟨e1, -⟩ := AddrC.eqE_vc (W := WWr n p r) (c := ((i + 1 : ℕ) : ℤ)) hd0 hd1
    (by positivity) (by exact_mod_cast (show i + 1 ≤ 2 ^ OW.jW n by omega)) hXd
    (jW_sqR (n := n) (p := p) (r := r))
  obtain ⟨e2, -⟩ := AddrC.eqE_vc (W := WWr n p r) (c := 2) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  obtain ⟨e3, -⟩ := AddrC.eqE_vc (W := WWr n p r) (c := 3) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  rw [(GR_blkParts (Uin := Uin) a hi).2.2.2.2.2.2]
  simp only [selE, kd2, kd3, WExp.eval]
  rw [e1, e2, e3, hl, hκ]

/-- **The output word**: the validity bit times the sum of the selection words. -/
theorem GR_finv : GR n p r Uin a (outR n p r) =
    GR n p r Uin a (KMr n p r) * ∑ i ∈ Finset.range (Prm.J n), GR n p r Uin a (pSel n p r i) := by
  rw [GR_fin a]
  simp only [finE, WExp.eval, sumF_eval]

/-- The output word at an address of depth `i + 1 ≤ J`. -/
theorem GR_out (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) (hd : OW.depthW a = i + 1) :
    GR n p r Uin a (outR n p r) =
      (if tOK a i then 1 else 0) *
        ((if ((OW.kindW a : ℕ) : ℤ) = 2 then 1 else 0) *
            GR n p r Uin a (RwW.oPW (rP n p r (WWr n p r) i) (Prm.qQ n p) (Prm.bB n p)
              (oRw n p r i)) +
          (if ((OW.kindW a : ℕ) : ℤ) = 3 then 1 else 0) *
            GR n p r Uin a (RwW.oPW (rP n p r (WWr n p r) i) (Prm.qQ n p) (Prm.bB n p)
              (oRw n p r i) + 1)) := by
  rw [GR_finv a, GR_valid a hA, ite_eq_left (by omega), one_mul, Finset.sum_eq_single i]
  · rw [GR_selv a hA hi, hd, ite_eq_left rfl, one_mul, GR_v (Uin := Uin) a hi]
  · intro j hj' hne
    rw [GR_selv a hA (Finset.mem_range.1 hj'), hd, ite_eq_right (by push_cast; omega), zero_mul,
      zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

set_option maxHeartbeats 1000000 in
/-- **At the row sites the stage outputs the bit of the wire oracle**: at depth `i + 1 ≤ J` and
kind `2` or `3`, for every mask, the output word is `oracleBitWire` modulo `2`; at the targets
`(m, a)` out of range both are `0`. -/
theorem row_bit (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) (hd : OW.depthW a = i + 1)
    (hc : (OW.kindW a : ℕ) = 2 ∨ (OW.kindW a : ℕ) = 3) :
    OW.oracleBitWire n p r Uin a = ((GR n p r Uin a (outR n p r) : ℤ) : ZMod 2) := by
  have : NeZero (AddrC.kL n i) := ⟨by have := kL_pos (n := n) i; omega⟩
  have hout := GR_out a hA hi hd
  rw [OW.oracleBitWire_stage Uin a hi hd]
  by_cases ht : tOK a i
  · rw [ite_eq_left ht, one_mul] at hout
    have hm : Mv a < Prm.L n p + 1 := Nat.lt_succ_of_le ht.1
    have ha : Av a < AddrC.kL n i := ht.2
    have e1 : mRv a i = Mv a := ite_eq_left ht
    have e2 : aRv a i = Av a := ite_eq_left ht
    have htW' : ((OW.zAt a (i + 1), (⟨Mv a, hm⟩, ⟨Av a, ha⟩)) :
        BGrid (Prm.L n p) (fieldDeg n) × (Fin (Prm.L n p + 1) × Fin (AddrC.kL n i))) = tW a i :=
      Prod.ext rfl (Prod.ext (Fin.ext e1.symm) (Fin.ext e2.symm))
    have htW : PrmB.RR n p (Prm.s n (i + 1)) (dimR (Prm.d₀ n) (Prm.s n) i)
        (OW.zAt a (i + 1), (⟨Mv a, hm⟩, ⟨Av a, ha⟩)) = recsR a i := by
      rw [htW']; rfl
    rcases hc with hk | hk
    · have hk' : OW.kindW a = 2 := Fin.ext hk
      have hout' : GR n p r Uin a (outR n p r) =
          GR n p r Uin a (RwW.oPW (rP n p r (WWr n p r) i) (Prm.qQ n p) (Prm.bB n p)
            (oRw n p r i)) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OW.stageW_c2 _ _ _ _ _ _ _ _ _ _ _ _ hm ha, htW, ← WireT.cast_mod2,
        ← par_row1 a hA hi, Int.cast_natCast, ZMod.natCast_zmod_val]
    · have hk' : OW.kindW a = 3 := Fin.ext hk
      have hout' : GR n p r Uin a (outR n p r) =
          GR n p r Uin a (RwW.oPW (rP n p r (WWr n p r) i) (Prm.qQ n p) (Prm.bB n p)
            (oRw n p r i) + 1) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OW.stageW_c3 _ _ _ _ _ _ _ _ _ _ _ _ hm ha, htW, ← WireT.cast_mod2,
        ← par_row2 a hA hi, Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [ite_eq_right ht, zero_mul] at hout
    have hc23 : OW.kindW a = 2 ∨ OW.kindW a = 3 := hc.imp Fin.ext Fin.ext
    have hn : ¬ (Mv a < Prm.L n p + 1 ∧ Av a < dimR (Prm.d₀ n) (Prm.s n) i) := fun h =>
      ht ⟨Nat.lt_succ_iff.1 h.1, h.2⟩
    rw [hout, OW.stageW_rX _ _ _ _ _ _ _ _ _ _ _ _ hc23 hn, dot_zero_left, Int.cast_zero]

/-- **Away from the row sites** the output word of the stage is `0`. -/
theorem row_zero (hA : AddrP.Adm n p Uin)
    (h : ¬ (1 ≤ OW.depthW a ∧ OW.depthW a ≤ Prm.J n ∧
      ((OW.kindW a : ℕ) = 2 ∨ (OW.kindW a : ℕ) = 3))) :
    GR n p r Uin a (outR n p r) = 0 := by
  rw [GR_finv a, GR_valid a hA]
  by_cases hv : OW.depthW a ≤ Prm.J n
  · rw [ite_eq_left hv, one_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [GR_selv a hA (Finset.mem_range.1 hi)]
    by_cases hj : (OW.depthW a : ℤ) = ((i + 1 : ℕ) : ℤ)
    · have hj' : OW.depthW a = i + 1 := by exact_mod_cast hj
      have hk : ¬ ((OW.kindW a : ℕ) = 2 ∨ (OW.kindW a : ℕ) = 3) := fun hk => h ⟨by omega, hv, hk⟩
      rw [ite_eq_right (show ¬ (((OW.kindW a : ℕ) : ℤ) = 2) by omega),
        ite_eq_right (show ¬ (((OW.kindW a : ℕ) : ℤ) = 3) by omega)]
      ring
    · rw [ite_eq_right hj, zero_mul, zero_mul]
  · rw [ite_eq_right hv, zero_mul]

end Output

end WireR

end Refined

end LinearQuerySynthesis
