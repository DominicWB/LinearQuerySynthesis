import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.RowWS
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements

/-! # The corrected row stage on wire addresses: the program, the inputs, the blocks -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireRS

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC Decoder WireR


section ParamFacts

variable (n p r : ℕ)


end ParamFacts


section Params

variable (n p r : ℕ)


end Params


/-! ### The input words -/

section Source

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem GRS_fix : XIsFix (progRS n p r) (GRS n p r Uin a) (nIn n p r) :=
  fix_xletsEval _ _ _ (progRS_ok n p r)

theorem GRS_inp {q : ℕ} (hq : q < nIn n p r) :
    GRS n p r Uin a q = WireP.G n p r Uin a (srcR n p r q) := by
  rw [GRS, xletsEval_lt _ _ _ hq, xR, ite_eq_left hq]

theorem GRS_mask {b : ℕ} (hb : b < KMr n p r) :
    GRS n p r Uin a b = ((OW.bitAt a b).val : ℤ) := by
  have := nIn_ge n p r
  rw [GRS_inp a (by omega), srcR, ite_eq_left hb]
  exact WireP.G_bit a (by unfold WireP.nIn OW.width; unfold KMr at hb; omega)


theorem GRS_lab {b : ℕ} (hb : b < Prm.K₁ n p) :
    GRS n p r Uin a (pLb n p r + b) = ((OW.labW a ⟨b, hb⟩).val : ℤ) := by
  have := nIn_ge n p r
  have hf := (lab_fit (n := n) (p := p) (r := r)).2.2
  rw [GRS_inp a (by unfold pLb; omega), srcR, ite_eq_right (by unfold pLb; omega),
    ite_eq_right (by unfold pLb; omega), ite_eq_right (by unfold pLb; omega),
    ite_eq_right (by unfold pLb; omega), ite_eq_right (by unfold pLb; omega),
    ite_eq_left (by unfold pLb pMb; omega), show pLb n p r + b - pLb n p r = b by omega]
  rw [WireP.G_bit a (by omega)]
  rfl

theorem GRS_mbit {b : ℕ} (hb : b < Prm.K₁ n p) :
    GRS n p r Uin a (pMb n p r + b) = ((OW.bitAt a (OW.pM n p r + b)).val : ℤ) := by
  have := nIn_ge n p r
  have hf := (lab_fit (n := n) (p := p) (r := r)).2.1
  rw [GRS_inp a (by unfold pMb; omega), srcR, ite_eq_right (by unfold pMb; omega),
    ite_eq_right (by unfold pMb; omega), ite_eq_right (by unfold pMb; omega),
    ite_eq_right (by unfold pMb; omega), ite_eq_right (by unfold pMb; omega),
    ite_eq_right (by unfold pMb; omega), ite_eq_left (by unfold pMb pAb; omega),
    show pMb n p r + b - pMb n p r = b by omega]
  exact WireP.G_bit a (by omega)

theorem GRS_abit {b : ℕ} (hb : b < Prm.K₁ n p) :
    GRS n p r Uin a (pAb n p r + b) = ((OW.bitAt a (OW.pA n p r + b)).val : ℤ) := by
  have := nIn_ge n p r
  have hf := (lab_fit (n := n) (p := p) (r := r)).1
  rw [GRS_inp a (by unfold pAb; omega), srcR, ite_eq_right (by unfold pAb; omega),
    ite_eq_right (by unfold pAb; omega), ite_eq_right (by unfold pAb; omega),
    ite_eq_right (by unfold pAb; omega), ite_eq_right (by unfold pAb; omega),
    ite_eq_right (by unfold pAb pMb; omega), ite_eq_right (by unfold pAb; omega),
    ite_eq_left (by unfold pAb; omega), show pAb n p r + b - pAb n p r = b by omega]
  exact WireP.G_bit a (by omega)


end Source

/-! ### The blocks along an address -/

section Blocks

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem GRS_parts :
    XIsFix [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)] (GRS n p r Uin a)
      (nIn n p r) ∧
    XIsFix (blksWS n p r (WWrS n p r) (Prm.J n)) (GRS n p r Uin a) (nIn n p r + 3) ∧
    GRS n p r Uin a (outR n p r) = (finE n p r).eval (GRS n p r Uin a) := by
  have h := GRS_fix (Uin := Uin) a
  have hlen := blksWS_length n p r (WWrS n p r) (Prm.J n)
  unfold progRS at h
  generalize blksWS n p r (WWrS n p r) (Prm.J n) = B at h hlen ⊢
  obtain ⟨h1, h2⟩ := xIsFix_append.1 h
  obtain ⟨h3, h4⟩ := xIsFix_append.1 h2
  refine ⟨h1, h3, ?_⟩
  have := h4 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at this
  rw [show nIn n p r + [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].length +
      B.length = outR n p r by
    rw [show [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].length = 3 from rfl,
      hlen]] at this
  exact this

theorem GRS_preN : GRS n p r Uin a (pN n p r) = (preN n p r).eval (GRS n p r Uin a) := by
  have := (GRS_parts (Uin := Uin) a).1 0 (by simp)
  simpa [XE.eval] using this

theorem GRS_preM : GRS n p r Uin a (pmV n p r) = (preM n p r).eval (GRS n p r Uin a) := by
  have := (GRS_parts (Uin := Uin) a).1 1 (by simp)
  simpa [XE.eval] using this

theorem GRS_preA : GRS n p r Uin a (paV n p r) = (preA n p r).eval (GRS n p r Uin a) := by
  have := (GRS_parts (Uin := Uin) a).1 2 (by simp)
  simpa [XE.eval] using this

theorem GRS_fin : GRS n p r Uin a (outR n p r) = (finE n p r).eval (GRS n p r Uin a) :=
  (GRS_parts (Uin := Uin) a).2.2

theorem blksWS_fix {W : ℕ} {G : ℕ → ℤ} :
    ∀ j, XIsFix (blksWS n p r W j) G (nIn n p r + 3) → ∀ i < j,
      XIsFix (blkWS n p r W i) G (oc n p r i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, h, i, hi => by
    simp only [blksWS] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · exact blksWS_fix j (xIsFix_append.1 h).1 i hi'
    · have := (xIsFix_append.1 h).2
      rwa [blksWS_length] at this

theorem GRS_blk {i : ℕ} (hi : i < Prm.J n) :
    XIsFix (blkWS n p r (WWrS n p r) i) (GRS n p r Uin a) (oc n p r i) :=
  blksWS_fix (Prm.J n) (GRS_parts (Uin := Uin) a).2.1 i hi

/-- The parts of the block of level `i + 1`: the bit of the target, the clamped target, the
register number, the decoder, the row-word block and the selection word. -/
theorem GRS_blkParts {i : ℕ} (hi : i < Prm.J n) :
    GRS n p r Uin a (pv n p r i) = (vrE n p r (WWrS n p r) i).eval (GRS n p r Uin a) ∧
    GRS n p r Uin a (pmR n p r i) = (mrE n p r i).eval (GRS n p r Uin a) ∧
    GRS n p r Uin a (paR n p r i) = (arE n p r i).eval (GRS n p r Uin a) ∧
    GRS n p r Uin a (pq n p r i) = (qrE n p r i).eval (GRS n p r Uin a) ∧
    IsFix ((AddrR.dP n p (WWrS n p r) i).Lev (gB n p r i) (oDe n p r i)) (GRS n p r Uin a)
      (oDe n p r i) ∧
    XIsFix (rowBS n p r (WWrS n p r) i) (GRS n p r Uin a) (oRw n p r i) ∧
    GRS n p r Uin a (pSel n p r i) = (selE n p r (WWrS n p r) i).eval (GRS n p r Uin a) := by
  have h := GRS_blk (Uin := Uin) a hi
  have hlen := RwW.RowWS_length (rP n p r (WWrS n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i)
    ((AddrR.dP n p (WWrS n p r) i).pSd (oDe n p r i))
    ((AddrR.dP n p (WWrS n p r) i).oU (oDe n p r i))
    ((AddrR.dP n p (WWrS n p r) i).pOk (oDe n p r i)) (oRw n p r i)
  have hdl := DecC.DPar.Lev_length (AddrR.dP n p (WWrS n p r) i) (gB n p r i) (oDe n p r i)
  rw [nRW_eq] at hlen
  unfold blkWS at h
  rw [show rowBS n p r (WWrS n p r) i = RwW.RowWS (rP n p r (WWrS n p r) i) (Prm.qQ n p) r
      (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i)
      ((AddrR.dP n p (WWrS n p r) i).pSd (oDe n p r i))
      ((AddrR.dP n p (WWrS n p r) i).oU (oDe n p r i))
      ((AddrR.dP n p (WWrS n p r) i).pOk (oDe n p r i)) (oRw n p r i) from rfl] at h ⊢
  generalize RwW.RowWS (rP n p r (WWrS n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i)
    ((AddrR.dP n p (WWrS n p r) i).pSd (oDe n p r i))
    ((AddrR.dP n p (WWrS n p r) i).oU (oDe n p r i))
    ((AddrR.dP n p (WWrS n p r) i).pOk (oDe n p r i)) (oRw n p r i) = B at h hlen ⊢
  generalize (AddrR.dP n p (WWrS n p r) i).Lev (gB n p r i) (oDe n p r i) = Dl at h hdl ⊢
  obtain ⟨h1, h2⟩ := xIsFix_append.1 h
  obtain ⟨h3, h4⟩ := xIsFix_append.1 h2
  obtain ⟨h5, h6⟩ := xIsFix_append.1 h4
  have e1 : oc n p r i + [XE.e (vrE n p r (WWrS n p r) i), XE.e (mrE n p r i),
      XE.e (arE n p r i), XE.e (qrE n p r i)].length = oDe n p r i := rfl
  have e2 : oDe n p r i + (Dl.map XE.e).length = oRw n p r i := by
    rw [List.length_map, hdl, AddrR.nLev_eq]
  rw [e1] at h3 h4
  rw [e1, e2] at h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, h5, ?_⟩
  · have := h1 0 (by simp); simpa [XE.eval] using this
  · have := h1 1 (by simp); simpa [XE.eval] using this
  · have := h1 2 (by simp); simpa [XE.eval] using this
  · have := h1 3 (by simp); simpa [XE.eval] using this
  · intro j hj
    have := h3 j (by rw [List.length_map]; exact hj)
    simpa only [List.getElem_map, XE.eval] using this
  · have := h6 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero, hlen] at this
    exact this

theorem fld_evalS {o K b0 : ℕ}
    (hb : ∀ b < K, GRS n p r Uin a (o + b) = ((OW.bitAt a (b0 + b)).val : ℤ)) :
    (WireP.fldE o K).eval (GRS n p r Uin a) = (OW.fieldV a b0 K : ℤ) := by
  unfold WireP.fldE OW.fieldV
  rw [sumF_eval, bitsNat_eq_sum, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => (WExp.mul (cst (2 ^ i)) (var (o + i))).eval
      (GRS n p r Uin a)) K]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [WExp.eval]
  rw [hb i i.2]
  push_cast; ring

theorem GRS_N : GRS n p r Uin a (pN n p r) = (bitsNat (OW.labW a) : ℤ) := by
  rw [GRS_preN a, preN]
  have := fld_evalS (Uin := Uin) a (o := pLb n p r) (K := Prm.K₁ n p) (b0 := OW.pLb n p r)
    fun b hb => by
      rw [GRS_lab a hb]; rfl
  rw [this]
  rfl

theorem GRS_M : GRS n p r Uin a (pmV n p r) = (Mv a : ℤ) := by
  rw [GRS_preM a, preM]
  exact fld_evalS (Uin := Uin) a fun b hb => GRS_mbit a hb

theorem GRS_A : GRS n p r Uin a (paV n p r) = (Av a : ℤ) := by
  rw [GRS_preA a, preA]
  exact fld_evalS (Uin := Uin) a fun b hb => GRS_abit a hb

theorem K1_ltS : Prm.K₁ n p < WWrS n p r - 1 := by
  have h := WWrS_big n p r
  have : Prm.K₁ n p ≤ Aqw n p r := by unfold Aqw; omega
  omega

/-- **The bit of the target of level `i + 1`.** -/
theorem GRS_v {i : ℕ} (hi : i < Prm.J n) :
    GRS n p r Uin a (pv n p r i) = if tOK a i then 1 else 0 := by
  have hK := K1_ltS (n := n) (p := p) (r := r)
  have hX := AddrR.X_le n p hi
  have hk1 := kL_pos (n := n) i
  have hM : Mv a < 2 ^ Prm.K₁ n p := OW.fieldV_lt a _ _
  have hAv : Av a < 2 ^ Prm.K₁ n p := OW.fieldV_lt a _ _
  have hks : AddrR.kL n i = AddrC.kL n i := rfl
  have e1 : (sub (cst (Prm.L n p : ℤ)) (var (pmV n p r))).eval (GRS n p r Uin a) =
      (Prm.L n p : ℤ) - (Mv a : ℤ) := by simp only [WExp.eval, GRS_M a]
  have e2 : (sub (cst ((AddrC.kL n i - 1 : ℕ) : ℤ)) (var (paV n p r))).eval (GRS n p r Uin a) =
      ((AddrC.kL n i - 1 : ℕ) : ℤ) - (Av a : ℤ) := by simp only [WExp.eval, GRS_A a]
  have b1 : |(sub (cst (Prm.L n p : ℤ)) (var (pmV n p r))).eval (GRS n p r Uin a)| ≤
      2 ^ Prm.K₁ n p := by
    rw [e1, abs_le]
    have h1 : (Mv a : ℤ) < 2 ^ Prm.K₁ n p := by exact_mod_cast hM
    have h2 : (Prm.L n p : ℤ) ≤ 2 ^ Prm.K₁ n p := by
      exact_mod_cast (show Prm.L n p ≤ 2 ^ Prm.K₁ n p by omega)
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (Mv a),
      Nat.cast_nonneg (α := ℤ) (Prm.L n p)]
  have b2 : |(sub (cst ((AddrC.kL n i - 1 : ℕ) : ℤ)) (var (paV n p r))).eval
      (GRS n p r Uin a)| ≤ 2 ^ Prm.K₁ n p := by
    rw [e2, abs_le]
    have h1 : (Av a : ℤ) < 2 ^ Prm.K₁ n p := by exact_mod_cast hAv
    have h2 : ((AddrC.kL n i - 1 : ℕ) : ℤ) ≤ 2 ^ Prm.K₁ n p := by
      exact_mod_cast (show AddrC.kL n i - 1 ≤ 2 ^ Prm.K₁ n p by omega)
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (Av a),
      Nat.cast_nonneg (α := ℤ) (AddrC.kL n i - 1)]
  rw [(GRS_blkParts (Uin := Uin) a hi).1, vrE]
  simp only [WExp.eval]
  rw [geZ_val hK b1, geZ_val hK b2, e1, e2]
  unfold tOK
  by_cases h1 : Mv a ≤ Prm.L n p
  · have c1 : (0 : ℤ) ≤ (Prm.L n p : ℤ) - (Mv a : ℤ) := by omega
    by_cases h2 : Av a < AddrC.kL n i
    · have c2 : (0 : ℤ) ≤ ((AddrC.kL n i - 1 : ℕ) : ℤ) - (Av a : ℤ) := by omega
      simp only [c1, c2, h1, h2, and_self, ite_true, mul_one]
    · have c2 : ¬ (0 : ℤ) ≤ ((AddrC.kL n i - 1 : ℕ) : ℤ) - (Av a : ℤ) := by omega
      simp only [c1, c2, h1, h2, and_false, ite_true, ite_false, mul_zero]
  · have c1 : ¬ (0 : ℤ) ≤ (Prm.L n p : ℤ) - (Mv a : ℤ) := by omega
    simp only [c1, h1, false_and, ite_false, zero_mul]

theorem GRS_mR {i : ℕ} (hi : i < Prm.J n) :
    GRS n p r Uin a (pmR n p r i) = (mRv a i : ℤ) := by
  rw [(GRS_blkParts (Uin := Uin) a hi).2.1, mrE]
  simp only [WExp.eval]
  rw [GRS_v (Uin := Uin) a hi, GRS_M a]
  split_ifs <;> simp

theorem GRS_aR {i : ℕ} (hi : i < Prm.J n) :
    GRS n p r Uin a (paR n p r i) = (aRv a i : ℤ) := by
  rw [(GRS_blkParts (Uin := Uin) a hi).2.2.1, arE]
  simp only [WExp.eval]
  rw [GRS_v (Uin := Uin) a hi, GRS_A a]
  split_ifs <;> simp


end Blocks

/-! ### The decoder of a level -/

section Dec

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem Rl_ltS {i : ℕ} (hi : i < Prm.J n) :
    DecC.DPar.LIn.Rl (AddrR.dP n p (WWrS n p r) i) <
      2 ^ ((AddrR.dP n p (WWrS n p r) i).W - 1) := by
  have h := AddrR.XL_le (n := n) (p := p) hi (WWrS n p r)
  have hW := WWrS_big n p r
  have hA : Prm.L n p + fieldDeg n ≤ Aqw n p r := by unfold Aqw; omega
  show 128 * ((AddrR.dP n p (WWrS n p r) i).XL + 2) * ((AddrR.dP n p (WWrS n p r) i).XL + 2) <
    2 ^ (WWrS n p r - 1)
  calc 128 * ((AddrR.dP n p (WWrS n p r) i).XL + 2) * ((AddrR.dP n p (WWrS n p r) i).XL + 2)
      ≤ 2 ^ 7 * 2 ^ (Prm.L n p + fieldDeg n + 3) * 2 ^ (Prm.L n p + fieldDeg n + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h) h
    _ = 2 ^ (2 * (Prm.L n p + fieldDeg n) + 13) := by rw [← pow_add, ← pow_add]; congr 1; ring
    _ < 2 ^ (WWrS n p r - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)


end Dec

/-! ### The row-word block of a level -/

section Row

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)


end Row

end WireRS

end Refined

end LinearQuerySynthesis
