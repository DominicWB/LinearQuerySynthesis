/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireRowV

set_option linter.unusedSectionVars false

/-!
# The row stage on wire addresses: the blocks along an address

* `GR_parts`, `GR_blk`, `GR_blkParts`: the values of the blocks;
* `GR_N`, `GR_M`, `GR_A`: the label number, the degree and the index of the address;
  `GR_v`, `GR_mR`, `GR_aR`, `GR_q`: the bit of the target, the clamped target and the register
  number; `qR_fields`: the row-word block reads the clamped target, the offset and the label word
  back from it;
* `dec_LIn`: the inputs of the decoder of level `i + 1` (the grid point `z_{i+1}` of the history);
* **`row_setup`**: the inputs `RwW.RWIn` of the row-word block with binary coefficient records of
  level `i + 1`, and the conditions of valid records; `row_FN`: its floors are those of the erasure
  records `rowRecsB` of the clamped target `tW`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WireR

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC Decoder

/-! ### Facts on the parameters -/

section ParamFacts

variable (n p r : ℕ)

theorem pow_Aq {e : ℕ} (he : e ≤ Aqw n p r) : 2 ^ e ≤ 2 ^ Aqw n p r :=
  Nat.pow_le_pow_right (by norm_num) he

theorem cWBw_pos : 0 < cWBw n p r := by unfold cWBw; positivity

theorem cWBw_le : cWBw n p r ≤ 2 ^ Aqw n p r := by
  unfold cWBw; exact pow_Aq n p r (by unfold Aqw; omega)

theorem WWr_ge : tDw n p r * (11 * Prm.L n p + 26) + 2 * Prm.J n + 4 * OW.jW n + 64 ≤ WWr n p r := by
  unfold WWr; omega

/-- The word length bounds `2 A_q + 13`. -/
theorem WWr_big : 2 * Aqw n p r + 13 < WWr n p r - 1 := by
  have h1 := WWr_ge n p r
  have h2 : 26 * tDw n p r ≤ tDw n p r * (11 * Prm.L n p + 26) := by nlinarith
  have h3 : tDw n p r = 2 * Aqw n p r + 2 := rfl
  omega

theorem BQ_le : Prm.B n p * ((Prm.Q n p + 1) * (Prm.Q n p + 1)) ≤ 2 ^ Aqw n p r := by
  have h := WireC.hrecW (n := n) (p := p) (r := r)
  have e : Prm.B n p * ((Prm.Q n p + 1) * (Prm.Q n p + 1)) =
      (2 ^ Prm.qQ n p + 1) * (2 ^ Prm.qQ n p + 1) * 2 ^ Prm.bB n p := by
    show 2 ^ (Prm.D n p + 3) * ((2 ^ Prm.qQ n p + 1) * (2 ^ Prm.qQ n p + 1)) = _
    have : Prm.bB n p = Prm.D n p + 3 := rfl
    rw [this]; ring
  rw [e]
  have hK : K2r n p r = WireC.K2w n p r := rfl
  exact h.trans (pow_Aq n p r (by unfold Aqw; omega))

end ParamFacts

/-! ### The blocks -/

section Blocks

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem GR_parts :
    XIsFix [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)] (GR n p r Uin a)
      (nIn n p r) ∧
    XIsFix (blksW n p r (WWr n p r) (Prm.J n)) (GR n p r Uin a) (nIn n p r + 3) ∧
    GR n p r Uin a (outR n p r) = (finE n p r).eval (GR n p r Uin a) := by
  have h := GR_fix (Uin := Uin) a
  have hlen := blksW_length n p r (WWr n p r) (Prm.J n)
  unfold progR at h
  generalize blksW n p r (WWr n p r) (Prm.J n) = B at h hlen ⊢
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

theorem GR_preN : GR n p r Uin a (pN n p r) = (preN n p r).eval (GR n p r Uin a) := by
  have := (GR_parts (Uin := Uin) a).1 0 (by simp)
  simpa [XE.eval] using this

theorem GR_preM : GR n p r Uin a (pmV n p r) = (preM n p r).eval (GR n p r Uin a) := by
  have := (GR_parts (Uin := Uin) a).1 1 (by simp)
  simpa [XE.eval] using this

theorem GR_preA : GR n p r Uin a (paV n p r) = (preA n p r).eval (GR n p r Uin a) := by
  have := (GR_parts (Uin := Uin) a).1 2 (by simp)
  simpa [XE.eval] using this

theorem GR_fin : GR n p r Uin a (outR n p r) = (finE n p r).eval (GR n p r Uin a) :=
  (GR_parts (Uin := Uin) a).2.2

theorem blksW_fix {W : ℕ} {G : ℕ → ℤ} :
    ∀ j, XIsFix (blksW n p r W j) G (nIn n p r + 3) → ∀ i < j,
      XIsFix (blkW n p r W i) G (oc n p r i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, h, i, hi => by
    simp only [blksW] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · exact blksW_fix j (xIsFix_append.1 h).1 i hi'
    · have := (xIsFix_append.1 h).2
      rwa [blksW_length] at this

theorem GR_blk {i : ℕ} (hi : i < Prm.J n) :
    XIsFix (blkW n p r (WWr n p r) i) (GR n p r Uin a) (oc n p r i) :=
  blksW_fix (Prm.J n) (GR_parts (Uin := Uin) a).2.1 i hi

/-- The parts of the block of level `i + 1`: the bit of the target, the clamped target, the
register number, the decoder, the row-word block and the selection word. -/
theorem GR_blkParts {i : ℕ} (hi : i < Prm.J n) :
    GR n p r Uin a (pv n p r i) = (vrE n p r (WWr n p r) i).eval (GR n p r Uin a) ∧
    GR n p r Uin a (pmR n p r i) = (mrE n p r i).eval (GR n p r Uin a) ∧
    GR n p r Uin a (paR n p r i) = (arE n p r i).eval (GR n p r Uin a) ∧
    GR n p r Uin a (pq n p r i) = (qrE n p r i).eval (GR n p r Uin a) ∧
    IsFix ((AddrR.dP n p (WWr n p r) i).Lev (gB n p r i) (oDe n p r i)) (GR n p r Uin a)
      (oDe n p r i) ∧
    XIsFix (rowB n p r (WWr n p r) i) (GR n p r Uin a) (oRw n p r i) ∧
    GR n p r Uin a (pSel n p r i) = (selE n p r (WWr n p r) i).eval (GR n p r Uin a) := by
  have h := GR_blk (Uin := Uin) a hi
  have hlen := RwW.RowW_length (rP n p r (WWr n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i)
    ((AddrR.dP n p (WWr n p r) i).pSd (oDe n p r i))
    ((AddrR.dP n p (WWr n p r) i).oU (oDe n p r i))
    ((AddrR.dP n p (WWr n p r) i).pOk (oDe n p r i)) (oRw n p r i)
  have hdl := DecC.DPar.Lev_length (AddrR.dP n p (WWr n p r) i) (gB n p r i) (oDe n p r i)
  rw [nRW_eq] at hlen
  unfold blkW at h
  rw [show rowB n p r (WWr n p r) i = RwW.RowW (rP n p r (WWr n p r) i) (Prm.qQ n p) r
      (Prm.bB n p) (Prm.Kh n p) (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i)
      ((AddrR.dP n p (WWr n p r) i).pSd (oDe n p r i))
      ((AddrR.dP n p (WWr n p r) i).oU (oDe n p r i))
      ((AddrR.dP n p (WWr n p r) i).pOk (oDe n p r i)) (oRw n p r i) from rfl] at h ⊢
  generalize RwW.RowW (rP n p r (WWr n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i)
    ((AddrR.dP n p (WWr n p r) i).pSd (oDe n p r i))
    ((AddrR.dP n p (WWr n p r) i).oU (oDe n p r i))
    ((AddrR.dP n p (WWr n p r) i).pOk (oDe n p r i)) (oRw n p r i) = B at h hlen ⊢
  generalize (AddrR.dP n p (WWr n p r) i).Lev (gB n p r i) (oDe n p r i) = Dl at h hdl ⊢
  obtain ⟨h1, h2⟩ := xIsFix_append.1 h
  obtain ⟨h3, h4⟩ := xIsFix_append.1 h2
  obtain ⟨h5, h6⟩ := xIsFix_append.1 h4
  have e1 : oc n p r i + [XE.e (vrE n p r (WWr n p r) i), XE.e (mrE n p r i),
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

/-! ### The fields of the address -/

/-- The degree and the index fields of the address. -/
abbrev Mv : ℕ := OW.fieldV a (OW.pM n p r) (Prm.K₁ n p)
abbrev Av : ℕ := OW.fieldV a (OW.pA n p r) (Prm.K₁ n p)

theorem fld_eval {o K b0 : ℕ}
    (hb : ∀ b < K, GR n p r Uin a (o + b) = ((OW.bitAt a (b0 + b)).val : ℤ)) :
    (WireP.fldE o K).eval (GR n p r Uin a) = (OW.fieldV a b0 K : ℤ) := by
  unfold WireP.fldE OW.fieldV
  rw [sumF_eval, bitsNat_eq_sum, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => (WExp.mul (cst (2 ^ i)) (var (o + i))).eval
      (GR n p r Uin a)) K]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [WExp.eval]
  rw [hb i i.2]
  push_cast; ring

theorem GR_N : GR n p r Uin a (pN n p r) = (bitsNat (OW.labW a) : ℤ) := by
  rw [GR_preN a, preN]
  have := fld_eval (Uin := Uin) a (o := pLb n p r) (K := Prm.K₁ n p) (b0 := OW.pLb n p r)
    fun b hb => by
      rw [GR_lab a hb]; rfl
  rw [this]
  rfl

theorem GR_M : GR n p r Uin a (pmV n p r) = (Mv a : ℤ) := by
  rw [GR_preM a, preM]
  exact fld_eval (Uin := Uin) a fun b hb => GR_mbit a hb

theorem GR_A : GR n p r Uin a (paV n p r) = (Av a : ℤ) := by
  rw [GR_preA a, preA]
  exact fld_eval (Uin := Uin) a fun b hb => GR_abit a hb

/-! ### The target and the register number of a level -/

/-- The target of level `i + 1` is in range: `m ≤ L` and `a < k`. -/
abbrev tOK (i : ℕ) : Prop := Mv a ≤ Prm.L n p ∧ Av a < AddrC.kL n i

/-- The clamped target of level `i + 1`. -/
noncomputable abbrev mRv (i : ℕ) : ℕ := if tOK a i then Mv a else 0
noncomputable abbrev aRv (i : ℕ) : ℕ := if tOK a i then Av a else 0

theorem kL_pos (i : ℕ) : 1 ≤ AddrC.kL n i := dimR_pos (Prm.s n) (Prm.ok n 0).hd0 i

/-- A comparison with `0` of a small word. -/
theorem geZ_val {W : ℕ} {e : WExp} {v : ℕ → ℤ} {K : ℕ} (hK : K < W - 1)
    (hb : |e.eval v| ≤ 2 ^ K) : (geZ W e).eval v = if 0 ≤ e.eval v then 1 else 0 := by
  have hR : InRange W (e.eval v) := CfB.inR2 hb hK
  split_ifs with h
  · exact AngC.geZ_one hR h
  · exact AngC.geZ_zero hR (by omega)

theorem K1_lt : Prm.K₁ n p < WWr n p r - 1 := by
  have h := WWr_big n p r
  have : Prm.K₁ n p ≤ Aqw n p r := by unfold Aqw; omega
  omega

/-- **The bit of the target of level `i + 1`.** -/
theorem GR_v {i : ℕ} (hi : i < Prm.J n) :
    GR n p r Uin a (pv n p r i) = if tOK a i then 1 else 0 := by
  have hK := K1_lt (n := n) (p := p) (r := r)
  have hX := AddrR.X_le n p hi
  have hk1 := kL_pos (n := n) i
  have hM : Mv a < 2 ^ Prm.K₁ n p := OW.fieldV_lt a _ _
  have hAv : Av a < 2 ^ Prm.K₁ n p := OW.fieldV_lt a _ _
  have hks : AddrR.kL n i = AddrC.kL n i := rfl
  have e1 : (sub (cst (Prm.L n p : ℤ)) (var (pmV n p r))).eval (GR n p r Uin a) =
      (Prm.L n p : ℤ) - (Mv a : ℤ) := by simp only [WExp.eval, GR_M a]
  have e2 : (sub (cst ((AddrC.kL n i - 1 : ℕ) : ℤ)) (var (paV n p r))).eval (GR n p r Uin a) =
      ((AddrC.kL n i - 1 : ℕ) : ℤ) - (Av a : ℤ) := by simp only [WExp.eval, GR_A a]
  have b1 : |(sub (cst (Prm.L n p : ℤ)) (var (pmV n p r))).eval (GR n p r Uin a)| ≤
      2 ^ Prm.K₁ n p := by
    rw [e1, abs_le]
    have h1 : (Mv a : ℤ) < 2 ^ Prm.K₁ n p := by exact_mod_cast hM
    have h2 : (Prm.L n p : ℤ) ≤ 2 ^ Prm.K₁ n p := by
      exact_mod_cast (show Prm.L n p ≤ 2 ^ Prm.K₁ n p by omega)
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (Mv a),
      Nat.cast_nonneg (α := ℤ) (Prm.L n p)]
  have b2 : |(sub (cst ((AddrC.kL n i - 1 : ℕ) : ℤ)) (var (paV n p r))).eval
      (GR n p r Uin a)| ≤ 2 ^ Prm.K₁ n p := by
    rw [e2, abs_le]
    have h1 : (Av a : ℤ) < 2 ^ Prm.K₁ n p := by exact_mod_cast hAv
    have h2 : ((AddrC.kL n i - 1 : ℕ) : ℤ) ≤ 2 ^ Prm.K₁ n p := by
      exact_mod_cast (show AddrC.kL n i - 1 ≤ 2 ^ Prm.K₁ n p by omega)
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (Av a),
      Nat.cast_nonneg (α := ℤ) (AddrC.kL n i - 1)]
  rw [(GR_blkParts (Uin := Uin) a hi).1, vrE]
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

theorem GR_mR {i : ℕ} (hi : i < Prm.J n) :
    GR n p r Uin a (pmR n p r i) = (mRv a i : ℤ) := by
  rw [(GR_blkParts (Uin := Uin) a hi).2.1, mrE]
  simp only [WExp.eval]
  rw [GR_v (Uin := Uin) a hi, GR_M a]
  split_ifs <;> simp

theorem GR_aR {i : ℕ} (hi : i < Prm.J n) :
    GR n p r Uin a (paR n p r i) = (aRv a i : ℤ) := by
  rw [(GR_blkParts (Uin := Uin) a hi).2.2.1, arE]
  simp only [WExp.eval]
  rw [GR_v (Uin := Uin) a hi, GR_A a]
  split_ifs <;> simp

/-- **The register number of the row-word block of level `i + 1`.** -/
noncomputable abbrev qRv (i : ℕ) : ℕ :=
  cWBw n p r * (mRv a i * AddrC.kL n i + aRv a i) +
    2 * ((OW.offW a : ℕ) + 2 ^ (Prm.qQ n p + K2r n p r + Prm.K₁ n p) * bitsNat (OW.labW a))

theorem GR_q (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GR n p r Uin a (pq n p r i) = (qRv a i : ℤ) := by
  rw [(GR_blkParts (Uin := Uin) a hi).2.2.2.1, qrE]
  simp only [WExp.eval]
  rw [GR_mR (Uin := Uin) a hi, GR_aR (Uin := Uin) a hi, GR_off a hA, GR_N a, qRv]
  push_cast; ring

theorem mRv_le (i : ℕ) : mRv a i ≤ Prm.L n p := by
  unfold mRv; split_ifs with h
  · exact h.1
  · exact Nat.zero_le _

theorem aRv_lt (i : ℕ) : aRv a i < AddrC.kL n i := by
  have := kL_pos (n := n) i
  unfold aRv; split_ifs with h
  · exact h.2
  · omega

/-- The scratch part of the register number. -/
theorem scrR_lt : 2 * ((OW.offW a : ℕ) + 2 ^ (Prm.qQ n p + K2r n p r + Prm.K₁ n p) *
    bitsNat (OW.labW a)) < cWBw n p r := by
  have h1 : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
  have h2 := bitsNat_lt (OW.labW a)
  have hq : 2 ^ Prm.qQ n p ≤ 2 ^ (Prm.qQ n p + K2r n p r + Prm.K₁ n p) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : cWBw n p r = 2 * (2 ^ (Prm.qQ n p + K2r n p r + Prm.K₁ n p) * 2 ^ Prm.K₁ n p) := by
    unfold cWBw; rw [← pow_add, ← pow_succ']; congr 1; ring
  rw [e]
  have : bitsNat (OW.labW a) + 1 ≤ 2 ^ Prm.K₁ n p := h2
  have h3 := Nat.mul_le_mul_left (2 ^ (Prm.qQ n p + K2r n p r + Prm.K₁ n p)) this
  rw [Nat.mul_add, Nat.mul_one] at h3
  omega

/-- **The fields of the register number** read by the row-word block. -/
theorem qR_fields (W i : ℕ) :
    RwC.RPar.mN (rP n p r W i) (qRv a i) = mRv a i ∧
      RwC.RPar.aN (rP n p r W i) (qRv a i) = aRv a i ∧
      RwC.RPar.offN (rP n p r W i) (qRv a i) = (OW.offW a : ℕ) ∧
      RwC.RPar.NN (rP n p r W i) (qRv a i) = bitsNat (OW.labW a) := by
  have hs := scrR_lt a
  have h1 : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
  have hm := mRv_le a i
  have ha := aRv_lt a i
  have hk := kL_pos (n := n) i
  have hcW := cWBw_pos n p r
  set Y := (OW.offW a : ℕ) + 2 ^ (Prm.qQ n p + K2r n p r + Prm.K₁ n p) * bitsNat (OW.labW a)
    with hY
  set X := mRv a i * AddrC.kL n i + aRv a i with hX
  have hXl : X < (Prm.L n p + 1) * AddrC.kL n i := by
    rw [hX]; nlinarith
  have hdiv : qRv a i / cWBw n p r = X := by
    show (cWBw n p r * X + 2 * Y) / cWBw n p r = X
    rw [Nat.mul_add_div hcW, Nat.div_eq_of_lt hs, Nat.add_zero]
  have hmod : qRv a i % cWBw n p r = 2 * Y := by
    show (cWBw n p r * X + 2 * Y) % cWBw n p r = 2 * Y
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have hR : (rP n p r W i).cWB = cWBw n p r := rfl
  have hRc : (rP n p r W i).cWc = 1 := rfl
  have hRm : (rP n p r W i).cMA = (Prm.L n p + 1) * AddrC.kL n i := rfl
  have hRk : (rP n p r W i).k = AddrC.kL n i := rfl
  have hRQ : (rP n p r W i).Q = 2 ^ Prm.qQ n p := rfl
  have hpow : 2 ^ (Prm.qQ n p + K2r n p r + Prm.K₁ n p) =
      2 ^ Prm.qQ n p * 2 ^ (K2r n p r + Prm.K₁ n p) := by
    rw [← pow_add]; congr 1; ring
  have hY2 : 2 * Y / 2 = Y := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · show qRv a i / (rP n p r W i).cWB / (rP n p r W i).cWc % (rP n p r W i).cMA /
      (rP n p r W i).k = _
    rw [hR, hRc, hRm, hRk, hdiv, Nat.div_one, Nat.mod_eq_of_lt hXl, hX,
      Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
  · show qRv a i / (rP n p r W i).cWB / (rP n p r W i).cWc % (rP n p r W i).cMA %
      (rP n p r W i).k = _
    rw [hR, hRc, hRm, hRk, hdiv, Nat.div_one, Nat.mod_eq_of_lt hXl, hX,
      Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  · show qRv a i % (rP n p r W i).cWB / 2 % (rP n p r W i).Q = _
    rw [hR, hRQ, hmod, hY2, hY, hpow, Nat.mul_assoc, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h1]
  · show qRv a i % (rP n p r W i).cWB / 2 / (rP n p r W i).Q /
      2 ^ ((rP n p r W i).K₂ + (rP n p r W i).K₁) = _
    have hK : (rP n p r W i).K₂ + (rP n p r W i).K₁ = K2r n p r + Prm.K₁ n p := rfl
    rw [hR, hRQ, hK, hmod, hY2, hY, hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt h1, zero_add, Nat.mul_div_cancel_left _ (by positivity)]

theorem qR_lt {i : ℕ} (hi : i < Prm.J n) : qRv a i < 2 ^ Aqw n p r := by
  have hs := scrR_lt a
  have hm := mRv_le a i
  have ha := aRv_lt a i
  have hLk := AddrR.Lk_le n p hi
  have hks : AddrR.kL n i = AddrC.kL n i := rfl
  have hX : mRv a i * AddrC.kL n i + aRv a i + 1 ≤ (Prm.L n p + 1) * AddrC.kL n i := by nlinarith
  have h1 : qRv a i < cWBw n p r * (mRv a i * AddrC.kL n i + aRv a i + 1) := by
    have e : cWBw n p r * (mRv a i * AddrC.kL n i + aRv a i + 1) =
        cWBw n p r * (mRv a i * AddrC.kL n i + aRv a i) + cWBw n p r := by ring
    rw [e]
    show cWBw n p r * (mRv a i * AddrC.kL n i + aRv a i) + _ < _
    omega
  have h2 : cWBw n p r * (mRv a i * AddrC.kL n i + aRv a i + 1) ≤ cWBw n p r * 2 ^ Prm.K₁ n p :=
    Nat.mul_le_mul_left _ (hX.trans (by rw [← hks]; exact hLk))
  have h3 : cWBw n p r * 2 ^ Prm.K₁ n p ≤ 2 ^ Aqw n p r := by
    unfold cWBw; rw [← pow_add]; exact pow_Aq n p r (by unfold Aqw; omega)
  omega

end Blocks

/-! ### The decoder of a level -/

section Dec

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem Rl_lt {i : ℕ} (hi : i < Prm.J n) :
    DecC.DPar.LIn.Rl (AddrR.dP n p (WWr n p r) i) <
      2 ^ ((AddrR.dP n p (WWr n p r) i).W - 1) := by
  have h := AddrR.XL_le (n := n) (p := p) hi (WWr n p r)
  have hW := WWr_big n p r
  have hA : Prm.L n p + fieldDeg n ≤ Aqw n p r := by unfold Aqw; omega
  show 128 * ((AddrR.dP n p (WWr n p r) i).XL + 2) * ((AddrR.dP n p (WWr n p r) i).XL + 2) <
    2 ^ (WWr n p r - 1)
  calc 128 * ((AddrR.dP n p (WWr n p r) i).XL + 2) * ((AddrR.dP n p (WWr n p r) i).XL + 2)
      ≤ 2 ^ 7 * 2 ^ (Prm.L n p + fieldDeg n + 3) * 2 ^ (Prm.L n p + fieldDeg n + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h) h
    _ = 2 ^ (2 * (Prm.L n p + fieldDeg n) + 13) := by rw [← pow_add, ← pow_add]; congr 1; ring
    _ < 2 ^ (WWr n p r - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **The inputs of the decoder of level `i + 1`**: the grid point `z_{i+1}` of the history. -/
theorem dec_LIn (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (AddrR.dP n p (WWr n p r) i).LIn n (gB n p r i) (oDe n p r i) (GR n p r Uin a)
      (OW.zAt a (i + 1)) where
  lok := { fok := ⟨rfl, fun _ _ _ => rfl⟩, hbn := fun _ _ _ => rfl, hca := fun _ _ _ => rfl,
           hcm := fun _ _ _ _ => rfl }
  fix := (GR_blkParts (Uin := Uin) a hi).2.2.2.2.1
  hz0 := by
    have := GR_grid a hA hi (t := 0) (WireP.nZ_pos n p)
    rw [Nat.add_zero] at this
    rw [this, AddrR.gridWord_zero (n := n) (p := p)]
    rfl
  hz := fun u h => by
    have hm := one_le_fieldDeg n
    have hlt : 1 + ((u : ℕ) * fieldDeg n + h) < nZ n p := by
      have : ((u : ℕ) + 1) * fieldDeg n ≤ Prm.L n p * fieldDeg n := Nat.mul_le_mul_right _ u.2
      rw [Nat.succ_mul] at this; unfold nZ WireP.nZ; have := h.2; omega
    have := GR_grid a hA hi hlt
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

/-! ### The row-word block of a level -/

section Row

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- The multiplicities found by the decoder of level `i + 1`. -/
noncomputable abbrev dFR (i : ℕ) : VArr (AddrR.sL n i) :=
  (AddrR.dP n p (WWr n p r) i).dF n (OW.zAt a (i + 1))

/-- The size of the multiset found by the decoder. -/
noncomputable def m0R (i : ℕ) : ℕ := ∑ j : Fin (AddrR.sL n i), (dFR a i).get j

/-- The memberships found by the decoder. -/
noncomputable def uR (i j : ℕ) : ℕ :=
  if h : j < AddrR.sL n i then (if (dFR a i).get ⟨j, h⟩ = 0 then 0 else 1) else 0

/-- The acceptance of the decoder. -/
noncomputable def okR (i : ℕ) : ℕ :=
  if (decodeB (bits n) (ofBits n) (label n (AddrR.sL n i)) (Prm.L n p)
    (-(OW.zAt a (i + 1)))).isSome then 1 else 0

theorem m0R_lt {i : ℕ} (hi : i < Prm.J n) : m0R a i < 2 ^ Aqw n p r := by
  have h := DecC.DPar.LIn.sd_le (D := AddrR.dP n p (WWr n p r) i) (n := n)
    (z := OW.zAt a (i + 1))
  have hs := AddrR.sL_lt n hi
  have h1 : (m0R a i : ℤ) ≤ AddrR.sL n i * 2 ^ (Prm.L n p + 1) := by
    unfold m0R; push_cast; exact h
  have h2 : m0R a i ≤ AddrR.sL n i * 2 ^ (Prm.L n p + 1) := by exact_mod_cast h1
  have h3 : AddrR.sL n i * 2 ^ (Prm.L n p + 1) < 2 ^ fieldDeg n * 2 ^ (Prm.L n p + 1) :=
    Nat.mul_lt_mul_of_pos_right hs (by positivity)
  have h4 : 2 ^ fieldDeg n * 2 ^ (Prm.L n p + 1) ≤ 2 ^ Aqw n p r := by
    rw [← pow_add]; exact pow_Aq n p r (by unfold Aqw; omega)
  omega

/-- **The inputs of the row-word block of level `i + 1`**: the register number and the decoder
outputs. -/
theorem row_RIn (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (rP n p r (WWr n p r) i).RIn (pq n p r i) ((AddrR.dP n p (WWr n p r) i).pSd (oDe n p r i))
      ((AddrR.dP n p (WWr n p r) i).oU (oDe n p r i))
      ((AddrR.dP n p (WWr n p r) i).pOk (oDe n p r i)) (oRw n p r i)
      (GR n p r Uin a) (qRv a i) (m0R a i) (Aqw n p r) (uR a i) (okR a i) where
  fix := RwW.RowW_fix_row _ _ _ _ _ _ _ (GR_blkParts (Uin := Uin) a hi).2.2.2.2.2.1
  hq := GR_q a hA hi
  hqA := qR_lt a hi
  hm0 := by
    rw [(dec_LIn a hA hi).sd_val]; unfold m0R; push_cast; rfl
  hm0A := m0R_lt a hi
  hu := fun j hj => by
    have hj' : j < AddrR.sL n i := hj
    have h := (dec_LIn a hA hi).u_val (i := j) hj
    have e : uR a i j = if (dFR a i).get ⟨j, hj'⟩ = 0 then 0 else 1 := by
      unfold uR; rw [dite_eq_left hj']
    refine ⟨?_, ?_⟩
    · rw [h, e]; simp only [Nat.cast_ite, Nat.cast_zero, Nat.cast_one]; rfl
    · rw [e]; split_ifs <;> omega
  hok := by
    refine ⟨?_, ?_⟩
    · rw [(dec_LIn a hA hi).ok_val]; simp only [okR, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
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

/-- The clamped target of level `i + 1` with the grid point `z_{i+1}` of the history. -/
noncomputable abbrev tW (i : ℕ) :
    BGrid (Prm.L n p) (fieldDeg n) × (Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) :=
  (OW.zAt a (i + 1), (⟨mRv a i, Nat.lt_succ_of_le (mRv_le a i)⟩, ⟨aRv a i, aRv_lt a i⟩))

/-- **The floors of the row-word block are the floors of the erasure records** of the clamped
target. -/
theorem row_FN (i W x : ℕ) :
    RwC.RPar.FN (rP n p r W i) (qRv a i) (m0R a i) (okR a i) (uR a i) x =
      RowS.flI (rP n p r W i).Q (rowMassB (PrmB.Kf n (AddrR.sL n i)) (tW a i)) x := by
  obtain ⟨em, ea, -, -⟩ := qR_fields a W i
  refine RowSB.FN_eq_flI (PrmB.Kf n (AddrR.sL n i)) (rP n p r W i) (tW a i) rfl rfl em.symm
    ea.symm rfl (fun μ hμ => ?_) (fun μ hμ j hj => ?_) x
  · have e := DecC.DPar.LIn.decodeB_some (D := AddrR.dP n p (WWr n p r) i) (n := n)
      (z := OW.zAt a (i + 1)) hμ
    rw [e]
    exact (DecC.card_countsMS _).symm
  · have e := DecC.DPar.LIn.decodeB_some (D := AddrR.dP n p (WWr n p r) i) (n := n)
      (z := OW.zAt a (i + 1)) hμ
    rw [e]
    unfold uR
    rw [dite_eq_left hj]
    have hm := DecC.mem_countsMS (dFR a i).get ⟨j, hj⟩
    by_cases h0 : (dFR a i).get ⟨j, hj⟩ = 0
    · rw [ite_eq_left h0]
      exact (ite_eq_right (fun h => (hm.1 h) h0)).symm
    · rw [ite_eq_right h0]
      exact (ite_eq_left (hm.2 h0)).symm

/-- **The floors meet the conditions of valid records.** -/
theorem row_valid (i W : ℕ) :
    ∃ x₁, (rP n p r W i).Valid (qRv a i) (m0R a i) (Aqw n p r) (uR a i) (okR a i) x₁ :=
  RowSB.valid_of (PrmB.Kf n (AddrR.sL n i)) (rP n p r W i) (tW a i) (row_FN a i W) rfl
    (BQ_le n p r)

/-- **The setting of the row-word block of level `i + 1`** along an address: the inputs of the
block with binary coefficient records. -/
theorem row_setup (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    RwW.RWIn (rP n p r (WWr n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
      (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i)
      ((AddrR.dP n p (WWr n p r) i).pSd (oDe n p r i))
      ((AddrR.dP n p (WWr n p r) i).oU (oDe n p r i))
      ((AddrR.dP n p (WWr n p r) i).pOk (oDe n p r i)) (oRw n p r i)
      (GR n p r Uin a) (qRv a i) (m0R a i) (Aqw n p r) (uR a i) (okR a i) where
  fix := (GR_blkParts (Uin := Uin) a hi).2.2.2.2.2.1
  rin := row_RIn a hA hi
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
