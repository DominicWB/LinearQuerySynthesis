/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.RowStageV

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The erasure stage of the raw-address circuit: the blocks along an address

* `GR_blk`, `GR_pre`, `GR_decFix`, `GR_rowFix`, `GR_sel`, `GR_fin`: the values of the blocks;
* `GR_bits`, `GR_NN`, `GR_q`: the bits of the label word, its value and the register number
  `c_WB (m k + a) + 2 (t + 2^{q + K₂ + K₁} N)`; `qR_fields`: the row-word block reads the degree,
  the retained index, the offset and the label word back from it;
* `dec_LIn`: the inputs of the decoder of level `i + 1` (the grid point of the encoder register);
* `row_RIn`: the inputs of the row-word block of level `i + 1` (the register number and the
  decoder outputs), `row_FN`: its floors are those of the erasure records `rowRecsB`,
  `row_valid`: they meet the conditions of valid records.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrR

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC Decoder

/-! ### Facts on the parameters -/

section ParamFacts

variable (n p : ℕ)

theorem kL_pos (i : ℕ) : 1 ≤ kL n i := dimR_pos (Prm.s n) (Prm.ok n 0).hd0 i

theorem kL_le {i : ℕ} (hi : i < Prm.J n) : kL n i + sL n i ≤ 2 ^ n :=
  (Prm.ok n 0).hDmax (i + 1) (by omega)

theorem Lk_le {i : ℕ} (hi : i < Prm.J n) : (Prm.L n p + 1) * kL n i ≤ 2 ^ Prm.K₁ n p := by
  have h1 := kL_le n hi
  have h2 := (Prm.ok n p).hK
  have h3 : (Prm.L n p + 1) * kL n i ≤ (Prm.L n p + 1) * 2 ^ n := Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem X_le {i : ℕ} (hi : i < Prm.J n) : kL n i + sL n i + Prm.L n p ≤ 2 ^ Prm.K₁ n p := by
  have h1 := kL_le n hi
  have h2 := (Prm.ok n p).hK'
  omega

theorem sL_lt {i : ℕ} (hi : i < Prm.J n) : sL n i < 2 ^ fieldDeg n := PrmB.s_lt n (by omega)

theorem L_pos : 1 ≤ Prm.L n p := (Prm.ok n p).hL1

theorem Q_eq : Prm.Q n p = 2 ^ Prm.qQ n p := rfl

theorem BQ_le : Prm.B n p * ((Prm.Q n p + 1) * (Prm.Q n p + 1)) ≤ 2 ^ Prm.K₂ n p := by
  have h := (Prm.ok n p).hrec
  rw [Nat.mul_comm]; exact h

theorem pow_Aq {e : ℕ} (he : e ≤ Aq n p) : 2 ^ e ≤ 2 ^ Aq n p := Nat.pow_le_pow_right (by norm_num) he

theorem cWBr_pos : 0 < cWBr n p := by unfold cWBr; positivity

theorem cWBr_le : cWBr n p ≤ 2 ^ Aq n p := by unfold cWBr; exact pow_Aq n p (by unfold Aq; omega)

theorem WR_ge : tD n p * (11 * Prm.L n p + 26) + 2 * Prm.J n + 64 ≤ WR n p := by unfold WR; omega

theorem tD_ge : 2 * Aq n p + 2 ≤ tD n p := le_rfl

theorem Aq_ge : Prm.qQ n p + Prm.K₂ n p + 3 * Prm.K₁ n p + Prm.L n p + fieldDeg n + 2 ≤ Aq n p :=
  le_rfl

/-- The word length bounds `2 A_q + 13`. -/
theorem WR_big : 2 * Aq n p + 13 < WR n p - 1 := by
  have h1 := WR_ge n p
  have h2 : 26 * tD n p ≤ tD n p * (11 * Prm.L n p + 26) := by nlinarith
  have h3 : tD n p = 2 * Aq n p + 2 := rfl
  omega

end ParamFacts

/-! ### The blocks -/

section Blocks

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

theorem GR_progW : IsFix (progW n p (WR n p)) (GR n p Uin a) (nIn n p) :=
  AddrT.xIsFix_map_e.1 (GR_fix a)

theorem blksR_fix {W : ℕ} {G : ℕ → ℤ} :
    ∀ j, IsFix (blksR n p W j) G (nIn n p) → ∀ i < j, IsFix (blkR n p W i) G (oc n p i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, h, i, hi => by
    simp only [blksR] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · exact blksR_fix j h.left i hi'
    · have := h.right
      rwa [blksR_length] at this

theorem GR_blk {i : ℕ} (hi : i < Prm.J n) :
    IsFix (blkR n p (WR n p) i) (GR n p Uin a) (oc n p i) := by
  have h := (GR_progW (Uin := Uin) a).left
  exact blksR_fix (Prm.J n) h i hi

theorem GR_pre {i u : ℕ} (hi : i < Prm.J n) (hu : u < Prm.K₁ n p + 2) :
    GR n p Uin a (oc n p i + u) = (preR n p i u).eval (GR n p Uin a) :=
  (GR_blk (Uin := Uin) a hi).left.ofFn ⟨u, hu⟩

theorem GR_decFix {i : ℕ} (hi : i < Prm.J n) :
    IsFix ((dP n p (WR n p) i).Lev (iB n p i + 4) (oDe n p i)) (GR n p Uin a) (oDe n p i) := by
  have h := (GR_blk (Uin := Uin) a hi).right
  rw [List.length_ofFn] at h
  have := h.left
  rwa [show oc n p i + (Prm.K₁ n p + 2) = oDe n p i by unfold oDe; omega] at this

theorem GR_rowFix {i : ℕ} (hi : i < Prm.J n) :
    IsFix ((rP n p (WR n p) i).Row (pq n p i) ((dP n p (WR n p) i).pSd (oDe n p i))
      ((dP n p (WR n p) i).oU (oDe n p i)) ((dP n p (WR n p) i).pOk (oDe n p i)) (oRw n p i))
      (GR n p Uin a) (oRw n p i) := by
  have h := (GR_blk (Uin := Uin) a hi).right.right
  rw [List.length_ofFn, DecC.DPar.Lev_length, nLev_eq] at h
  have := h.left
  rwa [show oc n p i + (Prm.K₁ n p + 2) + (dP n p 0 i).nLev = oRw n p i by
    unfold oRw oDe; omega] at this

theorem GR_sel {i : ℕ} (hi : i < Prm.J n) :
    GR n p Uin a (pSel n p i) = (selR n p (WR n p) i).eval (GR n p Uin a) := by
  have h := (GR_blk (Uin := Uin) a hi).right.right.right
  rw [List.length_ofFn, DecC.DPar.Lev_length, RwC.RPar.Row_length, nLev_eq, nRow_eq] at h
  have := h 0 (by simp)
  simp only [List.getElem_singleton, Nat.add_zero] at this
  rw [show pSel n p i = oc n p i + (Prm.K₁ n p + 2) + (dP n p 0 i).nLev + (rP n p 0 i).nRow by
    unfold pSel oRw oDe; omega, this]

theorem GR_fin : GR n p Uin a (outR n p) = (finR n p).eval (GR n p Uin a) := by
  have h := (GR_progW (Uin := Uin) a).right
  rw [blksR_length] at h
  have := h 0 (by simp)
  simp only [List.getElem_singleton, Nat.add_zero] at this
  exact this

/-! ### The register number of a level -/

/-- The fields of the encoder register of level `i + 1`: the row offset, the row label word, the
degree and the retained index. -/
noncomputable abbrev offR (i : ℕ) : ℕ := ((AddrC.yE n p a i).2.2.1.2.1 : ℕ)
noncomputable abbrev lbR (i : ℕ) : Fin (Prm.K₁ n p) → ZMod 2 := (AddrC.yE n p a i).2.2.1.1.1
noncomputable abbrev mR (i : ℕ) : ℕ := ((AddrC.yE n p a i).2.1.1.2.1 : ℕ)
noncomputable abbrev aR (i : ℕ) : ℕ := ((AddrC.yE n p a i).2.1.1.2.2 : ℕ)

/-- **The register number of the row-word block of level `i + 1`.** -/
noncomputable abbrev qR (i : ℕ) : ℕ :=
  cWBr n p * (mR a i * kL n i + aR a i) +
    2 * (offR a i + 2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) * bitsNat (lbR a i))

theorem GR_bits (hA : AddrP.Adm n p Uin) {i u : ℕ} (hi : i < Prm.J n) (hu : u < Prm.K₁ n p) :
    GR n p Uin a (oc n p i + u) =
      (((Enum.equiv (lbR a i) : Fin _) : ℕ) : ℤ) / 2 ^ (Prm.K₁ n p - 1 - u) % 2 := by
  rw [GR_pre a hi (by omega), preR, ite_eq_left hu, AddrT.bitE_eval]
  simp only [WExp.eval]
  rw [GR_lab a hA hi]

theorem GR_NN (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GR n p Uin a (oc n p i + Prm.K₁ n p) = (bitsNat (lbR a i) : ℤ) := by
  rw [GR_pre a hi (by omega), preR, ite_eq_right (lt_irrefl _), ite_eq_left rfl, sumF_eval,
    AddrT.bitsNat_of_index]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [WExp.eval]
  rw [GR_bits a hA hi (Finset.mem_range.1 hb)]

theorem GR_q (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GR n p Uin a (pq n p i) = (qR a i : ℤ) := by
  show GR n p Uin a (oc n p i + (Prm.K₁ n p + 1)) = _
  rw [GR_pre a hi (by omega), preR, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [WExp.eval]
  rw [GR_off a hA hi, GR_NN a hA hi, GR_m a hA hi, GR_a a hA hi, qR]
  push_cast; ring

theorem offR_lt (i : ℕ) : offR a i < 2 ^ Prm.qQ n p := (AddrC.yE n p a i).2.2.1.2.1.2

theorem mR_le (i : ℕ) : mR a i ≤ Prm.L n p := by
  have := (AddrC.yE n p a i).2.1.1.2.1.2; unfold mR; omega

theorem aR_lt (i : ℕ) : aR a i < kL n i := (AddrC.yE n p a i).2.1.1.2.2.2

/-- The scratch part of the register number. -/
theorem scrR_lt (i : ℕ) : 2 * (offR a i + 2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) *
    bitsNat (lbR a i)) < cWBr n p := by
  have h1 := offR_lt a i
  have h2 := bitsNat_lt (lbR a i)
  have hq : 2 ^ Prm.qQ n p ≤ 2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : cWBr n p = 2 * (2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) * 2 ^ Prm.K₁ n p) := by
    unfold cWBr; rw [← pow_add, ← pow_succ']; congr 1; ring
  rw [e]
  have : bitsNat (lbR a i) + 1 ≤ 2 ^ Prm.K₁ n p := h2
  have h3 := Nat.mul_le_mul_left (2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p)) this
  rw [Nat.mul_add, Nat.mul_one] at h3
  omega

/-- **The fields of the register number** read by the row-word block. -/
theorem qR_fields (W i : ℕ) :
    RwC.RPar.mN (rP n p W i) (qR a i) = mR a i ∧ RwC.RPar.aN (rP n p W i) (qR a i) = aR a i ∧
      RwC.RPar.offN (rP n p W i) (qR a i) = offR a i ∧
      RwC.RPar.NN (rP n p W i) (qR a i) = bitsNat (lbR a i) := by
  have hs := scrR_lt a i
  have h1 := offR_lt a i
  have hm := mR_le a i
  have ha := aR_lt a i
  have hk := kL_pos n i
  have hcW := cWBr_pos n p
  set Y := offR a i + 2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) * bitsNat (lbR a i) with hY
  set X := mR a i * kL n i + aR a i with hX
  have hXl : X < (Prm.L n p + 1) * kL n i := by
    rw [hX]; nlinarith
  have hdiv : qR a i / cWBr n p = X := by
    show (cWBr n p * X + 2 * Y) / cWBr n p = X
    rw [Nat.mul_add_div hcW, Nat.div_eq_of_lt hs, Nat.add_zero]
  have hmod : qR a i % cWBr n p = 2 * Y := by
    show (cWBr n p * X + 2 * Y) % cWBr n p = 2 * Y
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have hR : (rP n p W i).cWB = cWBr n p := rfl
  have hRc : (rP n p W i).cWc = 1 := rfl
  have hRm : (rP n p W i).cMA = (Prm.L n p + 1) * kL n i := rfl
  have hRk : (rP n p W i).k = kL n i := rfl
  have hRQ : (rP n p W i).Q = 2 ^ Prm.qQ n p := rfl
  have hpow : 2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) =
      2 ^ Prm.qQ n p * 2 ^ (Prm.K₂ n p + Prm.K₁ n p) := by
    rw [← pow_add]; congr 1; ring
  have hY2 : 2 * Y / 2 = Y := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · show qR a i / (rP n p W i).cWB / (rP n p W i).cWc % (rP n p W i).cMA / (rP n p W i).k = _
    rw [hR, hRc, hRm, hRk, hdiv, Nat.div_one, Nat.mod_eq_of_lt hXl, hX,
      Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
  · show qR a i / (rP n p W i).cWB / (rP n p W i).cWc % (rP n p W i).cMA % (rP n p W i).k = _
    rw [hR, hRc, hRm, hRk, hdiv, Nat.div_one, Nat.mod_eq_of_lt hXl, hX,
      Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  · show qR a i % (rP n p W i).cWB / 2 % (rP n p W i).Q = _
    rw [hR, hRQ, hmod, hY2, hY, hpow, Nat.mul_assoc, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h1]
  · show qR a i % (rP n p W i).cWB / 2 / (rP n p W i).Q / 2 ^ ((rP n p W i).K₂ + (rP n p W i).K₁) = _
    have hK : (rP n p W i).K₂ + (rP n p W i).K₁ = Prm.K₂ n p + Prm.K₁ n p := rfl
    rw [hR, hRQ, hK, hmod, hY2, hY, hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt h1, zero_add, Nat.mul_div_cancel_left _ (by positivity)]

theorem qR_lt {i : ℕ} (hi : i < Prm.J n) : qR a i < 2 ^ Aq n p := by
  have hs := scrR_lt a i
  have hm := mR_le a i
  have ha := aR_lt a i
  have hLk := Lk_le n p hi
  have hX : mR a i * kL n i + aR a i + 1 ≤ (Prm.L n p + 1) * kL n i := by nlinarith
  have h1 : qR a i < cWBr n p * (mR a i * kL n i + aR a i + 1) := by
    have e : cWBr n p * (mR a i * kL n i + aR a i + 1) =
        cWBr n p * (mR a i * kL n i + aR a i) + cWBr n p := by ring
    rw [e]
    show cWBr n p * (mR a i * kL n i + aR a i) + _ < _
    omega
  have h2 : cWBr n p * (mR a i * kL n i + aR a i + 1) ≤ cWBr n p * 2 ^ Prm.K₁ n p :=
    Nat.mul_le_mul_left _ (hX.trans hLk)
  have h3 : cWBr n p * 2 ^ Prm.K₁ n p ≤ 2 ^ Aq n p := by
    unfold cWBr; rw [← pow_add]; exact pow_Aq n p (by unfold Aq; omega)
  omega

end Blocks

/-! ### The decoder of a level -/

section Dec

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- The grid point of the encoder register of level `i + 1`. -/
noncomputable abbrev zR (i : ℕ) : BGrid (Prm.L n p) (fieldDeg n) := (AddrC.yE n p a i).2.1.1.1

theorem gridWord_zero (z : BGrid (Prm.L n p) (fieldDeg n)) : PhaseC.gridWord z 0 = (z.1.val : ℤ) := by
  unfold PhaseC.gridWord; rw [ite_eq_left rfl]

theorem gridWord_succ (z : BGrid (Prm.L n p) (fieldDeg n)) (u : Fin (Prm.L n p))
    (h : Fin (fieldDeg n)) :
    PhaseC.gridWord z (1 + ((u : ℕ) * fieldDeg n + h)) = ((z.2 u h).val : ℤ) := by
  have hm := one_le_fieldDeg n
  have hh := h.2
  have hu := u.2
  have hlt : (u : ℕ) * fieldDeg n + h < Prm.L n p * fieldDeg n := by
    have : ((u : ℕ) + 1) * fieldDeg n ≤ Prm.L n p * fieldDeg n := Nat.mul_le_mul_right _ hu
    rw [Nat.succ_mul] at this; omega
  have key : ∀ (u' : Fin (Prm.L n p)) (h' : Fin (fieldDeg n)), (u' : ℕ) = u → (h' : ℕ) = h →
      ((z.2 u' h').val : ℤ) = ((z.2 u h).val : ℤ) := by
    intro u' h' e1 e2
    obtain rfl : u' = u := Fin.ext e1
    obtain rfl : h' = h := Fin.ext e2
    rfl
  unfold PhaseC.gridWord
  rw [ite_eq_right (by omega), dite_eq_left (by omega)]
  have e1 : (1 + ((u : ℕ) * fieldDeg n + h) - 1) / fieldDeg n = u := by
    rw [show 1 + ((u : ℕ) * fieldDeg n + h) - 1 = h + fieldDeg n * u by ring_nf; omega,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hh, zero_add]
  have e2 : (1 + ((u : ℕ) * fieldDeg n + h) - 1) % fieldDeg n = h := by
    rw [show 1 + ((u : ℕ) * fieldDeg n + h) - 1 = h + fieldDeg n * u by ring_nf; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]
  exact key _ _ e1 e2

/-- The bound of the decoder words. -/
theorem XL_le {i : ℕ} (hi : i < Prm.J n) (W : ℕ) :
    (dP n p W i).XL + 2 ≤ 2 ^ (Prm.L n p + fieldDeg n + 3) := by
  have hs := sL_lt n hi
  have hm := one_le_fieldDeg n
  have hL := L_pos n p
  set L := Prm.L n p with hLd
  set m := fieldDeg n with hmd
  have hA : (8 : ℕ) ≤ 2 ^ (L + m + 1) := by
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (L + m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : sL n i * 2 ^ (L + 1) ≤ 2 ^ (L + m + 1) := by
    calc sL n i * 2 ^ (L + 1) ≤ 2 ^ m * 2 ^ (L + 1) := Nat.mul_le_mul_right _ hs.le
      _ = 2 ^ (L + m + 1) := by rw [← pow_add]; congr 1; ring
  have h2 : 2 ^ estar L ≤ 2 ^ (L + m + 1) := by
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have : estar L ≤ L + 1 := by
      unfold estar
      refine Nat.clog_le_of_le_pow ?_
      have := Nat.lt_two_pow_self (n := L)
      rw [pow_succ]; omega
    omega
  have h3 : (L + 1) * (m + 1) ≤ 2 ^ (L + m + 1) := by
    have e1 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    have e2 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    calc (L + 1) * (m + 1) ≤ 2 ^ L * 2 ^ m := Nat.mul_le_mul e1 e2
      _ ≤ 2 ^ (L + m + 1) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : (dP n p W i).XL = sL n i * 2 ^ (L + 1) + 2 ^ estar L + L * m + L + m + 4 := rfl
  have e2 : 2 ^ (L + m + 3) = 4 * 2 ^ (L + m + 1) := by
    rw [show L + m + 3 = (L + m + 1) + 2 by omega, pow_add]; ring
  rw [e, e2]
  nlinarith

theorem Rl_lt {i : ℕ} (hi : i < Prm.J n) :
    DecC.DPar.LIn.Rl (dP n p (WR n p) i) < 2 ^ ((dP n p (WR n p) i).W - 1) := by
  have h := XL_le (n := n) (p := p) hi (WR n p)
  have hW := WR_big n p
  have hAq := Aq_ge n p
  show 128 * ((dP n p (WR n p) i).XL + 2) * ((dP n p (WR n p) i).XL + 2) < 2 ^ (WR n p - 1)
  calc 128 * ((dP n p (WR n p) i).XL + 2) * ((dP n p (WR n p) i).XL + 2)
      ≤ 2 ^ 7 * 2 ^ (Prm.L n p + fieldDeg n + 3) * 2 ^ (Prm.L n p + fieldDeg n + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h) h
    _ = 2 ^ (2 * (Prm.L n p + fieldDeg n) + 13) := by rw [← pow_add, ← pow_add]; congr 1; ring
    _ < 2 ^ (WR n p - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **The inputs of the decoder of level `i + 1`**: the grid point of the encoder register. -/
theorem dec_LIn (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (dP n p (WR n p) i).LIn n (iB n p i + 4) (oDe n p i) (GR n p Uin a) (zR a i) where
  lok := { fok := ⟨rfl, fun _ _ _ => rfl⟩, hbn := fun _ _ _ => rfl, hca := fun _ _ _ => rfl,
           hcm := fun _ _ _ _ => rfl }
  fix := GR_decFix a hi
  hz0 := by
    have := GR_grid a hA hi (r := 0) (by unfold nZ; omega)
    rw [Nat.add_zero] at this
    rw [this, gridWord_zero]
    rfl
  hz := fun u h => by
    have hm := one_le_fieldDeg n
    have hlt : 1 + ((u : ℕ) * fieldDeg n + h) < nZ n p := by
      have : ((u : ℕ) + 1) * fieldDeg n ≤ Prm.L n p * fieldDeg n := Nat.mul_le_mul_right _ u.2
      rw [Nat.succ_mul] at this; unfold nZ; have := h.2; omega
    have := GR_grid a hA hi hlt
    rw [show iB n p i + 4 + (1 + ((u : ℕ) * fieldDeg n + h)) =
      iB n p i + 4 + 1 + ((u : ℕ) * (dP n p (WR n p) i).m + h) by
        show _ = iB n p i + 4 + 1 + ((u : ℕ) * fieldDeg n + h); omega] at this
    exact this.trans (gridWord_succ (zR a i) u h)
  heu := fun _ => rfl
  hes := rfl
  hEu := fun u hu => eu_le_estar (by omega) (by show u + 1 ≤ Prm.L n p; exact hu)
  hW := by
    have h := Rl_lt (n := n) (p := p) hi
    have h1 : (dP n p (WR n p) i).XL * (dP n p (WR n p) i).XL ≤ DecC.DPar.LIn.Rl (dP n p (WR n p) i) := by
      unfold DecC.DPar.LIn.Rl; nlinarith
    exact_mod_cast lt_of_le_of_lt h1 h

end Dec

/-! ### The row-word block of a level -/

section Row

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- The multiplicities found by the decoder of level `i + 1`. -/
noncomputable abbrev dFR (i : ℕ) : VArr (sL n i) := (dP n p (WR n p) i).dF n (zR a i)

/-- The size of the multiset found by the decoder. -/
noncomputable def m0R (i : ℕ) : ℕ := ∑ j : Fin (sL n i), (dFR a i).get j

/-- The memberships found by the decoder. -/
noncomputable def uR (i j : ℕ) : ℕ :=
  if h : j < sL n i then (if (dFR a i).get ⟨j, h⟩ = 0 then 0 else 1) else 0

/-- The acceptance of the decoder. -/
noncomputable def okR (i : ℕ) : ℕ :=
  if (decodeB (bits n) (ofBits n) (label n (sL n i)) (Prm.L n p) (-(zR a i))).isSome then 1 else 0

theorem m0R_lt (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) : m0R a i < 2 ^ Aq n p := by
  have S := dec_LIn a hA hi
  have h := DecC.DPar.LIn.sd_le (D := dP n p (WR n p) i) (n := n) (z := zR a i)
  have hs := sL_lt n hi
  have h1 : (m0R a i : ℤ) ≤ sL n i * 2 ^ (Prm.L n p + 1) := by
    unfold m0R; push_cast; exact h
  have h2 : m0R a i ≤ sL n i * 2 ^ (Prm.L n p + 1) := by exact_mod_cast h1
  have h3 : sL n i * 2 ^ (Prm.L n p + 1) < 2 ^ fieldDeg n * 2 ^ (Prm.L n p + 1) :=
    Nat.mul_lt_mul_of_pos_right hs (by positivity)
  have h4 : 2 ^ fieldDeg n * 2 ^ (Prm.L n p + 1) ≤ 2 ^ Aq n p := by
    rw [← pow_add]; exact pow_Aq n p (by unfold Aq; omega)
  omega

/-- **The inputs of the row-word block of level `i + 1`**: the register number and the decoder
outputs. -/
theorem row_RIn (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (rP n p (WR n p) i).RIn (pq n p i) ((dP n p (WR n p) i).pSd (oDe n p i))
      ((dP n p (WR n p) i).oU (oDe n p i)) ((dP n p (WR n p) i).pOk (oDe n p i)) (oRw n p i)
      (GR n p Uin a) (qR a i) (m0R a i) (Aq n p) (uR a i) (okR a i) where
  fix := GR_rowFix a hi
  hq := GR_q a hA hi
  hqA := qR_lt a hi
  hm0 := by
    rw [(dec_LIn a hA hi).sd_val]; unfold m0R; push_cast; rfl
  hm0A := m0R_lt a hA hi
  hu := fun j hj => by
    have hj' : j < sL n i := hj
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
  hcWB := ⟨cWBr_pos n p, cWBr_le n p⟩
  hcWc := ⟨Nat.one_pos, Nat.one_le_two_pow⟩
  hcMA := by
    have h1 := Lk_le n p hi
    have h2 : 2 ^ Prm.K₁ n p ≤ 2 ^ Aq n p := pow_Aq n p (by unfold Aq; omega)
    exact ⟨Nat.mul_pos (by omega) (kL_pos n i), h1.trans h2⟩
  hcMA' := rfl
  hk := kL_pos n i
  hX := by
    show 2 ^ Prm.qQ n p * (kL n i + sL n i + Prm.L n p + 1) + (kL n i + sL n i + Prm.L n p) +
      Prm.L n p + sL n i ≤ 2 ^ Aq n p
    have h1 := X_le n p hi
    have h2 : 2 ^ Prm.qQ n p * 2 ^ Prm.K₁ n p * 8 ≤ 2 ^ Aq n p := by
      rw [← pow_add, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
      exact pow_Aq n p (by unfold Aq; have := L_pos n p; omega)
    have h3 : 1 ≤ 2 ^ Prm.qQ n p := Nat.one_le_two_pow
    have h4 : 2 ^ Prm.qQ n p * (kL n i + sL n i + Prm.L n p + 1) ≤
        2 ^ Prm.qQ n p * (2 ^ Prm.K₁ n p + 1) := Nat.mul_le_mul_left _ (by omega)
    have h5 : 1 ≤ 2 ^ Prm.K₁ n p := Nat.one_le_two_pow
    nlinarith
  htD := by
    show 2 ^ Aq n p * 2 ^ Aq n p ≤ 2 ^ (2 * Aq n p + 2)
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  hW := by
    have := WR_big n p
    show Aq n p + 4 < WR n p - 1
    omega
  hbF := by show 1 ≤ Prm.bF n p; unfold Prm.bF; omega
  hWg := by
    show 3 * GtC.Ks (Prm.qQ n p) (Prm.bF n p) + (GtC.pF (Prm.bF n p) + 3) * (Prm.bF n p + 1) + 8 <
      WR n p - 1
    unfold WR; omega

/-- The phase point of the encoder register of level `i + 1`. -/
noncomputable abbrev tR (i : ℕ) :
    BGrid (Prm.L n p) (fieldDeg n) × (Fin (Prm.L n p + 1) × Fin (kL n i)) :=
  (AddrC.yE n p a i).2.1.1

/-- **The floors of the row-word block are the floors of the erasure records.** -/
theorem row_FN (i W x : ℕ) :
    RwC.RPar.FN (rP n p W i) (qR a i) (m0R a i) (okR a i) (uR a i) x =
      RowS.flI (rP n p W i).Q (rowMassB (PrmB.Kf n (sL n i)) (tR a i)) x := by
  obtain ⟨em, ea, -, -⟩ := qR_fields a W i
  refine RowSB.FN_eq_flI (PrmB.Kf n (sL n i)) (rP n p W i) (tR a i) rfl rfl em.symm ea.symm
    rfl (fun μ hμ => ?_) (fun μ hμ j hj => ?_) x
  · have e := DecC.DPar.LIn.decodeB_some (D := dP n p (WR n p) i) (n := n) (z := zR a i) hμ
    rw [e]
    exact (DecC.card_countsMS _).symm
  · have e := DecC.DPar.LIn.decodeB_some (D := dP n p (WR n p) i) (n := n) (z := zR a i) hμ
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
    ∃ x₁, (rP n p W i).Valid (qR a i) (m0R a i) (Aq n p) (uR a i) (okR a i) x₁ :=
  RowSB.valid_of (PrmB.Kf n (sL n i)) (rP n p W i) (tR a i) (row_FN a i W) rfl
    ((BQ_le n p).trans (pow_Aq n p (by unfold Aq; omega)))

end Row

end AddrR

end Refined

end LinearQuerySynthesis
