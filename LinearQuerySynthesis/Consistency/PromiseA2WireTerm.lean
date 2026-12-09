import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.WireTerm
import LinearQuerySynthesis.Consistency.PromiseA2WireProg

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/WireTerm.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.WireTerm` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireT

open SLC SLC.WExp XC Exec Bin ChainC

section Params

variable (n p r : ℕ)

end Params

section Values

variable (n p r : ℕ)

variable (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
  (a : Fin (OW.width n p r) → ZMod 2)

variable {n p r Uin}

theorem GT_valid_w (hA : AddrP.AdmW n p Uin) :
    GT n p r Uin a (KMt n p r) = if OW.depthW a ≤ Prm.J n then 1 else 0 := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  exact WireP.G_valid_w a hA

theorem GT_depth_w (hA : AddrP.AdmW n p Uin) : GT n p r Uin a (KMt n p r + 1) = (OW.depthW a : ℤ) := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]
  exact WireP.G_depth_w a hA

theorem GT_kind_w (hA : AddrP.AdmW n p Uin) :
    GT n p r Uin a (KMt n p r + 2) = ((OW.kindW a : ℕ) : ℤ) := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_kind_w a hA

theorem GT_off_w (hA : AddrP.AdmW n p Uin) :
    GT n p r Uin a (KMt n p r + 3) = ((OW.offW a : ℕ) : ℤ) := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_off_w a hA

theorem GT_X_w (hA : AddrP.AdmW n p Uin) :
    GT n p r Uin a (KMt n p r + 4) = (OW.fieldV a (OW.pX n p r) (Prm.K₁ n p) : ℤ) := by
  rw [GT_inp a (by unfold nT; omega), src1, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_X_w a hA

/-- **The matrix words** are the numerators of the matrix of level `0` along the history. -/
theorem GT_mat_w (hA : AddrP.AdmW n p Uin) {q : ℕ} (hq : q < 2 * (dT n * dT n)) :
    GT n p r Uin a (mB n p r + q) =
      ChainC.matIn (Prm.d₀ n) (PrmB.eS n p 0) (WireP.Mh n p r Uin a 0) q := by
  rw [GT_inp a (by unfold nT mB; omega), src1, ite_eq_right (by unfold mB; omega),
    ite_eq_right (by unfold mB; omega), ite_eq_right (by unfold mB; omega),
    ite_eq_right (by unfold mB; omega), ite_eq_right (by unfold mB; omega),
    ite_eq_right (by unfold mB; omega), ite_eq_right (by omega),
    show mB n p r + q - mB n p r = q by omega]
  have hfr := AddrP.bL_frame (L := Prm.L n p) (m := fieldDeg n) (d₀ := Prm.d₀ n) (W := PrmB.Wh n p)
    (Dτ := Prm.Dτ n p) (s := Prm.s n) (Kf := PrmB.Kf n) (eS := PrmB.eS n p) (Prm.J n) 0
    (Nat.zero_le _)
  have hin0 : ChainC.inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) 0 =
      2 * (Prm.d₀ n * Prm.d₀ n) := by simp [ChainC.inCh, dimR]
  have hnil : (ChainC.chP (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
      (PrmB.Kf n) (PrmB.eS n p) 0).length = 0 := rfl
  have hq' : q < 2 * (Prm.d₀ n * Prm.d₀ n) := hq
  rw [WireP.G_chain_w a hA _ (by unfold AddrP.nCh AddrP.chainP b0 AddrT.b0; omega)]
  show ChainC.chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
    (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (AddrP.Mtop n p Uin) (OW.zAt a) (b0 n p + q) = _
  rw [AddrS.chV_desc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
    (PrmB.Kf n) (PrmB.eS n p) (OW.zAt a) (Prm.J n) (AddrP.Mtop n p Uin) 0 (Nat.zero_le _) q]
  simp only [ChainC.chV, ChainC.chIn, Nat.zero_mul, Nat.not_lt_zero, ite_false, Nat.sub_zero]
  rfl

end Values

section Block

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- `v_X = [X ≤ d₀ + L - 1]`. -/
theorem GT_vX_w (hA : AddrP.AdmW n p Uin) :
    GT n p r Uin a (nT n p r) = if Xv a ≤ dT n + Prm.L n p - 1 then 1 else 0 := by
  have h := GT_pre (Uin := Uin) a (u := 0) (by norm_num)
  rw [add_zero] at h
  rw [h, preW, ite_eq_left rfl]
  have hX : Xv a < 2 ^ Prm.K₁ n p := OW.fieldV_lt a _ _
  have hdL := dL_le (n := n) (p := p)
  have hd := d_pos (n := n)
  have hW := WT_ge (n := n) (p := p) (r := r)
  have hev : (sub (cst ((dT n + Prm.L n p - 1 : ℕ) : ℤ)) (var (KMt n p r + 4))).eval
      (GT n p r Uin a) = ((dT n + Prm.L n p - 1 : ℕ) : ℤ) - Xv a := by
    simp only [WExp.eval, GT_X_w a hA]
  have hR : InRange (WT n p r) ((sub (cst ((dT n + Prm.L n p - 1 : ℕ) : ℤ))
      (var (KMt n p r + 4))).eval (GT n p r Uin a)) := by
    rw [hev]
    refine CfB.inR2 (K := Prm.K₁ n p) ?_ (by unfold aT eSc at hW; omega)
    have h1 : (Xv a : ℤ) < 2 ^ Prm.K₁ n p := by exact_mod_cast hX
    have h2 : ((dT n + Prm.L n p - 1 : ℕ) : ℤ) ≤ 2 ^ Prm.K₁ n p := by
      exact_mod_cast (show dT n + Prm.L n p - 1 ≤ 2 ^ Prm.K₁ n p by omega)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (Xv a),
      Nat.cast_nonneg (α := ℤ) (dT n + Prm.L n p - 1)]
  by_cases hc : Xv a ≤ dT n + Prm.L n p - 1
  · rw [ite_eq_left hc]
    have : (Xv a : ℤ) ≤ ((dT n + Prm.L n p - 1 : ℕ) : ℤ) := by exact_mod_cast hc
    exact AngC.geZ_one hR (by rw [hev]; linarith)
  · rw [ite_eq_right hc]
    have : ((dT n + Prm.L n p - 1 : ℕ) : ℤ) < Xv a := by exact_mod_cast (not_le.1 hc)
    exact AngC.geZ_zero hR (by rw [hev]; linarith)

theorem GT_Xc_w (hA : AddrP.AdmW n p Uin) : GT n p r Uin a (nT n p r + 1) = (Xc a : ℤ) := by
  rw [GT_pre a (by norm_num), preW, ite_eq_right (by norm_num), ite_eq_left rfl]
  simp only [WExp.eval]
  rw [GT_vX_w a hA, GT_X_w a hA, Xc]
  split_ifs <;> simp

theorem GT_r_w (hA : AddrP.AdmW n p Uin) : GT n p r Uin a (pr n p r) = (rW a : ℤ) := by
  show GT n p r Uin a (nT n p r + 3) = _
  rw [GT_pre a (by norm_num), preW, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num)]
  simp only [WExp.eval]
  rw [GT_Xc_w a hA, GT_off_w a hA, GT_N a, rW]
  push_cast; ring

theorem Mh_inv_w (hA : AddrP.AdmW n p Uin) {l : ℕ} (hl : l ≤ Prm.J n) :
    AddrS.InvT (PrmB.eS n p) (sT (Prm.aW n p) (Prm.τ₀ n p)) l (WireP.Mh n p r Uin a l) := by
  obtain ⟨U, hU⟩ := hA
  have hin := (AddrP.chain_at_w n p U Uin hU (OW.zAt a)).2.2.2.2
  have h := Prm.ok n p
  have heS : ∀ l < Prm.J n, PrmB.eS n p l = stepBits (dimR (Prm.d₀ n) (Prm.s n) l)
      (Prm.s n (l + 1)) (Prm.Dτ n p + 5 * (l + 1)) := fun l hl => by
    unfold PrmB.eS; rw [ite_eq_left hl]
  exact AddrS.hist_inv_tl (Kf := PrmB.Kf n) (fun l => Prm.sT_le_capW n p l) (Prm.capW_le n p) (fun l => Prm.sT_stepW n p l) (OW.zAt a) (Prm.J n) h.hstep heS _ hin l hl

theorem Mh0_facts_w (hA : AddrP.AdmW n p Uin) :
    (∀ x y, DenC (2 ^ eT n p) (WireP.Mh n p r Uin a 0 x y)) ∧
      ‖cm (WireP.Mh n p r Uin a 0)‖ ≤ 17 / 16 := by
  obtain ⟨hden, Uc, hUc, hUe⟩ := Mh_inv_w a hA (l := 0) (Nat.zero_le _)
  refine ⟨hden, ?_⟩
  have h1 : ‖Uc‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hUc
  have h2 : ‖cm (WireP.Mh n p r Uin a 0)‖ ≤ ‖cm (WireP.Mh n p r Uin a 0) - Uc‖ + ‖Uc‖ := by
    have := norm_add_le (cm (WireP.Mh n p r Uin a 0) - Uc) Uc
    rwa [sub_add_cancel] at this
  have hUe0 := hUe.trans (Prm.sT_le_sixteenth n p 0)
  linarith

theorem XnT_eq_w (hA : AddrP.AdmW n p Uin) (i c : Fin (dT n)) :
    XnT (Uin := Uin) a i c = numQ (eT n p) (WireP.Mh n p r Uin a 0 i c).re := by
  have hq : (i : ℕ) * dT n + c < 2 * (dT n * dT n) := by
    have : ((i : ℕ) + 1) * dT n ≤ dT n * dT n := Nat.mul_le_mul_right _ i.2
    nlinarith [c.2]
  unfold XnT
  rw [GT_mat_w a hA hq]
  exact AddrT.matIn_re (d := Prm.d₀ n) _ i c

theorem YnT_eq_w (hA : AddrP.AdmW n p Uin) (i c : Fin (dT n)) :
    YnT (Uin := Uin) a i c = numQ (eT n p) (WireP.Mh n p r Uin a 0 i c).im := by
  have hq : dT n * dT n + ((i : ℕ) * dT n + c) < 2 * (dT n * dT n) := by
    have : ((i : ℕ) + 1) * dT n ≤ dT n * dT n := Nat.mul_le_mul_right _ i.2
    nlinarith [c.2]
  unfold YnT
  rw [GT_mat_w a hA hq]
  exact AddrT.matIn_im (d := Prm.d₀ n) _ i c

/-- **The numerators read by the block** are those of the matrix of level `0`. -/
theorem repT_w (hA : AddrP.AdmW n p Uin) (i c : Fin (dT n)) :
    ((XnT (Uin := Uin) a i c : ℤ) : ℚ) = (WireP.Mh n p r Uin a 0 i c).re * 2 ^ eT n p ∧
      ((YnT (Uin := Uin) a i c : ℤ) : ℚ) = (WireP.Mh n p r Uin a 0 i c).im * 2 ^ eT n p := by
  obtain ⟨hden, -⟩ := Mh0_facts_w a hA
  rw [XnT_eq_w a hA, YnT_eq_w a hA]
  exact ⟨numQ_eq (hden i c).1, numQ_eq (hden i c).2⟩

theorem XnT_bd_w (hA : AddrP.AdmW n p Uin) (i c : Fin (dT n)) :
    (XnT (Uin := Uin) a i c).natAbs ≤ 2 ^ (eT n p + 1) ∧
      (YnT (Uin := Uin) a i c).natAbs ≤ 2 ^ (eT n p + 1) := by
  obtain ⟨-, hn⟩ := Mh0_facts_w a hA
  obtain ⟨h1, h2⟩ := repT_w a hA i c
  exact ⟨Prm.num_bd hn i c (q := 0) (by norm_num) (by rw [h1]; rfl),
    Prm.num_bd hn i c (q := 1) (by norm_num) (by rw [h2]; rfl)⟩

end Block

section TIn

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem GT_matB_w (hA : AddrP.AdmW n p Uin) {q : ℕ} (hq : q < dT n * dT n) :
    (GT n p r Uin a (mB n p r + q)).natAbs ≤ 2 ^ (eT n p + 1) ∧
      (GT n p r Uin a (mB n p r + (dT n * dT n + q))).natAbs ≤ 2 ^ (eT n p + 1) := by
  have hd : 0 < dT n := d_pos
  have hi : q / dT n < dT n := Nat.div_lt_of_lt_mul hq
  have hc : q % dT n < dT n := Nat.mod_lt _ hd
  have e : q = q / dT n * dT n + q % dT n := (Nat.div_add_mod' q (dT n)).symm
  have h := XnT_bd_w (Uin := Uin) a hA ⟨q / dT n, hi⟩ ⟨q % dT n, hc⟩
  unfold XnT YnT at h
  simp only at h
  rw [← e] at h
  exact h

/-- **The inputs of the terminal block along an address.** -/
theorem tInW_w (hA : AddrP.AdmW n p Uin) :
    (T n p r).TIn (pr n p r) (KMt n p r + 1) (KMt n p r + 2) (msrc n p r) (oTm n p r)
      (GT n p r Uin a) (rW a) (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) := by
  have hd := d_pos (n := n)
  have hK1 : Prm.K₁ n p ≤ aT n p := by unfold aT; omega
  have hdK : dT n ≤ 2 ^ Prm.K₁ n p := by have := dL_le (n := n) (p := p); omega
  have hKA : 2 ^ Prm.K₁ n p ≤ 2 ^ aT n p := Nat.pow_le_pow_right (by norm_num) hK1
  obtain ⟨-, hn⟩ := Mh0_facts_w a hA
  have hA8 : 8 ≤ 2 ^ aT n p := (AddrT.aT_ge (n := n) (p := p)).1
  obtain ⟨w1, w2, w3, w4, -⟩ := WT_facts (n := n) (p := p) (r := r)
  have hmk := mask_eq n p r
  have hjA : 2 ^ OW.jW n ≤ 2 ^ aT n p := Nat.pow_le_pow_right (by norm_num) jW_le_aT
  refine
    { fix := TmW.TermW_fix_term _ _ _ _ _ _ _ (GT_blkFix a)
      hr := GT_r_w a hA
      hrA := rW_lt a
      hcR := by show 0 < (dT n + Prm.L n p) * 2 ^ eSc n p; positivity
      hcRA := AddrT.cR_le
      hcT := Nat.two_pow_pos _
      hcTA := Nat.pow_le_pow_right (by norm_num) (show eSc n p ≤ aT n p by unfold aT; omega)
      hdA := le_trans hdK hKA
      hd := hd
      hX := fun i c hi hc => by
        show (msrc n p r (2 * (i * dT n + c))).eval (GT n p r Uin a) = XnT a i c
        rw [msrc_even hi hc]; simp only [WExp.eval, XnT]
      hY := fun i c hi hc => by
        show (msrc n p r (2 * (i * dT n + c) + 1)).eval (GT n p r Uin a) = YnT a i c
        rw [msrc_odd hi hc]; simp only [WExp.eval, YnT]
      hXb := fun i c hi hc => (XnT_bd_w a hA ⟨i, hi⟩ ⟨c, hc⟩).1
      hYb := fun i c hi hc => (XnT_bd_w a hA ⟨i, hi⟩ ⟨c, hc⟩).2
      hS := AddrT.FF_leG (T n p r) (AddrT.msG_sum_leG (T n p r)
        (Uq := WireP.Mh n p r Uin a 0) hn (fun i c => repT_w a hA i c))
      hWa := w1
      hprec := by show 7 ≤ Prm.prec n p; unfold Prm.prec; omega
      hbB := T_bB n p r
      hWang := w2
      hbF := le_rfl
      hWgate := w3
      hp1 := by
        rw [GT_depth_w a hA]
        have := WireP.depth_lt a
        exact ⟨by positivity, by exact_mod_cast (show OW.depthW a ≤ 2 ^ aT n p by omega)⟩
      hp2 := by
        rw [GT_kind_w a hA]
        have : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
        exact ⟨by positivity, by exact_mod_cast (show (OW.kindW a : ℕ) ≤ 2 ^ aT n p by omega)⟩
      hmask := fun m hm => by
        have hm' : m < KMt n p r := by rw [← hmk]; exact hm
        rw [GT_mask a hm']
        have := ZMod.val_lt (OW.bitAt a m)
        omega
      hmC := fun j hj => by
        have hj' : j < 2 * (dT n * dT n) := hj
        unfold msrc
        rw [ite_eq_left hj']
        have hj2 : j / 2 < dT n * dT n := by omega
        split_ifs with h2
        · exact (GT_matB_w a hA hj2).1
        · exact (GT_matB_w a hA hj2).2
      hmS := fun j => by unfold msrc; split_ifs <;> simp [WExp.size]
      hWc := by
        show 41 * (T n p r).V0 + dT n + Prm.K₁ n p + (KRq n p + CoefR.KF r - 1) + Prm.Kh n p + 1 +
          10 < WT n p r - 1
        rw [V0_eq]; exact w4 }

/-- **The inputs of the terminal block with binary coefficient records along an address.** -/
theorem twInW_w (hA : AddrP.AdmW n p Uin) :
    TmW.TWIn (T n p r) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (wrR n p r) (wiR n p r)
      (pr n p r) (KMt n p r + 1) (KMt n p r + 2) (msrc n p r) (oTm n p r) (GT n p r Uin a) (rW a)
      (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) where
  fix := GT_blkFix a
  tin := tInW_w a hA
  hq := rfl
  hβ := rfl
  hK := by
    show (KRq n p + CoefR.KF r - 1) + Prm.Kh n p + 1 =
      TmW.KR (Prm.qQ n p) (Prm.bB n p) + (Prm.Kh n p + CoefR.KF r)
    have := KF_pos r
    unfold KRq; omega
  hw := ⟨(CfB.dy_rootQ _ _).1.floor_eq, (CfB.dy_rootQ _ _).2.floor_eq⟩
  hKh := qQ_lt_Kh
  hWc := (WT_facts (n := n) (p := p) (r := r)).2.2.2.2

end TIn

section Bridge

end Bridge

section Output

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem phT_lt_w (hA : AddrP.AdmW n p Uin) (i : Fin (dT n)) : phT (Uin := Uin) a i < Prm.B n p :=
  (twInW_w a hA).phOf_lt' (Sum.inl i)

theorem hS_T_w (hA : AddrP.AdmW n p Uin) :
    TermS.cumF (Prm.Q n p) (msT (Uin := Uin) a) (dT n) ≤ Prm.Q n p :=
  (tInW_w a hA).hS

/-- **The records of the column of the address** are the records read by the block. -/
theorem recs_col_w (hA : AddrP.AdmW n p Uin) (hx : Xv a < dT n + Prm.L n p) :
    termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
        (OW.colOf (dT n) (Prm.L n p) (Xv a) hx) =
      ampRecs (Prm.Q n p) (Enum.labels (Fin (dT n) ⊕ Unit)) (msT (Uin := Uin) a)
        (phT (Uin := Uin) a) := by
  rw [TermS.termRecsQ_col]
  exact congrArg₂ _ (AddrT.colMs_eqG (T n p r) (Uq := U0 (Uin := Uin) a) (repT_w a hA) _
      (colOf_cOf a hx))
    (AddrT.colPh_eqG (T n p r) (Uq := U0 (Uin := Uin) a) (repT_w a hA) _ (colOf_cOf a hx))

/-- **The first lookup's word** at the terminal register of the address. -/
theorem word0_w (hA : AddrP.AdmW n p Uin) (hx : Xv a < dT n + Prm.L n p) :
    wordF₁ (OW.famW n p r) (codeT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)) lgT (OW.offW a) =
      Fin.append (natBits (Prm.K₁ n p) (TermS.codeOf ((T n p r).lab
          ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)))))
        (CoefW.cwW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3)
          (recOfR (Prm.Q n p) (Prm.B n p) (ampRecs (Prm.Q n p) (Enum.labels (Fin (dT n) ⊕ Unit))
            (msT (Uin := Uin) a) (phT (Uin := Uin) a))
            ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))))) := by
  obtain ⟨-, e2, -⟩ := rW_fields a
  rw [recs_col_w a hA hx]
  have hm := msT_nonneg (Uin := Uin) a
  have hS' := hS_T_w a hA
  obtain ⟨hk, hk1, hk2⟩ := (T n p r).k1_spec (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)
    (by rw [e2]; exact (OW.offW a).2)
  have hl := (T n p r).leftOf_lab (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a) hk
  have hn := (T n p r).lenOf_lab (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a) hk
  have hx1 : TermS.leftOf (Prm.Q n p) (msT (Uin := Uin) a)
      ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) ≤
        ((OW.offW a : Fin _) : ℕ) :=
    le_of_le_of_eq (hl.trans_le hk1) e2
  have hx2 : ((OW.offW a : Fin _) : ℕ) <
      TermS.leftOf (Prm.Q n p) (msT (Uin := Uin) a)
        ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) +
      TermS.lenOf (Prm.Q n p) (msT (Uin := Uin) a)
        ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) := by
    have h1 : TermS.leftOf (2 ^ (T n p r).qQ)
          ((T n p r).msG (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))
          ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) +
        TermS.lenOf (2 ^ (T n p r).qQ)
          ((T n p r).msG (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))
          ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a))) =
        (T n p r).FN (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)
          ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)) := by
      rw [hl, hn]; omega
    exact (lt_of_eq_of_lt e2.symm hk2).trans_eq h1.symm
  exact wordF₁_term (OW.famW n p r) hm (phT (Uin := Uin) a) hS' (OW.offW a) _ hx1 hx2

/-- **The second lookup's word** at the terminal register of the address. -/
theorem word1_w (hA : AddrP.AdmW n p Uin) (hx : Xv a < dT n + Prm.L n p) :
    wordF₂ (OW.famW n p r) (decT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)) (OW.labW a) =
      Fin.append (natBits (Prm.K₁ n p) 0)
        (CoefW.cwW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3)
          (recOfR (Prm.Q n p) (Prm.B n p) (ampRecs (Prm.Q n p) (Enum.labels (Fin (dT n) ⊕ Unit))
            (msT (Uin := Uin) a) (phT (Uin := Uin) a)) ((T n p r).lab ((T n p r).k2 (rW a))))) := by
  obtain ⟨-, -, e3⟩ := rW_fields a
  have hdec : decT (d := dT n) (K₁ := Prm.K₁ n p) (OW.labW a) =
      (T n p r).lab ((T n p r).k2 (rW a)) :=
    @AddrT.decT_labG (T n p r) (Prm.K₁ n p) instNeZero_dT (rW a) _ e3.symm
  rw [recs_col_w a hA hx, wordF₂, natBits_zero_word, hdec]
  rfl

/-- The parity of the first lookup's word with the mask is the first parity of the block. -/
theorem par0_w (hA : AddrP.AdmW n p Uin) (hx : Xv a < dT n + Prm.L n p) :
    ((dot (wordF₁ (OW.famW n p r) (codeT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)) lgT (OW.offW a)) (OW.maskW a)).val : ℤ) =
      GT n p r Uin a (TmW.oPW (T n p r) (Prm.qQ n p) (Prm.bB n p) (oTm n p r)) % 2 := by
  rw [word0_w a hA hx]
  obtain ⟨h1, h2, h3⟩ := recOfR_amp (msT_nonneg (Uin := Uin) a) (phT_lt_w a hA) (hS_T_w a hA)
    ((T n p r).lab ((T n p r).k1 (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) (rW a)))
  refine (dot_cw' (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r)
    (β := Prm.D n p + 3) _ _ h1 h2 h3 (OW.maskW a) (GT n p r Uin a) (mask_hG a)).trans ?_
  rw [(twInW_w a hA).P1W_val]
  rfl

/-- The parity of the second lookup's word with the mask is the second parity of the block. -/
theorem par1_w (hA : AddrP.AdmW n p Uin) (hx : Xv a < dT n + Prm.L n p) :
    ((dot (wordF₂ (OW.famW n p r) (decT (d := dT n) (K₁ := Prm.K₁ n p))
        (termRecsQ (L := Prm.L n p) (Prm.Q n p) (Prm.prec n p) (Prm.bB n p) (U0 (Uin := Uin) a)
          (OW.colOf (dT n) (Prm.L n p) (Xv a) hx)) (OW.labW a)) (OW.maskW a)).val : ℤ) =
      GT n p r Uin a (TmW.oPW (T n p r) (Prm.qQ n p) (Prm.bB n p) (oTm n p r) + 1) % 2 := by
  rw [word1_w a hA hx]
  obtain ⟨h1, h2, h3⟩ := recOfR_amp (msT_nonneg (Uin := Uin) a) (phT_lt_w a hA) (hS_T_w a hA)
    ((T n p r).lab ((T n p r).k2 (rW a)))
  refine (dot_cw' (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r)
    (β := Prm.D n p + 3) _ _ h1 h2 h3 (OW.maskW a) (GT n p r Uin a) (mask_hG a)).trans ?_
  rw [(twInW_w a hA).P2W_val, Prm.bsum_zero, zero_add]
  rfl

/-- **The output word of the stage**: validity, `v_X` and the tag selection of the block. -/
theorem GT_out_val_w (hA : AddrP.AdmW n p Uin) :
    GT n p r Uin a (outT n p r) =
      (if OW.depthW a ≤ Prm.J n then 1 else 0) * (if Xv a ≤ dT n + Prm.L n p - 1 then 1 else 0) *
        ((if (OW.depthW a : ℤ) = 0 then 1 else 0) *
          ((if ((OW.kindW a : ℕ) : ℤ) = 0 then 1 else 0) *
              GT n p r Uin a (TmW.oPW (T n p r) (Prm.qQ n p) (Prm.bB n p) (oTm n p r)) +
            (if ((OW.kindW a : ℕ) : ℤ) = 1 then 1 else 0) *
              GT n p r Uin a (TmW.oPW (T n p r) (Prm.qQ n p) (Prm.bB n p) (oTm n p r) + 1))) := by
  rw [GT_fin a, finW]
  simp only [WExp.eval]
  rw [GT_valid_w a hA, GT_vX_w a hA, (twInW_w a hA).sel_val, GT_depth_w a hA, GT_kind_w a hA]

/-- **At every terminal address the stage outputs the bit of the wire oracle**, for every mask:
the two lookups at the columns `X < d₀ + L`, and `0` at the empty column numbers `X ≥ d₀ + L` and
at the kinds other than the two lookups. -/
theorem term_bit_w (hA : AddrP.AdmW n p Uin) (h0 : OW.depthW a = 0) :
    OW.oracleBitWire n p r Uin a = ((GT n p r Uin a (outT n p r) : ℤ) : ZMod 2) := by
  rw [GT_out_val_w a hA, h0, ite_eq_left (Nat.zero_le _), Nat.cast_zero, ite_eq_left rfl, one_mul,
    one_mul]
  by_cases hx : Xv a < dT n + Prm.L n p
  · rw [ite_eq_left (show Xv a ≤ dT n + Prm.L n p - 1 by omega), one_mul]
    rcases (show (OW.kindW a : ℕ) = 0 ∨ (OW.kindW a : ℕ) = 1 ∨ 2 ≤ (OW.kindW a : ℕ) by omega)
      with hk | hk | hk
    · rw [hk, Nat.cast_zero, ite_eq_left rfl, ite_eq_right (by norm_num), one_mul, zero_mul,
        add_zero, oracle_k0 a h0 hx (Fin.ext hk), ← cast_mod2, ← par0_w a hA hx, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    · rw [hk, Nat.cast_one, ite_eq_right (by norm_num), ite_eq_left rfl, zero_mul, one_mul,
        zero_add, oracle_k1 a h0 hx (Fin.ext hk), ← cast_mod2, ← par1_w a hA hx, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    · rw [ite_eq_right (show ¬ ((OW.kindW a : ℕ) : ℤ) = 0 by omega),
        ite_eq_right (show ¬ ((OW.kindW a : ℕ) : ℤ) = 1 by omega), oracle_k2 a h0 hk]
      simp
  · have hd := d_pos (n := n)
    rw [ite_eq_right (show ¬ Xv a ≤ dT n + Prm.L n p - 1 by omega), zero_mul, oracle_X a h0 hx]
    simp

/-- **Away from the terminal addresses** the stage outputs `0`. -/
theorem term_zero_w (hA : AddrP.AdmW n p Uin) (h0 : OW.depthW a ≠ 0) :
    GT n p r Uin a (outT n p r) = 0 := by
  rw [GT_out_val_w a hA, ite_eq_right (show ¬ ((OW.depthW a : ℕ) : ℤ) = 0 by exact_mod_cast h0)]
  ring

end Output

section Compiled

variable (n p r : ℕ)

end Compiled

section Circuit

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The input words of the stage lie in the range of its word length.** -/
theorem in_range_w (hA : AddrP.AdmW n p Uin) {u : ℕ} (hu : u < nT n p r) :
    InRange (WT n p r) (GT n p r Uin a u) := by
  obtain ⟨-, w2, -, -, -⟩ := WT_facts (n := n) (p := p) (r := r)
  have hW := WT_ge (n := n) (p := p) (r := r)
  unfold aT eSc at hW
  have hb01 : ∀ {x : ℤ}, x = 0 ∨ x = 1 → InRange (WT n p r) x := fun h =>
    CfB.inR2 (CfB.abs01 h) (by omega)
  have hnn : ∀ {x : ℤ} {K : ℕ}, 0 ≤ x → x ≤ 2 ^ K → K < WT n p r - 1 →
      InRange (WT n p r) x :=
    fun h0 h1 hK => CfB.inR2 (by rw [abs_of_nonneg h0]; exact h1) hK
  by_cases h1 : u < KMt n p r
  · rw [GT_mask a h1]; exact hb01 (bit01 _)
  by_cases h2 : u = KMt n p r
  · subst h2; rw [GT_valid_w a hA]; exact hb01 (by split_ifs <;> simp)
  by_cases h3 : u = KMt n p r + 1
  · subst h3; rw [GT_depth_w a hA]
    have hd := WireP.depth_lt a
    have hj := jW_le_aT (n := n) (p := p)
    unfold aT eSc at hj
    exact hnn (by positivity) (by exact_mod_cast hd.le) (by omega)
  by_cases h4 : u = KMt n p r + 2
  · subst h4; rw [GT_kind_w a hA]
    have hk : (OW.kindW a : ℕ) < 2 ^ 3 := (OW.kindW a).2
    exact hnn (by positivity) (by exact_mod_cast hk.le) (by omega)
  by_cases h5 : u = KMt n p r + 3
  · subst h5; rw [GT_off_w a hA]
    have hk : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
    exact hnn (by positivity) (by exact_mod_cast hk.le) (by omega)
  by_cases h6 : u = KMt n p r + 4
  · subst h6; rw [GT_X_w a hA]
    have hk := OW.fieldV_lt a (OW.pX n p r) (Prm.K₁ n p)
    exact hnn (by positivity) (by exact_mod_cast hk.le) (by omega)
  by_cases h7 : u < mB n p r
  · obtain ⟨i, rfl⟩ : ∃ i, u = KMt n p r + 5 + i := ⟨u - (KMt n p r + 5), by omega⟩
    rw [GT_lab a (show i < Prm.K₁ n p by unfold mB at h7; omega)]
    exact hb01 (bit01 _)
  obtain ⟨q, rfl⟩ : ∃ q, u = mB n p r + q := ⟨u - mB n p r, by omega⟩
  have hq : q < 2 * (dT n * dT n) := by unfold nT mB at hu; omega
  have hab : ∀ {x : ℤ}, x.natAbs ≤ 2 ^ (eT n p + 1) → InRange (WT n p r) x := fun h =>
    CfB.inR2 (K := eT n p + 1) (by rw [Int.abs_eq_natAbs]; exact_mod_cast h) (by omega)
  by_cases hq1 : q < dT n * dT n
  · exact hab (GT_matB_w a hA hq1).1
  · obtain ⟨q', rfl⟩ : ∃ q', q = dT n * dT n + q' := ⟨q - dT n * dT n, by omega⟩
    exact hab (GT_matB_w a hA (show q' < dT n * dT n by omega)).2

/-- The words before the block lie in the range of the word length. -/
theorem preW_allIn_w (hA : AddrP.AdmW n p Uin) (u : Fin 4) :
    (preW n p r u).AllIn (WT n p r) (GT n p r Uin a) := by
  have hW := WT_ge (n := n) (p := p) (r := r)
  unfold aT eSc at hW
  have hX : |GT n p r Uin a (KMt n p r + 4)| ≤ 2 ^ Prm.K₁ n p := by
    rw [GT_X_w a hA, abs_of_nonneg (by positivity)]
    exact_mod_cast (OW.fieldV_lt a _ _).le
  have hv : |GT n p r Uin a (nT n p r)| ≤ 2 ^ Prm.K₁ n p := by
    have h1 : (1 : ℤ) ≤ 2 ^ Prm.K₁ n p := one_le_pow₀ (by norm_num)
    rw [GT_vX_w a hA]
    split_ifs
    · rw [abs_one]; exact h1
    · rw [abs_zero]; exact le_trans zero_le_one h1
  have heSc : eSc n p = Prm.qQ n p + Prm.K₁ n p := rfl
  have hKe : 2 ^ Prm.K₁ n p ≤ 2 ^ eSc n p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQe : 2 ^ Prm.qQ n p ≤ 2 ^ eSc n p := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases u with ⟨u, hu⟩
  unfold preW
  split_ifs with h0 h1 h2
  · have hdL := dL_le (n := n) (p := p)
    have hc : |((dT n + Prm.L n p - 1 : ℕ) : ℤ)| ≤ 2 ^ Prm.K₁ n p := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (show dT n + Prm.L n p - 1 ≤ 2 ^ Prm.K₁ n p by omega)
    exact (CfB.BV.gz (CfB.BV.sb (CfB.BV.ct hc) (CfB.BV.vr hX))).allIn (by omega)
  · exact (CfB.BV.ml (CfB.BV.vr hv) (CfB.BV.vr hX)).allIn (by omega)
  · exact WireP.fldE_allIn (o := KMt n p r + 5) (K := Prm.K₁ n p) (by omega)
      fun i hi => by rw [GT_lab a hi]; exact bit01 _
  · have hXc : |GT n p r Uin a (nT n p r + 1)| ≤ 2 ^ eSc n p := by
      rw [GT_Xc_w a hA, abs_of_nonneg (by positivity)]
      have h1 := Xc_lt a
      have h2 := dL_le (n := n) (p := p)
      exact_mod_cast (show Xc a ≤ 2 ^ eSc n p by omega)
    have hO : |GT n p r Uin a (KMt n p r + 3)| ≤ 2 ^ eSc n p := by
      rw [GT_off_w a hA, abs_of_nonneg (by positivity)]
      have h1 : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
      exact_mod_cast (show (OW.offW a : ℕ) ≤ 2 ^ eSc n p by omega)
    have hN : |GT n p r Uin a (nT n p r + 2)| ≤ 2 ^ eSc n p := by
      rw [GT_N a, abs_of_nonneg (by positivity)]
      have h1 := bitsNat_lt (OW.labW a)
      exact_mod_cast (show bitsNat (OW.labW a) ≤ 2 ^ eSc n p by omega)
    exact (CfB.BV.ad (CfB.BV.ml (CfB.BV.vr hXc) (CfB.BV.ct (CfB.abs_pow2 (eSc n p))))
      (CfB.BV.ad (CfB.BV.vr hO)
        (CfB.BV.ml (CfB.BV.ct (CfB.abs_pow2 (Prm.qQ n p))) (CfB.BV.vr hN)))).allIn
      (by unfold eSc; omega)

/-- The output word lies in the range of the word length. -/
theorem finW_allIn_w (hA : AddrP.AdmW n p Uin) :
    (finW n p r).AllIn (WT n p r) (GT n p r Uin a) := by
  have hW := WT_ge (n := n) (p := p) (r := r)
  have hb01 : ∀ {x : ℤ}, x = 0 ∨ x = 1 → InRange (WT n p r) x := fun h =>
    CfB.inR2 (CfB.abs01 h) (by omega)
  have h1 : GT n p r Uin a (KMt n p r) = 0 ∨ GT n p r Uin a (KMt n p r) = 1 := by
    rw [GT_valid_w a hA]; split_ifs <;> simp
  have h2 : GT n p r Uin a (nT n p r) = 0 ∨ GT n p r Uin a (nT n p r) = 1 := by
    rw [GT_vX_w a hA]; split_ifs <;> simp
  have hs : InRange (WT n p r) (GT n p r Uin a (selT n p r)) := by
    have := wexp_inRange ((twInW_w a hA).pW_allIn (u := 2) (by norm_num))
    rwa [← (twInW_w a hA).fixP 2 (by norm_num)] at this
  have h12 : GT n p r Uin a (KMt n p r) * GT n p r Uin a (nT n p r) = 0 ∨
      GT n p r Uin a (KMt n p r) * GT n p r Uin a (nT n p r) = 1 := by
    rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h']
  unfold finW
  simp only [WExp.AllIn, WExp.eval]
  refine ⟨⟨hb01 h1, hb01 h2, hb01 h12⟩, hs, ?_⟩
  rcases h12 with h | h <;> rw [h]
  · rw [zero_mul]; exact inRange_zero
  · rw [one_mul]; exact hs

/-- **Every word of the program lies in the range of the word length**, and the preconditions
hold. -/
theorem progT_allIn_w (hA : AddrP.AdmW n p Uin) :
    ∀ y ∈ progT n p r, y.AllIn (WT n p r) (GT n p r Uin a) ∧ y.Pre (GT n p r Uin a) := by
  have hblk : ∀ y ∈ blkT n p r, y.AllIn (WT n p r) (GT n p r Uin a) ∧ y.Pre (GT n p r Uin a) :=
    (twInW_w a hA).allIn_pre
  intro y hy
  unfold progT at hy
  generalize blkT n p r = B at hy hblk
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with h | h | rfl
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h
    exact ⟨preW_allIn_w a hA u, trivial⟩
  · exact hblk y h
  · exact ⟨finW_allIn_w a hA, trivial⟩

/-- **The Boolean circuit of the terminal stage**, on the words read from the first stage: well
formed, every word holds the value of the run and lies below the end of the circuit, and at most
`2 + 32 W_T² · size` gates. -/
theorem stage_circuit_w (hA : AddrP.AdmW n p Uin) :
    WF (nT n p r * WT n p r) (circT n p r) ∧
      (∀ u < nT n p r + (progT n p r).length,
        Holds (run (inBits (WT n p r) (nT n p r) (GT n p r Uin a)) (nT n p r * WT n p r)
            (circT n p r)) (outW n p r u) (WT n p r) (GT n p r Uin a u)) ∧
      (∀ u < nT n p r + (progT n p r).length,
        Below (nT n p r * WT n p r + (circT n p r).length) (outW n p r u)) ∧
      (circT n p r).length ≤ 2 + 32 * WT n p r ^ 2 * xletsSize (progT n p r) := by
  have hW1 : 1 ≤ WT n p r := by have := WT_ge (n := n) (p := p) (r := r); omega
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW1 (progT_ok n p r) (x := GT n p r Uin a)
    (fun _ _ => rfl) (fun u hu => in_range_w a hA hu) (GT_fix a) (progT_allIn_w a hA)
  exact ⟨c1, c2, xletCirc_below hW1 (progT_ok n p r) (fun u hu => in_range_w a hA hu) (GT_fix a)
    (progT_allIn_w a hA), c3⟩

end Circuit

section Size

variable (n p r : ℕ)

end Size

end WireT

end Refined

end LinearQuerySynthesis
