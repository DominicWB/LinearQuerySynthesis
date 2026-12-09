import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.WireColT
import LinearQuerySynthesis.Consistency.PromiseA2WireColS
import LinearQuerySynthesis.Consistency.PromiseA2WireColV

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/WireColT.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.WireColT` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace WireC

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

section Setup

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The inputs of the column-word block of level `i + 1`** along an address. -/
theorem col_CIn_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (cP n p r (WW n p r) i).CIn (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
      (pB n p r i) (oCo n p r i) (GC n p r Uin a) (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r) := by
  have h := Prm.ok n p
  have hK1e : Prm.K₁ n p ≤ eScW n p r := by unfold eScW; omega
  have hqQe : Prm.qQ n p ≤ eScW n p r := by unfold eScW; omega
  have hq3 : 3 ≤ Prm.qQ n p := by unfold Prm.qQ; omega
  have hAe : 2 ^ eScW n p r * 8 ≤ 2 ^ AW n p r := by
    have e : 2 ^ AW n p r = 2 ^ eScW n p r * 2 ^ (eScW n p r + 2) := by
      rw [← pow_add]; unfold AW; congr 1; ring
    rw [e]
    refine Nat.mul_le_mul_left _ ?_
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (eScW n p r + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK1 : 2 ^ Prm.K₁ n p ≤ 2 ^ eScW n p r := Nat.pow_le_pow_right (by norm_num) hK1e
  have hqQ : 2 ^ Prm.qQ n p ≤ 2 ^ eScW n p r := Nat.pow_le_pow_right (by norm_num) hqQe
  have h8 : 8 ≤ 2 ^ eScW n p r := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ eScW n p r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hρA : Xc a i < 2 ^ AW n p r := by
    have h1 : Xv a < 2 ^ Prm.K₁ n p := OW.fieldV_lt a _ _
    have : Xc a i < 2 ^ Prm.K₁ n p := by unfold Xc; split_ifs <;> omega
    omega
  have hκA : (OW.kindW a : ℕ) < 2 ^ AW n p r := by
    have : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
    omega
  have hDA : 2 * (cP n p r (WW n p r) i).D + (cP n p r (WW n p r) i).d +
      (cP n p r (WW n p r) i).Q + 4 ≤ 2 ^ AW n p r := by
    have h1 := h.hK
    have h2 := h.hDmax i (by omega)
    have h3 := h.hDmax (i + 1) (by omega)
    have hK' := h.hK'
    have hD2 : 2 * ((Prm.L n p + 1) * AddrC.kL n i) ≤ 2 ^ Prm.K₁ n p := by
      calc 2 * ((Prm.L n p + 1) * AddrC.kL n i) ≤ 2 * ((Prm.L n p + 1) * 2 ^ n) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
        _ = 2 * (Prm.L n p + 1) * 2 ^ n := by ring
        _ ≤ _ := h1
    have hd : AddrC.kL n i + AddrC.sL n i ≤ 2 ^ Prm.K₁ n p := by
      have e : AddrC.kL n i + AddrC.sL n i = dimR (Prm.d₀ n) (Prm.s n) (i + 1) := rfl
      omega
    show 2 * ((Prm.L n p + 1) * AddrC.kL n i) + (AddrC.kL n i + AddrC.sL n i) +
      2 ^ Prm.qQ n p + 4 ≤ 2 ^ AW n p r
    omega
  have hfix := ClW.ColW_fix_col _ _ _ _ _ _ _ (GC_blkParts (Uin := Uin) a hi).2.2.1
  exact ⟨hfix, GC_q_w a hA, GC_ρ_w a hA hi, GC_kind_w a hA, qW_lt a, hρA, hκA,
    dimR_pos (Prm.s n) h.hd0 i, hDA, by
      show AW n p r + 4 < WW n p r - 1
      have := WW_ge (n := n) (p := p) (r := r)
      have := VW_ge (n := n) (p := p) (r := r)
      omega⟩

/-- **The specification of the column-word block of level `i + 1`** along an address. -/
theorem col_SpecZ_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n)
    (SC : (cP n p r (WW n p r) i).CIn (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
      (pB n p r i) (oCo n p r i) (GC n p r Uin a) (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r)) :
    SC.SpecZ (WpL n p r Uin a i) (czL n p r a i) (ZtL a i) (xL a i) := by
  obtain ⟨hden, -, -⟩ := lvl_facts_w a hA hi
  have hV := StageC.vnum_of_den hden
  refine ⟨fun p' c' q hq' => ?_, fun j hj b hb => ?_, fun j hj => ?_, ?_, ?_, (enum_xL a i).symm⟩
  · have hp' : (p' : ℕ) < AddrC.dL n i := p'.2
    have hc' : (c' : ℕ) < AddrC.dL n i := c'.2
    have e1 : (cP n p r (WW n p r) i).wP (pW n p r i) p' c' q =
        pW n p r i + (2 * ((p' : ℕ) * AddrC.dL n i + c') + q) := rfl
    have e2 : (cP n p r (WW n p r) i).eV = PrmB.eS n p (i + 1) := rfl
    rw [e1, e2, GC_w_w a hA hi hp' hc' hq']
    have hx := hV (finSumFinEquiv.symm p') (finSumFinEquiv.symm c')
    erw [AddrC.ix_symm (k := AddrC.kL n i) (s := AddrC.sL n i) p',
      AddrC.ix_symm (k := AddrC.kL n i) (s := AddrC.sL n i) c'] at hx
    have h2 : (2 : ℚ) ^ PrmB.eS n p (i + 1) ≠ 0 := by positivity
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · rw [ite_eq_left rfl]
      erw [hx]
      simp only [part, ite_true]
      field_simp
    · rw [ite_eq_right one_ne_zero]
      erw [hx]
      simp only [part, one_ne_zero, ite_false]
      field_simp
  · exact GC_b_w a hA hi hj hb
  · have hj' : j < AddrC.sL n i := hj
    rw [czL, dite_eq_left hj']
    exact ZMod.val_lt _
  · show Prm.bR n p ≤ PrmB.bZ n p
    unfold Prm.bR PrmB.bZ; omega
  · show (phaseQB (PrmB.bZ n p) (AddrC.KcL n i) (OW.zAt a (i + 1))).get = _
    unfold phaseQB
    rw [QArr.get_ofMat]
    congr 1
    funext j
    show _ = qpow (PrmB.bZ n p) (rootQ (PrmB.bZ n p) (AddrC.eK n p)) (czL n p r a i j)
    rw [czL, dite_eq_left j.2]

/-- The norms of the selected matrix `W` or `W†` of level `i + 1`. -/
theorem col_norms_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    ‖cm ((cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i))‖ ≤ 17 / 16 ∧
      ‖blkD (cm ((cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i)))‖ ≤ 9 / 16 ∧
      ‖blkC (cm ((cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i)))‖ ≤
        17 / 16 := by
  obtain ⟨-, hWn, hDn⟩ := lvl_facts_w a hA hi
  exact Prm.sel_norms hWn hDn (OW.kindW a : ℕ)

/-- **The masses of the column records of level `i + 1` sum to at most `1`.** -/
theorem col_sum_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n)
    {SC : (cP n p r (WW n p r) i).CIn (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
      (pB n p r i) (oCo n p r i) (GC n p r Uin a) (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r)}
    (T : SC.SpecZ (WpL n p r Uin a i) (czL n p r a i) (ZtL a i) (xL a i)) :
    ∑ y, T.ms y ≤ 1 := by
  obtain ⟨-, hDs, hCs⟩ := col_norms_w a hA hi
  obtain ⟨hεZ, hbud⟩ := AddrC.εL_facts n p hi
  show ∑ y, ColZ.cMassZ (Prm.bR n p) (ZtL a i)
    ((cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i)) (xL a i) y ≤ 1
  rcases (xL a i) with (b' | j) | l
  · exact Prm.keptMass_sum b'
  · exact ColB.colMassQB_sum_le (AddrC.KcL n i) hDs hCs _ (col_phase a i) hεZ (Prm.bR n p) hbud j
  · simp [ColZ.cMassZ]

/-- **The inputs `CIn2` of the column-word block of level `i + 1`** along an address. -/
theorem col_CIn2_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n)
    {SC : (cP n p r (WW n p r) i).CIn (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
      (pB n p r i) (oCo n p r i) (GC n p r Uin a) (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r)}
    (T : SC.SpecZ (WpL n p r Uin a i) (czL n p r a i) (ZtL a i) (xL a i)) :
    (cP n p r (WW n p r) i).CIn2 (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
      (pB n p r i) (oCo n p r i) (GC n p r Uin a) (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r) := by
  obtain ⟨-, hDs, hCs⟩ := col_norms_w a hA hi
  obtain ⟨hεZ, hbud⟩ := AddrC.εL_facts n p hi
  have hW := WW_ge (n := n) (p := p) (r := r)
  exact
    { toCIn := SC
      hS := T.FN_D_le (col_sum_w a hA hi T)
      hgb := T.gv_bd fun j _ hh a' q =>
        ColB.pathOut_part_leB (AddrC.KcL n i) hDs hCs _ (col_phase a i) hεZ (Prm.bR n p) hbud j
          hh a' q
      hprec := by show 7 ≤ Prm.prec n p; unfold Prm.prec; omega
      hbB := by show 1 ≤ Prm.bB n p; unfold Prm.bB; omega
      hbF := le_rfl
      hWang := by
        show Prm.bR n p + 1 + (Prm.prec n p + 3) * (Prm.bB n p + 1) + 4 < WW n p r - 1
        unfold WW; omega
      hWgate := by
        show 3 * GtC.Ks (Prm.qQ n p) 1 + (GtC.pF 1 + 3) * (1 + 1) + 8 < WW n p r - 1
        unfold WW; omega }

/-- **The range conditions of the column-word block of level `i + 1`** along an address. -/
theorem col_CRgZ_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n)
    {S2 : (cP n p r (WW n p r) i).CIn2 (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
      (pB n p r i) (oCo n p r i) (GC n p r Uin a) (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r)}
    (T : S2.toCIn.SpecZ (WpL n p r Uin a i) (czL n p r a i) (ZtL a i) (xL a i)) :
    S2.CRgZ T (VW n p r) := by
  have h := Prm.ok n p
  obtain ⟨-, hWn, -⟩ := lvl_facts_w a hA hi
  obtain ⟨hVn, hDs, -⟩ := col_norms_w a hA hi
  obtain ⟨hεZ, hbud⟩ := AddrC.εL_facts n p hi
  obtain ⟨hbZ9, hbZK⟩ := phase_bits (a := Prm.lam n p) (n := n) (K := AddrC.eK n p)
    (D := Prm.D n p)
  have hmk := mask_eq n p r
  have hmask1 : ∀ m < Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1,
      (GC n p r Uin a m).natAbs ≤ 1 := by
    intro m hm
    have hm' : m < KMc n p r := by
      have : Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1 = KMc n p r := hmk
      omega
    rw [GC_mask a hm', Int.natAbs_natCast]
    have := ZMod.val_lt (OW.bitAt a m)
    omega
  have hVp : (cP n p r (WW n p r) i).D * (((cP n p r (WW n p r) i).L + 1) *
      2 ^ (2 * (cP n p r (WW n p r) i).bR + 3)) ≤ 2 ^ VW n p r := by
    show (Prm.L n p + 1) * AddrC.kL n i * ((Prm.L n p + 1) * 2 ^ (2 * Prm.bR n p + 3)) ≤
      2 ^ VW n p r
    exact (Prm.vp_aux (h.hDmax i (by omega)) Nat.one_le_two_pow h.hK).trans
      (Nat.pow_le_pow_right (by norm_num) (by unfold VW; omega))
  have hE := PrmB.eS_le n p (i + 1)
  have hW := WW_ge (n := n) (p := p) (r := r)
  exact
    { hWn := hWn
      hVn := hVn
      hD := hDs
      hpr := fun j _ hh j' q =>
        ColB.pathRow_part_leB (AddrC.KcL n i) hDs _ (col_phase a i) hεZ (Prm.bR n p) hbud j hh j' q
      hbZ9 := hbZ9
      hbZK := hbZK
      hVA := by unfold VW; omega
      hVe := by show PrmB.eS n p (i + 1) + PrmB.bZ n p + 3 ≤ VW n p r; unfold VW; omega
      hVz := by show 2 * PrmB.bZ n p + 3 ≤ VW n p r; unfold VW; omega
      hVp := hVp
      hVs := by
        show eScW n p r + Prm.qQ n p + K2w n p r + Prm.bB n p + 1 ≤ VW n p r
        unfold VW; omega
      hrec := hrecW
      hmask := hmask1
      hK := by
        show Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1 ≤ 2 ^ VW n p r
        exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by unfold VW; omega))
      hW := by show VW n p r * 20 < WW n p r - 1; omega
      hWa := by
        show 2 * (Prm.bR n p + 1) + (Prm.prec n p + 3) * (Prm.bB n p + 1) + 8 < WW n p r - 1
        unfold WW; omega }

/-- **The setting of the column-word block of level `i + 1`** along an address: the inputs of the
block with binary coefficient records, the specification and the ranges of its prefix. -/
theorem col_setup_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    ∃ (S : ClW.CWIn (cP n p r (WW n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
        (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
        (pB n p r i) (oCo n p r i) (GC n p r Uin a) (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r))
      (T : S.cin.toCIn.SpecZ (WpL n p r Uin a i) (czL n p r a i) (ZtL a i) (xL a i)),
      (∑ y, T.ms y ≤ 1) ∧ S.cin.CRgZ T (VW n p r) := by
  have T := col_SpecZ_w a hA hi (col_CIn_w a hA hi)
  have S2 := col_CIn2_w a hA hi T
  have hmk := mask_eq n p r
  have hW := WW_ge (n := n) (p := p) (r := r)
  let S : ClW.CWIn (cP n p r (WW n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
      (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
      (pB n p r i) (oCo n p r i) (GC n p r Uin a) (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r) :=
    { fix := (GC_blkParts (Uin := Uin) a hi).2.2.1
      cin := S2
      hq := rfl
      hβ := rfl
      hK := by
        show K2w n p r + Prm.Kh n p + 1 = _
        exact K2w_eq n p r
      hm01 := fun m hm => by
        have hm' : m < KMc n p r := by
          have : Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1 = KMc n p r := hmk
          show m < KMc n p r
          have : m < Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1 := hm
          omega
        rw [GC_mask a hm']
        exact WireT.bit01 _
      hw := ⟨(CfB.dy_rootQ _ _).1.floor_eq, (CfB.dy_rootQ _ _).2.floor_eq⟩
      hKh := WireT.qQ_lt_Kh
      hWc := by
        show 4 * CfB.bP r (Prm.bB n p) + 2 * r + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 60 <
          WW n p r - 1
        unfold WW; omega }
  exact ⟨S, T, col_sum_w a hA hi T, col_CRgZ_w a hA hi T⟩

end Setup

end WireC

end Refined

end LinearQuerySynthesis
