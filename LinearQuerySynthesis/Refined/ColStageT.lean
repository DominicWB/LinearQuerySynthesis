/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ColStageS

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The column stage of the raw-address circuit: the setting of the blocks

**`col_setup`**: along every address, the column-word block of every level `i + 1 ≤ J` meets the
inputs `CIn2` and the specification `SpecZ` of `ClC.CPar.Col` for the permuted matrix
`P_π⁻¹ V` of the level, the phase matrix `phaseQB b_Z K z` of the grid point `z` of the level, the
register number of the offset and the label word and the label `ρ` of the encoder register of the
level; the masses of its records sum to at most `1`, and the range conditions `CRgZ` hold with the
word exponent `VC`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrC

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

theorem ix_symm {k s : ℕ} (x : Fin (k + s)) :
    ChildC.ix (finSumFinEquiv.symm x : Fin k ⊕ Fin s) = (x : ℕ) := by
  have h := ChainC.finSum_toIx (k := k) (s := s) x.2
  have e : ChildC.toIx (k := k) (s := s) x x.2 = finSumFinEquiv.symm x := by
    rw [Equiv.eq_symm_apply, h]
  rw [← e, ChildC.ix_toIx]

section Setup

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- The phase matrix of level `i + 1` at the grid point of the address. -/
noncomputable abbrev ZtL (i : ℕ) : QArr (sL n i) (sL n i) :=
  phaseQB (PrmB.bZ n p) (KcL n i) (AddrP.zsv n p a (i + 1))

/-- **The inputs of the column-word block of level `i + 1`** along an address. -/
theorem col_CIn (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (cP n p (WC n p) i).CIn (pq n p i) (iB n p i) (KMc n p + 2) (pW n p i) (pB n p i)
      (oCo n p i) (GC n p Uin a) (qL a i) (ρL a i) (AddrP.kdv n p a) (AC n p) := by
  have h := Prm.ok n p
  have hK1e : Prm.K₁ n p ≤ eScC n p := by unfold eScC; omega
  have hqQe : Prm.qQ n p ≤ eScC n p := by unfold eScC; omega
  have hq3 : 3 ≤ Prm.qQ n p := by unfold Prm.qQ; omega
  have hAe : 2 ^ eScC n p * 8 ≤ 2 ^ AC n p := by
    have e : 2 ^ AC n p = 2 ^ eScC n p * 2 ^ (eScC n p + 2) := by
      rw [← pow_add]; unfold AC; congr 1; ring
    rw [e]
    refine Nat.mul_le_mul_left _ ?_
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (eScC n p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK1 : 2 ^ Prm.K₁ n p ≤ 2 ^ eScC n p := Nat.pow_le_pow_right (by norm_num) hK1e
  have hqQ : 2 ^ Prm.qQ n p ≤ 2 ^ eScC n p := Nat.pow_le_pow_right (by norm_num) hqQe
  have h8 : 8 ≤ 2 ^ eScC n p := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ eScC n p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hρA : ρL a i < 2 ^ AC n p := by
    have h1 := AddrP.ρv_lt (n := n) (p := p) a i
    have h2 := h.hDmax (i + 1) (by omega)
    have h3 := h.hK'
    have e : dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) = dimR (Prm.d₀ n) (Prm.s n) (i + 1) :=
      rfl
    have : ρL a i < 2 ^ Prm.K₁ n p := by
      show AddrP.ρv n p a i < _
      omega
    omega
  have hκA : AddrP.kdv n p a < 2 ^ AC n p := by
    have : AddrP.kdv n p a < 8 := Nat.mod_lt _ (by norm_num)
    omega
  have hDA : 2 * (cP n p (WC n p) i).D + (cP n p (WC n p) i).d + (cP n p (WC n p) i).Q + 4 ≤
      2 ^ AC n p := by
    have h1 := h.hK
    have h2 := h.hDmax i (by omega)
    have h3 := h.hDmax (i + 1) (by omega)
    have hK' := h.hK'
    have hD2 : 2 * ((Prm.L n p + 1) * kL n i) ≤ 2 ^ Prm.K₁ n p := by
      calc 2 * ((Prm.L n p + 1) * kL n i) ≤ 2 * ((Prm.L n p + 1) * 2 ^ n) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
        _ = 2 * (Prm.L n p + 1) * 2 ^ n := by ring
        _ ≤ _ := h1
    have hd : kL n i + sL n i ≤ 2 ^ Prm.K₁ n p := by
      have e : kL n i + sL n i = dimR (Prm.d₀ n) (Prm.s n) (i + 1) := rfl
      omega
    show 2 * ((Prm.L n p + 1) * kL n i) + (kL n i + sL n i) + 2 ^ Prm.qQ n p + 4 ≤ 2 ^ AC n p
    omega
  exact ⟨GC_colFix (Uin := Uin) a hi, GC_q a hA hi, GC_rho a hA hi, GC_kind a hA, qL_lt a i, hρA,
    hκA, dimR_pos (Prm.s n) h.hd0 i, hDA, by show AC n p + 4 < WC n p - 1; unfold WC VC; omega⟩

/-- **The specification of the column-word block of level `i + 1`** along an address. -/
theorem col_SpecZ (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n)
    (SC : (cP n p (WC n p) i).CIn (pq n p i) (iB n p i) (KMc n p + 2) (pW n p i) (pB n p i)
      (oCo n p i) (GC n p Uin a) (qL a i) (ρL a i) (AddrP.kdv n p a) (AC n p)) :
    SC.SpecZ (WpL n p Uin a i) (czL n p a i) (ZtL a i) (yE n p a i).1 := by
  obtain ⟨hden, -, -⟩ := lvl_facts a hA hi
  have hV := StageC.vnum_of_den hden
  refine ⟨fun p' c' q hq' => ?_, fun j hj b hb => ?_, fun j hj => ?_, ?_, ?_, rfl⟩
  · have hp' : (p' : ℕ) < dL n i := p'.2
    have hc' : (c' : ℕ) < dL n i := c'.2
    have e1 : (cP n p (WC n p) i).wP (pW n p i) p' c' q =
        pW n p i + (2 * ((p' : ℕ) * dL n i + c') + q) := rfl
    have e2 : (cP n p (WC n p) i).eV = PrmB.eS n p (i + 1) := rfl
    rw [e1, e2, GC_w a hA hi hp' hc' hq']
    have hx := hV (finSumFinEquiv.symm p') (finSumFinEquiv.symm c')
    erw [ix_symm (k := kL n i) (s := sL n i) p', ix_symm (k := kL n i) (s := sL n i) c'] at hx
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
  · exact GC_b a hA hi hj hb
  · have hj' : j < sL n i := hj
    rw [czL, dite_eq_left hj']
    exact ZMod.val_lt _
  · show Prm.bR n p ≤ PrmB.bZ n p
    unfold Prm.bR PrmB.bZ; omega
  · show (phaseQB (PrmB.bZ n p) (KcL n i) (AddrP.zsv n p a (i + 1))).get = _
    unfold phaseQB
    rw [QArr.get_ofMat]
    congr 1
    funext j
    show _ = qpow (PrmB.bZ n p) (rootQ (PrmB.bZ n p) (eK n p)) (czL n p a i j)
    rw [czL, dite_eq_left j.2]

/-- The norms of the selected matrix `W` or `W†` of level `i + 1`. -/
theorem col_norms (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    ‖cm ((cP n p (WC n p) i).Vsel (AddrP.kdv n p a) (WpL n p Uin a i))‖ ≤ 17 / 16 ∧
      ‖blkD (cm ((cP n p (WC n p) i).Vsel (AddrP.kdv n p a) (WpL n p Uin a i)))‖ ≤ 9 / 16 ∧
      ‖blkC (cm ((cP n p (WC n p) i).Vsel (AddrP.kdv n p a) (WpL n p Uin a i)))‖ ≤ 17 / 16 := by
  obtain ⟨-, hWn, hDn⟩ := lvl_facts a hA hi
  exact Prm.sel_norms hWn hDn (AddrP.kdv n p a)

/-- The phase error of the phase matrix of level `i + 1`. -/
theorem col_phase (i : ℕ) :
    ‖cm (ZtL a i).get - Refined.binPhase (KcL n i).coord (KcL n i).α (AddrP.zsv n p a (i + 1))‖ ≤
      εL n p i := by
  obtain ⟨hbZ9, hbZK⟩ := phase_bits (a := Prm.lam n p) (n := n) (K := eK n p) (D := Prm.D n p)
  exact phaseQB_err hbZ9 hbZK (KcL n i) _

/-- **The masses of the column records of level `i + 1` sum to at most `1`.** -/
theorem col_sum (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n)
    {SC : (cP n p (WC n p) i).CIn (pq n p i) (iB n p i) (KMc n p + 2) (pW n p i) (pB n p i)
      (oCo n p i) (GC n p Uin a) (qL a i) (ρL a i) (AddrP.kdv n p a) (AC n p)}
    (T : SC.SpecZ (WpL n p Uin a i) (czL n p a i) (ZtL a i) (yE n p a i).1) :
    ∑ y, T.ms y ≤ 1 := by
  obtain ⟨-, hDs, hCs⟩ := col_norms a hA hi
  obtain ⟨hεZ, hbud⟩ := εL_facts n p hi
  show ∑ y, ColZ.cMassZ (Prm.bR n p) (ZtL a i)
    ((cP n p (WC n p) i).Vsel (AddrP.kdv n p a) (WpL n p Uin a i)) (yE n p a i).1 y ≤ 1
  rcases (yE n p a i).1 with (b' | j) | l
  · exact Prm.keptMass_sum b'
  · exact ColB.colMassQB_sum_le (KcL n i) hDs hCs _ (col_phase a i) hεZ (Prm.bR n p) hbud j
  · simp [ColZ.cMassZ]

/-- **The inputs `CIn2` of the column-word block of level `i + 1`** along an address. -/
theorem col_CIn2 (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n)
    {SC : (cP n p (WC n p) i).CIn (pq n p i) (iB n p i) (KMc n p + 2) (pW n p i) (pB n p i)
      (oCo n p i) (GC n p Uin a) (qL a i) (ρL a i) (AddrP.kdv n p a) (AC n p)}
    (T : SC.SpecZ (WpL n p Uin a i) (czL n p a i) (ZtL a i) (yE n p a i).1) :
    (cP n p (WC n p) i).CIn2 (pq n p i) (iB n p i) (KMc n p + 2) (pW n p i) (pB n p i)
      (oCo n p i) (GC n p Uin a) (qL a i) (ρL a i) (AddrP.kdv n p a) (AC n p) := by
  obtain ⟨-, hDs, hCs⟩ := col_norms a hA hi
  obtain ⟨hεZ, hbud⟩ := εL_facts n p hi
  exact
    { toCIn := SC
      hS := T.FN_D_le (col_sum a hA hi T)
      hgb := T.gv_bd fun j _ hh a' q =>
        ColB.pathOut_part_leB (KcL n i) hDs hCs _ (col_phase a i) hεZ (Prm.bR n p) hbud j hh a' q
      hprec := by show 7 ≤ Prm.prec n p; unfold Prm.prec; omega
      hbB := by show 1 ≤ Prm.bB n p; unfold Prm.bB; omega
      hbF := by show 1 ≤ Prm.bF n p; unfold Prm.bF; omega
      hWang := by
        show Prm.bR n p + 1 + (Prm.prec n p + 3) * (Prm.bB n p + 1) + 4 < WC n p - 1
        unfold WC; omega
      hWgate := by
        show 3 * GtC.Ks (Prm.qQ n p) (Prm.bF n p) + (GtC.pF (Prm.bF n p) + 3) * (Prm.bF n p + 1) +
          8 < WC n p - 1
        unfold WC; omega }

/-- **The range conditions of the column-word block of level `i + 1`** along an address. -/
theorem col_CRgZ (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n)
    {S2 : (cP n p (WC n p) i).CIn2 (pq n p i) (iB n p i) (KMc n p + 2) (pW n p i) (pB n p i)
      (oCo n p i) (GC n p Uin a) (qL a i) (ρL a i) (AddrP.kdv n p a) (AC n p)}
    (T : S2.toCIn.SpecZ (WpL n p Uin a i) (czL n p a i) (ZtL a i) (yE n p a i).1) :
    S2.CRgZ T (VC n p) := by
  have h := Prm.ok n p
  obtain ⟨-, hWn, -⟩ := lvl_facts a hA hi
  obtain ⟨hVn, hDs, -⟩ := col_norms a hA hi
  obtain ⟨hεZ, hbud⟩ := εL_facts n p hi
  obtain ⟨hbZ9, hbZK⟩ := phase_bits (a := Prm.lam n p) (n := n) (K := eK n p) (D := Prm.D n p)
  have hmask1 : ∀ m < Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p,
      (GC n p Uin a m).natAbs ≤ 1 := by
    intro m hm
    have hm' : m < KMc n p := by unfold KMc Prm.KW; omega
    rw [GC_mask a hm', Int.natAbs_natCast]
    have := ZMod.val_lt (a ⟨m, by
      have e : KMc n p = AddrP.KM n p := rfl
      show m < AddrP.KM n p + AddrP.AN n p; omega⟩)
    omega
  have hVp : (cP n p (WC n p) i).D * (((cP n p (WC n p) i).L + 1) *
      2 ^ (2 * (cP n p (WC n p) i).bR + 3)) ≤ 2 ^ VC n p := by
    show (Prm.L n p + 1) * kL n i * ((Prm.L n p + 1) * 2 ^ (2 * Prm.bR n p + 3)) ≤ 2 ^ VC n p
    exact (Prm.vp_aux (h.hDmax i (by omega)) Nat.one_le_two_pow h.hK).trans
      (Nat.pow_le_pow_right (by norm_num) (by unfold VC; omega))
  have hE := PrmB.eS_le n p (i + 1)
  exact
    { hWn := hWn
      hVn := hVn
      hD := hDs
      hpr := fun j _ hh j' q =>
        ColB.pathRow_part_leB (KcL n i) hDs _ (col_phase a i) hεZ (Prm.bR n p) hbud j hh j' q
      hbZ9 := hbZ9
      hbZK := hbZK
      hVA := by unfold VC; omega
      hVe := by show PrmB.eS n p (i + 1) + PrmB.bZ n p + 3 ≤ VC n p; unfold VC; omega
      hVz := by show 2 * PrmB.bZ n p + 3 ≤ VC n p; unfold VC; omega
      hVp := hVp
      hVs := by
        show eScC n p + Prm.qQ n p + Prm.K₂ n p + Prm.bB n p + Prm.bF n p ≤ VC n p
        unfold VC; omega
      hrec := h.hrec
      hmask := hmask1
      hK := by
        show Prm.K₁ n p + Prm.K₂ n p + Prm.Kh n p + Prm.bF n p ≤ 2 ^ VC n p
        exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by unfold VC; omega))
      hW := by show VC n p * 20 < WC n p - 1; unfold WC; omega
      hWa := by
        show 2 * (Prm.bR n p + 1) + (Prm.prec n p + 3) * (Prm.bB n p + 1) + 8 < WC n p - 1
        unfold WC; omega }

/-- **The setting of the column-word block of level `i + 1`** along an address. -/
theorem col_setup (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    ∃ (S2 : (cP n p (WC n p) i).CIn2 (pq n p i) (iB n p i) (KMc n p + 2) (pW n p i) (pB n p i)
        (oCo n p i) (GC n p Uin a) (qL a i) (ρL a i) (AddrP.kdv n p a) (AC n p))
      (T : S2.toCIn.SpecZ (WpL n p Uin a i) (czL n p a i) (ZtL a i) (yE n p a i).1),
      (∑ y, T.ms y ≤ 1) ∧ S2.CRgZ T (VC n p) := by
  have T := col_SpecZ a hA hi (col_CIn a hA hi)
  exact ⟨col_CIn2 a hA hi T, T, col_sum a hA hi T, col_CRgZ a hA hi T⟩

end Setup

end AddrC

end Refined

end LinearQuerySynthesis
