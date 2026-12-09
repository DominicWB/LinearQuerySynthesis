import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.SlotA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9d.ColAVal
import LinearQuerySynthesis.Consistency.PromiseA2WireColT
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.RangeA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.ValA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Consistency.Generation.CampW9c.CoefAWf
import LinearQuerySynthesis.Consistency.Generation.CampW9j.LayA
import LinearQuerySynthesis.Consistency.PromiseA2WireColS
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/-!
# The setting of the column-word blocks of `WireCA`

* `colA_pos`: the positions read by the block lie below its start (from `colA_ok`);
* `col_preFix`: the prefix of the block is a fixed point at `GCA`;
* `col_CInA`, `col_SpecZA`, `col_sum_wA`, `col_CIn2A`, `col_CRgZA`: `col_CIn_w`,
 `col_SpecZ_w`, `col_sum_w`, `col_CIn2_w`, `col_CRgZ_w` through `CIn_ext`, `RepW_ext`,
 `RepB_ext`, `CIn2_aux`, `aux_widths_WWA`;
* **`col_setupA`**: the setting `CWInA` with `E = V_W + 1` (`bR_le_VW`, `CfA.hW_WWA`), its
 specification and its ranges;
* **`colAOK_w`**: the hypothesis `ColAOK` of `RangeA.lean` holds at every admissible input
 (`CWInA.allIn_pre`, `CWInA.parW_bd`);
* **`colSlotA_specW_w`**: the column slot meets `Slot.SpecW` (`SlotA.lean`).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace WireCA

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC WireC

section Setup

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

variable (n p r) in
/-- The positions read by the column-word block of level `i + 1` lie below its start. -/
theorem colA_pos (W : ℕ) {i : ℕ} (hi : i < Prm.J n) :
    pq n p r < oCo n p r i ∧ pρ n p r i < oCo n p r i ∧ KMc n p r + 2 < oCo n p r i ∧
    (∀ p' < (cP n p r W i).d, ∀ c < (cP n p r W i).d, ∀ q' < 2,
      (cP n p r W i).wP (pW n p r i) p' c q' < oCo n p r i) ∧
    (∀ j < (cP n p r W i).s, ∀ b < (cP n p r W i).K,
      (cP n p r W i).bP (pB n p r i) j b < oCo n p r i) ∧
    (cP n p r W i).K₁ + (cP n p r W i).K₂ + (cP n p r W i).Kh + (cP n p r W i).bF ≤
      oCo n p r i := by
  have hnC : nC n p r = iB n p r (Prm.J n) := rfl
  have hoCo : oCo n p r i = oc n p r i + 2 := rfl
  have h1 := iB_le n p r hi
  have h2 := oc_ge n p r i
  have hKM := iB_ge n p r (Prm.J n)
  have hKMi := iB_ge n p r i
  have hmk := mask_eq n p r
  refine ⟨by unfold pq oCo; omega, by unfold pρ oCo; omega, by unfold oCo; omega,
    fun p' hp c hc q' hq => ?_, fun j hj b hb => ?_, ?_⟩
  · show iB n p r i + (2 * (p' * AddrC.dL n i + c) + q') < oCo n p r i
    have hp' : p' < AddrC.dL n i := hp
    have hc' : c < AddrC.dL n i := hc
    have : 2 * (p' * AddrC.dL n i + c) + q' < 2 * (AddrC.dL n i * AddrC.dL n i) := by
      have h3 : (p' + 1) * AddrC.dL n i ≤ AddrC.dL n i * AddrC.dL n i :=
        Nat.mul_le_mul_right _ hp'
      rw [Nat.succ_mul] at h3
      omega
    unfold nB nWL AddrC.nWL at h1; unfold oCo; omega
  · show iB n p r i + nWL n i + (j * AddrC.eK n p + b) < oCo n p r i
    have hj' : j < AddrC.sL n i := hj
    have hb' : b < AddrC.eK n p := hb
    have : j * AddrC.eK n p + b < AddrC.sL n i * AddrC.eK n p := by
      have h3 : (j + 1) * AddrC.eK n p ≤ AddrC.sL n i * AddrC.eK n p :=
        Nat.mul_le_mul_right _ hj'
      rw [Nat.succ_mul] at h3
      omega
    unfold nB at h1; unfold oCo; omega
  · show Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1 ≤ oCo n p r i
    have : Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1 = KMc n p r := hmk
    unfold oCo; omega

/-- The prefix of the column-word block of level `i + 1` is a fixed point at `GCA`. -/
theorem col_preFix {i : ℕ} (hi : i < Prm.J n) :
    IsFix (List.ofFn fun u : Fin (cP n p r (WWA n p r) i).nPre =>
      (cP n p r (WWA n p r) i).preE (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
        (pB n p r i) (oCo n p r i) u) (GCA n p r Uin a) (oCo n p r i) :=
  ClA.ColA_fix_pre (GCA_blkParts (Uin := Uin) a hi).2.2.1

/--
 **The inputs of the completed column-word block of level `i + 1`** along an address
(`col_CIn_w` for `ClA.aux` at the completion, through `ClA.CIn_ext`).
-/
theorem col_CInA (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (ClA.aux (cP n p r (WWA n p r) i)).CIn (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
      (pB n p r i) (oCo n p r i)
      (ClA.ext (cP n p r (WWA n p r) i) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
        (pB n p r i) (oCo n p r i) (GCA n p r Uin a))
      (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r) := by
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
  have hDA : 2 * (cP n p r (WWA n p r) i).D + (cP n p r (WWA n p r) i).d +
      (cP n p r (WWA n p r) i).Q + 4 ≤ 2 ^ AW n p r := by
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
  obtain ⟨hpq, hpρ, hpκ, hpW, hpB, hmask⟩ := colA_pos n p r (WWA n p r) hi
  exact ClA.CIn_ext (col_preFix a hi) (ClA.aux_Col_ok hpq hpρ hpκ hpW hpB hmask le_rfl) hpq hpρ
    hpκ (GCA_q_w a hA) (GCA_ρ_w a hA hi) (GCA_kind_w a hA) (qW_lt a) hρA hκA
    (dimR_pos (Prm.s n) h.hd0 i) hDA (by
      show AW n p r + 4 < WWA n p r - 1
      have := WWA_ge n p r
      have := VW_ge (n := n) (p := p) (r := r)
      omega)

/--
 **The specification of the completed column-word block of level `i + 1`** along an address
(`col_SpecZ_w`; the scanned and bit words through `ClA.RepW_ext`, `ClA.RepB_ext`).
-/
theorem col_SpecZA (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n)
    (SC : (ClA.aux (cP n p r (WWA n p r) i)).CIn (pq n p r) (pρ n p r i) (KMc n p r + 2)
      (pW n p r i) (pB n p r i) (oCo n p r i)
      (ClA.ext (cP n p r (WWA n p r) i) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
        (pB n p r i) (oCo n p r i) (GCA n p r Uin a))
      (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r)) :
    SC.SpecZ (WpL n p r Uin a i) (czL n p r a i) (ZtL a i) (xL a i) := by
  obtain ⟨hden, -, -⟩ := lvl_facts_w a hA hi
  have hV := StageC.vnum_of_den hden
  obtain ⟨-, -, -, hpW, hpB, -⟩ := colA_pos n p r (WWA n p r) hi
  have hpre := col_preFix (Uin := Uin) a hi
  have hW0 : (cP n p r (WWA n p r) i).RepW (GCA n p r Uin a) (pW n p r i) (WpL n p r Uin a i) := by
    intro p' c' q hq'
    have hp' : (p' : ℕ) < AddrC.dL n i := p'.2
    have hc' : (c' : ℕ) < AddrC.dL n i := c'.2
    have e1 : (cP n p r (WWA n p r) i).wP (pW n p r i) p' c' q =
        pW n p r i + (2 * ((p' : ℕ) * AddrC.dL n i + c') + q) := rfl
    have e2 : (cP n p r (WWA n p r) i).eV = PrmB.eS n p (i + 1) := rfl
    rw [e1, e2, GCA_w_w a hA hi hp' hc' hq']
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
  refine ⟨ClA.RepW_ext hpre hpW hW0,
    ClA.RepB_ext hpre hpB (fun j hj b hb => GCA_b_w a hA hi hj hb), fun j hj => ?_, ?_, ?_,
    (enum_xL a i).symm⟩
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

/--
 The norms of the selected matrix `W` or `W†` of level `i + 1` (`col_norms_w`, stated at
the completed parameters).
-/
theorem col_normsA (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    ‖cm ((ClA.aux (cP n p r (WWA n p r) i)).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i))‖ ≤
        17 / 16 ∧
      ‖blkD (cm ((ClA.aux (cP n p r (WWA n p r) i)).Vsel (OW.kindW a : ℕ)
        (WpL n p r Uin a i)))‖ ≤ 9 / 16 ∧
      ‖blkC (cm ((ClA.aux (cP n p r (WWA n p r) i)).Vsel (OW.kindW a : ℕ)
        (WpL n p r Uin a i)))‖ ≤ 17 / 16 := by
  obtain ⟨-, hWn, hDn⟩ := lvl_facts_w a hA hi
  unfold ClC.CPar.Vsel
  exact Prm.sel_norms hWn hDn (OW.kindW a : ℕ)

/--  **The masses of the column records of level `i + 1` sum to at most `1`** (`col_sum_w`). -/
theorem col_sum_wA (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) {G' : ℕ → ℤ}
    {SC : (ClA.aux (cP n p r (WWA n p r) i)).CIn (pq n p r) (pρ n p r i) (KMc n p r + 2)
      (pW n p r i) (pB n p r i) (oCo n p r i) G' (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r)}
    (T : SC.SpecZ (WpL n p r Uin a i) (czL n p r a i) (ZtL a i) (xL a i)) :
    ∑ y, T.ms y ≤ 1 := by
  obtain ⟨-, hDs, hCs⟩ := col_normsA a hA hi
  obtain ⟨hεZ, hbud⟩ := AddrC.εL_facts n p hi
  show ∑ y, ColZ.cMassZ (Prm.bR n p) (ZtL a i)
    ((ClA.aux (cP n p r (WWA n p r) i)).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i)) (xL a i) y ≤ 1
  rcases (xL a i) with (b' | j) | l
  · exact Prm.keptMass_sum b'
  · exact ColB.colMassQB_sum_le (AddrC.KcL n i) hDs hCs _ (col_phase a i) hεZ (Prm.bR n p) hbud j
  · simp [ColZ.cMassZ]

/--  **The inputs `CIn2` of the completed column-word block of level `i + 1`** (`col_CIn2_w`, through `ClA.CIn2_aux` and `aux_widths_WWA`). -/
theorem col_CIn2A (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) {G' : ℕ → ℤ}
    {SC : (ClA.aux (cP n p r (WWA n p r) i)).CIn (pq n p r) (pρ n p r i) (KMc n p r + 2)
      (pW n p r i) (pB n p r i) (oCo n p r i) G' (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r)}
    (T : SC.SpecZ (WpL n p r Uin a i) (czL n p r a i) (ZtL a i) (xL a i)) :
    (ClA.aux (cP n p r (WWA n p r) i)).CIn2 (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
      (pB n p r i) (oCo n p r i) G' (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r) := by
  obtain ⟨-, hDs, hCs⟩ := col_normsA a hA hi
  obtain ⟨hεZ, hbud⟩ := AddrC.εL_facts n p hi
  obtain ⟨hw1, hw2, -⟩ := aux_widths_WWA n p r i
  exact ClA.CIn2_aux SC (T.FN_D_le (col_sum_wA a hA hi T))
    (T.gv_bd fun j _ hh a' q =>
      ColB.pathOut_part_leB (AddrC.KcL n i) hDs hCs _ (col_phase a i) hεZ (Prm.bR n p) hbud j
        hh a' q)
    (by show 1 ≤ Prm.bB n p; unfold Prm.bB; omega) le_rfl hw1 hw2

/--  **The range conditions of the completed column-word block of level `i + 1`** (`col_CRgZ_w`; the mask words of the completion are those of `GCA`). -/
theorem col_CRgZA (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n)
    {S2 : (ClA.aux (cP n p r (WWA n p r) i)).CIn2 (pq n p r) (pρ n p r i) (KMc n p r + 2)
      (pW n p r i) (pB n p r i) (oCo n p r i)
      (ClA.ext (cP n p r (WWA n p r) i) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
        (pB n p r i) (oCo n p r i) (GCA n p r Uin a))
      (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r)}
    (T : S2.toCIn.SpecZ (WpL n p r Uin a i) (czL n p r a i) (ZtL a i) (xL a i)) :
    S2.CRgZ T (VW n p r) := by
  have h := Prm.ok n p
  obtain ⟨-, hWn, -⟩ := lvl_facts_w a hA hi
  obtain ⟨hVn, hDs, -⟩ := col_normsA a hA hi
  obtain ⟨hεZ, hbud⟩ := AddrC.εL_facts n p hi
  obtain ⟨hbZ9, hbZK⟩ := phase_bits (a := Prm.lam n p) (n := n) (K := AddrC.eK n p)
    (D := Prm.D n p)
  have hmk := mask_eq n p r
  have hpre := col_preFix (Uin := Uin) a hi
  obtain ⟨-, -, -, -, -, hmo⟩ := colA_pos n p r (WWA n p r) hi
  have hmo' : Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1 ≤ oCo n p r i := hmo
  have hmask1 : ∀ m < Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1,
      (ClA.ext (cP n p r (WWA n p r) i) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
        (pB n p r i) (oCo n p r i) (GCA n p r Uin a) m).natAbs ≤ 1 := by
    intro m hm
    have hm' : m < KMc n p r := by
      have : Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1 = KMc n p r := hmk
      omega
    rw [ClA.ext_eq hpre (by omega), GCA_mask a hm', Int.natAbs_natCast]
    have := ZMod.val_lt (OW.bitAt a m)
    omega
  have hVp : (cP n p r (WWA n p r) i).D * (((cP n p r (WWA n p r) i).L + 1) *
      2 ^ (2 * (cP n p r (WWA n p r) i).bR + 3)) ≤ 2 ^ VW n p r := by
    show (Prm.L n p + 1) * AddrC.kL n i * ((Prm.L n p + 1) * 2 ^ (2 * Prm.bR n p + 3)) ≤
      2 ^ VW n p r
    exact (Prm.vp_aux (h.hDmax i (by omega)) Nat.one_le_two_pow h.hK).trans
      (Nat.pow_le_pow_right (by norm_num) (by unfold VW; omega))
  have hE := PrmB.eS_le n p (i + 1)
  have hW := WWA_ge n p r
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
      hW := by show VW n p r * 20 < WWA n p r - 1; omega
      hWa := (aux_widths_WWA n p r i).2.2 }

/-- Auxiliary specification `col_setupA`. -/
theorem col_setupA (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    ∃ (S : ClA.CWInA (cP n p r (WWA n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
        (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i) (pB n p r i) (oCo n p r i)
        (GCA n p r Uin a) (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r) (VW n p r + 1))
      (T : S.cin.toCIn.SpecZ (WpL n p r Uin a i) (czL n p r a i) (ZtL a i) (xL a i)),
      (∑ y, T.ms y ≤ 1) ∧ S.cin.CRgZ T (VW n p r) := by
  have T := col_SpecZA a hA hi (col_CInA a hA hi)
  have S2 := col_CIn2A a hA hi T
  have hmk := mask_eq n p r
  have hK2 := K2w_eq n p r
  let S : ClA.CWInA (cP n p r (WWA n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
      (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i) (pB n p r i) (oCo n p r i)
      (GCA n p r Uin a) (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r) (VW n p r + 1) :=
    { fix := (GCA_blkParts (Uin := Uin) a hi).2.2.1
      cin := S2
      hq := rfl
      hm01 := fun m hm => by
        have hm' : m < KMc n p r := by
          have : Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1 = KMc n p r := hmk
          have : m < Prm.K₁ n p + TmW.KR (Prm.qQ n p) (Prm.bB n p) +
              (Prm.Kh n p + CoefR.KF r) := hm
          omega
        rw [GCA_mask a hm']
        exact WireT.bit01 _
      hKh := WireT.qQ_lt_Kh
      hE := bR_le_VW n p r (WWA n p r) i
      hWc := CfA.hW_WWA n p r }
  exact ⟨S, T, col_sum_wA a hA hi T, col_CRgZA a hA hi T⟩

/--  **The facts `ColAOK` of the column-word blocks hold at every admissible input** (`ClA.CWInA.allIn_pre`, `ClA.CWInA.parW_bd` at the setting `col_setupA`). -/
theorem colAOK_w (hA : AddrP.AdmW n p Uin) : ColAOK n p r Uin a := fun i hi => by
  obtain ⟨S, T, -, R⟩ := col_setupA a hA hi
  obtain ⟨hpq, hpρ, hpκ, hpW, hpB, -⟩ := colA_pos n p r (WWA n p r) hi
  have hK : ClW.KR (Prm.qQ n p) (Prm.bB n p) + (Prm.Kh n p + CoefR.KF r) ≤
      (cP n p r (WWA n p r) i).K₂ + (cP n p r (WWA n p r) i).Kh +
        (cP n p r (WWA n p r) i).bF := by
    have := K2w_eq n p r
    show TmW.KR (Prm.qQ n p) (Prm.bB n p) + (Prm.Kh n p + CoefR.KF r) ≤
      K2w n p r + Prm.Kh n p + 1
    omega
  exact ⟨S.allIn_pre R hK hpq hpρ hpκ hpW hpB, fun u hu => S.parW_bd R hK hu⟩

end Setup

open WireB in
variable (n p r) in
/-- Auxiliary specification `colSlotA_specW_w`. -/
theorem colSlotA_specW_w :
    (Slot.mk (circCA n p r) (srcC n p r) (WWA n p r) (nC n p r) (outWCA n p r (outCA n p r))).SpecW
      n p r (fun Uin a => GCA n p r Uin a (outCA n p r)) :=
  colSlotA_specW_of n p r fun _ hA a => colAOK_w a hA

end WireCA

end Refined

end LinearQuerySynthesis
