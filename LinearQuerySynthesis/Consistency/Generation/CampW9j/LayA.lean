import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA
import LinearQuerySynthesis.Consistency.Generation.CampW9c.CoefAWf

/-! # The layout of the column stage `WireCA` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace ClA

open SLC SLC.WExp Exec FbC ClC Refined Refined.XC

variable (C : CPar) (q r β Kh : ℕ)

/-- The parities of the block read earlier words only. -/
theorem parE_varsL {o u : ℕ} (hm : C.K₁ + (q + 1) + (q + 1) ≤ o) (hu : u < 2) :
    (parE C q o u).VarsLt (oPW C q o + u) := by
  have es : ∀ j, C.sP o j = o + C.oS + j := fun j => rfl
  have hS : C.oS + 13 = C.nPre := rfl
  have e1 : oPW C q o = o + C.nPre + 2 * CfA.nB q := by
    simp only [oPW, oC2, oC1]; ring
  have hp1 : CfA.pP q (oC1 C o) < oPW C q o := by
    simp only [CfA.pP, CfA.os, CfA.oP, CfA.nF, oPW, oC2, oC1, CfA.nB]; omega
  have hp2 : CfA.pP q (oC2 C q o) < oPW C q o + 1 := by
    simp only [CfA.pP, CfA.os, CfA.oP, CfA.nF, oPW, oC2, oC1, CfA.nB]; omega
  unfold parE
  split_ifs with h0
  · simp only [VarsLt]
    refine ⟨⟨⟨TmC.TPar.bitDot_vars ?_ ?_, TmC.TPar.bitDot_vars ?_ ?_⟩,
      TmC.TPar.bitDot_vars ?_ ?_⟩, ?_⟩ <;> (try rw [es]) <;> omega
  · simp only [VarsLt]
    refine ⟨⟨TmC.TPar.bitDot_vars ?_ ?_, TmC.TPar.bitDot_vars ?_ ?_⟩, ?_⟩ <;> (try rw [es]) <;>
      omega

/-- **The column-word block with amplitude-coefficient records reads earlier words only.** -/
theorem ColA_okL {pq pρ pκ pW pB o : ℕ} (hpq : pq < o) (hpρ : pρ < o) (hpκ : pκ < o)
    (hpW : ∀ p < C.d, ∀ c < C.d, ∀ q' < 2, C.wP pW p c q' < o)
    (hpB : ∀ j < C.s, ∀ i < C.K, C.bP pB j i < o)
    (hK : C.K₁ + ClW.KR q β + (Kh + CoefR.KF r) ≤ o) :
    XLetsOK (ColA C q r β Kh pq pρ pκ pW pB o) o := by
  have es : ∀ j, C.sP o j = o + C.oS + j := fun j => rfl
  have hS : C.oS + 13 = C.nPre := rfl
  have hkr : ClW.KR q β = (q + 1) + ((q + 1) + β) := rfl
  have e1 : oC1 C o = o + C.nPre := rfl
  have e2 : oC2 C q o = o + C.nPre + CfA.nB q := rfl
  unfold ColA
  refine xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨xLetsOK_append.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro j hj
    have hj' : j < C.nPre := by
      simp only [List.length_map, List.length_ofFn] at hj; exact hj
    simp only [List.getElem_map, List.getElem_ofFn]
    exact C.preE_vars hpq hpρ hpκ hpW hpB hj'
  · simp only [List.length_map, List.length_ofFn]
    exact CfA.CoefA_ok C.W q r Kh (by rw [es]; omega) (by rw [es]; omega) (by rw [es]; omega)
      (by omega)
  · simp only [List.length_append, List.length_map, List.length_ofFn, CfA.CoefA_length]
    have e : o + (C.nPre + CfA.nB q) = oC2 C q o := by simp only [oC2, oC1]; ring
    rw [e]
    exact CfA.CoefA_ok C.W q r Kh (by simp only [oC2, oC1]; rw [es]; omega)
      (by simp only [oC2, oC1]; rw [es]; omega) (by simp only [oC2, oC1]; rw [es]; omega)
      (by simp only [oC2, oC1]; omega)
  · simp only [List.length_append, List.length_map, List.length_ofFn, CfA.CoefA_length]
    have e : o + (C.nPre + CfA.nB q + CfA.nB q) = oPW C q o := by
      simp only [oPW, oC2, oC1]; ring
    rw [e]
    exact xLetsOK_ofFn.2 fun u => parE_varsL C q (by omega) u.2

end ClA

namespace Refined

namespace WireCA

open SLC SLC.WExp XC Exec FbC Bin WireC

section Params

variable (n p r : ℕ)

/-- The prefix length of the block does not depend on the word length. -/
theorem nPre_eq (W i : ℕ) : (cP n p r W i).nPre = (cP n p r 0 i).nPre := rfl

theorem nCW_eq (W i : ℕ) :
    ClA.nCW (cP n p r W i) (Prm.qQ n p) = nCWL n p r i := rfl

theorem oPW_add (W i o : ℕ) :
    ClA.oPW (cP n p r W i) (Prm.qQ n p) o + 2 = o + nCWL n p r i := by
  simp only [ClA.oPW, ClA.oC2, ClA.oC1, nCWL, ClA.nCW]
  rw [nPre_eq n p r W i]
  omega

theorem blkW_length (W i : ℕ) : (blkW n p r W i).length = nE n p r i := by
  simp only [blkW, List.length_append, List.length_cons, List.length_nil, ClA.ColA_length,
    nCW_eq]
  unfold nE; omega

theorem blksW_length (W : ℕ) : ∀ i, nC n p r + 2 + (blksW n p r W i).length = oc n p r i
  | 0 => by simp [blksW, oc]
  | i + 1 => by
    simp only [blksW, List.length_append, blkW_length, oc]
    have := blksW_length W i
    omega

theorem progCA_length : nC n p r + (progCA n p r).length = outCA n p r + 1 := by
  simp only [progCA, List.length_append, List.length_cons, List.length_nil]
  have := blksW_length n p r (WWA n p r) (Prm.J n)
  unfold outCA; omega

theorem oc_mono : ∀ {i j : ℕ}, i ≤ j → oc n p r i ≤ oc n p r j
  | i, 0, h => by obtain rfl : i = 0 := by omega
                  exact le_rfl
  | i, j + 1, h => by
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := oc_mono (i := i) (j := j) (by omega)
      simp only [oc]; omega
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

theorem oc_ge (i : ℕ) : nC n p r + 2 ≤ oc n p r i := by
  have := oc_mono n p r (i := 0) (j := i) (Nat.zero_le _)
  simpa only [oc] using this

theorem pSel_lt {i : ℕ} (hi : i < Prm.J n) : pSel n p r i < outCA n p r := by
  have := oc_mono n p r (i := i + 1) (j := Prm.J n) (by omega)
  simp only [oc] at this
  unfold pSel oCo outCA nE at *; omega

theorem selE_vars (W i : ℕ) : (selE n p r W i).VarsLt (pSel n p r i) := by
  have hge := oc_ge n p r i
  have hKM := iB_ge n p r (Prm.J n)
  have hnC : nC n p r = iB n p r (Prm.J n) := rfl
  have hoCo : oCo n p r i = oc n p r i + 2 := rfl
  have hpS : pSel n p r i = oCo n p r i + nCWL n p r i := rfl
  have hT := oPW_add n p r W i (oCo n p r i)
  obtain ⟨k1, k2⟩ := kd_vars n p r W (pSel n p r i) (by unfold pSel oCo; omega)
  refine ⟨⟨eqE_varsLt (show (var (KMc n p r + 1)).VarsLt (pSel n p r i) by
      show _ < _; unfold pSel oCo; omega) trivial, show pv n p r i < pSel n p r i by
      unfold pSel oCo pv; omega⟩, ⟨k1, show _ < _ by unfold pSel; omega⟩,
    ⟨k2, show _ < _ by unfold pSel; omega⟩⟩

theorem colA_ok (W : ℕ) {i : ℕ} (hi : i < Prm.J n) :
    XLetsOK (ClA.ColA (cP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (pq n p r)
      (pρ n p r i) (KMc n p r + 2) (pW n p r i) (pB n p r i) (oCo n p r i)) (oCo n p r i) := by
  have hnC : nC n p r = iB n p r (Prm.J n) := rfl
  have hoCo : oCo n p r i = oc n p r i + 2 := rfl
  have h1 := iB_le n p r hi
  have h2 := oc_ge n p r i
  have hKM := iB_ge n p r (Prm.J n)
  have hKMi := iB_ge n p r i
  have hmk := mask_eq n p r
  have hK2 := K2w_eq n p r
  refine ClA.ColA_okL (cP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (by unfold pq oCo; omega) (by unfold pρ oCo; omega)
    (by unfold oCo; omega) (fun p' hp c hc q' hq => ?_) (fun j hj b hb => ?_) ?_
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
  · show Prm.K₁ n p + TmW.KR (Prm.qQ n p) (Prm.bB n p) + (Prm.Kh n p + CoefR.KF r) ≤
      oCo n p r i
    have : Prm.K₁ n p + K2w n p r + Prm.Kh n p + 1 = KMc n p r := hmk
    unfold oCo; omega

theorem blkW_ok (W : ℕ) {i : ℕ} (hi : i < Prm.J n) : XLetsOK (blkW n p r W i) (oc n p r i) := by
  have hnC : nC n p r = iB n p r (Prm.J n) := rfl
  have h2 := oc_ge n p r i
  have hKM := iB_ge n p r (Prm.J n)
  have hcol := colA_ok n p r W hi
  have hlen := ClA.ColA_length (cP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
    (pB n p r i) (oCo n p r i)
  have hsel := selE_vars n p r W i
  rw [nCW_eq] at hlen
  unfold blkW
  generalize ClA.ColA (cP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i) (pB n p r i)
    (oCo n p r i) = B at hcol hlen ⊢
  refine xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · show (vxE n p r W i).VarsLt (oc n p r i + 0)
      exact ⟨trivial, ⟨trivial, show KMc n p r + 4 < oc n p r i + 0 by omega⟩⟩
    · show (rhoE n p r i).VarsLt (oc n p r i + 1)
      exact ⟨show pv n p r i < oc n p r i + 1 by unfold pv; omega,
        show KMc n p r + 4 < oc n p r i + 1 by omega⟩
  · have e : oc n p r i + [XE.e (vxE n p r W i), XE.e (rhoE n p r i)].length = oCo n p r i := rfl
    rw [e]; exact hcol
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    have e : oc n p r i + [XE.e (vxE n p r W i), XE.e (rhoE n p r i)].length + B.length + 0 =
        pSel n p r i := by
      rw [hlen]; rfl
    rw [e]
    exact hsel

theorem blksW_ok (W : ℕ) : ∀ i ≤ Prm.J n, XLetsOK (blksW n p r W i) (nC n p r + 2)
  | 0, _ => fun j hj => absurd hj (by simp [blksW])
  | i + 1, hi => by
    simp only [blksW]
    refine xLetsOK_append.2 ⟨blksW_ok W i (by omega), ?_⟩
    rw [blksW_length]
    exact blkW_ok n p r W (by omega)

theorem finE_vars : (finE n p r).VarsLt (outCA n p r) := by
  have hKM := iB_ge n p r (Prm.J n)
  have hnC : nC n p r = iB n p r (Prm.J n) := rfl
  have hout : outCA n p r = oc n p r (Prm.J n) := rfl
  have hge := oc_ge n p r (Prm.J n)
  refine ⟨show _ < _ by unfold outCA; omega, sumF_varsLt _ _ fun i hi => ?_⟩
  exact pSel_lt n p r hi

theorem progCA_ok : XLetsOK (progCA n p r) (nC n p r) := by
  have hb := blksW_ok n p r (WWA n p r) (Prm.J n) le_rfl
  have hlen := blksW_length n p r (WWA n p r) (Prm.J n)
  have hf := finE_vars n p r
  unfold progCA
  generalize blksW n p r (WWA n p r) (Prm.J n) = B at hb hlen ⊢
  refine xLetsOK_append.2 ⟨?_, xLetsOK_append.2 ⟨?_, ?_⟩⟩
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact preN_vars n p r
    · exact preQ_vars n p r
  · have e : nC n p r + [XE.e (preN n p r), XE.e (preQ n p r)].length = nC n p r + 2 := rfl
    rw [e]; exact hb
  · intro j hj
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    have e : nC n p r + [XE.e (preN n p r), XE.e (preQ n p r)].length + B.length + 0 =
        outCA n p r := by
      have e2 : [XE.e (preN n p r), XE.e (preQ n p r)].length = 2 := rfl
      rw [e2, Nat.add_zero, hlen]
    rw [e]
    exact hf

end Params

end WireCA

end Refined

end LinearQuerySynthesis

