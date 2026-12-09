import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.RowBnd
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvRb
import LinearQuerySynthesis.Consistency.Generation.AFExtra.ColBB
import LinearQuerySynthesis.Refined.WireRowZ
import LinearQuerySynthesis.Refined.GenCostR3
import LinearQuerySynthesis.Refined.GFBits

set_option autoImplicit false

/-!
* generic: `rowPrmsW_le` (the numbers `RowT.prms` of a row-word block, word length as a VALUE), `nRW_le`
  (the words of a block), `c1G_le`, `c2G_le`, `blkG_le` (the numbers of the coefficient blocks and of the
  words around them), `decG_le` (the numbers of a decoder), `oRd_mono`, `pdR_le`;
* `outR_le`: the last position of the row stage is below `2^{102403 T}`;
* **`envWRb_B`**: `EnvB (envWRb n p r) ((2^{131072 T})^{200})` for `r ≤ T`;
* **`envOK_envWRb`**: `EnvOK (fun n p _ => envWRb n p (rCh n p)) 98`, constant `52428800000`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WRowT

open Gen Gen.PrmC Exec SLC Prm

/-! ### Generic bounds -/

theorem rowPrmsW_le : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.rowPrmsW_le :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.rowPrmsW_le


theorem c1G_le : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.c1G_le :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.c1G_le

theorem c2G_le : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.c2G_le :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.c2G_le

theorem blkG_le : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.blkG_le :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.blkG_le

theorem decG_le : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.decG_le :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.decG_le

theorem oRd_mono : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.oRd_mono :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.oRd_mono


/-! ### The positions of the row stage -/

section Pos

variable (n p r : ℕ)



theorem tDw_le : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.tDw_le :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.tDw_le



/-- **The last position of the row stage.** -/
theorem outR_le : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.outR_le :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.outR_le

end Pos

/-! ### More generic facts -/

theorem bz_abs : type_of% @_root_.LinearQuerySynthesis.Refined.DecC.natAbs_bz :=
  @_root_.LinearQuerySynthesis.Refined.DecC.natAbs_bz

theorem rt_abs : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.rt_abs :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.rt_abs

theorem decPos_le : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.decPos_le :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.decPos_le

theorem prmsRg_le : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.prmsRg_le :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.prmsRg_le

/-! ### The bound of the cut environment -/

section Bnd

variable (n p r : ℕ)

theorem sB_le : sB n ≤ Prm.J n * 2 ^ Tb n p := by
  unfold sB
  calc ∑ i ∈ Finset.range (Prm.J n), Prm.s n (i + 1)
      ≤ ∑ _i ∈ Finset.range (Prm.J n), 2 ^ Tb n p := Finset.sum_le_sum fun i hi => by
        have := WCT.dims_le n p (Finset.mem_range.1 hi)
        show AddrC.sL n i ≤ _
        omega
    _ = Prm.J n * 2 ^ Tb n p := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **The cut environment of the row stage is bounded** by `(2^{131072 T})^{200}`, for `r ≤ T`. -/
theorem envWRb_B (hr : r ≤ Tb n p) : EnvB (envWRb n p r) ((2 ^ (131072 * Tb n p)) ^ 200) := by
  obtain ⟨hL, hD, hlam, hJ', hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hT := WCT.Tb_ge n p
  have hU := WCT.U_le16 n p
  have hrT : r ≤ 2 ^ Tb n p := hr.trans Nat.lt_two_pow_self.le
  set Λ := 2 ^ (131072 * Tb n p) with hΛ
  have hΛ2 : 2 ≤ Λ := Nat.le_self_pow (by omega) 2
  have hΛM : Λ ≤ Λ ^ 200 := Nat.le_self_pow (by norm_num) Λ
  have hK2w : WireC.K2w n p r ≤ 4 * WireM.V n p r := WireC.K2w_le n p r
  have hK2r : WireR.K2r n p r ≤ 4 * WireM.V n p r := hK2w
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hTΛ : 2 ^ Tb n p ≤ Λ := WCT.lin_T n p (by norm_num) le_rfl
  have hUT : GateX.U n p ≤ 2 ^ Tb n p := IBC.W12fE.lin_le n p (k := 16384) (by norm_num) le_rfl
  have hJ : Prm.J n ≤ 2 ^ Tb n p := IBC.W12fE.lin_le n p (by norm_num) (GateX.J_le n p)
  have hout := outR_le n p r hr
  have houtΛ : WireR.outR n p r ≤ Λ := hout.trans (WCT.pw_mono n p (by norm_num))
  have hpw : ∀ e, e ≤ 131072 * Tb n p → 2 ^ e ≤ Λ ^ 200 := fun e he =>
    (Nat.pow_le_pow_right (by norm_num) he).trans hΛM
  -- the word length
  have hWW : WireR.WWr n p r ≤ Λ := by
    have h1 := WireR.WWr_le n p r
    have hVT : WireM.V n p r ≤ 2 ^ Tb n p := by
      rw [hV]; exact IBC.W12fE.lin_le n p (k := 16384 + 2000) (by norm_num) (by unfold GateX.U Tb at *; omega)
    have h2 : WireM.V n p r * WireM.V n p r ≤ 2 ^ Tb n p * 2 ^ Tb n p := Nat.mul_le_mul hVT hVT
    have h3 : 256 * (2 ^ Tb n p * 2 ^ Tb n p) = 2 ^ (2 * Tb n p + 8) := by
      rw [← pow_add, show 2 * Tb n p + 8 = Tb n p + Tb n p + 8 by ring, pow_add]; ring
    have h4 : 2 ^ (2 * Tb n p + 8) ≤ Λ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have htD := tDw_le n p r
  have hKM : Bin.OW.KM n p r ≤ Bin.OW.width n p r := by unfold Bin.OW.width; omega
  have hw := IBC.W12fE.width_le n p r hrT
  have hw8 : 2 ^ (8 * Tb n p) ≤ Λ := WCT.pw_mono n p (by norm_num)
  have hcWB : WireR.cWBw n p r ≤ Λ := by
    unfold WireR.cWBw; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB : Prm.B n p ≤ Λ := by
    show 2 ^ (Prm.D n p + 3) ≤ _; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h17 : 2 ^ (17 * Tb n p) ≤ Λ := WCT.pw_mono n p (by norm_num)
  have hpdims : ∀ i < Prm.J n, AddrC.kL n i + AddrC.sL n i ≤ Λ := fun i hi => (WCT.dims_le n p hi).trans hTΛ
  have hcMA : ∀ i < Prm.J n, (Prm.L n p + 1) * AddrC.kL n i ≤ Λ := by
    intro i hi
    have h1 := WCT.dims_le n p hi
    have hU1 : GateX.U n p + 1 ≤ 2 ^ Tb n p :=
      IBC.W12fE.lin_le n p (k := 16385) (by norm_num) (by unfold GateX.U; omega)
    have h2 : Prm.L n p + 1 ≤ 2 ^ Tb n p := by omega
    have := Nat.mul_le_mul h2 (show AddrC.kL n i ≤ 2 ^ Tb n p by omega)
    rw [← pow_add] at this
    exact this.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- the positions of a level
  have hpos : ∀ i < Prm.J n,
      WireR.oc n p r i + 4 + (AddrR.dP n p 0 i).nLev + WireR.nRWL n p r i + 1 ≤ Λ := by
    intro i hi
    have h1 := WireR.oc_mono n p r (i := i + 1) (j := Prm.J n) hi
    have h2 : WireR.oc n p r (i + 1) =
        WireR.oc n p r i + (4 + (AddrR.dP n p 0 i).nLev + WireR.nRWL n p r i + 1) := rfl
    have h3 : WireR.oc n p r (Prm.J n) ≤ Λ := houtΛ
    omega
  have hnl : ∀ i, (Dl n p r i).nLev = (AddrR.dP n p 0 i).nLev := by
    intro i
    unfold DecC.DPar.nLev
    rw [PrmC.oRd_W n p i (WireR.WWr n p r) 0]
    rfl
  have hdp : ∀ i < Prm.J n, WireR.oDe n p r i + (Dl n p r i).nLev ≤ Λ := by
    intro i hi
    have := hpos i hi
    rw [hnl]
    show WireR.oc n p r i + 4 + _ ≤ Λ
    omega
  have hoRd : ∀ i < Prm.J n, (Dl n p r i).oRd ((Dl n p r i).L + 1) ≤ Λ := by
    intro i hi
    rw [PrmC.oRd_W n p i (WireR.WWr n p r) 0]
    exact (oRdL_le17 n p (i := i) hi.le).trans h17
  -- the numbers of a level
  have hRow : ∀ i < Prm.J n, ∀ x ∈ rowNums n p r i, x ≤ Λ ^ 200 := by
    intro i hi
    have hd := hpdims i hi
    obtain ⟨-, -, hpSd, hoU, hpOk, -⟩ := decPos_le (Dl n p r i) (WireR.oDe n p r i) Λ (hdp i hi)
    have hp := hpos i hi
    have hnl' := hnl i
    exact rowPrmsW_le (Rl n p r i) _ _ _ _ _ (L := 131072 * Tb n p) rfl hΛ2 (by omega) hWW
      (by show AddrC.kL n i ≤ _; omega) (by show AddrC.sL n i ≤ _; omega)
      (by show Prm.L n p ≤ _; omega) (by show Prm.qQ n p ≤ _; omega) hB
      (by show Prm.K₁ n p ≤ _; omega) (by show WireR.K2r n p r ≤ _; omega)
      (by show Prm.Kh n p ≤ _; omega) (by show 1 ≤ _; omega) hcWB (by show 1 ≤ _; omega)
      (hcMA i hi) (by show WireR.tDw n p r ≤ _; omega) (by show WireR.oc n p r i + 3 ≤ _; omega)
      hpSd hoU hpOk (by show WireR.oc n p r i + 4 + (AddrR.dP n p 0 i).nLev ≤ _; omega) le_rfl
  have hDec : ∀ i < Prm.J n, ∀ x ∈ decNums n p r i, x ≤ Λ ^ 200 := by
    intro i hi
    have hd := hpdims i hi
    have hp := hpos i hi
    have hgB : WireR.gB n p r i ≤ Λ := by
      have := WireR.gB_le n p r hi
      have := WireR.oc_ge n p r i
      show _ ≤ Λ
      have h0 : WireR.oc n p r i ≤ Λ := by omega
      unfold WireR.nIn at *
      omega
    exact decG_le (Dl n p r i) (WireR.WWr n p r) (WireR.gB n p r i) (WireR.oDe n p r i)
      (L := 131072 * Tb n p) rfl hΛ2 hWW (by show AddrC.sL n i ≤ _; omega)
      (by show Prm.L n p ≤ _; omega) (by show fieldDeg n ≤ _; omega)
      (by show estar (Prm.L n p) ≤ _; omega) hgB (by show WireR.oc n p r i + 4 ≤ _; omega)
      (hoRd i hi) le_rfl
  have hC1 : ∀ i < Prm.J n, ∀ x ∈ c1Nums n p r i, x ≤ Λ ^ 200 := by
    intro i hi
    have hd := hpdims i hi
    have hp := hpos i hi
    exact c1G_le (Rl n p r i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireR.oRw n p r i)
      (L := 131072 * Tb n p) rfl hΛ2 (by omega) hWW
      (by show AddrC.kL n i ≤ _; omega) (by show AddrC.sL n i ≤ _; omega)
      (by show Prm.L n p ≤ _; omega) (by show Prm.qQ n p ≤ _; omega) (by show Prm.K₁ n p ≤ _; omega)
      (by show 1 ≤ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by show WireR.oc n p r i + 4 + (AddrR.dP n p 0 i).nLev ≤ _; omega) le_rfl
  have hC2 : ∀ i < Prm.J n, ∀ x ∈ c2Nums n p r i, x ≤ Λ ^ 200 := by
    intro i hi
    have hd := hpdims i hi
    have hp := hpos i hi
    exact c2G_le (Rl n p r i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireR.oRw n p r i)
      (L := 131072 * Tb n p) rfl hΛ2 (by omega) hWW
      (by show AddrC.kL n i ≤ _; omega) (by show AddrC.sL n i ≤ _; omega)
      (by show Prm.L n p ≤ _; omega) (by show Prm.qQ n p ≤ _; omega) (by show Prm.K₁ n p ≤ _; omega)
      (by show 1 ≤ _; omega) (by omega) (by omega) (by omega) (by omega)
      (by show WireR.oc n p r i + 4 + (AddrR.dP n p 0 i).nLev ≤ _; omega) le_rfl
  have hBlk : ∀ i < Prm.J n, ∀ x ∈ blkNums n p r i, x ≤ Λ ^ 200 := by
    intro i hi
    have hd := hpdims i hi
    have hp := hpos i hi
    exact blkG_le (Rl n p r i) (Prm.qQ n p) (Prm.bB n p) (AddrC.kL n i) (WireR.oc n p r i)
      (WireR.oRw n p r i) (WireR.pSel n p r i) (L := 131072 * Tb n p) rfl hΛ2 (by omega)
      (by show AddrC.kL n i ≤ _; omega) (by show AddrC.sL n i ≤ _; omega)
      (by show Prm.L n p ≤ _; omega) (by show Prm.qQ n p ≤ _; omega) (by show 1 ≤ _; omega)
      (by omega) (by omega) (by omega) (by omega)
      (by show WireR.oc n p r i + 4 + (AddrR.dP n p 0 i).nLev ≤ _; omega)
      (by show WireR.oc n p r i + 4 + (AddrR.dP n p 0 i).nLev + WireR.nRWL n p r i ≤ _; omega) le_rfl
  -- the natural tables
  have htn : ∀ t y, y < tnRng n p r t → tnR n p r t y ≤ Λ ^ 200 := by
    intro t y hy
    rcases Nat.lt_or_ge t 5 with ht | ht
    · interval_cases t
      · unfold tnR; rw [ite_eq_left rfl]
        exact getD_map_range_le (fun j _ => le_trans (mg_le _ _) (hpw _ (by
          show WireR.tDw n p r ≤ _; omega))) y
      · have hy' : y < Prm.L n p := by unfold tnRng at hy; simpa using hy
        unfold tnR; rw [ite_eq_right (by norm_num), ite_eq_left rfl]
        have := Refined.Bin.eu_le_estar (L := Prm.L n p) (u := y + 1) (by omega) (by omega)
        exact (show Refined.eu (Prm.L n p) (y + 1) ≤ Λ by omega).trans hΛM
      all_goals
        have hy' : y < Prm.J n * (Prm.L n p + 2) := by
          rw [tnRng_rd n p r (by norm_num) (by norm_num)] at hy; exact hy
        have hi : y / (Prm.L n p + 2) < Prm.J n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hy')
        have hj : y % (Prm.L n p + 2) < Prm.L n p + 2 := Nat.mod_lt _ (by omega)
        unfold tnR
        rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      · rw [ite_eq_left rfl]
        have h1 := oRd_mono (Dl n p r (y / (Prm.L n p + 2))) (i := y % (Prm.L n p + 2))
          (j := (Dl n p r (y / (Prm.L n p + 2))).L + 1) (by show _ ≤ Prm.L n p + 1; omega)
        exact (h1.trans (hoRd _ hi)).trans hΛM
      · rw [ite_eq_right (by norm_num), ite_eq_left rfl]
        have hd := hpdims _ hi
        exact ((min_le_left _ _).trans (show AddrC.sL n (y / (Prm.L n p + 2)) ≤ Λ by omega)).trans hΛM
      · rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
        exact ((decPos_le _ _ _ (hdp _ hi)).2.2.2.2.2 _ (by show _ ≤ Prm.L n p + 1; omega)).trans hΛM
    · have hr' : 10 ≤ t ∧ t < 98 := by
        by_contra hc
        have : tnRng n p r t = 0 := by
          unfold tnRng
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hc]
        omega
      have hy' : y < Prm.J n := by rwa [tnRng_lv n p r hr'.1 hr'.2] at hy
      unfold tnR
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      unfold tnN
      split_ifs
      · exact getD_le_of (hDec y hy') _
      · exact getD_le_of (hRow y hy') _
      · exact getD_le_of (hC1 y hy') _
      · exact getD_le_of (hC2 y hy') _
      · exact getD_le_of (hBlk y hy') _
  -- the roots
  have hbP : CfB.bP r (Prm.bB n p) = r + 2 * Prm.bB n p + 10 := rfl
  have hroot := WCT.floor_root_le (CfB.bP r (Prm.bB n p)) (Prm.bB n p) (by omega)
  have hpw2 : 2 ^ (CfB.bP r (Prm.bB n p) + 2) ≤ Λ ^ 200 := hpw _ (by omega)
  have hF7 : 7 ≤ GtC.pF 1 := by simp only [GtC.pF]; omega
  have hsB := sB_le n p
  have hsBΛ : sB n ≤ Λ := by
    have := Nat.mul_le_mul_right (2 ^ Tb n p) hJ
    rw [← pow_add] at this
    exact hsB.trans (this.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  refine ⟨⟨fun j => ?_, fun t y => ?_⟩, fun j => ?_, fun t y => ?_⟩
  · refine getD_le_of (fun x hx => ?_) j
    have hnI : WireR.nIn n p r ≤ Λ := by
      have := WireR.oc_ge n p r (Prm.J n); unfold WireR.outR at houtΛ; omega
    exact prmsRg_le (WireR.WWr n p r) (Prm.J n) (Prm.L n p) (Prm.K₁ n p) (WireR.KMr n p r)
      (WireR.nIn n p r) (WireR.cWBw n p r) (Prm.qQ n p) (WireR.K2r n p r) (Prm.bB n p) (fieldDeg n)
      (sB n) (L := 131072 * Tb n p) rfl hΛ2 (by omega) hWW (by omega) (by omega) (by omega)
      (by show Bin.OW.KM n p r ≤ _; omega) hnI hcWB (by omega) (by omega) (by omega) (by omega) hsBΛ
      le_rfl x hx
  · show tnRb n p r t y ≤ _
    unfold tnRb
    split_ifs with hy
    · exact htn t y hy
    · exact Nat.zero_le _
  · show ([WireT.wrR n p r, WireT.wiR n p r].getD j 0).natAbs ≤ _
    refine getDZ_le (fun x hx => ?_) j
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact hroot.1.trans hpw2
    · exact hroot.2.trans hpw2
  · show (tzRb n p r t y).natAbs ≤ _
    have h1 : 1 ≤ Λ ^ 200 := Nat.one_le_iff_ne_zero.2 (by positivity)
    unfold tzRb
    split_ifs with h0 hb h3 h4 hu h5 hz h6 hz6 h7 hz7 h8 hz8
    · rw [Int.natAbs_pow]
      exact (Nat.pow_le_pow_right (by norm_num) hb).trans (hpw _ (by
        show Prm.qQ n p + WireR.K2r n p r + Prm.K₁ n p + 2 * r + CfB.bP r (Prm.bB n p) + Prm.L n p +
          estar (Prm.L n p) + 1 ≤ _
        omega))
    · simp
    · have ht1 : 1 ≤ t := by omega
      interval_cases t
      · show ((AsmT.powL (GtC.Ks (Prm.qQ n p) 1)).getD y 0).natAbs ≤ _
        exact getDZ_le (powL_natAbs (hpw _ (by simp only [GtC.Ks, GtC.sF]; omega))) y
      · show ((AsmT.rreL (GtC.pF 1) 1).getD y 0).natAbs ≤ _
        exact getDZ_le (rreL_natAbs hF7 (hpw _ (by simp only [GtC.pF]; omega))) y
      · show ((AsmT.rimL (GtC.pF 1) 1).getD y 0).natAbs ≤ _
        exact getDZ_le (rimL_natAbs hF7 (hpw _ (by simp only [GtC.pF]; omega))) y
    · subst h4
      show (2 ^ Refined.eu (Prm.L n p) (y + 1) : ℤ).natAbs ≤ _
      rw [Int.natAbs_pow]
      have := Refined.Bin.eu_le_estar (L := Prm.L n p) (u := y + 1) (by omega) (by omega)
      exact (Nat.pow_le_pow_right (by norm_num) this).trans (hpw _ (by omega))
    · simp
    · subst h5
      exact (rt_abs _ _ _ _).trans h1
    · simp
    · subst h6
      show (GFB.bz n _ _).natAbs ≤ _
      exact (bz_abs _ _).trans h1
    · simp
    · subst h7
      show (GFB.bz n _ _).natAbs ≤ _
      exact (bz_abs _ _).trans h1
    · simp
    · subst h8
      show (GFB.bz n _ _).natAbs ≤ _
      exact (bz_abs _ _).trans h1
    · simp
    · simp

end Bnd

end WRowT

end Refined

namespace IBC

namespace W1j

open Gen Gen.PrmC Exec Refined Prm

/-- **`EnvOK` of the cut row-stage environment** (`T = 98`, constant `52428800000`). -/
theorem envOK_envWRb : EnvOK (fun n p _ => WRowT.envWRb n p (RS.rCh n p)) 98 := by
  refine ⟨52428800000, fun n p _ => ⟨?_, WRowT.envWRb_tabOK _ _ _, WRowT.envWRb_zero _ _ _⟩⟩
  have h := WRowT.envWRb_B n p (RS.rCh n p) (rCh_leT n p)
  rwa [← pow_mul, show 131072 * Tb n p * 200 = 52428800000 * (n + p + 1) by unfold Tb; ring] at h

end W1j

end IBC

end LinearQuerySynthesis

