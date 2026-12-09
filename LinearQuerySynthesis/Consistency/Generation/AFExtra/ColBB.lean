import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.RowBnd
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.ColB
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.EnvBd
import LinearQuerySynthesis.Gen.EnvBnd
import LinearQuerySynthesis.Refined.WireColZ
import LinearQuerySynthesis.Refined.RowStageS
import LinearQuerySynthesis.FbCirc.Bounds

set_option autoImplicit false

/-!
* `colPrmsW_le`: the numbers and integers of a column-word block (`ColT.prms`, `ColT.zprms`) are at most
  `Λ^K` (`K ≥ 200`, `Λ = 2^L`), with the word length bounded as a VALUE (`C.W ≤ Λ`; the package's
  `colEnvB` asks `C.W ≤ L`, false here: the word length of the column stage is quadratic in `n + p`);
* `nCW_le`, `prmXg_le`: the size of a block and the numbers of the rest of a level;
* `floor_root_le`: `|⌊Re(rootQ b K) 2^b⌋|, |⌊Im(rootQ b K) 2^b⌋| ≤ 2^{b+2}` (`wrR`, `wiR`);
* `outC_le`: the last position of the column stage is below `2^{4096 T}`;
* **`envCb_B`**: `EnvB (envCb n p r) ((2^{4096 T})^{200})` for `r ≤ T`;
* **`envOK_envCb`**: `EnvOK (fun n p _ => envCb n p (rCh n p)) 290`, constant `819200 · 2000`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WCT

open Gen Gen.PrmC Exec SLC Prm

/-! ### Generic bounds of a column-word block -/

set_option maxHeartbeats 2000000 in
theorem colPrmsW_le (C : ClC.CPar) (pq pρ pκ pW pB o : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L) (hΛ2 : 2 ≤ Λ)
    (hL : 2000 ≤ L) (hW : C.W ≤ Λ) (hk : C.k ≤ Λ) (hs : C.s ≤ Λ) (hLL : C.L ≤ L) (hKK : C.K ≤ L)
    (heV : C.eV ≤ L) (hbZ : C.bZ ≤ L) (hbZ7 : 7 ≤ C.bZ) (hbR : C.bR ≤ L) (hq : C.qQ ≤ L)
    (hbB : C.bB ≤ L) (hpr : C.prec ≤ L) (hK1 : C.K₁ ≤ L) (hK2 : C.K₂ ≤ L) (hKh : C.Kh ≤ L)
    (hbF : C.bF ≤ L) (heSc : C.eSc ≤ L) (hPs : C.Ps ≤ Λ) (hpq : pq ≤ Λ) (hpρ : pρ ≤ Λ) (hpκ : pκ ≤ Λ)
    (hpW : pW ≤ Λ) (hpB : pB ≤ Λ) (ho : o ≤ Λ) (hK : 200 ≤ K) :
    (∀ x ∈ ColT.prms C pq pρ pκ pW pB o, x ≤ Λ ^ K) ∧ ∀ x ∈ ColT.zprms C, x.natAbs ≤ Λ ^ K := by
  have hwre : C.wre.natAbs ≤ 2 ^ (C.bZ + 1) := AngC.rre_bd C.bZ hbZ7
  have hwim : C.wim.natAbs ≤ 2 ^ (C.bZ + 1) := AngC.rim_bd C.bZ hbZ7
  refine ⟨?_, ?_⟩
  · simp only [ColT.prms, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals lbK
  · simp only [ColT.zprms, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    repeat' refine And.intro ?_ ?_
    all_goals lbzK

set_option maxHeartbeats 2000000 in
theorem nCW_le (C : ClC.CPar) (q β : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L) (hΛ2 : 2 ≤ Λ) (hL : 2000 ≤ L)
    (hk : C.k ≤ Λ) (hs : C.s ≤ Λ) (hLL : C.L ≤ L) (hKK : C.K ≤ L) (hq : C.qQ ≤ L) (hbB : C.bB ≤ L)
    (hbF : C.bF ≤ L) (hq' : q ≤ L) (hβ : β ≤ L) (hK : 200 ≤ K) : ClW.nCW C q β ≤ Λ ^ K := by
  lbK

set_option maxHeartbeats 2000000 in
theorem prmXg_le (C : ClC.CPar) (W dLL KM pv q r β Kh i1 pS o : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L)
    (hΛ2 : 2 ≤ Λ) (hL : 2000 ≤ L) (hW : W ≤ Λ) (hdLL : dLL ≤ Λ) (hKM : KM ≤ Λ) (hpv : pv ≤ Λ)
    (hk : C.k ≤ Λ) (hs : C.s ≤ Λ) (hLL : C.L ≤ L) (hKK : C.K ≤ L) (hq : C.qQ ≤ L) (hbB : C.bB ≤ L)
    (hbF : C.bF ≤ L) (hK1 : C.K₁ ≤ L) (hq' : q ≤ L) (hr : r ≤ L) (hβ : β ≤ L) (hKh : Kh ≤ L)
    (hi1 : i1 ≤ Λ) (hpS : pS ≤ Λ) (ho : o ≤ Λ) (hK : 200 ≤ K) :
    ∀ x ∈ [W - 1, dLL, KM + 4, pv, C.sP o 6, C.pIdx (C.oA1 o), C.sP o 12, C.pIdx (C.oA2 o), q, r, β, Kh,
      CfB.bP r β, C.K₁ + ClW.KR q β, C.sP o 3, ClW.oK C o, ClW.oC1 C o, C.sP o 9, ClW.oK C o + 1,
      ClW.oC2 C q β o, C.sP o 0, C.sP o 1, C.K₁, CfB.pP q β (ClW.oC1 C o), C.sP o 7,
      CfB.pP q β (ClW.oC2 C q β o), KM + 1, i1, ClW.oPW C q β o, KM + 2, pS], x ≤ Λ ^ K := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  repeat' refine And.intro ?_ ?_
  all_goals lbK

theorem floor_root_le : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.floor_root_le :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.floor_root_le

/-! ### The positions of the column stage -/

section Pos

variable (n p r : ℕ)

theorem Tb_ge : type_of% @_root_.LinearQuerySynthesis.Prm.Tb_ge :=
  @_root_.LinearQuerySynthesis.Prm.Tb_ge

theorem pw_mono : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.pw_mono :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.pw_mono

theorem pw_mul2 : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.pw_mul2 :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.pw_mul2

theorem pw_add2 : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.pw_add2 :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.pw_add2

theorem lin_T : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.lin_T :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.lin_T

theorem U_le16 : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.U_le16 :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.U_le16

theorem dims_le : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.dims_le :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.dims_le

theorem nB_le {i : ℕ} (hi : i < Prm.J n) : WireC.nB n p i ≤ 2 ^ (4 * Tb n p) := by
  have hd := dims_le n p hi
  have he : AddrC.eK n p ≤ 2 ^ Tb n p :=
    IBC.W12fE.lin_le n p (k := 16384) (by norm_num) (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : AddrC.dL n i * AddrC.dL n i ≤ 2 ^ Tb n p * 2 ^ Tb n p := Nat.mul_le_mul hd hd
  have h2 : AddrC.sL n i * AddrC.eK n p ≤ 2 ^ Tb n p * 2 ^ Tb n p := Nat.mul_le_mul (by omega) he
  have e : 2 ^ Tb n p * 2 ^ Tb n p = 2 ^ (2 * Tb n p) := by rw [← pow_add]; ring_nf
  have h3 : 4 * 2 ^ (2 * Tb n p) ≤ 2 ^ (4 * Tb n p) := by
    rw [show 4 * 2 ^ (2 * Tb n p) = 2 ^ (2 * Tb n p + 2) by rw [pow_add]; ring]
    exact Nat.pow_le_pow_right (by norm_num) (by have := Tb_ge n p; omega)
  show 2 * (AddrC.dL n i * AddrC.dL n i) + AddrC.sL n i * AddrC.eK n p ≤ _
  omega

theorem nCWL_le {i : ℕ} (hi : i < Prm.J n) : WireC.nCWL n p r i ≤ 2 ^ (3200 * Tb n p) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hU := U_le16 n p
  have hd := dims_le n p hi
  have hT := Tb_ge n p
  have h := nCW_le (WireC.cP n p r 0 i) (Prm.qQ n p) (Prm.bB n p) (Λ := 2 ^ (16 * Tb n p))
    (L := 16 * Tb n p) (K := 200) rfl (Nat.le_self_pow (by omega) 2) (by omega)
    (lin_T n p (by norm_num) (by show AddrC.kL n i ≤ _; omega))
    (lin_T n p (by norm_num) (by show AddrC.sL n i ≤ _; omega))
    (by show Prm.L n p ≤ _; omega) (by show estar (Prm.L n p) ≤ _; omega) (by show Prm.qQ n p ≤ _; omega)
    (by show Prm.bB n p ≤ _; omega) (by show 1 ≤ _; omega) (by omega) (by omega) le_rfl
  rw [← pow_mul, show 16 * Tb n p * 200 = 3200 * Tb n p by ring] at h
  exact h

theorem iB_lin : ∀ i, i ≤ Prm.J n → WireC.iB n p r i ≤ WireC.iB n p r 0 + i * 2 ^ (4 * Tb n p)
  | 0, _ => by simp
  | i + 1, h => by
    have h1 := iB_lin i (by omega)
    have h2 := nB_le n p (i := i) (by omega)
    show WireC.iB n p r i + WireC.nB n p i ≤ _
    rw [Nat.succ_mul]
    omega

theorem oc_lin : ∀ i, i ≤ Prm.J n → WireC.oc n p r i ≤ WireC.oc n p r 0 + i * 2 ^ (3201 * Tb n p)
  | 0, _ => by simp
  | i + 1, h => by
    have h1 := oc_lin i (by omega)
    have h2 := nCWL_le n p r (i := i) (by omega)
    have h4 : 3 ≤ 2 ^ (3200 * Tb n p) :=
      (show 3 ≤ 2 ^ 2 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by have := Tb_ge n p; omega))
    have h3 : 2 ^ (3200 * Tb n p) + 3 ≤ 2 ^ (3201 * Tb n p) := pw_add2 n p le_rfl h4
    show WireC.oc n p r i + WireC.nE n p r i ≤ _
    rw [Nat.succ_mul]
    show WireC.oc n p r i + (2 + WireC.nCWL n p r i + 1) ≤ _
    omega

theorem oc_mono : ∀ i j, i ≤ j → WireC.oc n p r i ≤ WireC.oc n p r j := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.WireC.oc_mono, *]

/-- **The last position of the column stage.** -/
theorem outC_le (hr : r ≤ 2 ^ Tb n p) : WireC.outC n p r + 3 ≤ 2 ^ (3205 * Tb n p) := by
  have hT := Tb_ge n p
  have hJ : Prm.J n ≤ 2 ^ Tb n p := IBC.W12fE.lin_le n p (by norm_num) (GateX.J_le n p)
  have hw := IBC.W12fE.width_le n p r hr
  have hKM : Bin.OW.KM n p r ≤ Bin.OW.width n p r := by unfold Bin.OW.width; omega
  have hK1 : Prm.K₁ n p ≤ 2 ^ Tb n p := IBC.W12fE.lin_le n p (by norm_num) (GateX.K₁_le n p)
  have hiB := iB_lin n p r (Prm.J n) le_rfl
  have hoc := oc_lin n p r (Prm.J n) le_rfl
  have hiB0 : WireC.iB n p r 0 = Bin.OW.KM n p r + 5 + Prm.K₁ n p := rfl
  have hoc0 : WireC.oc n p r 0 = WireC.iB n p r (Prm.J n) + 2 := rfl
  have c1 : 2 ^ (8 * Tb n p) ≤ 2 ^ (3202 * Tb n p) := pw_mono n p (by norm_num)
  have c2 : 2 ^ Tb n p ≤ 2 ^ (3202 * Tb n p) := lin_T n p (by norm_num) le_rfl
  have c3 : 16 ≤ 2 ^ (3202 * Tb n p) :=
    (show 16 ≤ 2 ^ 4 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have a1 : Prm.J n * 2 ^ (4 * Tb n p) ≤ 2 ^ (3202 * Tb n p) := by
    have := Nat.mul_le_mul_right (2 ^ (4 * Tb n p)) hJ
    rw [show 2 ^ Tb n p = 2 ^ (1 * Tb n p) by rw [one_mul], pw_mul2] at this
    exact this.trans (pw_mono n p (by norm_num))
  have a2 : Prm.J n * 2 ^ (3201 * Tb n p) ≤ 2 ^ (3202 * Tb n p) := by
    have := Nat.mul_le_mul_right (2 ^ (3201 * Tb n p)) hJ
    rw [show 2 ^ Tb n p = 2 ^ (1 * Tb n p) by rw [one_mul], pw_mul2] at this
    exact this
  have e8 : 8 * 2 ^ (3202 * Tb n p) = 2 ^ (3202 * Tb n p + 3) := by rw [pow_add]; ring
  have h8 : 2 ^ (3202 * Tb n p + 3) ≤ 2 ^ (3205 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  show WireC.oc n p r (Prm.J n) + 3 ≤ _
  omega

end Pos

/-! ### The bounds of the cut environment -/

section Bnd

variable (n p r : ℕ)

local notation "CC" => WireC.cP n p r (WireC.WW n p r)

/-- **The cut environment of the column stage is bounded** by `(2^{4096 T})^{200}`, for `r ≤ T`. -/
theorem envCb_B (hr : r ≤ Tb n p) : EnvB (envCb n p r) ((2 ^ (4096 * Tb n p)) ^ 200) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hT := Tb_ge n p
  have hU := U_le16 n p
  have hrT : r ≤ 2 ^ Tb n p := hr.trans Nat.lt_two_pow_self.le
  set Λ := 2 ^ (4096 * Tb n p) with hΛ
  have hΛ2 : 2 ≤ Λ := Nat.le_self_pow (by omega) 2
  have hΛM : Λ ≤ Λ ^ 200 := Nat.le_self_pow (by norm_num) Λ
  have hK2w : WireC.K2w n p r ≤ 4 * WireM.V n p r := WireC.K2w_le n p r
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hout := outC_le n p r hrT
  have hoΛ : 2 ^ (3205 * Tb n p) ≤ Λ := pw_mono n p (by norm_num)
  have hTΛ : 2 ^ Tb n p ≤ Λ := lin_T n p (by norm_num) le_rfl
  have hLT : Tb n p ≤ 4096 * Tb n p := by omega
  -- the word length
  have hWW : WireC.WW n p r ≤ Λ := by
    have h1 := WireC.WWW_le n p r
    have hVT : WireM.V n p r ≤ 2 ^ Tb n p := by
      rw [hV]; exact IBC.W12fE.lin_le n p (k := 16384 + 2000) (by norm_num) (by unfold GateX.U Tb at *; omega)
    have h2 : WireM.V n p r * WireM.V n p r ≤ 2 ^ Tb n p * 2 ^ Tb n p := Nat.mul_le_mul hVT hVT
    have h3 : 256 * (2 ^ Tb n p * 2 ^ Tb n p) = 2 ^ (2 * Tb n p + 8) := by
      rw [← pow_add, show 2 * Tb n p + 8 = Tb n p + Tb n p + 8 by ring, pow_add]; ring
    have h4 : 2 ^ (2 * Tb n p + 8) ≤ Λ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- the positions
  have hKM : Bin.OW.KM n p r ≤ Bin.OW.width n p r := by unfold Bin.OW.width; omega
  have hw := IBC.W12fE.width_le n p r hrT
  have hw8 : 2 ^ (8 * Tb n p) ≤ Λ := pw_mono n p (by norm_num)
  have hnC := WireC.nC_ge (n := n) (p := p) (r := r)
  have hnC' : Bin.OW.KM n p r + 5 + Prm.K₁ n p ≤ WireC.nC n p r := hnC
  have hUT : GateX.U n p ≤ 2 ^ Tb n p := IBC.W12fE.lin_le n p (k := 16384) (by norm_num) le_rfl
  have hTΛ' : 1024 * 2 ^ Tb n p ≤ Λ := by
    rw [show 1024 * 2 ^ Tb n p = 2 ^ (Tb n p + 10) by rw [pow_add]; ring]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hoc0 : WireC.oc n p r 0 = WireC.nC n p r + 2 := rfl
  have hocJ := oc_mono n p r 0 (Prm.J n) (Nat.zero_le _)
  have hpos : ∀ i < Prm.J n, WireC.oc n p r i + 3 + WireC.nCWL n p r i ≤ Λ ∧
      WireC.iB n p r i + WireC.nB n p i ≤ WireC.nC n p r ∧ AddrC.nWL n i ≤ WireC.nB n p i := by
    intro i hi
    have h1 := oc_mono n p r (i + 1) (Prm.J n) hi
    have h2 : WireC.oc n p r (i + 1) = WireC.oc n p r i + (2 + WireC.nCWL n p r i + 1) := rfl
    exact ⟨by show _ ≤ Λ; have := hout; unfold WireC.outC at this; omega, WireC.iB_le n p r hi,
      Nat.le_add_right _ _⟩
  have hnCΛ : WireC.nC n p r + 2 ≤ Λ := by unfold WireC.outC at hout; omega
  have hdims : ∀ i < Prm.J n, AddrC.kL n i + AddrC.sL n i ≤ Λ := fun i hi => (dims_le n p hi).trans hTΛ
  have hbZ7 : 7 ≤ Bin.PrmB.bZ n p := by unfold Bin.PrmB.bZ; omega
  have hpr7 : 7 ≤ Prm.prec n p := by unfold Prm.prec; omega
  -- the numbers of a level
  have hCB : ∀ i < Prm.J n, (∀ x ∈ prmCB n p r i, x ≤ Λ ^ 200) ∧ ∀ x ∈ ColT.zprms (CC i), x.natAbs ≤ Λ ^ 200 := by
    intro i hi
    obtain ⟨h1, h2, h4⟩ := hpos i hi
    have h3 := hdims i hi
    exact colPrmsW_le (CC i) _ _ _ _ _ _ (L := 4096 * Tb n p) rfl hΛ2 (by omega) hWW
      (by show AddrC.kL n i ≤ _; omega) (by show AddrC.sL n i ≤ _; omega)
      (by show Prm.L n p ≤ _; omega) (by show estar (Prm.L n p) ≤ _; omega)
      (by show Bin.PrmB.eS n p (i + 1) ≤ _; have := heS (i + 1); omega) (by show Bin.PrmB.bZ n p ≤ _; omega)
      hbZ7 (by show Prm.bR n p ≤ _; omega) (by show Prm.qQ n p ≤ _; omega) (by show Prm.bB n p ≤ _; omega)
      (by show Prm.prec n p ≤ _; omega) (by show Prm.K₁ n p ≤ _; omega)
      (by show WireC.K2w n p r ≤ _; omega) (by show Prm.Kh n p ≤ _; omega) (by show 1 ≤ _; omega)
      (by show WireC.eScW n p r ≤ _; unfold WireC.eScW; omega)
      (by show estar (Prm.L n p) ≤ _; omega) (by show WireC.nC n p r + 1 ≤ _; omega)
      (by show WireC.oc n p r i + 1 ≤ _; omega) (by show Bin.OW.KM n p r + 2 ≤ _; omega)
      (by show WireC.iB n p r i ≤ _; omega) (by show WireC.iB n p r i + AddrC.nWL n i ≤ _; omega)
      (by show WireC.oc n p r i + 2 ≤ _; omega) le_rfl
  have hX : ∀ i < Prm.J n, ∀ x ∈ prmX n p r i, x ≤ Λ ^ 200 := by
    intro i hi
    obtain ⟨h1, h2, h4⟩ := hpos i hi
    have h3 := hdims i hi
    have h5 := dims_le n p hi
    have hdL : AddrC.dL n i + Prm.L n p - 1 ≤ Λ :=
      (Nat.sub_le _ _).trans (by show AddrC.kL n i + AddrC.sL n i + Prm.L n p ≤ Λ; omega)
    exact prmXg_le (CC i) (WireC.WW n p r) (AddrC.dL n i + Prm.L n p - 1) (Bin.OW.KM n p r)
      (WireC.oc n p r i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (i + 1) (WireC.pSel n p r i)
      (WireC.oc n p r i + 2) (L := 4096 * Tb n p) rfl hΛ2 (by omega) hWW hdL (by omega) (by omega)
      (by show AddrC.kL n i ≤ _; omega) (by show AddrC.sL n i ≤ _; omega)
      (by show Prm.L n p ≤ _; omega) (by show estar (Prm.L n p) ≤ _; omega) (by show Prm.qQ n p ≤ _; omega)
      (by show Prm.bB n p ≤ _; omega) (by show 1 ≤ _; omega) (by show Prm.K₁ n p ≤ _; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by show WireC.oc n p r i + 2 + WireC.nCWL n p r i ≤ _; omega) (by omega) le_rfl
  -- the roots
  have hbP : CfB.bP r (Prm.bB n p) = r + 2 * Prm.bB n p + 10 := rfl
  have hroot := floor_root_le (CfB.bP r (Prm.bB n p)) (Prm.bB n p) (by omega)
  have hpw2 : 2 ^ (CfB.bP r (Prm.bB n p) + 2) ≤ Λ ^ 200 :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hΛM
  have hzX : ∀ x ∈ zprmX n p r, x.natAbs ≤ Λ ^ 200 := by
    simp only [zprmX, List.mem_cons, List.mem_nil_iff, or_false]
    rintro x (rfl | rfl)
    · exact hroot.1.trans hpw2
    · exact hroot.2.trans hpw2
  -- the shared tables
  have hBW : BW n p r ≤ 4096 * Tb n p := by
    unfold BW WireC.eScW; simp only [CfB.bP, CoefR.phPrec, GtC.Ks, GtC.sF, AngC.nS]; omega
  have hpwBW : 2 ^ BW n p r ≤ Λ ^ 200 := (Nat.pow_le_pow_right (by norm_num) hBW).trans hΛM
  have hpwpr : 2 ^ (Prm.prec n p + 1) ≤ Λ ^ 200 :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hΛM
  have hpwF : 2 ^ (GtC.pF 1 + 1) ≤ Λ ^ 200 :=
    (Nat.pow_le_pow_right (by norm_num) (by simp only [GtC.pF]; omega)).trans hΛM
  have hF7 : 7 ≤ GtC.pF 1 := by simp only [GtC.pF]; omega
  refine ⟨⟨fun j => ?_, fun t x => ?_⟩, fun _ => by simp [envCb], fun t x => ?_⟩
  · refine Gen.PrmC.getD_le_of (fun y hy => ?_) j
    simp only [prmG, List.mem_cons, List.mem_nil_iff, or_false] at hy
    have hJΛ : Prm.J n ≤ Λ := (IBC.W12fE.lin_le n p (by norm_num) (GateX.J_le n p)).trans hTΛ
    have hpN : WireC.pN n p r + 2 ≤ Λ := hnCΛ
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact (show _ ≤ Λ by unfold WireC.eScW; omega).trans hΛM
      | exact (show _ ≤ Λ by omega).trans hΛM
  · show tnC n p r t x ≤ _
    unfold tnC
    split_ifs with h1 h2 h3
    · exact Nat.zero_le _
    · exact Gen.PrmC.getD_le_of (hCB x h2).1 _
    · exact Gen.PrmC.getD_le_of (hX x h2) _
    · exact Nat.zero_le _
  · show (tzCb n p r t x).natAbs ≤ _
    unfold tzCb
    split_ifs with h1 h2 h3
    · rcases t / 2 with _ | _ | _ | _ | _ | k
      · exact getDZ_le (powL_natAbs hpwBW) x
      · exact getDZ_le (rreL_natAbs hpr7 hpwpr) x
      · exact getDZ_le (rimL_natAbs hpr7 hpwpr) x
      · exact getDZ_le (rreL_natAbs hF7 hpwF) x
      · exact getDZ_le (rimL_natAbs hF7 hpwF) x
      · simp [tabCb]
    · exact getDZ_le (hCB x h2).2 _
    · exact getDZ_le hzX _
    · simp

end Bnd

end WCT

end Refined

namespace IBC

namespace W1j

open Gen Gen.PrmC Exec Refined Prm

theorem rCh_leT : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.rCh_leT :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.rCh_leT

/-- **`EnvOK` of the cut column-stage environment** (`T = 290`, constant `1638400000`). -/
theorem envOK_envCb : EnvOK (fun n p _ => WCT.envCb n p (RS.rCh n p)) 290 := by
  refine ⟨1638400000, fun n p _ => ⟨?_, WCT.envCb_tabOK _ _ _, WCT.envCb_zero _ _ _⟩⟩
  have h := WCT.envCb_B n p (RS.rCh n p) (rCh_leT n p)
  rwa [← pow_mul, show 4096 * Tb n p * 200 = 1638400000 * (n + p + 1) by unfold Tb; ring] at h

end W1j

end IBC

end LinearQuerySynthesis

