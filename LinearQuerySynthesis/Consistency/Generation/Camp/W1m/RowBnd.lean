import LinearQuerySynthesis.Gen.EnvBnd
import LinearQuerySynthesis.Refined.WireColZ
import LinearQuerySynthesis.Refined.RowStageS
import LinearQuerySynthesis.FbCirc.Bounds
import LinearQuerySynthesis.Refined.WireRowZ
import LinearQuerySynthesis.Refined.GenCostR3
import LinearQuerySynthesis.Refined.GFBits
import LinearQuerySynthesis.Refined.GenCostV
import LinearQuerySynthesis.Refined.StageBd
import LinearQuerySynthesis.Refined.ChanW

set_option autoImplicit false

/-!
# Generic bounds for the row-stage environments (`Refined.WRowBT`)

Bounds on schedule dimensions, widths, and row-stage environment parameters built directly over
the imported `Gen.EnvBnd`, `FbCirc.Bounds`, and `Refined.{WireColZ,RowStageS,WireRowZ,GenCostR3,GFBits,GenCostV,StageBd,ChanW}` definitions:

* schedule and width arithmetic: `floor_root_le`, `Tb_ge`, `pw_mono`, `pw_mul2`, `pw_add2`, `lin_T`,
  `U_le16`, `dims_le`, `rCh_leT`, `T_eq`, `lin_le`, `width_le`;
* row-stage parameter and position bounds: `rowPrmsW_le`, `nRW_le`, `c1G_le`, `c2G_le`, `blkG_le`,
  `decG_le`, `oRd_mono`, `pdR_le`, `nLev_le`, `tDw_le`, `nRWL_le`, `oc_linR`, `outR_le`, `bz_abs`,
  `rt_abs`, `decPos_le`, `prmsRg_le`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WRowBT

open Gen Gen.PrmC Exec SLC Prm

/-- The floors of the scaled root of unity are at most `2^{b+2}`. -/
theorem floor_root_le (b K : ℕ) (hb : 7 ≤ b) :
    (⌊(rootQ b K).re * 2 ^ b⌋).natAbs ≤ 2 ^ (b + 2) ∧ (⌊(rootQ b K).im * 2 ^ b⌋).natAbs ≤ 2 ^ (b + 2) := by
  have hn := FbC.rootQ_norm hb K
  have key : ∀ x : ℚ, |(x : ℝ)| ≤ 2 → (⌊x * 2 ^ b⌋).natAbs ≤ 2 ^ (b + 2) := by
    intro x hx
    have hx' : |x| ≤ 2 := by exact_mod_cast hx
    have h2 : (0 : ℚ) < 2 ^ b := by positivity
    have hlo : -(2 * 2 ^ b) ≤ x * 2 ^ b := by
      have := neg_abs_le x
      nlinarith
    have hhi : x * 2 ^ b ≤ 2 * 2 ^ b := by
      have := le_abs_self x
      nlinarith
    have f1 := Int.floor_le (x * 2 ^ b)
    have f2 := Int.lt_floor_add_one (x * 2 ^ b)
    have a1 : ((⌊x * 2 ^ b⌋ : ℤ) : ℚ) ≤ ((2 * 2 ^ b : ℤ) : ℚ) := by push_cast; linarith
    have a2 : ((-(2 * 2 ^ b) - 1 : ℤ) : ℚ) < ((⌊x * 2 ^ b⌋ : ℤ) : ℚ) := by push_cast; linarith
    have b1 : ⌊x * 2 ^ b⌋ ≤ 2 * 2 ^ b := by exact_mod_cast a1
    have b2 : -(2 * 2 ^ b) - 1 < ⌊x * 2 ^ b⌋ := by exact_mod_cast a2
    have e4 : (2 : ℤ) ^ (b + 2) = 4 * 2 ^ b := by rw [pow_add]; ring
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
    push_cast
    rw [e4]
    have : (0 : ℤ) < 2 ^ b := by positivity
    constructor <;> omega
  refine ⟨key _ ?_, key _ ?_⟩
  · have := Complex.abs_re_le_norm (QC.toC (rootQ b K))
    rw [QC.toC_re] at this
    exact this.trans hn
  · have := Complex.abs_im_le_norm (QC.toC (rootQ b K))
    rw [QC.toC_im] at this
    exact this.trans hn

section PosC

variable (n p r : ℕ)

theorem Tb_ge : type_of% @_root_.LinearQuerySynthesis.Prm.Tb_ge :=
  @_root_.LinearQuerySynthesis.Prm.Tb_ge

theorem pw_mono {a b : ℕ} (h : a ≤ b) : 2 ^ (a * Tb n p) ≤ 2 ^ (b * Tb n p) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h)

theorem pw_mul2 (a b : ℕ) : 2 ^ (a * Tb n p) * 2 ^ (b * Tb n p) = 2 ^ ((a + b) * Tb n p) := by
  rw [← pow_add, Nat.add_mul]

/-- `x ≤ 2^{aT}` and `y ≤ 2^{aT}` give `x + y ≤ 2^{(a+1)T}`. -/
theorem pw_add2 {x y a : ℕ} (hx : x ≤ 2 ^ (a * Tb n p)) (hy : y ≤ 2 ^ (a * Tb n p)) :
    x + y ≤ 2 ^ ((a + 1) * Tb n p) := by
  have h1 : 2 ^ (a * Tb n p) + 2 ^ (a * Tb n p) = 2 ^ (a * Tb n p + 1) := by rw [pow_succ]; ring
  have h2 : 2 ^ (a * Tb n p + 1) ≤ 2 ^ ((a + 1) * Tb n p) :=
    Nat.pow_le_pow_right (by norm_num) (by have := _root_.LinearQuerySynthesis.Prm.Tb_ge n p; rw [Nat.add_mul]; omega)
  omega

theorem lin_T {x k : ℕ} (hk : 1 ≤ k) (hx : x ≤ 2 ^ Tb n p) : x ≤ 2 ^ (k * Tb n p) :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

theorem U_le16 : GateX.U n p ≤ 16 * Tb n p := by have := U_le_Tb n p; omega

theorem dims_le {i : ℕ} (hi : i < Prm.J n) : AddrC.kL n i + AddrC.sL n i ≤ 2 ^ Tb n p :=
  (AddrR.kL_le n hi).trans (N_le_T n p)

end PosC

section RCh

open Refined.GenS Refined.Bin

theorem rCh_leT (n p : ℕ) : RS.rCh n p ≤ Tb n p := by
  have h : Nat.clog 2 (16384 * (n + p + 1)) ≤ 14 + (n + p + 1) :=
    Nat.clog_le_of_le_pow (by rw [pow_add]; exact Nat.mul_le_mul (by norm_num) Nat.lt_two_pow_self.le)
  show p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ 2000 * (n + p + 1)
  omega

section LinO

variable (n p : ℕ)

theorem T_eq : Tb n p = 2000 * (n + p + 1) := rfl

/-- A linear parameter is below `2^T`. -/
theorem lin_le {x k : ℕ} (hk : k ≤ 16 * 2000) (hx : x ≤ k * (n + p + 1)) : x ≤ 2 ^ Tb n p := by
  have h1 := T_small n p
  have h2 : k * (n + p + 1) ≤ 32000 * (n + p + 1) := Nat.mul_le_mul_right _ hk
  have h3 := T_eq n p
  omega

/-- **The width of the wire layout**: `W + 5 ≤ 2^{8T}` for `r ≤ 2^T`. -/
theorem width_le (r : ℕ) (hr : r ≤ 2 ^ Tb n p) : OW.width n p r + 5 ≤ 2 ^ (8 * Tb n p) := by
  set V := 2 ^ Tb n p with hV
  have h1 : 1 ≤ V := Nat.one_le_two_pow
  have hUV : GateX.U n p ≤ V := lin_le n p (k := 16384) (by norm_num) le_rfl
  have hJ : Prm.J n ≤ V := lin_le n p (by norm_num) (GateX.J_le n p)
  have hK1 : Prm.K₁ n p ≤ V := lin_le n p (by norm_num) (GateX.K₁_le n p)
  have hqQ : Prm.qQ n p ≤ V := lin_le n p (by norm_num) (GateX.qQ_le n p)
  have hD : Prm.D n p ≤ V := lin_le n p (by norm_num) (GateX.D_le n p)
  have hKh : Prm.Kh n p ≤ V := lin_le n p (by norm_num) (GateX.Kh_le n p)
  have hjW : OW.jW n ≤ Prm.J n := Nat.size_le.2 Nat.lt_two_pow_self
  have hgV : OW.gW n p ≤ V + V * (V * V) :=
    (GateX.bgrid_le n p).trans (Nat.add_le_add hUV (Nat.mul_le_mul hUV (Nat.mul_le_mul hUV hUV)))
  have hJg : Prm.J n * OW.gW n p ≤ V * (V + V * (V * V)) := Nat.mul_le_mul hJ hgV
  have q1 : V ≤ V * V := Nat.le_mul_of_pos_left V h1
  have q2 : V * V ≤ V * (V * V) := Nat.le_mul_of_pos_left _ h1
  have q3 : V * (V * V) ≤ V * (V * (V * V)) := Nat.le_mul_of_pos_left _ h1
  have e1 : V * (V + V * (V * V)) = V * V + V * (V * (V * V)) := by ring
  have hQ : 64 * (V * (V * (V * V))) ≤ 2 ^ (8 * Tb n p) := by
    have e : 64 * (V * (V * (V * V))) = 2 ^ (6 + 4 * Tb n p) := by
      rw [hV, pow_add, show 4 * Tb n p = Tb n p + Tb n p + Tb n p + Tb n p by ring, pow_add, pow_add, pow_add]
      ring
    rw [e]; exact Nat.pow_le_pow_right (by norm_num) (by have := _root_.LinearQuerySynthesis.Prm.Tb_ge n p; omega)
  simp only [OW.width, OW.KM, OW.KWW, CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, OW.locW]
  omega

end LinO

end RCh

/-! ### Generic bounds -/

set_option maxHeartbeats 2000000 in
theorem rowPrmsW_le (R : RwC.RPar) (pq pm pu pok o : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L) (hΛ2 : 2 ≤ Λ)
    (hL : 2000 ≤ L) (hW : R.W ≤ Λ) (hk : R.k ≤ Λ) (hs : R.s ≤ Λ) (hLL : R.L ≤ L) (hq : R.qQ ≤ L)
    (hB : R.B ≤ Λ) (hK1 : R.K₁ ≤ L) (hK2 : R.K₂ ≤ L) (hKh : R.Kh ≤ L) (hbF : R.bF ≤ L)
    (hcWB : R.cWB ≤ Λ) (hcWc : R.cWc ≤ Λ) (hcMA : R.cMA ≤ Λ) (htD : R.tD ≤ L) (hpq : pq ≤ Λ)
    (hpm : pm ≤ Λ) (hpu : pu ≤ Λ) (hpok : pok ≤ Λ) (ho : o ≤ Λ) (hK : 200 ≤ K) :
    ∀ x ∈ RowT.prms R pq pm pu pok o, x ≤ Λ ^ K := by
  simp only [RowT.prms, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  repeat' refine And.intro ?_ ?_
  all_goals lbK

set_option maxHeartbeats 2000000 in
theorem nRW_le (R : RwC.RPar) (q β : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L) (hΛ2 : 2 ≤ Λ) (hL : 2000 ≤ L)
    (hk : R.k ≤ Λ) (hs : R.s ≤ Λ) (hLL : R.L ≤ L) (hq : R.qQ ≤ L) (hbF : R.bF ≤ L) (hq' : q ≤ L)
    (hβ : β ≤ L) (hK : 200 ≤ K) : RwW.nRW R q β ≤ Λ ^ K := by
  lbK

set_option maxHeartbeats 2000000 in
theorem c1G_le (R : RwC.RPar) (q r β Kh o : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L) (hΛ2 : 2 ≤ Λ)
    (hL : 2000 ≤ L) (hW : R.W ≤ Λ) (hk : R.k ≤ Λ) (hs : R.s ≤ Λ) (hLL : R.L ≤ L) (hq : R.qQ ≤ L)
    (hK1 : R.K₁ ≤ L) (hbF : R.bF ≤ L) (hq' : q ≤ L) (hr : r ≤ L) (hβ : β ≤ L) (hKh : Kh ≤ L)
    (ho : o ≤ Λ) (hK : 200 ≤ K) :
    ∀ x ∈ [R.W - 1, q, r, β, Kh, CfB.bP r β, o + R.oD + 3, RwW.oK R o, R.K₁ + RwW.KR q β,
      RwW.oC1 R o], x ≤ Λ ^ K := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  repeat' refine And.intro ?_ ?_
  all_goals lbK

set_option maxHeartbeats 2000000 in
theorem c2G_le (R : RwC.RPar) (q r β Kh o : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L) (hΛ2 : 2 ≤ Λ)
    (hL : 2000 ≤ L) (hW : R.W ≤ Λ) (hk : R.k ≤ Λ) (hs : R.s ≤ Λ) (hLL : R.L ≤ L) (hq : R.qQ ≤ L)
    (hK1 : R.K₁ ≤ L) (hbF : R.bF ≤ L) (hq' : q ≤ L) (hr : r ≤ L) (hβ : β ≤ L) (hKh : Kh ≤ L)
    (ho : o ≤ Λ) (hK : 200 ≤ K) :
    ∀ x ∈ [R.W - 1, q, r, β, Kh, CfB.bP r β, o + R.oD + 6, RwW.oK R o, R.K₁ + RwW.KR q β,
      RwW.oC2 R q β o], x ≤ Λ ^ K := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  repeat' refine And.intro ?_ ?_
  all_goals lbK

set_option maxHeartbeats 2000000 in
theorem blkG_le (R : RwC.RPar) (q β kL ocv o pS : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L) (hΛ2 : 2 ≤ Λ)
    (hL : 2000 ≤ L) (hk : R.k ≤ Λ) (hs : R.s ≤ Λ) (hLL : R.L ≤ L) (hq : R.qQ ≤ L) (hbF : R.bF ≤ L)
    (hq' : q ≤ L) (hβ : β ≤ L) (hkL : kL ≤ Λ) (hocv : ocv ≤ Λ) (ho : o ≤ Λ) (hpS : pS ≤ Λ)
    (hK : 200 ≤ K) :
    ∀ x ∈ [kL - 1, ocv, kL, o + R.oD, RwW.oPW R q β o, RwW.oC1 R o, RwW.oC2 R q β o, pS],
      x ≤ Λ ^ K := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  repeat' refine And.intro ?_ ?_
  all_goals lbK

set_option maxHeartbeats 2000000 in
theorem decG_le (D : DecC.DPar) (W gB o : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L) (hΛ2 : 2 ≤ Λ)
    (hW : W ≤ Λ) (hs : D.s ≤ Λ) (hLL : D.L ≤ L) (hm : D.m ≤ L) (hes : D.es ≤ L)
    (hgB : gB ≤ Λ) (ho : o ≤ Λ) (hR : D.oRd (D.L + 1) ≤ Λ) (hK : 200 ≤ K) :
    ∀ x ∈ [W - 1, D.s, D.L, D.m, D.es, gB, o, D.nW, D.oR0 o, D.oFi o], x ≤ Λ ^ K := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  repeat' refine And.intro ?_ ?_
  all_goals lbK

theorem oRd_mono (D : DecC.DPar) : ∀ {i j : ℕ}, i ≤ j → D.oRd i ≤ D.oRd j
  | i, 0, h => by obtain rfl : i = 0 := by omega
                  exact le_rfl
  | i, j + 1, h => by
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := oRd_mono D (i := i) (j := j) (by omega)
      show D.oRd i ≤ D.oRd j + D.nRd j
      omega
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

theorem pdR_le (D : DecC.DPar) (o : ℕ) {j : ℕ} (hj : j ≤ D.L + 1) : D.pdR o j ≤ D.oFi o := by
  rcases j with _ | j
  · show o + D.nW ≤ o + D.nW + D.s + D.oRd (D.L + 1)
    omega
  · have h1 := oRd_mono D (i := j + 1) (j := D.L + 1) hj
    have h2 : D.oRd (j + 1) = D.oRd j + D.nRd j := rfl
    show D.oD j (D.oR0 o + D.oRd j) ≤ D.oR0 o + D.oRd (D.L + 1)
    show D.oR0 o + D.oRd j + D.nS j + 1 + (D.tt j + 1) * D.nCol (D.tt j) + (D.tt j + 2) + (D.tt j + 1) +
      D.s * D.nM (D.tt j) + D.s * (D.tt j + 1) + D.s ≤ _
    have h3 : D.nRd j = D.nS j + 1 + (D.tt j + 1) * D.nCol (D.tt j) + (D.tt j + 2) + (D.tt j + 1) +
      D.s * D.nM (D.tt j) + D.s * (D.tt j + 1) + 2 * D.s := rfl
    omega

/-! ### The positions of the row stage -/

section Pos

variable (n p r : ℕ)

theorem nLev_le {i : ℕ} (hi : i < Prm.J n) : (AddrR.dP n p 0 i).nLev ≤ 2 ^ (18 * Tb n p) := by
  have hT := _root_.LinearQuerySynthesis.Prm.Tb_ge n p
  have hR := oRdL_le17 n p (i := i) hi.le
  have hd := dims_le n p hi
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hU := U_le16 n p
  have hUT : GateX.U n p ≤ 2 ^ Tb n p := lin_le n p (k := 16384) (by norm_num) le_rfl
  have hLm : Prm.L n p * fieldDeg n ≤ 2 ^ Tb n p * 2 ^ Tb n p := Nat.mul_le_mul (hL.trans hUT) (hm.trans hUT)
  have e2 : 2 ^ Tb n p * 2 ^ Tb n p = 2 ^ (2 * Tb n p) := by rw [← pow_add]; ring_nf
  have h17 : 2 ^ (17 * Tb n p) + 2 ^ (17 * Tb n p) ≤ 2 ^ (18 * Tb n p) := pw_add2 n p le_rfl le_rfl
  have h2 : 8 * 2 ^ (2 * Tb n p) ≤ 2 ^ (17 * Tb n p) := by
    rw [show 8 * 2 ^ (2 * Tb n p) = 2 ^ (2 * Tb n p + 3) by rw [pow_add]; ring]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ Tb n p ≤ 2 ^ (2 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  show Prm.L n p * fieldDeg n + AddrC.sL n i + oRdL n p i + 4 + Prm.L n p * fieldDeg n + AddrC.sL n i ≤ _
  omega


theorem tDw_le : WireR.tDw n p r ≤ 512 * Tb n p + 8 * r := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hU := U_le16 n p
  have hK2w : WireC.K2w n p r ≤ 4 * WireM.V n p r := WireC.K2w_le n p r
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hT := _root_.LinearQuerySynthesis.Prm.Tb_ge n p
  show 2 * (Prm.qQ n p + WireC.K2w n p r + 3 * Prm.K₁ n p + Prm.L n p + fieldDeg n + 2) + 2 ≤ _
  omega

theorem nRWL_le {i : ℕ} (hi : i < Prm.J n) : WireR.nRWL n p r i ≤ 2 ^ (102400 * Tb n p) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hU := U_le16 n p
  have hd := dims_le n p hi
  have hT := _root_.LinearQuerySynthesis.Prm.Tb_ge n p
  have h := nRW_le (WireR.rP n p r 0 i) (Prm.qQ n p) (Prm.bB n p) (Λ := 2 ^ (512 * Tb n p))
    (L := 512 * Tb n p) (K := 200) rfl (Nat.le_self_pow (by omega) 2) (by omega)
    (lin_T n p (by norm_num) (by show AddrC.kL n i ≤ _; omega))
    (lin_T n p (by norm_num) (by show AddrC.sL n i ≤ _; omega))
    (by show Prm.L n p ≤ _; omega) (by show Prm.qQ n p ≤ _; omega) (by show 1 ≤ _; omega)
    (by omega) (by omega) le_rfl
  rw [← pow_mul, show 512 * Tb n p * 200 = 102400 * Tb n p by ring] at h
  exact h

theorem oc_linR :
    ∀ i, i ≤ Prm.J n → WireR.oc n p r i ≤ WireR.oc n p r 0 + i * 2 ^ (102401 * Tb n p)
  | 0, _ => by simp
  | i + 1, h => by
    have hT := _root_.LinearQuerySynthesis.Prm.Tb_ge n p
    have h1 := oc_linR i (by omega)
    have h2 := nRWL_le n p r (i := i) (by omega)
    have h3 := nLev_le n p (i := i) (by omega)
    have h4 : 2 ^ (18 * Tb n p) ≤ 2 ^ (102400 * Tb n p) := pw_mono n p (by norm_num)
    have h5 : 5 ≤ 2 ^ (102400 * Tb n p) :=
      (show 5 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h6 : 4 * 2 ^ (102400 * Tb n p) ≤ 2 ^ (102401 * Tb n p) := by
      rw [show 4 * 2 ^ (102400 * Tb n p) = 2 ^ (102400 * Tb n p + 2) by rw [pow_add]; ring]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    show WireR.oc n p r i + (4 + (AddrR.dP n p 0 i).nLev + WireR.nRWL n p r i + 1) ≤ _
    rw [Nat.succ_mul]
    omega

/-- **The last position of the row stage.** -/
theorem outR_le (hr : r ≤ Tb n p) : WireR.outR n p r ≤ 2 ^ (102403 * Tb n p) := by
  obtain ⟨hL, hD, hlam, hJ', hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hT := _root_.LinearQuerySynthesis.Prm.Tb_ge n p
  have hrT : r ≤ 2 ^ Tb n p := hr.trans Nat.lt_two_pow_self.le
  have hJ : Prm.J n ≤ 2 ^ Tb n p := lin_le n p (by norm_num) (GateX.J_le n p)
  have hw := width_le n p r hrT
  have hKM : Bin.OW.KM n p r ≤ Bin.OW.width n p r := by unfold Bin.OW.width; omega
  have hK1 : Prm.K₁ n p ≤ 2 ^ Tb n p := lin_le n p (by norm_num) (GateX.K₁_le n p)
  have hUT : GateX.U n p ≤ 2 ^ Tb n p := lin_le n p (k := 16384) (by norm_num) le_rfl
  have hoc := oc_linR n p r (Prm.J n) le_rfl
  have hoc0 : WireR.oc n p r 0 =
      Bin.OW.KM n p r + 4 + 3 * Prm.K₁ n p + Prm.J n * (1 + Prm.L n p * fieldDeg n) + 3 := rfl
  have e2 : 2 ^ Tb n p * 2 ^ Tb n p = 2 ^ (2 * Tb n p) := by rw [← pow_add]; ring_nf
  have hLm : Prm.L n p * fieldDeg n ≤ 2 ^ (2 * Tb n p) :=
    e2 ▸ Nat.mul_le_mul (hL.trans hUT) (hm.trans hUT)
  have h3 : 1 + Prm.L n p * fieldDeg n ≤ 2 ^ (3 * Tb n p) := by
    have : 2 * 2 ^ (2 * Tb n p) ≤ 2 ^ (3 * Tb n p) := by
      rw [show 2 * 2 ^ (2 * Tb n p) = 2 ^ (2 * Tb n p + 1) by rw [pow_add]; ring]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 1 ≤ 2 ^ (2 * Tb n p) := Nat.one_le_two_pow
    omega
  have hnZ : Prm.J n * (1 + Prm.L n p * fieldDeg n) ≤ 2 ^ (4 * Tb n p) := by
    have := Nat.mul_le_mul hJ h3
    rwa [← pow_add, show Tb n p + 3 * Tb n p = 4 * Tb n p by ring] at this
  have a2 : Prm.J n * 2 ^ (102401 * Tb n p) ≤ 2 ^ (102402 * Tb n p) := by
    have := Nat.mul_le_mul_right (2 ^ (102401 * Tb n p)) hJ
    rwa [← pow_add, show Tb n p + 102401 * Tb n p = 102402 * Tb n p by ring] at this
  have c1 : 2 ^ (4 * Tb n p) ≤ 2 ^ (8 * Tb n p) := pw_mono n p (by norm_num)
  have c2 : 2 ^ Tb n p ≤ 2 ^ (8 * Tb n p) := lin_T n p (by norm_num) le_rfl
  have c3 : 8 * 2 ^ (8 * Tb n p) ≤ 2 ^ (102402 * Tb n p) := by
    rw [show 8 * 2 ^ (8 * Tb n p) = 2 ^ (8 * Tb n p + 3) by rw [pow_add]; ring]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have c4 : 2 ^ (102402 * Tb n p) + 2 ^ (102402 * Tb n p) ≤ 2 ^ (102403 * Tb n p) :=
    pw_add2 n p le_rfl le_rfl
  show WireR.oc n p r (Prm.J n) ≤ _
  omega

end Pos

/-! ### More generic facts -/

theorem bz_abs : type_of% @_root_.LinearQuerySynthesis.Refined.DecC.natAbs_bz :=
  @_root_.LinearQuerySynthesis.Refined.DecC.natAbs_bz

theorem rt_abs (n u v h : ℕ) : (GFB.rt n u v h).natAbs ≤ 1 := by
  rcases GFB.rt01 (n := n) u v h with e | e <;> rw [e] <;> norm_num

/-- The positions of a decoder at base `o`, below `o + nLev`. -/
theorem decPos_le (D : DecC.DPar) (o X : ℕ) (h : o + D.nLev ≤ X) :
    D.oR0 o ≤ X ∧ D.oFi o ≤ X ∧ D.pSd o ≤ X ∧ D.oU o ≤ X ∧ D.pOk o ≤ X ∧
      ∀ j, j ≤ D.L + 1 → D.pdR o j ≤ X := by
  have h' : o + (D.nW + D.s + D.oRd (D.L + 1) + 4 + D.nW + D.s) ≤ X := h
  have hF : D.oFi o ≤ X := by show o + D.nW + D.s + D.oRd (D.L + 1) ≤ X; omega
  refine ⟨by show o + D.nW + D.s ≤ X; omega, hF, hF,
    by show o + D.nW + D.s + D.oRd (D.L + 1) + 3 + D.nW + 1 ≤ X; omega,
    by show o + D.nW + D.s + D.oRd (D.L + 1) + 3 + D.nW ≤ X; omega,
    fun j hj => (pdR_le D o hj).trans hF⟩

set_option maxHeartbeats 2000000 in
theorem prmsRg_le (W J Lp K1 KM nI cW q K2 β m sB : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L) (hΛ2 : 2 ≤ Λ)
    (hL : 2000 ≤ L) (hW : W ≤ Λ) (hJ : J ≤ Λ) (hLp : Lp ≤ L) (hK1 : K1 ≤ L) (hKM : KM ≤ Λ) (hnI : nI ≤ Λ)
    (hcW : cW ≤ Λ) (hq : q ≤ L) (hK2 : K2 ≤ L) (hβ : β ≤ L) (hm : m ≤ L) (hsB : sB ≤ Λ) (hK : 200 ≤ K) :
    ∀ x ∈ [W - 1, J, Lp, K1, KM, nI, cW, q + K2 + K1, q, β, Lp * m * sB, sB * (sB + 1) * m,
      sB * (sB + 1) * m * m], x ≤ Λ ^ K := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  repeat' refine And.intro ?_ ?_
  all_goals lbK

end WRowBT

end Refined

end LinearQuerySynthesis
