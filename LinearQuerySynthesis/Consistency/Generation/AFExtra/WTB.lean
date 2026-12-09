import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.WT
import LinearQuerySynthesis.Consistency.Generation.AFExtra.ColBB
import LinearQuerySynthesis.Refined.WireMainT

set_option autoImplicit false

/-!
* `termPrmsW_le`: the 61 numbers `TermT.prms` of a terminal block are at most `Λ^K` (`K ≥ 200`,
  `Λ = 2^L`), with the word length bounded as a VALUE (`T.W ≤ Λ`; the package's `termEnvB` asks
  `T.W ≤ L`, false here: `WireT.WT` is quadratic in `n + p`);
* `prmsWg_le`: the 9 numbers of the rest of the stage;
* **`envWTb_B`**: `EnvB (envWTb n p r) ((2^{128 T})^{200})` for `r ≤ T`;
* **`envOK_envWTb`**: `EnvOK (fun n p _ => envWTb n p (rCh n p)) 6`, constant `51200000`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WTermT

open Gen Gen.PrmC Exec SLC Prm

set_option maxHeartbeats 2000000 in
theorem termPrmsW_le (T : TmC.TPar) (pr p1 p2 o jz dd2 mb : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L)
    (hΛ2 : 2 ≤ Λ) (hL : 2000 ≤ L) (hW : T.W ≤ Λ) (hA : T.A ≤ L) (hd : T.d ≤ Λ) (hcR : T.cR0 ≤ Λ)
    (hcT : T.cTW ≤ Λ) (heSc : T.eSc ≤ L) (hq : T.qQ ≤ L) (heLb : T.eLb ≤ L) (hE : T.E ≤ L)
    (hpr : T.prec ≤ L) (hbB : T.bB ≤ L) (hK1 : T.K₁ ≤ L) (hK2 : T.K₂ ≤ L) (hKh : T.Kh ≤ L)
    (hbF : T.bF ≤ L) (hpr' : pr ≤ Λ) (hp1 : p1 ≤ Λ) (hp2 : p2 ≤ Λ) (ho : o ≤ Λ) (hjz : jz ≤ Λ)
    (hdd : dd2 ≤ Λ) (hmb : mb ≤ Λ) (hK : 200 ≤ K) :
    ∀ x ∈ TermT.prms T pr p1 p2 o jz dd2 mb, x ≤ Λ ^ K := by
  simp only [TermT.prms, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  repeat' refine And.intro ?_ ?_
  all_goals lbK

set_option maxHeartbeats 2000000 in
theorem prmsWg_le (T : TmC.TPar) (W KM nT dL r q β KR : ℕ) {Λ L K : ℕ} (hΛ : Λ = 2 ^ L)
    (hΛ2 : 2 ≤ Λ) (hL : 2000 ≤ L) (hW : W ≤ Λ) (hKM : KM ≤ Λ) (hnT : nT ≤ Λ) (hdL : dL ≤ Λ)
    (hr : r ≤ L) (hq : q ≤ L) (hβ : β ≤ L) (hKR : KR ≤ L) (hd : T.d ≤ Λ) (hbB : T.bB ≤ L)
    (hqQ : T.qQ ≤ L) (hbF : T.bF ≤ L) (hK : 200 ≤ K) :
    ∀ x ∈ [W - 1, KM, nT, dL, r, CfB.bP r β, T.nTerm, KR, CfB.nB q β], x ≤ Λ ^ K := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  repeat' refine And.intro ?_ ?_
  all_goals lbK

section Bnd

variable (n p r : ℕ)

/-- **The cut terminal environment is bounded** by `(2^{128 T})^{200}`, for `r ≤ T`. -/
theorem envWTb_B (hr : r ≤ Tb n p) : EnvB (envWTb n p r) ((2 ^ (128 * Tb n p)) ^ 200) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hT := WCT.Tb_ge n p
  have hU := WCT.U_le16 n p
  have hrT : r ≤ 2 ^ Tb n p := hr.trans Nat.lt_two_pow_self.le
  set Λ := 2 ^ (128 * Tb n p) with hΛ
  have hΛ2 : 2 ≤ Λ := Nat.le_self_pow (by omega) 2
  have hΛM : Λ ≤ Λ ^ 200 := Nat.le_self_pow (by norm_num) Λ
  have hTΛ : 2 ^ Tb n p ≤ Λ := WCT.lin_T n p (by norm_num) le_rfl
  have hUT : GateX.U n p ≤ 2 ^ Tb n p := IBC.W12fE.lin_le n p (k := 16384) (by norm_num) le_rfl
  have hd0 : Prm.d₀ n ≤ 256 := (Prm.ok n 0).hd0'.le
  have hK2w : WireC.K2w n p r ≤ 4 * WireM.V n p r := WireC.K2w_le n p r
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hVT : WireM.V n p r ≤ 2 ^ Tb n p := by
    rw [hV]; exact IBC.W12fE.lin_le n p (k := 16384 + 2000) (by norm_num) (by unfold GateX.U Tb at *; omega)
  -- the word length
  have hWT : WireT.WT n p r ≤ Λ := by
    have h1 := WireM.WTW_le n p r
    have h2 : WireM.V n p r * WireM.V n p r ≤ 2 ^ Tb n p * 2 ^ Tb n p := Nat.mul_le_mul hVT hVT
    have h3 : 256 * (2 ^ Tb n p * 2 ^ Tb n p) = 2 ^ (2 * Tb n p + 8) := by
      rw [← pow_add, show 2 * Tb n p + 8 = Tb n p + Tb n p + 8 by ring, pow_add]; ring
    have h4 : 2 ^ (2 * Tb n p + 8) ≤ Λ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- the positions
  have hw := IBC.W12fE.width_le n p r hrT
  have hKM : Bin.OW.KM n p r ≤ Bin.OW.width n p r := by unfold Bin.OW.width; omega
  have hw9 : 4 * 2 ^ (8 * Tb n p) ≤ Λ := by
    rw [show 4 * 2 ^ (8 * Tb n p) = 2 ^ (8 * Tb n p + 2) by rw [pow_add]; ring]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTT8 : 16 + 2 ^ Tb n p ≤ 2 ^ (8 * Tb n p) := by
    have h1 := WCT.pw_add2 n p (a := 1) (x := 2 ^ Tb n p) (y := 16) (by rw [one_mul])
      (by rw [one_mul]; exact (show 16 ≤ 2 ^ 4 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : 2 ^ ((1 + 1) * Tb n p) ≤ 2 ^ (8 * Tb n p) := WCT.pw_mono n p (by norm_num)
    omega
  have hdd : 2 * (Prm.d₀ n * Prm.d₀ n) ≤ 2 ^ (8 * Tb n p) := by
    have : Prm.d₀ n * Prm.d₀ n ≤ 256 * 256 := Nat.mul_le_mul hd0 hd0
    have : 2 ^ 17 ≤ 2 ^ (8 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hK1T : Prm.K₁ n p ≤ 2 ^ Tb n p := hK₁.trans hUT
  have hnT : WireT.nT n p r + 4 ≤ Λ := by
    show Bin.OW.KM n p r + 5 + Prm.K₁ n p + 2 * (Prm.d₀ n * Prm.d₀ n) + 4 ≤ Λ
    omega
  have h256 : 256 ≤ 2 ^ Tb n p :=
    (show 256 ≤ 2 ^ 8 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2T : 2 * 2 ^ Tb n p ≤ Λ := by
    have : 2 ^ Tb n p ≤ 2 ^ (8 * Tb n p) := WCT.lin_T n p (by norm_num) le_rfl
    omega
  -- the exponents
  have heSc : WireT.eSc n p ≤ 32 * Tb n p := by show Prm.qQ n p + Prm.K₁ n p ≤ _; omega
  have hcR : (Prm.d₀ n + Prm.L n p) * 2 ^ WireT.eSc n p ≤ Λ := by
    have h1 : Prm.d₀ n + Prm.L n p ≤ 2 ^ (Tb n p + 1) := by rw [pow_succ]; omega
    have h2 : 2 ^ WireT.eSc n p ≤ 2 ^ (32 * Tb n p) := Nat.pow_le_pow_right (by norm_num) heSc
    have h3 := Nat.mul_le_mul h1 h2
    rw [← pow_add] at h3
    exact h3.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hcT : 2 ^ WireT.eSc n p ≤ Λ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hprms : ∀ x ∈ prmsT n p r, x ≤ Λ ^ 200 :=
    termPrmsW_le (WireT.T n p r) _ _ _ _ _ _ _ (L := 128 * Tb n p) rfl hΛ2 (by omega) hWT
      (by show WireT.eSc n p + Prm.K₁ n p ≤ _; omega) (by show Prm.d₀ n ≤ _; omega) hcR hcT
      (by show WireT.eSc n p ≤ _; omega) (by show Prm.qQ n p ≤ _; omega)
      (by show Prm.qQ n p ≤ _; omega) (by show Bin.PrmB.eS n p 0 ≤ _; have := heS 0; omega)
      (by show Prm.prec n p ≤ _; omega) (by show Prm.bB n p ≤ _; omega)
      (by show Prm.K₁ n p ≤ _; omega) (by show WireC.K2w n p r ≤ _; omega)
      (by show Prm.Kh n p ≤ _; omega) (by show 1 ≤ _; omega)
      (by show WireT.nT n p r + 3 ≤ _; omega) (by show Bin.OW.KM n p r + 1 ≤ _; omega)
      (by show Bin.OW.KM n p r + 2 ≤ _; omega) (by show WireT.nT n p r + 4 ≤ _; omega) (by omega)
      (by show 2 * (Prm.d₀ n * Prm.d₀ n) ≤ _; omega)
      (by show Bin.OW.KM n p r + 5 + Prm.K₁ n p ≤ _; omega) le_rfl
  have hW : ∀ x ∈ prmsW n p r, x ≤ Λ ^ 200 :=
    prmsWg_le (WireT.T n p r) (WireT.WT n p r) (Bin.OW.KM n p r) (WireT.nT n p r)
      (WireT.dT n + Prm.L n p - 1) r (Prm.qQ n p) (Prm.bB n p) (WireT.KRq n p) (L := 128 * Tb n p) rfl
      hΛ2 (by omega) hWT (by omega) (by omega)
      ((Nat.sub_le _ _).trans (by show Prm.d₀ n + Prm.L n p ≤ Λ; omega)) (by omega) (by omega)
      (by omega) (by unfold WireT.KRq TmW.KR; omega) (by show Prm.d₀ n ≤ _; omega)
      (by show Prm.bB n p ≤ _; omega) (by show Prm.qQ n p ≤ _; omega) (by show 1 ≤ _; omega) le_rfl
  -- the roots and the tables
  have hbP : CfB.bP r (Prm.bB n p) = r + 2 * Prm.bB n p + 10 := rfl
  have hroot := WCT.floor_root_le (CfB.bP r (Prm.bB n p)) (Prm.bB n p) (by omega)
  have hpw2 : 2 ^ (CfB.bP r (Prm.bB n p) + 2) ≤ Λ ^ 200 :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hΛM
  have hpr7 : 7 ≤ Prm.prec n p := by unfold Prm.prec; omega
  have hpwpr : 2 ^ (Prm.prec n p + 1) ≤ Λ ^ 200 :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hΛM
  have hF7 : 7 ≤ GtC.pF 1 := by simp only [GtC.pF]; omega
  have hpwF : 2 ^ (GtC.pF 1 + 1) ≤ Λ ^ 200 :=
    (Nat.pow_le_pow_right (by norm_num) (by simp only [GtC.pF]; omega)).trans hΛM
  have hpw0 : 2 ^ (max (GtC.Ks (Prm.qQ n p) 1) (AngC.nS (Prm.bB n p))) ≤ Λ ^ 200 :=
    (Nat.pow_le_pow_right (by norm_num) (max_le (by simp only [GtC.Ks, GtC.sF]; omega)
      (by simp only [AngC.nS]; omega))).trans hΛM
  have hpwT : 2 ^ (bdT n p r + 1) ≤ Λ ^ 200 :=
    (Nat.pow_le_pow_right (by norm_num) (by show WireT.eSc n p + 2 * r + CfB.bP r (Prm.bB n p) + 1 ≤ _; omega)).trans hΛM
  refine ⟨⟨fun i => ?_, fun _ _ => by simp [envWTb]⟩, fun i => ?_, fun t i => ?_⟩
  · show (prmsT n p r ++ prmsW n p r).getD i 0 ≤ _
    refine Gen.PrmC.getD_le_of (fun y hy => ?_) i
    rcases List.mem_append.1 hy with h | h
    · exact hprms y h
    · exact hW y h
  · show ([WireT.wrR n p r, WireT.wiR n p r].getD i 0).natAbs ≤ _
    refine getDZ_le (fun y hy => ?_) i
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl
    · exact hroot.1.trans hpw2
    · exact hroot.2.trans hpw2
  · show (if t < 6 then (envWT n p r).tz t i else 0).natAbs ≤ _
    split_ifs with ht
    · show (AsmT.termTabs (WireT.T n p r) (fun i => (AsmT.powL (bdT n p r + 1)).getD i 0) t i).natAbs ≤ _
      rcases t with _ | _ | _ | _ | _ | t
      · exact getDZ_le (powL_natAbs hpw0) i
      · exact getDZ_le (rreL_natAbs hpr7 hpwpr) i
      · exact getDZ_le (rimL_natAbs hpr7 hpwpr) i
      · exact getDZ_le (rreL_natAbs hF7 hpwF) i
      · exact getDZ_le (rimL_natAbs hF7 hpwF) i
      · exact getDZ_le (powL_natAbs hpwT) i
    · simp

end Bnd

end WTermT

end Refined

namespace IBC

namespace W1j

open Gen Gen.PrmC Exec Refined Prm

/-- **`EnvOK` of the cut terminal environment** (`T = 6`, constant `51200000`). -/
theorem envOK_envWTb : EnvOK (fun n p _ => WTermT.envWTb n p (RS.rCh n p)) 6 := by
  refine ⟨51200000, fun n p _ => ⟨?_, WTermT.envWTb_tabOK _ _ _, WTermT.envWTb_zero _ _ _⟩⟩
  have h := WTermT.envWTb_B n p (RS.rCh n p) (rCh_leT n p)
  rwa [← pow_mul, show 128 * Tb n p * 200 = 51200000 * (n + p + 1) by unfold Tb; ring] at h

end W1j

end IBC

end LinearQuerySynthesis

