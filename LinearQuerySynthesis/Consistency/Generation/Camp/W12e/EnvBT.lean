import LinearQuerySynthesis.Consistency.EmissionBound
import LinearQuerySynthesis.Consistency.Generation.Camp.W12e.Side

set_option autoImplicit false

/-!
# `EnvOKA` of the terminal environment `envTA`

* `linT_le`: the 54 numbers of `TermT.prms ++ prmsW` that are not powers are at most `600000 (n + p + r + 1)`;
* `prmTA_le`: every one of the 70 numbers is at most `2^{10⁶ (n + p + r + 1)}` (the 16 powers and quotients
 `c_R(0) = (d₀ + L) 2^{e_Sc}`, `2^{t_D}`, `2^q`, `2^{b_B}`, `2^{prec}`, `4^{s_F}`, … have linear exponents);
* **`envOKA_envTA`**: `W1jB.EnvOKA (fun n p _ => envTA n p (rCh n p)) T` for every `T ≥ 1`, with the explicit
 exponent `c = 129·10⁶` (`TabOK` and the zero tables from `1` are `envTA_tabOK`, `envTA_zero`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12e

open Exec Gen SLC Refined Refined.XC Refined.RT RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k
  Refined.WTA9

/-- The numbers of the terminal environment that are not powers of two. -/
def linT : List ℕ :=
  [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44,
    45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69]

theorem linT_le (n p r : ℕ) : ∀ i ∈ linT,
    (prmsT n p r ++ prmsW n p r).getD i 0 ≤ 600000 * (n + p + r + 1) := by
  have hK₁ := GateX.K₁_le n p
  have hqQ := GateX.qQ_le n p
  have hKh := GateX.Kh_le n p
  have hbB := GateX.bB_le n p
  have heT := GateX.eS_le n p 0
  have hD := GateX.D_le n p
  have hpr := GateX.prec_le n p
  have hL := GateX.L_le n p
  have hd := (Prm.ok n p).hd0'
  have hdd : Prm.d₀ n * Prm.d₀ n ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
  have hW := WireTA.WTA_le n p r
  simp only [linT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructorm* _ ∧ _
  all_goals
    simp only [prmsT, prmsW, TermT.prms, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, WireTA.T, WireT.tP, TmC.TPar.tD, TmC.TPar.nPre, TmC.TPar.oC, TmC.TPar.oD,
      TmC.TPar.oP, TmC.TPar.oF, TmC.TPar.oE, TmC.TPar.oS1, TmC.TPar.oL, TmC.TPar.oE2, TmC.TPar.oS2,
      TmC.TPar.oA1, TmC.TPar.oA2, TmC.TPar.oR, TmC.TPar.oG1, TmC.TPar.oG2, TmC.TPar.oT, TmC.TPar.pIdx,
      GtC.pH, GtC.pR, GtC.nG, GtC.n1, GtC.nC, GtC.Ks, GtC.sF, AngC.nA, AngC.nS,
      TmA.oC1, TmA.oC2, TmA.oPW, CfA.nB, CfA.nF, WireT.pr, WireT.oTm, WireT.nT, WireT.KMt, WireT.mB,
      WireT.dT, WireT.eSc, WireT.aT, WireT.eT, WireT.KRq, Bin.OW.KM, Bin.OW.KWW, CoefW.KW, CoefW.KR,
      CoefR.KC, CoefR.KF, CoefR.SW, TmW.KR]
    omega

/-- `x ≤ 2^e`, `e ≤ m` give `x ≤ 2^m`. -/
theorem le_pow_of {x e m : ℕ} (hx : x ≤ 2 ^ e) (he : e ≤ m) : x ≤ 2 ^ m  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.EmissionBound.mono2, *]

theorem add_le_pow {a b e f : ℕ} (ha : a ≤ 2 ^ e) (hb : b ≤ 2 ^ f) : a + b ≤ 2 ^ (e + f + 1)  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.EmissionBound.add_le2, *]

/-- **Every number of the terminal environment** is at most `2^{10⁶ (n + p + r + 1)}`. -/
theorem prmTA_le (n p r : ℕ) (i : ℕ) :
    (prmsT n p r ++ prmsW n p r).getD i 0 ≤ 2 ^ (1000000 * (n + p + r + 1)) := by
  set R := n + p + r + 1 with hR
  have hK₁ := GateX.K₁_le n p
  have hqQ := GateX.qQ_le n p
  have hbB := GateX.bB_le n p
  have hpr := GateX.prec_le n p
  have hL := GateX.L_le n p
  have hd := (Prm.ok n p).hd0'
  by_cases hl : i ∈ linT
  · have h := linT_le n p r i hl
    exact le_pow_of (h.trans Nat.lt_two_pow_self.le) (by omega)
  by_cases h70 : i < 70
  · have hi : i = 3 ∨ i = 4 ∨ (16 ≤ i ∧ i ≤ 29) := by
      simp only [linT, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
    have heSc : 2 ^ WireT.eSc n p ≤ 2 ^ WireT.eSc n p := le_rfl
    have hcR : (Prm.d₀ n + Prm.L n p) * 2 ^ WireT.eSc n p ≤ 2 ^ (Prm.d₀ n + Prm.L n p + WireT.eSc n p) :=
      (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans (by rw [← pow_add])
    have hq1 : 2 ^ Prm.qQ n p + 1 ≤ 2 ^ (Prm.qQ n p + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := Prm.qQ n p); omega
    have htD : 2 ^ (2 * (WireT.eSc n p + Prm.K₁ n p) + 2) ≤ 2 ^ (2 * (WireT.eSc n p + Prm.K₁ n p) + 2) := le_rfl
    rcases hi with rfl | rfl | ⟨h1, h2⟩
    · simp only [prmsT, prmsW, TermT.prms, List.cons_append, List.getD_cons_succ, List.getD_cons_zero,
        WireTA.T, WireT.tP, WireT.dT]
      exact le_pow_of hcR (by simp only [WireT.eSc]; omega)
    · simp only [prmsT, prmsW, TermT.prms, List.cons_append, List.getD_cons_succ, List.getD_cons_zero,
        WireTA.T, WireT.tP]
      exact le_pow_of heSc (by simp only [WireT.eSc]; omega)
    · interval_cases i <;>
      simp only [prmsT, prmsW, TermT.prms, List.cons_append, List.getD_cons_succ, List.getD_cons_zero,
        WireTA.T, WireT.tP, TmC.TPar.tD, WireT.aT, WireT.dT, WireT.eT, GtC.sF, GtC.pF]
      · exact le_pow_of ((Nat.div_le_self _ _).trans
          ((Nat.sub_le _ _).trans (add_le_pow htD hcR))) (by simp only [WireT.eSc]; omega)
      · exact le_pow_of ((Nat.div_le_self _ _).trans
          ((Nat.sub_le _ _).trans (add_le_pow htD heSc))) (by simp only [WireT.eSc]; omega)
      · exact le_pow_of le_rfl (by simp only [WireT.eSc]; omega)
      · exact le_pow_of le_rfl (by omega)
      · exact le_pow_of le_rfl (by omega)
      · exact le_pow_of le_rfl (by omega)
      · exact le_pow_of hq1 (by omega)
      · exact le_pow_of le_rfl (by omega)
      · exact le_pow_of le_rfl (by omega)
      · exact le_pow_of le_rfl (by omega)
      · exact le_pow_of (by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]) (by omega)
      · exact le_pow_of le_rfl (by omega)
      · exact le_pow_of le_rfl (by omega)
      · exact le_pow_of le_rfl (by omega)
  · rw [List.getD_eq_default _ _ (by simp only [List.length_append, prmsT_length]; simp [prmsW]; omega)]
    exact Nat.zero_le _

/-- **`EnvOKA` of the terminal environment** at every table count `T ≥ 1`. -/
theorem envOKA_envTA {T : ℕ} (hT : 1 ≤ T) :
    W1jB.EnvOKA (fun n p _ => envTA n p (RS.rCh n p)) T := by
  refine ⟨129000000, fun n p _ _ => ⟨⟨⟨fun i => ?_, fun t i => ?_⟩, fun i => ?_, fun t i => ?_⟩,
    envTA_tabOK n p _, fun t ht i => envTA_zero n p _ t (by omega) i⟩⟩
  · have h := prmTA_le n p (RS.rCh n p) i
    have hr := rCh_lin n p
    exact le_pow_of h (by omega)
  · exact Nat.zero_le _
  · simp [envTA]
  · show ((if t = 0 ∧ i ≤ bdP n p (RS.rCh n p) then (2 : ℤ) ^ i else 0)).natAbs ≤ _
    split_ifs with h
    · have hK₁ := GateX.K₁_le n p
      have hqQ := GateX.qQ_le n p
      have hr := rCh_lin n p
      rw [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl]
      have : bdP n p (RS.rCh n p) ≤ 129000000 * (n + p + 1) := by
        simp only [bdP, WireT.eSc]; omega
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · simp

end W12e

end D12

end IBC

end LinearQuerySynthesis

