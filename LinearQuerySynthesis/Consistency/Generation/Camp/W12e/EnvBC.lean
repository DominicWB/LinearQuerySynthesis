import LinearQuerySynthesis.Consistency.Generation.Camp.W12e.EnvBT
import LinearQuerySynthesis.Refined.GenCostV

set_option autoImplicit false

/-!
# Environment bounds `EnvOKA` for the column environment `WCA9.envCA`

Proves the `EnvB` / `EnvOKA` bounds for `WCA9.envCA`:

* `prmCB_all_le`, `prmXA_all_le`: every entry of `ColT.prms` outside the ten power indices
  `19, 43, 44, 66–72` (`polyCB`) and every entry of `prmXA` is at most `10¹² N² R²` (`R = n + p + r + 1`);
* `prmCB_pow_le`, `prmG_all_le`: the ten power entries of `ColT.prms` and every parameter of `prmG`
  are at most `2^{10⁶ R}`;
* `tnCA_le`, `tzCA_le`: every natural and integer table entry of `envCA` (including powers of two and
  `ColT.zprms`, with root numerators bounded via `rootRe_le`) has magnitude at most `2^{10⁶ R}`;
* **`envOKA_envCA`**: `W1jB.EnvOKA (fun n p _ => envCA n p (rCh n p)) T` for every `T ≥ 4 · 73`,
  with exponent `129·10⁶` (combined with `envCA_tabOK` and `envCA_zero`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12e

open Exec Gen SLC Refined Refined.XC Refined.RT RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k
  Refined.WCA9

section Col

variable (n p r : ℕ)

/-- `10¹² N² R² ≤ 2^{10⁶ R}`. -/
theorem poly_le_pow :
    1000000000000 * (2 ^ n * 2 ^ n * (n + p + r + 1) * (n + p + r + 1)) ≤ 2 ^ (1000000 * (n + p + r + 1)) := by
  have h1 : n + p + r + 1 < 2 ^ (n + p + r + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ n ≤ 2 ^ (n + p + r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 1000000000000 * (2 ^ n * 2 ^ n * (n + p + r + 1) * (n + p + r + 1)) ≤
        2 ^ 40 * (2 ^ (n + p + r + 1) * 2 ^ (n + p + r + 1) * 2 ^ (n + p + r + 1) * 2 ^ (n + p + r + 1)) :=
        Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h1.le) h1.le)
    _ = 2 ^ (40 + 4 * (n + p + r + 1)) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (1000000 * (n + p + r + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The numbers of `ColT.prms` that are not powers of two. -/
def polyCB : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
    31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
    60, 61, 62, 63, 64, 65]

theorem prmCB_all_le {i : ℕ} (hi : i < Prm.J n) : ∀ j ∈ polyCB,
    (WCA9.prmCB n p r i).getD j 0 ≤ 1000000000000 * (2 ^ n * 2 ^ n * (n + p + r + 1) * (n + p + r + 1)) := by
  have h := levB n p r hi
  obtain ⟨hL, hD, hlam, hJ, hfd, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    GateX.env n p
  have heSi := heS (i + 1)
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  have heK : AddrC.eK n p ≤ 16384 * (n + p + r + 1) := by simp only [AddrC.eK]; omega
  have hWW := WireCA.WWA_le n p r
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hoc := oc_le' n p r (i := i) hi.le
  have hiB := iB_le' n p r (i := i) hi.le
  have hnC := nC_le n p r
  obtain ⟨m1, m2, m3⟩ := mono_NR n p r
  have := h.ss; have := h.sk; have := h.sZ; have := h.Ls; have := h.Lk; have := h.L1k; have := h.NR
  have := h.RN; have := h.NN; have := h.NRN; have := h.ks; have := h.dd
  simp only [polyCB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructorm* _ ∧ _
  all_goals
    simp only [WCA9.prmCB, ColT.prms, List.getD_cons_succ, List.getD_cons_zero, WireC.cP, ClC.CPar.nPre,
      ClC.CPar.oS, ClC.CPar.oE2, ClC.CPar.oE, ClC.CPar.oF, ClC.CPar.oP, ClC.CPar.oM, ClC.CPar.oG,
      ClC.CPar.oU, ClC.CPar.oX, ClC.CPar.oZ, ClC.CPar.oCs, ClC.CPar.oDs, ClC.CPar.nA, ClC.CPar.d, ClC.CPar.D,
      ClC.CPar.nZ, ClC.CPar.eM, ClC.CPar.oA1, ClC.CPar.oA2, ClC.CPar.oR, ClC.CPar.oG1, ClC.CPar.oG2,
      ClC.CPar.pIdx, GtC.pH, GtC.pR, GtC.nG, GtC.n1, GtC.nC, GtC.Ks, GtC.sF, AngC.nA, AngC.nS,
      WireC.pq, WireCA.pρ, WireC.pW, WireC.pB, WireCA.oCo, WireC.nWL, AddrC.nWL,
      WireC.K2w, WireC.eScW, WireC.KMc, Bin.OW.KM, Bin.OW.KWW, CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF,
      CoefR.SW, TmW.KR]
    omega

theorem prmXA_all_le {i : ℕ} (hi : i < Prm.J n) (j : ℕ) :
    (WCA9.prmXA n p r i).getD j 0 ≤ 1000000000000 * (2 ^ n * 2 ^ n * (n + p + r + 1) * (n + p + r + 1)) := by
  have hb : BC n p r ≤ 1000000000000 * (2 ^ n * 2 ^ n * (n + p + r + 1) * (n + p + r + 1)) := by
    unfold BC; omega
  by_cases hm : j ∈ readXA
  · exact (prmXA_le n p r hi j hm).trans hb
  by_cases h25 : j < 25
  · have hj : j = 1 ∨ j = 21 := by
      simp only [readXA, List.mem_cons, List.not_mem_nil, or_false] at hm; omega
    have h := levB n p r hi
    have hL := (GateX.env n p).1
    have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
    have hJ := J_R n p r
    obtain ⟨m1, m2, m3⟩ := mono_NR n p r
    have := h.RN; have := h.NN; have := h.NRN; have := h.ks; have := h.N1; have := h.NR
    rcases hj with rfl | rfl <;>
    · simp only [WCA9.prmXA, List.getD_cons_succ, List.getD_cons_zero, AddrC.dL]
      omega
  · rw [List.getD_eq_default _ _ (by rw [prmXA_length]; omega)]
    exact Nat.zero_le _

theorem prmCB_pow_le (i j : ℕ) (hj : j ∉ polyCB) :
    (WCA9.prmCB n p r i).getD j 0 ≤ 2 ^ (1000000 * (n + p + r + 1)) := by
  have hqQ := GateX.qQ_le n p
  have hbB := GateX.bB_le n p
  have hpr := GateX.prec_le n p
  by_cases h73 : j < 73
  · have hj : j = 19 ∨ j = 43 ∨ j = 44 ∨ (66 ≤ j ∧ j ≤ 72) := by
      simp only [polyCB, List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    have hq1 : 2 ^ Prm.qQ n p + 1 ≤ 2 ^ (Prm.qQ n p + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := Prm.qQ n p); omega
    rcases hj with rfl | rfl | rfl | ⟨h1, h2⟩
    · simp only [WCA9.prmCB, ColT.prms, List.getD_cons_succ, List.getD_cons_zero, WireC.cP, ClC.CPar.Q]
      exact le_pow_of le_rfl (by omega)
    · simp only [WCA9.prmCB, ColT.prms, List.getD_cons_succ, List.getD_cons_zero, WireC.cP, ClC.CPar.Q]
      exact le_pow_of hq1 (by omega)
    · simp only [WCA9.prmCB, ColT.prms, List.getD_cons_succ, List.getD_cons_zero, WireC.cP]
      exact le_pow_of le_rfl (by omega)
    · interval_cases j <;>
      simp only [WCA9.prmCB, ColT.prms, List.getD_cons_succ, List.getD_cons_zero, WireC.cP, GtC.sF, GtC.pF]
      · exact le_pow_of le_rfl (by omega)
      · exact le_pow_of le_rfl (by omega)
      · exact le_pow_of le_rfl (by omega)
      · exact le_pow_of (by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]) (by omega)
      · exact le_pow_of le_rfl (by omega)
      · exact le_pow_of le_rfl (by omega)
      · exact le_pow_of le_rfl (by omega)
  · rw [List.getD_eq_default _ _ (by rw [prmCB_length]; omega)]
    exact Nat.zero_le _

/-- Every natural table entry of `envCA` is at most `2^{10⁶ R}`. -/
theorem tnCA_le (t x : ℕ) : tnCA n p r t x ≤ 2 ^ (1000000 * (n + p + r + 1)) := by
  have hP := poly_le_pow n p r
  unfold tnCA
  split_ifs with h1 h2 h3
  · exact Nat.zero_le _
  · by_cases hm : t / 4 ∈ polyCB
    · exact (prmCB_all_le n p r h2 _ hm).trans hP
    · exact prmCB_pow_le n p r _ _ hm
  · exact (prmXA_all_le n p r h2 _).trans hP
  · exact Nat.zero_le _

/-- Every parameter of `envCA` is at most `2^{10⁶ R}`. -/
theorem prmG_all_le (j : ℕ) : (WCA9.prmG n p r).getD j 0 ≤ 2 ^ (1000000 * (n + p + r + 1)) := by
  have hP := poly_le_pow n p r
  obtain ⟨hL, hD, hlam, hJ, hfd, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    GateX.env n p
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  have hnC := nC_le n p r
  obtain ⟨m1, m2, m3⟩ := mono_NR n p r
  refine le_trans ?_ hP
  by_cases h8 : j < 8
  · interval_cases j <;>
    · simp only [WCA9.prmG, List.getD_cons_succ, List.getD_cons_zero, WireC.pN, WireC.KMc, Bin.OW.KM,
        Bin.OW.KWW, CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, WireC.eScW, WireC.K2w, TmW.KR]
      omega
  · rw [List.getD_eq_default _ _ (by simp [WCA9.prmG]; omega)]
    exact Nat.zero_le _

theorem natAbs_sub_one_le (a : ℕ) : ((a : ℤ) - 1).natAbs ≤ a + 1 := by omega

theorem natAbs_two_mul_sub_one_le (a : ℕ) : (2 * (a : ℤ) - 1).natAbs ≤ 2 * a + 1 := by omega

/-- Every integer table entry of `envCA` is at most `2^{10⁶ R}` in absolute value. -/
theorem tzCA_le (t x : ℕ) : (tzCA n p r t x).natAbs ≤ 2 ^ (1000000 * (n + p + r + 1)) := by
  obtain ⟨hL, hD, hlam, hJ, hfd, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    GateX.env n p
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  have hP := poly_le_pow n p r
  obtain ⟨m1, m2, m3⟩ := mono_NR n p r
  have h2 : ((2 : ℤ)).natAbs = 2 := rfl
  have hR1 : 1 ≤ 1000000 * (n + p + r + 1) := by omega
  have hpz' : 2 ^ (1000000 * (n + p + r + 1) - 1) + 2 ^ (1000000 * (n + p + r + 1) - 1) =
      2 ^ (1000000 * (n + p + r + 1)) := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hR1]
  unfold tzCA
  split_ifs with h1 h3 h4
  · unfold tabCA
    split_ifs with h5
    · rw [Int.natAbs_pow, h2]
      exact Nat.pow_le_pow_right (by norm_num) (by
        simp only [WCA9.BWA, WireC.eScW, WireC.K2w, TmW.KR, CoefR.KF, CoefR.SW] at h5; omega)
    · simp
  · have hl := levB n p r h3
    have hbZ8 : 8 ≤ PrmB.bZ n p := by unfold PrmB.bZ; omega
    have hre : (ClC.CPar.wre (WireC.cP n p r (WireCA.WWA n p r) x)).natAbs ≤ 2 ^ (PrmB.bZ n p + 1) :=
      Gen.PrmC.rootRe_le (b := PrmB.bZ n p) (K := AddrC.eK n p) hbZ8
    have him : (ClC.CPar.wim (WireC.cP n p r (WireCA.WWA n p r) x)).natAbs ≤ 2 ^ (PrmB.bZ n p + 1) :=
      Gen.PrmC.rootIm_le (b := PrmB.bZ n p) (K := AddrC.eK n p) hbZ8
    have hpz : 2 ^ (PrmB.bZ n p + 1) ≤ 2 ^ (1000000 * (n + p + r + 1) - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hz : 2 ^ PrmB.bZ n p ≤ 2 ^ (PrmB.bZ n p + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsub := Int.natAbs_sub_le (ClC.CPar.wre (WireC.cP n p r (WireCA.WWA n p r) x)) ((2 : ℤ) ^ PrmB.bZ n p)
    have hone : ((2 : ℤ) ^ PrmB.bZ n p).natAbs = 2 ^ PrmB.bZ n p := by rw [Int.natAbs_pow, h2]
    have := hl.ks; have := hl.NR; have := hl.NRN; have := hl.L1k
    set C := WireC.cP n p r (WireCA.WWA n p r) x with hC
    have hM : n + p + r + 1 ≤ 2 ^ n * 2 ^ n * (n + p + r + 1) * (n + p + r + 1) := m2
    have fe : C.eSc ≤ 1000000 * (n + p + r + 1) := by
      simp only [hC, WireC.cP, WireC.eScW, WireC.K2w, TmW.KR, CoefR.KF, CoefR.SW]; omega
    have fq : C.qQ ≤ 1000000 * (n + p + r + 1) := by simp only [hC, WireC.cP]; omega
    have fk : C.k = AddrC.kL n x := rfl
    have fd : C.d = AddrC.kL n x + AddrC.sL n x := rfl
    have fD : C.D = (Prm.L n p + 1) * AddrC.kL n x := rfl
    have fz : C.bZ = PrmB.bZ n p := rfl
    have fr : 2 * C.bR ≤ 1000000 * (n + p + r + 1) := by simp only [hC, WireC.cP]; omega
    have fqe : C.qQ - C.eM ≤ 1000000 * (n + p + r + 1) := by omega
    have hpw (e : ℕ) (he : e ≤ 1000000 * (n + p + r + 1)) : ((2 : ℤ) ^ e).natAbs ≤ 2 ^ (1000000 * (n + p + r + 1)) := by
      rw [Int.natAbs_pow, h2]; exact Nat.pow_le_pow_right (by norm_num) he
    have hsub := Int.natAbs_sub_le (ClC.CPar.wre C) ((2 : ℤ) ^ C.bZ)
    have hone : ((2 : ℤ) ^ C.bZ).natAbs = 2 ^ PrmB.bZ n p := by rw [Int.natAbs_pow, h2, fz]
    obtain ⟨j, hj⟩ : ∃ j, t / 4 = j := ⟨_, rfl⟩
    rw [hj]
    by_cases h10 : j < 10
    · interval_cases j <;> simp only [ColT.zprms, List.getD_cons_succ, List.getD_cons_zero, ClC.CPar.one]
      · exact hpw _ fe
      · exact hpw _ fq
      · have := natAbs_sub_one_le C.k
        rw [fk] at this ⊢
        omega
      · have := natAbs_sub_one_le C.d
        rw [fd] at this ⊢
        omega
      · have := natAbs_two_mul_sub_one_le C.D
        rw [fD] at this ⊢
        omega
      · exact hpw _ (by rw [fz]; omega)
      · omega
      · omega
      · exact hpw _ fr
      · exact hpw _ fqe
    · rw [List.getD_eq_default _ _ (by simp [ColT.zprms]; omega)]
      simp
  · simp
  · simp

end Col

/-- **`EnvOKA` of the column environment** at every table count `T ≥ 4 · 73`. -/
theorem envOKA_envCA {T : ℕ} (hT : 4 * 73 ≤ T) :
    W1jB.EnvOKA (fun n p _ => envCA n p (RS.rCh n p)) T := by
  refine ⟨129000000, fun n p _ _ => ⟨⟨⟨fun i => ?_, fun t i => ?_⟩, fun i => ?_, fun t i => ?_⟩,
    envCA_tabOK n p _, fun t ht i => envCA_zero n p _ t (by omega) i⟩⟩
  · exact le_pow_of (prmG_all_le n p (RS.rCh n p) i) (by have := rCh_lin n p; omega)
  · exact le_pow_of (tnCA_le n p (RS.rCh n p) t i) (by have := rCh_lin n p; omega)
  · simp [envCA]
  · exact le_pow_of (tzCA_le n p (RS.rCh n p) t i) (by have := rCh_lin n p; omega)

end W12e

end D12

end IBC

end LinearQuerySynthesis

