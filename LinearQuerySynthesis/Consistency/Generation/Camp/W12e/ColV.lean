import LinearQuerySynthesis.Consistency.Generation.Camp.W12e.TermV
import LinearQuerySynthesis.Consistency.Generation.CampW9a.ColSize

set_option autoImplicit false

/-!
# The column slot at index width `vA2`

* **Reads outside the constants** (`progCAX_ok`, decided on the template): outside its integer constants the
 template reads only the parameters `0, 1, 4, 5, 6, 7` of `prmG` (`K₁`, `K_M + 5`, `K_M + 3`, `p_N`, `K_M`,
 `J`), the natural tables `4 j + 1` for `j ∈ readCB` (41 of the 73 numbers `ColT.prms` of each level) and
 `4 j + 3` for `j ∈ readXA` (23 of the 25 numbers `prmXA`). Their values are at most
 `3·10¹¹ · N² R²` (`N = 2^n`, `R = n + p + r + 1`): dimensions `k, s ≤ N`, word offsets of the column
 program, field widths. **No wide natural-number template outside `.cst`**: the wide numbers of
 `ColT.prms` (`Q = 2^q`, `2^{b_B}`, `2^{prec}`, `2^{s_F}`, …, indices `19, 43, 44, 66–72`) are read only inside
 integer constants.
* Proves the read and parameter bounds (`prmCB_le`, `prmXA_le`, `prmG_le`, `envCA_en_le`, `envCA_tn_le`);
 the three downstream conclusions `progCAX_ltV`, `col_ltv`, and `col_cost` are proved in `W12e/ColC.lean`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12e

open Exec Gen SLC Refined Refined.XC Refined.RT RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k
  Refined.WCA9

/-! ### The reads of the column template -/

/-- The numbers of `ColT.prms` read outside the constants (natural tables `4 j + 1`). -/
def readCB : List ℕ :=
  [0, 1, 2, 3, 4, 5, 8, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38,
    39, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52]

/-- The numbers of `prmXA` read outside the constants (natural tables `4 j + 3`). -/
def readXA : List ℕ := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24]

/-- The parameters read outside the constants. -/
def readG : List ℕ := [0, 1, 4, 5, 6, 7]

def bpC (i : ℕ) : Bool := !(readG.contains i)

def btC (t : ℕ) : Bool :=
  !((t % 4 == 1 && readCB.contains (t / 4)) || (t % 4 == 3 && readXA.contains (t / 4)))

/-- **The column template reads only `readG`, the tables `4 j + 1` (`j ∈ readCB`) and `4 j + 3`
(`j ∈ readXA`) outside its integer constants.** -/
theorem progCAX_ok : xpOK bpC btC WCA9.progCAX = true := by decide +kernel

/-! ### The layout of the column stage -/

section Layout

variable (n p r : ℕ)

theorem lev_le {i : ℕ} (hi : i < Prm.J n) : AddrC.kL n i + AddrC.sL n i ≤ 2 ^ n := by
  have h := (Prm.ok n 0).hDmax (i + 1) hi
  simpa only [AddrC.kL, AddrC.sL, dimR] using h

theorem U_le : 16384 * (n + p + 1) ≤ 16384 * (n + p + r + 1) := by omega

theorem nB_le {i : ℕ} (hi : i < Prm.J n) :
    WireC.nB n p i ≤ 2 * (2 ^ n * 2 ^ n) + 16384 * (2 ^ n * (n + p + r + 1)) := by
  have hl := lev_le n hi
  have hes := (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  have h1 : AddrC.dL n i * AddrC.dL n i ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul (by simp only [AddrC.dL]; omega)
    (by simp only [AddrC.dL]; omega)
  have h2 : AddrC.sL n i * AddrC.eK n p ≤ 2 ^ n * (16384 * (n + p + r + 1)) :=
    Nat.mul_le_mul (by omega) (by simp only [AddrC.eK]; omega)
  simp only [WireC.nB, WireC.nWL, AddrC.nWL]
  rw [show 2 ^ n * (16384 * (n + p + r + 1)) = 16384 * (2 ^ n * (n + p + r + 1)) by ring] at h2
  omega

theorem iB_le : ∀ i ≤ Prm.J n,
    WireC.iB n p r i ≤ WireC.iB n p r 0 + i * (2 * (2 ^ n * 2 ^ n) + 16384 * (2 ^ n * (n + p + r + 1)))
  | 0, _ => by simp
  | i + 1, hi => by
    have ih := iB_le i (by omega)
    have h := nB_le n p r (i := i) (by omega)
    show WireC.iB n p r i + WireC.nB n p i ≤ _
    rw [Nat.succ_mul]
    omega

/-- The products of the level numbers of level `i + 1` (`k = kL`, `s = sL`, `L`, `K = eK`). -/
structure LevB (i : ℕ) : Prop where
  ks : AddrC.kL n i + AddrC.sL n i ≤ 2 ^ n
  ss : AddrC.sL n i * AddrC.sL n i ≤ 2 ^ n * 2 ^ n
  sk : AddrC.sL n i * AddrC.kL n i ≤ 2 ^ n * 2 ^ n
  dd : AddrC.dL n i * AddrC.dL n i ≤ 2 ^ n * 2 ^ n
  sZ : AddrC.sL n i * (6 * AddrC.eK n p + 2) ≤ 98306 * (2 ^ n * (n + p + r + 1))
  Ls : Prm.L n p * AddrC.sL n i ≤ 16384 * (2 ^ n * (n + p + r + 1))
  Lk : Prm.L n p * AddrC.kL n i ≤ 16384 * (2 ^ n * (n + p + r + 1))
  L1k : (Prm.L n p + 1) * AddrC.kL n i ≤ 16385 * (2 ^ n * (n + p + r + 1))
  N1 : 1 ≤ 2 ^ n
  NR : 2 ^ n ≤ 2 ^ n * (n + p + r + 1)
  RN : n + p + r + 1 ≤ 2 ^ n * (n + p + r + 1)
  NN : 2 ^ n * 2 ^ n ≤ 2 ^ n * 2 ^ n * (n + p + r + 1)
  NRN : 2 ^ n * (n + p + r + 1) ≤ 2 ^ n * 2 ^ n * (n + p + r + 1)

theorem levB {i : ℕ} (hi : i < Prm.J n) : LevB n p r i := by
  have hl := lev_le n hi
  have hes := (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL := (GateX.env n p).1
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  have heK : AddrC.eK n p ≤ 16384 * (n + p + r + 1) := by simp only [AddrC.eK]; omega
  have hLR : Prm.L n p ≤ 16384 * (n + p + r + 1) := by omega
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hs : AddrC.sL n i ≤ 2 ^ n := by omega
  have hk : AddrC.kL n i ≤ 2 ^ n := by omega
  have hR : 1 ≤ n + p + r + 1 := by omega
  refine ⟨hl, Nat.mul_le_mul hs hs, Nat.mul_le_mul hs hk,
    Nat.mul_le_mul (by simp only [AddrC.dL]; omega) (by simp only [AddrC.dL]; omega), ?_, ?_, ?_, ?_, hN,
    Nat.le_mul_of_pos_right _ (by omega), Nat.le_mul_of_pos_left _ (by omega),
    Nat.le_mul_of_pos_right _ (by omega), ?_⟩
  · calc AddrC.sL n i * (6 * AddrC.eK n p + 2) ≤ 2 ^ n * (98306 * (n + p + r + 1)) :=
          Nat.mul_le_mul hs (by omega)
      _ = 98306 * (2 ^ n * (n + p + r + 1)) := by ring
  · calc Prm.L n p * AddrC.sL n i ≤ (16384 * (n + p + r + 1)) * 2 ^ n := Nat.mul_le_mul hLR hs
      _ = 16384 * (2 ^ n * (n + p + r + 1)) := by ring
  · calc Prm.L n p * AddrC.kL n i ≤ (16384 * (n + p + r + 1)) * 2 ^ n := Nat.mul_le_mul hLR hk
      _ = 16384 * (2 ^ n * (n + p + r + 1)) := by ring
  · calc (Prm.L n p + 1) * AddrC.kL n i ≤ (16385 * (n + p + r + 1)) * 2 ^ n := Nat.mul_le_mul (by omega) hk
      _ = 16385 * (2 ^ n * (n + p + r + 1)) := by ring
  · calc 2 ^ n * (n + p + r + 1) = 1 * (2 ^ n * (n + p + r + 1)) := by ring
      _ ≤ 2 ^ n * (2 ^ n * (n + p + r + 1)) := Nat.mul_le_mul_right _ hN
      _ = 2 ^ n * 2 ^ n * (n + p + r + 1) := by ring

/-- The words of the block of level `i + 1`. -/
theorem nCWL_le {i : ℕ} (hi : i < Prm.J n) :
    WireCA.nCWL n p r i ≤ 400000 * (2 ^ n * 2 ^ n * (n + p + r + 1)) := by
  have h := levB n p r hi
  have hq := (GateX.env n p).2.2.2.2.2.2.1
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  simp only [WireCA.nCWL, ClA.nCW, CfA.nB, CfA.nF, ClC.CPar.nPre, ClC.CPar.oS, ClC.CPar.oE2, ClC.CPar.oE,
    ClC.CPar.oF, ClC.CPar.oP, ClC.CPar.oM, ClC.CPar.oG, ClC.CPar.oU, ClC.CPar.oX, ClC.CPar.oZ,
    ClC.CPar.oCs, ClC.CPar.oDs, ClC.CPar.nA, ClC.CPar.d, ClC.CPar.D, ClC.CPar.nZ, WireC.cP]
  have := h.ss; have := h.sk; have := h.sZ; have := h.Ls; have := h.Lk; have := h.L1k; have := h.NR
  have := h.RN; have := h.NN; have := h.NRN; have := h.ks
  omega

theorem oc_le : ∀ i ≤ Prm.J n,
    WireCA.oc n p r i ≤ WireC.nC n p r + 2 + i * (3 + 400000 * (2 ^ n * 2 ^ n * (n + p + r + 1)))
  | 0, _ => by simp [WireCA.oc]
  | i + 1, hi => by
    have ih := oc_le i (by omega)
    have h := nCWL_le n p r (i := i) (by omega)
    show WireCA.oc n p r i + WireCA.nE n p r i ≤ _
    simp only [WireCA.nE]
    rw [Nat.succ_mul]
    omega

/-- `J ≤ 180 R`. -/
theorem J_R : Prm.J n ≤ 180 * (n + p + r + 1) := by have := GateX.J_le n p; omega

/-- The input words of the levels: `iB i ≤ 3·10⁶ N² R²` for `i ≤ J`. -/
theorem iB_le' {i : ℕ} (hi : i ≤ Prm.J n) :
    WireC.iB n p r i ≤ 3000000 * (2 ^ n * 2 ^ n * (n + p + r + 1) * (n + p + r + 1)) := by
  have h := iB_le n p r i hi
  have hJ : i ≤ 180 * (n + p + r + 1) := le_trans hi (J_R n p r)
  have hK₁ := GateX.K₁_le n p
  have hqQ := GateX.qQ_le n p
  have hKh := GateX.Kh_le n p
  have hD := GateX.D_le n p
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h0 : WireC.iB n p r 0 ≤ 3000 * (n + p + r + 1) := by
    simp only [WireC.iB, WireC.KMc, Bin.OW.KM, Bin.OW.KWW, CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW]
    omega
  set R := n + p + r + 1 with hR
  set N := 2 ^ n with hNd
  have h1 : i * (2 * (N * N) + 16384 * (N * R)) ≤ 180 * R * (2 * (N * N) + 16384 * (N * R)) :=
    Nat.mul_le_mul_right _ hJ
  have h2 : 180 * R * (2 * (N * N) + 16384 * (N * R)) = 360 * (N * N * R) + 2949120 * (N * R * R) := by ring
  have h3 : N * N * R ≤ N * N * R * R := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : N * R * R ≤ N * N * R * R := by
    calc N * R * R = 1 * (N * R * R) := by ring
      _ ≤ N * (N * R * R) := Nat.mul_le_mul_right _ hN
      _ = N * N * R * R := by ring
  have h5 : R ≤ N * N * R * R := by
    calc R = 1 * 1 * R * 1 := by ring
      _ ≤ N * N * R * R := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hN hN)) (by omega)
  omega

/-- The input words of the column stage: `n_C ≤ 3·10⁶ N² R²`. -/
theorem nC_le : WireC.nC n p r ≤ 3000000 * (2 ^ n * 2 ^ n * (n + p + r + 1) * (n + p + r + 1)) :=
  iB_le' n p r le_rfl

/-- **Every entry offset of the column program**: `oc i ≤ 8·10⁷ N² R²` for `i ≤ J`. -/
theorem oc_le' {i : ℕ} (hi : i ≤ Prm.J n) :
    WireCA.oc n p r i ≤ 80000000 * (2 ^ n * 2 ^ n * (n + p + r + 1) * (n + p + r + 1)) := by
  have h := oc_le n p r i hi
  have hC := nC_le n p r
  have hJ := J_R n p r
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  set R := n + p + r + 1 with hR
  set N := 2 ^ n with hNd
  have h1 : i * (3 + 400000 * (N * N * R)) ≤ 180 * R * (3 + 400000 * (N * N * R)) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : 180 * R * (3 + 400000 * (N * N * R)) = 540 * R + 72000000 * (N * N * R * R) := by ring
  have h5 : R ≤ N * N * R * R := by
    calc R = 1 * 1 * R * 1 := by ring
      _ ≤ N * N * R * R := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hN hN)) (by omega)
  have h6 : 1 ≤ N * N * R * R := le_trans (by omega) h5
  omega

/-- The bound of every number the column template reads outside its constants. -/
abbrev BC : ℕ := 1000000000 * (2 ^ n * 2 ^ n * (n + p + r + 1) * (n + p + r + 1))

/-- The monomials below `N² R²`. -/
theorem mono_NR : 1 ≤ 2 ^ n * 2 ^ n * (n + p + r + 1) * (n + p + r + 1) ∧
    n + p + r + 1 ≤ 2 ^ n * 2 ^ n * (n + p + r + 1) * (n + p + r + 1) ∧
    2 ^ n * 2 ^ n * (n + p + r + 1) ≤ 2 ^ n * 2 ^ n * (n + p + r + 1) * (n + p + r + 1) := by
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h5 : n + p + r + 1 ≤ 2 ^ n * 2 ^ n * (n + p + r + 1) * (n + p + r + 1) := by
    calc n + p + r + 1 = 1 * 1 * (n + p + r + 1) * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hN hN)) (by omega)
  exact ⟨le_trans (by omega) h5, h5, Nat.le_mul_of_pos_right _ (by omega)⟩

/-- The numbers of `ColT.prms` of level `i + 1` read outside the constants. -/
theorem prmCB_le {i : ℕ} (hi : i < Prm.J n) : ∀ j ∈ readCB, (WCA9.prmCB n p r i).getD j 0 ≤ BC n p r := by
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
  simp only [BC, readCB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructorm* _ ∧ _
  all_goals
    simp only [WCA9.prmCB, ColT.prms, List.getD_cons_succ, List.getD_cons_zero, WireC.cP, ClC.CPar.nPre,
      ClC.CPar.oS, ClC.CPar.oE2, ClC.CPar.oE, ClC.CPar.oF, ClC.CPar.oP, ClC.CPar.oM, ClC.CPar.oG,
      ClC.CPar.oU, ClC.CPar.oX, ClC.CPar.oZ, ClC.CPar.oCs, ClC.CPar.oDs, ClC.CPar.nA, ClC.CPar.d, ClC.CPar.D,
      ClC.CPar.nZ, ClC.CPar.eM, WireC.pq, WireCA.pρ, WireC.pW, WireC.pB, WireCA.oCo, WireC.nWL, AddrC.nWL,
      WireC.K2w, WireC.eScW, WireC.KMc, Bin.OW.KM, Bin.OW.KWW, CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF,
      CoefR.SW, TmW.KR]
    omega

/-- The numbers of `prmXA` of level `i + 1` read outside the constants. -/
theorem prmXA_le {i : ℕ} (hi : i < Prm.J n) : ∀ j ∈ readXA, (WCA9.prmXA n p r i).getD j 0 ≤ BC n p r := by
  have h := levB n p r hi
  obtain ⟨hL, hD, hlam, hJ, hfd, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    GateX.env n p
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  have hWW := WireCA.WWA_le n p r
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hoc := oc_le' n p r (i := i) hi.le
  have hcw := nCWL_le n p r hi
  obtain ⟨m1, m2, m3⟩ := mono_NR n p r
  have := h.ss; have := h.sk; have := h.sZ; have := h.Ls; have := h.Lk; have := h.L1k; have := h.NR
  have := h.RN; have := h.NN; have := h.NRN; have := h.ks
  simp only [BC, readXA, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructorm* _ ∧ _
  all_goals
    simp only [WCA9.prmXA, List.getD_cons_succ, List.getD_cons_zero, WireC.cP, ClC.CPar.sP, ClA.oC1, ClA.oC2,
      ClA.oPW, CfA.nB, CfA.nF, ClC.CPar.nPre,
      ClC.CPar.oS, ClC.CPar.oE2, ClC.CPar.oE, ClC.CPar.oF, ClC.CPar.oP, ClC.CPar.oM, ClC.CPar.oG,
      ClC.CPar.oU, ClC.CPar.oX, ClC.CPar.oZ, ClC.CPar.oCs, ClC.CPar.oDs, ClC.CPar.nA, ClC.CPar.d, ClC.CPar.D,
      ClC.CPar.nZ, WireCA.pv, WireCA.oCo, WireCA.pSel, WireC.KMc, Bin.OW.KM, Bin.OW.KWW, CoefW.KW,
      CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW, ClW.KR]
    omega

/-- The parameters read outside the constants. -/
theorem prmG_le : ∀ j ∈ readG, (WCA9.prmG n p r).getD j 0 ≤ BC n p r := by
  obtain ⟨hL, hD, hlam, hJ, hfd, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    GateX.env n p
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  have hnC := nC_le n p r
  obtain ⟨m1, m2, m3⟩ := mono_NR n p r
  simp only [BC, readG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructorm* _ ∧ _
  all_goals
    simp only [WCA9.prmG, List.getD_cons_succ, List.getD_cons_zero, WireC.pN, WireC.KMc, Bin.OW.KM, Bin.OW.KWW,
      CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW]
    omega

theorem envCA_en_le : ∀ i, bpC i = false → (envCA n p r).en i ≤ BC n p r := by
  intro i hi
  have hm : i ∈ readG := by simpa [bpC] using hi
  exact prmG_le n p r i hm

theorem envCA_tn_le : ∀ t x, btC t = false → (envCA n p r).tn t x ≤ BC n p r := by
  intro t x ht
  have h' : (t % 4 = 1 ∧ t / 4 ∈ readCB) ∨ (t % 4 = 3 ∧ t / 4 ∈ readXA) := by
    have h0 : ((t % 4 == 1 && readCB.contains (t / 4)) || (t % 4 == 3 && readXA.contains (t / 4))) = true := by
      simpa only [btC, Bool.not_eq_false'] using ht
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h0
    exact h0
  show tnCA n p r t x ≤ _
  unfold tnCA
  split_ifs with h1 h2 h3
  · exact Nat.zero_le _
  · rcases h' with ⟨_, hm⟩ | ⟨h4, _⟩
    · exact prmCB_le n p r h2 _ hm
    · omega
  · rcases h' with ⟨h4, _⟩ | ⟨_, hm⟩
    · omega
    · exact prmXA_le n p r h2 _ hm
  · exact Nat.zero_le _

end Layout

end W12e

end D12

end IBC

end LinearQuerySynthesis

