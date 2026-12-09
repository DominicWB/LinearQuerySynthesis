import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.InputWords
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.RowBnd
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.W1d.FirstW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1d.PermQ
import LinearQuerySynthesis.Refined.GenCostV
import LinearQuerySynthesis.Refined.StageBd

set_option autoImplicit false

/-!
Original header: the bounds of the stage environments (`EnvOK`) and the fit of the chain

With `T = Tb n p = 2000 (n + p + 1)` and the package's bound `Mg n p = 2^{2000 T} = 2^{4·10⁶ (n + p + 1)}`
(`Gen.PrmC.Mg`), at `r = rCh n p`:

The widths of the wire layout are bounded by `width_le` (`W + 5 ≤ 2^{8T}` for `r ≤ 2^T`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12fE

open Exec Gen Gen.PrmC Refined Refined.GenS Refined.Bin Prm

/-! ### Environments from lists -/

theorem envG_beyond {lp : List ℕ} {lz : List ℤ} {tns : List (List ℕ)} {tzs : List (List ℤ)} {T : ℕ}
    (h1 : tns.length ≤ T) (h2 : tzs.length ≤ T) :
    ∀ t, T ≤ t → ∀ i, (envG lp lz tns tzs).tz t i = 0 ∧ (envG lp lz tns tzs).tn t i = 0 := by
  intro t ht i
  have e1 : tzs.getD t [] = [] := List.getD_eq_default _ _ (by omega)
  have e2 : tns.getD t [] = [] := List.getD_eq_default _ _ (by omega)
  show (tzs.getD t []).getD i 0 = 0 ∧ (tns.getD t []).getD i 0 = 0
  rw [e1, e2]; simp

/-- The bound `Mg` as `2^{c (n + p + 1)}`. -/
theorem Mg_eq (n p : ℕ) : Mg n p = 2 ^ (4000000 * (n + p + 1)) := by
  have e : 2000 * Tb n p = 4000000 * (n + p + 1) := by unfold Tb; ring
  show 2 ^ (2000 * Tb n p) = _
  rw [e]

section Bounds

variable (n p : ℕ)


theorem lin_le : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.lin_le :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.lin_le

theorem twoT_le_Mg {k : ℕ} (hk : k ≤ 2000) : 2 ^ (k * Tb n p) ≤ Mg n p :=
  pow_le_Mg n p (Nat.mul_le_mul_right _ hk)

theorem V_le_Mg {x : ℕ} (hx : x ≤ 2 ^ Tb n p) : x ≤ Mg n p :=
  hx.trans (pow_le_Mg n p (by have := Tb_pos n p; omega))

theorem rCh_le : RS.rCh n p ≤ 2 ^ Tb n p := by
  have h : Nat.clog 2 (16384 * (n + p + 1)) ≤ 14 + (n + p + 1) :=
    Nat.clog_le_of_le_pow (by rw [pow_add]; exact Nat.mul_le_mul (by norm_num) Nat.lt_two_pow_self.le)
  exact _root_.LinearQuerySynthesis.Refined.WRowBT.lin_le n p (k := 128) (by norm_num) (by
    show p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ 128 * (n + p + 1); omega)

theorem width_le : type_of% @_root_.LinearQuerySynthesis.Refined.WRowBT.width_le :=
  @_root_.LinearQuerySynthesis.Refined.WRowBT.width_le

theorem width_le_Mg (r : ℕ) (hr : r ≤ 2 ^ Tb n p) : OW.width n p r + 5 ≤ Mg n p :=
  (_root_.LinearQuerySynthesis.Refined.WRowBT.width_le n p r hr).trans (twoT_le_Mg n p (by norm_num))

theorem pO_le (r : ℕ) : OW.pO n p r + Prm.qQ n p + Prm.K₁ n p ≤ OW.width n p r := by
  simp only [OW.pO, OW.pA, OW.pM, OW.pX, OW.pC, OW.pJ, OW.width, OW.locW]; omega

theorem pH_le (r : ℕ) : OW.pH n p r ≤ OW.width n p r := by
  have := pO_le n p r; simp only [OW.pH, OW.pLb]; omega


theorem J_leM : Prm.J n ≤ Mg n p := V_le_Mg n p (_root_.LinearQuerySynthesis.Refined.WRowBT.lin_le n p (by norm_num) (GateX.J_le n p))
theorem K₁_leM : Prm.K₁ n p ≤ Mg n p := V_le_Mg n p (_root_.LinearQuerySynthesis.Refined.WRowBT.lin_le n p (by norm_num) (GateX.K₁_le n p))
theorem qQ_leM : Prm.qQ n p ≤ Mg n p := V_le_Mg n p (_root_.LinearQuerySynthesis.Refined.WRowBT.lin_le n p (by norm_num) (GateX.qQ_le n p))
theorem L_leM : Prm.L n p ≤ Mg n p := V_le_Mg n p (_root_.LinearQuerySynthesis.Refined.WRowBT.lin_le n p (by norm_num) (GateX.L_le n p))
theorem Wh_leM : PrmB.Wh n p ≤ Mg n p := V_le_Mg n p (_root_.LinearQuerySynthesis.Refined.WRowBT.lin_le n p (by norm_num) (GateX.Wh_le n p))
theorem es_leM : estar (Prm.L n p) ≤ Mg n p := V_le_Mg n p (_root_.LinearQuerySynthesis.Refined.WRowBT.lin_le n p (by norm_num) (GateX.es_le n p))
theorem m_leM : fieldDeg n ≤ Mg n p := V_le_Mg n p (_root_.LinearQuerySynthesis.Refined.WRowBT.lin_le n p (k := 1) (by norm_num) (by
  have := GateX.m_le n p; omega))

theorem Lm_leM : 1 + Prm.L n p * fieldDeg n ≤ Mg n p := by
  have := _root_.LinearQuerySynthesis.Gen.PrmC.gls_leM n p 7; rw [gls_eq] at this; exact this

theorem JLm_leM : Prm.J n * (1 + Prm.L n p * fieldDeg n) ≤ Mg n p := by
  have := _root_.LinearQuerySynthesis.Gen.PrmC.gls_leM n p 8; rw [gls_eq] at this; exact this

theorem nCh_leM : AddrP.nCh n p ≤ Mg n p := by
  have := _root_.LinearQuerySynthesis.Gen.PrmC.gls_leM n p 11; rw [gls_eq] at this; exact this


theorem nInq_leM : WireQ.nInq n p ≤ Mg n p := by
  have hK := _root_.LinearQuerySynthesis.Refined.WRowBT.lin_le n p (by norm_num) (GateX.K₁_le n p)
  have hJ := _root_.LinearQuerySynthesis.Refined.WRowBT.lin_le n p (by norm_num) (GateX.J_le n p)
  have hN := _root_.LinearQuerySynthesis.Gen.PrmC.two_pow_n_le n p
  have hm : Prm.J n * AddrP.Nm n ≤ 2 ^ Tb n p * 2 ^ Tb n p := Nat.mul_le_mul hJ hN
  have h3 : 2 ^ Tb n p * 2 ^ Tb n p * 4 = 2 ^ (2 * Tb n p + 2) := by rw [pow_add, two_mul, pow_add]; ring
  have h4 : 1 ≤ 2 ^ Tb n p := Nat.one_le_two_pow
  have h5 : 2 ^ Tb n p ≤ 2 ^ Tb n p * 2 ^ Tb n p := Nat.le_mul_of_pos_left _ h4
  have h6 := twoT_le_Mg n p (k := 3) (by norm_num)
  have h7 : 2 ^ (2 * Tb n p + 2) ≤ 2 ^ (3 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by
    have := Tb_ge n p; omega)
  have h8 : 16 ≤ 2 ^ Tb n p := by have := T_small n p; omega
  unfold WireQ.nInq; omega

theorem Bq_leM : WireQ.Bq n ≤ Mg n p := by
  have hN := _root_.LinearQuerySynthesis.Gen.PrmC.two_pow_n_le n p
  have h := twoT_le_Mg n p (k := 2) (by norm_num)
  have e : 2 ^ (2 * Tb n p) = 2 ^ Tb n p * 2 ^ Tb n p := by rw [two_mul, pow_add]
  have h4 : 16 ≤ 2 ^ Tb n p := by have := T_small n p; omega
  have : 4 * 2 ^ Tb n p ≤ 2 ^ Tb n p * 2 ^ Tb n p := Nat.mul_le_mul_right _ (by omega)
  show 2 * 2 ^ n + 7 ≤ _; omega

theorem Nm_leM : AddrP.Nm n ≤ Mg n p := V_le_Mg n p (_root_.LinearQuerySynthesis.Gen.PrmC.two_pow_n_le n p)

end Bounds

/-! ### The permutation stage -/

/-- **The environment of the permutation stage is bounded by `Mg`.** -/
theorem envQ_ok (n p : ℕ) : EnvB (PermQT.envQ n p) (Mg n p) ∧ (PermQT.envQ n p).TabOK ∧
    ∀ t, 2 ≤ t → ∀ i, (PermQT.envQ n p).tz t i = 0 ∧ (PermQT.envQ n p).tn t i = 0 := by
  refine ⟨envG_B ?_ (by simp) ?_ (by simp), envG_tabOK _ _ _ _, envG_beyond (by simp) (by simp)⟩
  · simp only [PermQT.prmQ, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact (Nat.sub_le _ _).trans (Wh_leM n p)
    · exact K₁_leM n p
    · exact Nm_leM n p
    · exact nInq_leM n p
    · exact Bq_leM n p
    · exact J_leM n p
    · exact L_leM n p
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro l (rfl | rfl) x hx
    · simp at hx
    · exact tn1R_le n p x hx

/-! ### The source map -/

theorem envSrcQ_ok (n p r : ℕ) (hr : r ≤ 2 ^ Tb n p) : EnvB (PermQT.envSrcQ n p r) (Mg n p) ∧
    (PermQT.envSrcQ n p r).TabOK ∧
    ∀ t, 3 ≤ t → ∀ i, (PermQT.envSrcQ n p r).tz t i = 0 ∧ (PermQT.envSrcQ n p r).tn t i = 0 := by
  have hw := width_le_Mg n p r hr
  refine ⟨envG_B ?_ (by simp) ?_ (by simp), envG_tabOK _ _ _ _, envG_beyond (by simp [PermQT.tabSrcQ])
    (by simp)⟩
  · simp only [PermQT.prmSrcQ, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact K₁_leM n p
    · show OW.width n p r ≤ _; omega
    · exact Nm_leM n p
    · show OW.width n p r + 5 ≤ _; omega
    · exact Lm_leM n p
  · simp only [PermQT.tabSrcQ, List.mem_cons, List.not_mem_nil, or_false]
    rintro l (rfl | rfl | rfl) x hx
    · exact tn1R_le n p x hx
    · exact tn3V_le n p x hx
    · exact tn4R_le n p x hx

/-! ### The decoder of the first stage -/

theorem pw2s_natAbs {k M : ℕ} (h : 2 ^ k ≤ M) : ∀ x ∈ FirstWT.pw2s k, x.natAbs ≤ M := by
  intro x hx
  simp only [FirstWT.pw2s, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [Int.natAbs_pow]
  exact le_trans (Nat.pow_le_pow_right (by norm_num) hi.le) h

theorem pwW_le (n p : ℕ) : 2 ^ FirstWT.pwW n p ≤ Mg n p := by
  have hjW : OW.jW n ≤ Prm.J n := Nat.size_le.2 Nat.lt_two_pow_self
  have hJ := GateX.J_le n p; have hK := GateX.K₁_le n p; have hq := GateX.qQ_le n p
  have he := GateX.es_le n p
  have : FirstWT.pwW n p ≤ Tb n p := by
    unfold FirstWT.pwW; rw [_root_.LinearQuerySynthesis.Refined.WRowBT.T_eq]
    refine max_le (max_le (by omega) (by omega)) (max_le (max_le (by omega) (by omega)) (by omega))
  exact V_le_Mg n p (Nat.pow_le_pow_right (by norm_num) this)

theorem envDecW_ok (n p r : ℕ) (hr : r ≤ 2 ^ Tb n p) : EnvB (FirstWT.envDecW n p r) (Mg n p) ∧
    (FirstWT.envDecW n p r).TabOK ∧
    ∀ t, 1 ≤ t → ∀ i, (FirstWT.envDecW n p r).tz t i = 0 ∧ (FirstWT.envDecW n p r).tn t i = 0 := by
  have hw := width_le_Mg n p r hr
  have hO := pO_le n p r
  refine ⟨envG_B ?_ (by simp) (by simp) ?_, envG_tabOK _ _ _ _, envG_beyond (by simp) (by simp)⟩
  · simp only [FirstWT.prmDecW, List.mem_cons, List.not_mem_nil, or_false]
    have hjW : OW.jW n ≤ Prm.J n := Nat.size_le.2 Nat.lt_two_pow_self
    have hJ := J_leM n p
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact (Nat.sub_le _ _).trans (Wh_leM n p)
    · simp only [OW.pO, OW.pA, OW.pM, OW.pX, OW.pC] at hO; omega
    · omega
    · simp only [OW.pO, OW.pA, OW.pM, OW.pX] at hO; omega
    · simp only [OW.pO, OW.pA, OW.pM] at hO; omega
    · exact K₁_leM n p
    · omega
    · exact qQ_leM n p
    · exact hJ
    · show OW.width n p r ≤ _; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro l rfl
    exact pw2s_natAbs (pwW_le n p)

/-! ### The inputs of the chain (admissible inputs) -/

theorem eu_le (L u : ℕ) : eu L u ≤ 1 + L := by
  unfold eu
  rcases Nat.eq_zero_or_pos (L / u) with h | h
  · rw [h]; simp
  · have h1 := Nat.pow_log_le_self 2 (x := L / u) (by omega)
    have h2 : Nat.log 2 (L / u) < 2 ^ Nat.log 2 (L / u) := Nat.lt_two_pow_self
    have h3 := Nat.div_le_self L u
    omega

theorem regOff_le (n p : ℕ) {u : ℕ} (hu : u < Prm.L n p) : OW.regOff n p u 0 ≤ OW.gW n p := by
  unfold OW.regOff OW.gW bgridBits
  rw [Fin.sum_univ_eq_sum_range (fun v => eu (Prm.L n p) (v + 1)) (Prm.L n p)]
  have : ∑ v ∈ Finset.range u, eu (Prm.L n p) (v + 1) ≤ ∑ v ∈ Finset.range (Prm.L n p), eu (Prm.L n p) (v + 1) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hu.le)
  have := Nat.mul_le_mul_left (fieldDeg n) this
  omega

theorem gW_leM (n p : ℕ) : OW.gW n p ≤ Mg n p := by
  have hUV : GateX.U n p ≤ 2 ^ Tb n p := _root_.LinearQuerySynthesis.Refined.WRowBT.lin_le n p (k := 16384) (by norm_num) le_rfl
  have hg := GateX.bgrid_le n p
  have h3 : GateX.U n p + GateX.U n p * (GateX.U n p * GateX.U n p) ≤
      2 ^ Tb n p + 2 ^ Tb n p * (2 ^ Tb n p * 2 ^ Tb n p) :=
    Nat.add_le_add hUV (Nat.mul_le_mul hUV (Nat.mul_le_mul hUV hUV))
  have h1 : 1 ≤ 2 ^ Tb n p := Nat.one_le_two_pow
  have q : 2 ^ Tb n p ≤ 2 ^ Tb n p * (2 ^ Tb n p * 2 ^ Tb n p) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos h1 h1)
  have e : 2 ^ Tb n p * (2 ^ Tb n p * 2 ^ Tb n p) * 2 = 2 ^ (3 * Tb n p + 1) := by
    rw [pow_succ, show 3 * Tb n p = Tb n p + Tb n p + Tb n p by ring, pow_add, pow_add]; ring
  have h4 := twoT_le_Mg n p (k := 4) (by norm_num)
  have h5 : 2 ^ (3 * Tb n p + 1) ≤ 2 ^ (4 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by
    have := Tb_ge n p; omega)
  show bgridBits _ _ ≤ _
  omega

/-- **The environment of the inputs of the chain is bounded by `Mg`** for an admissible input. -/
theorem envAdW_ok (n p r : ℕ) (hr : r ≤ 2 ^ Tb n p) (Uin : UM n p) (hA : AddrP.AdmW n p Uin) :
    EnvB (FirstWT.envAdW n p r (FirstWT.mwW n p Uin)) (Mg n p) ∧
    (FirstWT.envAdW n p r (FirstWT.mwW n p Uin)).TabOK ∧
    ∀ t, 2 ≤ t → ∀ i, (FirstWT.envAdW n p r (FirstWT.mwW n p Uin)).tz t i = 0 ∧
      (FirstWT.envAdW n p r (FirstWT.mwW n p Uin)).tn t i = 0 := by
  have hw := width_le_Mg n p r hr
  have hH := pH_le n p r
  have hg := gW_leM n p
  refine ⟨envG_B ?_ (by simp) ?_ ?_, envG_tabOK _ _ _ _, envG_beyond (by simp [FirstWT.tabAdW]) (by simp)⟩
  · simp only [FirstWT.prmAdW, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact nCh_leM n p
    · exact Lm_leM n p
    · exact JLm_leM n p
    · omega
    · exact J_leM n p
    · exact hg
    · exact es_leM n p
    · exact m_leM n p
  · simp only [FirstWT.tabAdW, List.mem_cons, List.not_mem_nil, or_false]
    rintro l (rfl | rfl) x hx <;> simp only [List.mem_map, List.mem_range] at hx <;> obtain ⟨u, hu, rfl⟩ := hx
    · exact (regOff_le n p hu).trans hg
    · exact (eu_le _ _).trans (by have := L_leM n p; have := T_small n p
                                  exact V_le_Mg n p (_root_.LinearQuerySynthesis.Refined.WRowBT.lin_le n p (k := 192) (by norm_num)
                                    (by have := GateX.L_le n p; omega)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro l (rfl | rfl)
    · exact pw2s_natAbs (pwW_le n p)
    · exact mw_le_of_operator n p Uin hA

/-! ### The chain at the wire offset -/

/-- **The chain environments fit at the wire offset `WireP.oA n p r`** for every `r ≤ 2^T`. -/
theorem chFit_wire (n p r : ℕ) (hr : r ≤ 2 ^ Tb n p) :
    LvT.ChFit (chEnvsOf (lvDs n p)) (Mg n p) (Zg n p) (Prm.J n) (WireP.oA n p r) := by
  refine chFit_lvDs n p (Prm.J n) le_rfl _ ?_
  have hw := _root_.LinearQuerySynthesis.Refined.WRowBT.width_le n p r hr
  have hJ1 : Prm.J n + 1 ≤ 2 ^ Tb n p := _root_.LinearQuerySynthesis.Refined.WRowBT.lin_le n p (k := 181) (by norm_num) (by
    have := GateX.J_le n p; omega)
  have h8 : 8 * 2 ^ (400 * Tb n p) * (Prm.J n + 1) ≤ 2 ^ (3 + 400 * Tb n p + Tb n p) := by
    rw [pow_add, pow_add]; exact Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) le_rfl) hJ1
  have hT := Tb_ge n p
  have a1 : 2 ^ (8 * Tb n p) < 2 ^ (12000 * Tb n p + 15) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have a2 : 2 ^ (3 + 400 * Tb n p + Tb n p) ≤ 2 ^ (12000 * Tb n p + 15) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : 2 ^ (12000 * Tb n p + 16) = 2 * 2 ^ (12000 * Tb n p + 15) := by rw [pow_succ]; ring
  have hpos : 1 ≤ 2 ^ (12000 * Tb n p + 15) := Nat.one_le_two_pow
  show OW.width n p r + 5 + 8 * 2 ^ (400 * Tb n p) * (Prm.J n + 1) < 2 ^ (12000 * Tb n p + 16)
  omega

/-- The fit at the target offset `r = rCh n p`. -/
theorem chFit_wire_rCh (n p : ℕ) :
    LvT.ChFit (chEnvsOf (lvDs n p)) (Mg n p) (Zg n p) (Prm.J n) (WireP.oA n p (RS.rCh n p)) :=
  chFit_wire n p _ (rCh_le n p)

end W12fE

end IBC

end LinearQuerySynthesis

