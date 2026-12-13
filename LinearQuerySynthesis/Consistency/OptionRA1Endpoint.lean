import LinearQuerySynthesis.Consistency.ElementaryMainR
import LinearQuerySynthesis.Consistency.DeterministicQuantum.QueriedGenerator
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CertifiedInput
import LinearQuerySynthesis.Consistency.DeterministicQuantum.ChannelD
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9h.EndsA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11h.Q
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11h.RD
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11k.AD
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10h.EvalA2
import LinearQuerySynthesis.Consistency.Generation.CampW9a.ColSize
import LinearQuerySynthesis.Consistency.Generation.CampW9b.TermSizeA
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CommonEntry
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonWords
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsFinal
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.JoinNewDH_InputsGateI11
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.JoinReadyThree

/-!
# Unified lookup-based endpoint with weaker bounds (all `n ≥ 0`, including `n = 0`)

The Appendix A input model specifies `n ≥ 1` (`N = 2^n`), whereas the expressions in
the weaker bounds (`O(n + 1)` queries and `(n + 1)[1 + p + log(n + 1)][n + log(2 + p + log(n + 1))]`
qubits) are well-defined for every `n : ℕ`, including `n = 0`. Here we establish the
complete unified lookup-based endpoint with weaker bounds on the exact same elementary
quantum circuit `os` (built from `{H, T, T†, CNOT}` with no rotation-synthesis hypothesis),
the exact same Boolean circuit `D = WireD.oracleCircD ...`, and the exact same fixed
deep-embedded indexed bit-cost machine `P : IBC.Prog`, valid for **every `n, p : ℕ`
(both `n = 0` and `n ≥ 1`)**:

* `IBC.D11G.genA2_time_oracleCircD_all_n`: the fixed machine `P : IBC.Prog` writes the
  serialized gate list of `WireD.oracleCircD` in time `O(S_A2 v_A2^2)` for every `n, p : ℕ`
  and every operator-admissible input `AddrP.AdmW n p Uin`.
* `Refined.WireD.oracleCircD_table_all_n` and `Refined.BitEval.evalA2_bound_oracleCircD_all_n`:
  the gate-count bound `O(S_A2)` and single-bit indexed evaluation bound `O(S_A2 v_A2)` for
  every `n, p : ℕ` (extending `BitEval.width_le_SA2` to `n = 0`).
* `Refined.RS.thm_main_optionR_unified`: unified lookup-based endpoint with weaker bounds for all
  `n, p : ℕ` under the operator-norm input promise `‖Uin - U‖ ≤ Prm.tolW n p`, combining
  all three quantum accuracy guarantees, query count, elementary gate bound, `QA1` qubit
  bound, address-buffer embedding disjoint from the response wire, indexed machine
  generation (`O(S_A2 v_A2^2)` and `O(N^4 (n + p + 1)^5)`), single-bit indexed evaluation
  (`O(S_A2 v_A2)` and `O(N^4 (n + p + 1)^4)`), and Boolean gate count (`O(S_A2)` and
  `O(N^4 (n + p + 1)^3)`).
* `Refined.RS.thm_main_optionR_coord_tau`: the same unified endpoint for all `n, p : ℕ`
  under the coordinate input promise `|Re(Uin - U)_{ij}|, |Im(Uin - U)_{ij}| ≤ τ / (2N)`.
* `Refined.RS.thm_main_optionR_fixed_p`: the fixed-accuracy corollary giving
  `O_p(N^3 (n + 1)^4)` indexed generation and evaluation time and `O_p(N^3 (n + 1)^2)`
  Boolean gate count for every fixed `p : ℕ` and every `n : ℕ` under the `τ / (2N)` promise.
* `Refined.RS.thm_main_optionR_of_queried_generator`: clean `1 ≤ n` specialization derived
  directly from `Refined.RS.queried_generator_for_every_operator_input`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1200000

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

/-! ### Arithmetic bridges from Theorem A.1 parameters to `QA1` and fixed-`p` bounds -/

namespace IBC

theorem vA2_le_four_mul (n p : ℕ) : vA2 n p ≤ 4 * (n + p + 1) := by
  have hc : Nat.clog 2 (n + p + 3) ≤ n + p + 3 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  unfold vA2
  omega

theorem vA2_le_four_mul_prod (n p : ℕ) : vA2 n p ≤ 4 * ((n + 1) * (p + 1)) := by
  have h1 := vA2_le_four_mul n p
  have h2 : n + p + 1 ≤ (n + 1) * (p + 1) := by nlinarith
  omega

theorem SA2_le_A1_cubic (n p : ℕ) : SA2 n p ≤ (2 ^ n) ^ 3 * (n + p + 1) ^ 3 := by
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h1 : 2 ^ n + p ≤ 2 ^ n * (n + p + 1) := by nlinarith
  calc SA2 n p = (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 := rfl
    _ ≤ (2 ^ n) ^ 2 * (2 ^ n * (n + p + 1)) * (n + p + 1) ^ 2 := by gcongr
    _ = (2 ^ n) ^ 3 * (n + p + 1) ^ 3 := by ring

theorem SA2_le_A1 (n p : ℕ) : SA2 n p ≤ (2 ^ n) ^ 4 * (n + p + 1) ^ 3 := by
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  calc SA2 n p ≤ (2 ^ n) ^ 3 * (n + p + 1) ^ 3 := SA2_le_A1_cubic n p
    _ ≤ (2 ^ n) ^ 3 * 2 ^ n * (n + p + 1) ^ 3 := by
        have h3 : (2 ^ n) ^ 3 ≤ (2 ^ n) ^ 3 * 2 ^ n := Nat.le_mul_of_pos_right _ hN
        exact Nat.mul_le_mul_right _ h3
    _ = (2 ^ n) ^ 4 * (n + p + 1) ^ 3 := by ring

theorem SA2_mul_vA2_le_A1 (n p : ℕ) :
    SA2 n p * vA2 n p ≤ 4 * ((2 ^ n) ^ 4 * (n + p + 1) ^ 4) := by
  have hS := SA2_le_A1 n p
  have hv := vA2_le_four_mul n p
  calc SA2 n p * vA2 n p ≤ ((2 ^ n) ^ 4 * (n + p + 1) ^ 3) * (4 * (n + p + 1)) :=
        Nat.mul_le_mul hS hv
    _ = 4 * ((2 ^ n) ^ 4 * (n + p + 1) ^ 4) := by ring

theorem SA2_mul_vA2_sq_le_A1 (n p : ℕ) :
    SA2 n p * vA2 n p ^ 2 ≤ 16 * ((2 ^ n) ^ 4 * (n + p + 1) ^ 5) := by
  have hS := SA2_le_A1 n p
  have hv := vA2_le_four_mul n p
  calc SA2 n p * vA2 n p ^ 2
      ≤ ((2 ^ n) ^ 4 * (n + p + 1) ^ 3) * (4 * (n + p + 1)) ^ 2 := by gcongr
    _ = 16 * ((2 ^ n) ^ 4 * (n + p + 1) ^ 5) := by ring

theorem SA2_le_fixed_p (n p : ℕ) :
    SA2 n p ≤ (p + 1) ^ 3 * ((2 ^ n) ^ 3 * (n + 1) ^ 2) := by
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h1 : 2 ^ n + p ≤ 2 ^ n * (p + 1) := by nlinarith
  have h2 : n + p + 1 ≤ (n + 1) * (p + 1) := by nlinarith
  calc SA2 n p = (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 := rfl
    _ ≤ (2 ^ n) ^ 2 * (2 ^ n * (p + 1)) * ((n + 1) * (p + 1)) ^ 2 := by gcongr
    _ = (p + 1) ^ 3 * ((2 ^ n) ^ 3 * (n + 1) ^ 2) := by ring

/-- Sharp fixed-accuracy single-bit evaluation bound: `S_A2 v_A2 = O_p(N^3 (n + 1)^3)`. -/
theorem SA2_mul_vA2_le_fixed_p_sharp (n p : ℕ) :
    SA2 n p * vA2 n p ≤ 4 * (p + 1) ^ 4 * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by
  have hS := SA2_le_fixed_p n p
  have hv := vA2_le_four_mul_prod n p
  calc SA2 n p * vA2 n p
      ≤ ((p + 1) ^ 3 * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) * (4 * ((n + 1) * (p + 1))) :=
        Nat.mul_le_mul hS hv
    _ = 4 * (p + 1) ^ 4 * ((2 ^ n) ^ 3 * (n + 1) ^ 3) := by ring

theorem SA2_mul_vA2_le_fixed_p (n p : ℕ) :
    SA2 n p * vA2 n p ≤ 4 * (p + 1) ^ 4 * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by
  have h34 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc SA2 n p * vA2 n p ≤ 4 * (p + 1) ^ 4 * ((2 ^ n) ^ 3 * (n + 1) ^ 3) :=
        SA2_mul_vA2_le_fixed_p_sharp n p
    _ ≤ 4 * (p + 1) ^ 4 * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by gcongr

theorem SA2_mul_vA2_sq_le_fixed_p (n p : ℕ) :
    SA2 n p * vA2 n p ^ 2 ≤ 16 * (p + 1) ^ 5 * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by
  have hS := SA2_le_fixed_p n p
  have hv := vA2_le_four_mul_prod n p
  calc SA2 n p * vA2 n p ^ 2
      ≤ ((p + 1) ^ 3 * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) * (4 * ((n + 1) * (p + 1))) ^ 2 := by gcongr
    _ = 16 * (p + 1) ^ 5 * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by ring

/-! ### All-`n` (including `n = 0`) indexed generation of `WireD.oracleCircD` -/

namespace D11G

open Exec Gen SLC Refined Refined.XC Refined.YGen RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/-- The fixed indexed bit-cost machine `P : IBC.Prog` generates the serialized gate list of
`WireD.oracleCircD` in time `O(SA2 n p * vA2 n p ^ 2)` for every `n, p : ℕ` (including `n = 0`)
and every operator-admissible input `AddrP.AdmW n p Uin`. -/
theorem genA2_time_oracleCircD_all_n :
    ∃ (P : IBC.Prog) (C : ℕ), ∀ (n p : ℕ)
      (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      AddrP.AdmW n p Uin →
      let D := WireD.oracleCircD n p (RS.rCh n p) Uin
        (WireBA.termSlotA n p (RS.rCh n p)) (WireBA.colSlotA n p (RS.rCh n p))
      Writes P (inU n p Uin)
        (serial (EvaluateBit.width (Bin.OW.width n p (RS.rCh n p)) D.gates.length) D.gates)
        (C * (SA2 n p * vA2 n p ^ 2)) := by
  have hF : F1bVYwH := GY.Block.step_of_three
    (fun Y a g => GY.Block.blockEntry Y a (GLM.oneWord g))
    (fun Y a g => GY.Block.blockEntry Y a (GC.gl g))
    (fun Y a g h => GY.Block.blockEntry Y a (GLM.pickWord g h))
    GY.Block.blockK (by
      intro Y F Zb H _ _ room
      refine ⟨?_, ?_, ?_⟩
      · intro a g L d
        exact GY.Block.block_entry_spec H room _ _ _ L d
          (fun ctx bounds t bd lt sz ok => GLM.data_bc1 a g H.tabOK bd lt sz ok)
      · intro a g L d
        exact GY.Block.block_entry_spec H room _ _ _ L d
          (fun ctx bounds t bd lt sz _ => GLM.data_bcE a g H.tabOK bd lt sz)
      · intro a g h L d
        exact GY.Block.block_entry_spec H room _ _ _ L d
          (fun ctx bounds t bd lt sz _ => GLM.data_bcH a g h H.tabOK bd lt sz))
  obtain ⟨Krow, hRD⟩ := row_gate_budget
  have core := AFIN2.coreInV2LH_A2 AFIN2.T2 (by decide)
  have hD : CoreInV2LHD BdA2 vA2 AFIN2.T2 :=
    ⟨core.hT, core.f1b, core.f1a, core.dec, core.ad, core.lv, core.chFit, core.nums, core.ltv,
      core.cost⟩
  have R := AFIN2.stW_SRB (AFINRow.genWRBb_A2 (by decide))
    _root_.LinearQuerySynthesis.Refined.WireRB.progRB_length
    _root_.LinearQuerySynthesis.Refined.WireRS.progRS_length
    _root_.LinearQuerySynthesis.Refined.WireRB.progRB_ok
  obtain ⟨Csz, hc⟩ := W11t.size_of_row_gates hRD
  have hStmt : GenStmtVD BdA2 vA2 W1m.STA W1m.SCA SRD W1m.SQ :=
    W11z.genOfVD4H_closed BdA2 vA2 AFIN2.T2 W1m.STA W1m.SCA SRD W1m.SQ hF hD
      AFIN2.stW_STA AFIN2.stW_SCA (srd_inputs4_verified _ (by decide) R) AFIN2.stW_SQ
      ⟨Csz + 3, fun n p Uin hA => by
        have h1 := hc n p Uin hA
        have h2 := W12h.size_lt_pow_vA2 Csz n p
        omega⟩
      W12r.chOffW_A2 W12l.zwProg_vA2
  obtain ⟨P, K, c, hP⟩ := hStmt
  refine ⟨P, 36 * K * Csz * (c + 1) ^ 2 + K, fun n p Uin hA => ?_⟩
  obtain ⟨h1, h2⟩ := hP n p Uin hA
  have hL := hc n p Uin hA
  have heq : GwGD W1m.STA W1m.SCA SRD W1m.SQ n p Uin =
      (WireD.oracleCircD n p (RS.rCh n p) Uin
        (WireBA.termSlotA n p (RS.rCh n p)) (WireBA.colSlotA n p (RS.rCh n p))).gates :=
    GwD_eq n p Uin
  rw [heq] at h1 h2 hL
  refine ⟨h1, h2.trans ?_⟩
  have hv : 1 ≤ vA2 n p := by unfold vA2; omega
  have hcB := cB_mul_le c (vA2 n p) hv
  have e1 : K * ((WireD.oracleCircD n p (RS.rCh n p) Uin (WireBA.termSlotA n p (RS.rCh n p))
      (WireBA.colSlotA n p (RS.rCh n p))).gates.length +
      HwGD W1m.STA W1m.SCA SRD W1m.SQ n p Uin) * cB (c * vA2 n p) ≤
      K * (Csz * SA2 n p) * (36 * (c + 1) ^ 2 * vA2 n p ^ 2) := by gcongr
  have e2 : K * (Csz * SA2 n p) * (36 * (c + 1) ^ 2 * vA2 n p ^ 2) =
      36 * K * Csz * (c + 1) ^ 2 * (SA2 n p * vA2 n p ^ 2) := by ring
  unfold BdA2
  nlinarith [e1, e2]

end D11G

end IBC

/-! ### All-`n` (including `n = 0`) gate count, indexed evaluation, and quantum channel bounds -/

namespace Refined

namespace WireD

open SLC Exec Bin

/-- Gate-count bound `O(SA2 n p)` for `WireD.oracleCircD` valid for every `n, p : ℕ`
(including `n = 0`). -/
theorem oracleCircD_table_all_n :
    ∃ K : ℕ, ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      (oracleCircD n p (RS.rCh n p) Uin
        (WireBA.termSlotA n p (RS.rCh n p)) (WireBA.colSlotA n p (RS.rCh n p))).gates.length ≤
        K * IBC.SA2 n p := by
  let K0 : ℕ := 2 * (32 * 11182 ^ 2 * 1800000 + 2)
  let KR : ℕ := 857359105744134400022488578
  refine ⟨98 * K0 + 10 ^ 27 + WireCA.KC + 98 * KR + 98 * K0 + 3, fun n p Uin => ?_⟩
  rw [oracleCircD_length]
  have e := H26_le_SA2 n p
  have hS := WireS.SA2_pos n p
  have g1 : (WireM.gates1 n p (RS.rCh n p) Uin).length ≤ K0 * (98 * IBC.SA2 n p) :=
    (gates1_H26_K n p Uin).trans (Nat.mul_le_mul_left K0 e)
  have gQ : (WireQ.circQ n p).length ≤ K0 * (98 * IBC.SA2 n p) :=
    (circQ_H26_K n p).trans (Nat.mul_le_mul_left K0 e)
  have gR : (WireRD.circRD n p (RS.rCh n p)).length ≤ KR * (98 * IBC.SA2 n p) :=
    (WireRD.circRD_H26_K n p).trans (Nat.mul_le_mul_left KR ((Nat.le_add_left _ _).trans e))
  have gC : (WireBA.colSlotA n p (RS.rCh n p)).circ.length ≤ WireCA.KC * IBC.SA2 n p :=
    WireCA.circCA_length_le_ch n p
  have hcube : (n + p + 1) ^ 3 ≤ IBC.SA2 n p := by
    have hn2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have hN : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow _ _ (Nat.two_pow_pos n)
    calc (n + p + 1) ^ 3 = (n + p + 1) * (n + p + 1) ^ 2 := by ring
      _ ≤ (2 ^ n + p) * (n + p + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 := by
        have h1 : 2 ^ n + p ≤ (2 ^ n) ^ 2 * (2 ^ n + p) := Nat.le_mul_of_pos_left _ hN
        exact Nat.mul_le_mul_right _ h1
      _ = IBC.SA2 n p := rfl
  have gT : (WireBA.termSlotA n p (RS.rCh n p)).circ.length ≤ 10 ^ 27 * IBC.SA2 n p :=
    (WireTA.circTA_rCh_le n p).trans (Nat.mul_le_mul_left _ hcube)
  generalize IBC.SA2 n p = S at *
  have e3 : (98 * K0 + 10 ^ 27 + WireCA.KC + 98 * KR + 98 * K0 + 3) * S =
      K0 * (98 * S) + 10 ^ 27 * S + WireCA.KC * S + KR * (98 * S) + K0 * (98 * S) + 3 * S := by
    ring
  rw [e3]
  omega

end WireD

namespace BitEval

open SLC Gen Exec RandomSubcubic Bin

/-- The oracle input width is at most `2^51 * SA2 n p` for every `n, p : ℕ` (including `n = 0`). -/
theorem width_le_SA2_all_n (n p : ℕ) : OW.width n p (RS.rCh n p) ≤ 2 ^ 51 * IBC.SA2 n p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hK := RS.KM_le 0 p (RS.rCh 0 p)
    have hA := RS.addrW_le 0 p (RS.rCh 0 p)
    have hJ0 : Prm.J 0 = 0 := by have := Prm.J_le 0; omega
    have hVe : WireM.V 0 p (RS.rCh 0 p) =
        16384 * (0 + p + 1) + (p + 97 + 2 * Nat.clog 2 (16384 * (0 + p + 1))) := rfl
    have hcl : Nat.clog 2 (16384 * (0 + p + 1)) ≤ 16384 * (0 + p + 1) :=
      Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
    have hV : WireM.V 0 p (RS.rCh 0 p) ≤ 49250 * (p + 1) := by rw [hVe]; omega
    have hS0 : IBC.SA2 0 p = (p + 1) ^ 3 := by unfold IBC.SA2; ring
    have hp1 : p + 1 ≤ (p + 1) ^ 3 := Nat.le_self_pow (by norm_num) (p + 1)
    show OW.KM 0 p (RS.rCh 0 p) + (OW.jW 0 + 3 + OW.locW 0 p + Prm.J 0 * OW.gW 0 p) ≤
      2 ^ 51 * IBC.SA2 0 p
    rw [hJ0, zero_mul, hS0]
    have e51 : (2 : ℕ) ^ 51 = 2251799813685248 := by norm_num
    rw [e51]
    omega
  · exact width_le_SA2 n p hn

/-- Single-bit indexed evaluation correctness and `O(SA2 n p * vA2 n p)` cost for
`WireD.oracleCircD` valid for every `n, p : ℕ` (including `n = 0`). -/
theorem evalA2_bound_oracleCircD_all_n :
    ∃ (Ksz Keval : ℕ), ∀ (n p : ℕ)
      (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      AddrP.AdmW n p Uin →
      let D := WireD.oracleCircD n p (RS.rCh n p) Uin
        (WireBA.termSlotA n p (RS.rCh n p)) (WireBA.colSlotA n p (RS.rCh n p))
      D.gates.length ≤ Ksz * IBC.SA2 n p ∧
      ∀ a, (evalA2 D a).val = OWA.oracleBitWireA n p (RS.rCh n p) Uin a ∧
        (evalA2 D a).cost ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p) := by
  obtain ⟨Ksz, hKsz⟩ := WireD.oracleCircD_table_all_n
  let CA : ℕ := 2 ^ 51
  refine ⟨Ksz, 9 * (CA + Ksz + 4) * (CA + Ksz), fun n p Uin hA => ?_⟩
  let D := WireD.oracleCircD n p (RS.rCh n p) Uin
    (WireBA.termSlotA n p (RS.rCh n p)) (WireBA.colSlotA n p (RS.rCh n p))
  have hG : D.gates.length ≤ Ksz * IBC.SA2 n p := hKsz n p Uin
  have hwf : WF (OW.width n p (RS.rCh n p)) D.gates :=
    WireD.oracleCircD_WF (WireBA.termSlotA_specW n p _) (WireBA.colSlotA_specW n p _) hA
  have hout : D.out = OW.width n p (RS.rCh n p) + D.gates.length - 1 :=
    WireD.oracleCircD_out _ _
  have hpos : 0 < D.gates.length := by
    dsimp only [D]
    rw [WireD.oracleCircD_length]
    omega
  refine ⟨hG, fun a => ?_⟩
  obtain ⟨hval, hcost⟩ := evalA2_spec D hwf hout hpos a
  refine ⟨hval.trans (WireD.circuitD_answer hA a), ?_⟩
  have hA_le : OW.width n p (RS.rCh n p) ≤ CA * IBC.SA2 n p := width_le_SA2_all_n n p
  have hS : 1 ≤ IBC.SA2 n p := WireS.SA2_pos n p
  have hsum : OW.width n p (RS.rCh n p) + D.gates.length + 1 ≤ (CA + Ksz + 1) * IBC.SA2 n p := by
    have e : (CA + Ksz + 1) * IBC.SA2 n p = CA * IBC.SA2 n p + Ksz * IBC.SA2 n p + IBC.SA2 n p := by
      ring
    omega
  have hwv : EvaluateBit.width (OW.width n p (RS.rCh n p)) D.gates.length ≤
      (CA + Ksz + 1 + 3) * IBC.vA2 n p := fieldWidth_le n p _ _ _ hsum
  have hw3 : 3 ≤ EvaluateBit.width (OW.width n p (RS.rCh n p)) D.gates.length := by
    unfold EvaluateBit.width; omega
  exact cost_arith hcost hA_le hG hwv hw3

end BitEval

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA RandomSubcubic

/-- All-`n` (including `n = 0`) quantum circuit and channel accuracy guarantees wired directly
to `WireD.oracleCircD`, with the weaker query, elementary-gate, `QA1` qubit, and address-buffer
bounds. -/
theorem refined_wire_sharp_channel_addr_D_all_n (n p : ℕ) :
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧
      EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.looks (amp3Ops dW os) = 3 * EOps.looks os ∧
      EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * QA1 n p ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * QA1 n p ∧
      OW.width n p (rCh n p) ≤ 2 ^ 45 * QA1 n p ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
        o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        let D := WireD.oracleCircD n p (rCh n p) Uin
          (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
        (∀ a, D.eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
              (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
              (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, inp, dW, aw, hlk, hg, hq, -, hcode, hsel, hresp, hlook,
    hU⟩ := refined_wire_compiled_ref_addr_wA n p (rCh n p)
  have hgW := gatesWR_lin n p (rCh n p)
  have hqW := qubitsW_lin n p (rCh n p)
  have hY := Y0_ch_le n p
  have hJ := Prm.J_le n
  have hlk3 := looks_amp3Ops dW os
  have hg3 := gates_amp3Ops dW os
  have hw3 := card_ampW dW
  have hwA1 := refined_width_le_A1 n p
  have haw : OW.width n p (rCh n p) ≤ Fintype.card (CW W (OW.KM n p (rCh n p)) A) := by
    simpa using Fintype.card_le_of_embedding aw
  obtain ⟨B, hB⟩ : ∃ B, (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) = B := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, rCh n p * Nat.clog 2 (Prm.L n p + 1) = R := ⟨_, rfl⟩
  have hYB : (Prm.J n + 1) * Y0 n p (rCh n p) ≤ 128 * B := by
    rw [← hB]
    calc (Prm.J n + 1) * Y0 n p (rCh n p)
        ≤ (Prm.J n + 1) * (128 * ((n + 1) * Prm.L n p + (n + p + 1))) :=
          Nat.mul_le_mul_left _ hY
      _ = 128 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) := by ring
  rw [hR] at hgW
  have hg1 : EOps.gates os ≤ 2 ^ 50 * B + 5484 * R := by
    have e : 2 ^ 50 * B = 2 ^ 43 * (128 * B) := by ring
    rw [e]
    calc EOps.gates os ≤ 2 ^ 43 * ((Prm.J n + 1) * Y0 n p (rCh n p)) + 5484 * R := hg.trans hgW
      _ ≤ 2 ^ 43 * (128 * B) + 5484 * R := by gcongr
  have hq1 : Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 32 * B := by
    have e : 2 ^ 32 * B = 2 ^ 25 * (128 * B) := by ring
    rw [e]
    calc Fintype.card (CW W (OW.KM n p (rCh n p)) A)
        ≤ 2 ^ 25 * ((Prm.J n + 1) * Y0 n p (rCh n p)) := hq.trans hqW
      _ ≤ 2 ^ 25 * (128 * B) := by gcongr
  have hB1 : 1 ≤ B := by
    rw [← hB]
    exact Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hg3_le : EOps.gates (amp3Ops dW os) ≤ 2 ^ 52 * B + 16452 * R := by
    have e1 : (2 : ℕ) ^ 52 = 4503599627370496 := by norm_num
    have e2 : (2 : ℕ) ^ 50 = 1125899906842624 := by norm_num
    have e3 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    rw [e1]; rw [e2] at hg1; rw [e3] at hq1; omega
  have hq3_le : Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 34 * B := by
    have e1 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
    have e3 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    rw [e1]; rw [e3] at hq1; omega
  -- convert B, R bounds into QA1 and (n + p + 1)^3 bounds
  obtain ⟨m, hm⟩ : ∃ m, n + p + 1 = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hJ1 : Prm.J n + 1 ≤ 180 * m := by omega
  have hcl : Nat.clog 2 (n + 1) ≤ n :=
    Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := n); omega)
  have hcJ : Prm.cJ n ≤ 8 + Nat.clog 2 (n + 1) := by
    unfold Prm.cJ
    apply Nat.clog_le_of_le_pow
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) _
    rw [pow_add]; omega
  have hL : Prm.L n p ≤ 18 * m := by
    unfold Prm.L
    have : (p + 10 + Prm.cJ n) / 2 ≤ p + 10 + Prm.cJ n := Nat.div_le_self _ _
    omega
  have hmm : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
  have hm23 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm1 (by norm_num)
  have hBm : B ≤ 3420 * m ^ 3 := by
    rw [← hB]
    have h1 : (n + 1) * Prm.L n p ≤ m * (18 * m) := Nat.mul_le_mul (by omega) hL
    have e1 : m * (18 * m) = 18 * m ^ 2 := by ring
    have h2 : (n + 1) * Prm.L n p + (n + p + 1) ≤ 19 * m ^ 2 := by omega
    have h3 := Nat.mul_le_mul hJ1 h2
    have e2 : 180 * m * (19 * m ^ 2) = 3420 * m ^ 3 := by ring
    omega
  have hRm : R ≤ 2286 * m ^ 2 := by
    rw [← hR]
    have h1 : rCh n p ≤ 127 * m := by have := rCh_le n p; omega
    have h2 : Nat.clog 2 (Prm.L n p + 1) ≤ 18 * m :=
      (Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := Prm.L n p); omega)).trans hL
    have h3 := Nat.mul_le_mul h1 h2
    have e : 127 * m * (18 * m) = 2286 * m ^ 2 := by ring
    omega
  obtain ⟨Q, hQe⟩ : ∃ Q, QA1 n p = Q := ⟨_, rfl⟩
  have hQe' : (n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)) = Q := hQe
  rw [hB, hQe'] at hwA1
  obtain ⟨M2, hM2⟩ : ∃ M2, m ^ 2 = M2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M3, m ^ 3 = M3 := ⟨_, rfl⟩
  rw [hM2] at hRm hm23
  rw [hM3] at hBm hm23
  have e32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have e34 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
  have e45 : (2 : ℕ) ^ 45 = 35184372088832 := by norm_num
  have e47 : (2 : ℕ) ^ 47 = 140737488355328 := by norm_num
  have e50 : (2 : ℕ) ^ 50 = 1125899906842624 := by norm_num
  have e52 : (2 : ℕ) ^ 52 = 4503599627370496 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  rw [e32] at hq1 hwA1
  rw [e34] at hq3_le
  rw [e45] at hwA1
  rw [e50] at hg1
  rw [e52] at hg3_le
  have hG : EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 := by rw [hm, hM3, e64]; omega
  have hG3 : EOps.gates (amp3Ops dW os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 := by rw [hm, hM3, e64]; omega
  have hC : Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * QA1 n p := by
    rw [hQe, e45]; omega
  have hC3 : Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * QA1 n p := by
    rw [hQe, e47]; omega
  have hWd : OW.width n p (rCh n p) ≤ 2 ^ 45 * QA1 n p := by rw [hQe, e45]; omega
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, hlk, by rw [hlk]; omega,
    hlk3, hG, hG3, hC, hC3, hWd, mem_amp3Ops dW os, hsel, hresp, hlook,
    fun U Uin hU' => ?_⟩
  have hA : AddrP.AdmW n p Uin := ⟨U, hU'⟩
  have hval : ∀ a, (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p))
      (WireBA.colSlotA n p (rCh n p))).eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a :=
    fun a => WireD.circuitD_answer hA a
  have heqQ : (fun z => (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p))
      (WireBA.colSlotA n p (rCh n p))).eval (sel z)) =
      (fun z => Bin.OWA.oracleBitWireA n p (rCh n p) Uin (sel z)) :=
    funext fun z => hval (sel z)
  refine ⟨hval, ?_⟩
  rw [heqQ]
  set G := qWord (W := W) (K := OW.KM n p (rCh n p)) (A := A)
    (fun z => Bin.OWA.oracleBitWireA n p (rCh n p) Uin (sel z)) with hGdef
  have hcs : ∀ a, (dataSplit dW).symm (a, 0) =
      (cleanSt (inp a) : St (CW W (OW.KM n p (rCh n p)) A)) :=
    fun a => funext fun x => by rw [dataSplit_symm_zero, hcode]
  have hblk : (cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) =
      Matrix.of fun a a' => EOps.eval G os (cleanSt (inp a)) (cleanSt (inp a')) := by
    rw [cleanJ_mul_cleanV]
    ext a a'
    simp only [Matrix.of_apply, hcs]
  have hB8 : ‖(cleanJ dW)ᴴ * cleanV dW (EOps.eval G os) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [hblk]
    exact (hU U Uin hU').trans (err_le_chA n p (rCh n p) le_rfl)
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  have hVi : (cleanV dW (EOps.eval G os))ᴴ * cleanV dW (EOps.eval G os) = 1 :=
    cleanV_isometry dW (EOps.eval_mem_unitaryGroup G os)
  have hD := channel_error_le_four_mul (cleanV dW (EOps.eval G os)) hVi 0 U
    (α := (1 / 2 : ℝ) ^ p / 4) (by rw [workspaceKraus_cleanV]; exact hB8.trans (by linarith))
  have e4 : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e4] at hD
  refine ⟨hD, ?_⟩
  have hcl0 := amp3_clean dW G os U.2 hB8
  have hs2 : Real.sqrt 2 ≤ 2 := sqrt_two_le_two
  have hcl : ‖cleanV (dWA dW) (EOps.eval (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os)) -
      cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
    refine hcl0.trans ?_
    calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ p / 8) ≤ 2 * 2 * ((1 / 2 : ℝ) ^ p / 8) := by gcongr
      _ = (1 / 2 : ℝ) ^ p / 2 := by ring
  refine ⟨hcl, ?_⟩
  have hV := cleanV_isometry (dWA dW) (EOps.eval_mem_unitaryGroup
    (fun t y => G t (y ∘ Sum.inl)) (amp3Ops dW os))
  have hJU : (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))ᴴ *
      (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) = 1 := by
    have hUU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using U.2.1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cleanJ (dWA dW))ᴴ,
      cleanJ_isometry (dWA dW), Matrix.one_mul, hUU]
  have h := isometric_channel_error (norm_le_one_of_isometry hV) (norm_le_one_of_isometry hJU) hcl
  have e3 : 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p := by ring
  rw [e3] at h
  exact h

/-! ### Unified public lookup-based endpoint with weaker bounds -/

/-- **Unified lookup-based endpoint with weaker bounds (all `n, p : ℕ`, including `n = 0`, under the
operator-norm promise `‖Uin - U‖ ≤ Prm.tolW n p`)**:
one fixed deep-embedded indexed bit-cost machine `P : IBC.Prog` emitting the serialized Boolean
oracle `D.gates`, one existentially chosen target-independent elementary `{H, T, T†, CNOT}`
quantum circuit `os` per `(n, p)` (requiring no rotation-synthesis hypothesis; uniform
polynomial-time `IBC` generation of the quantum gate list jointly wired to `WireD.oracleCircD`
is proved in `UniformDBridge.lean` by `Refined.RS.GenA2.thm_main_gen_D`), and one Boolean
circuit `D = WireD.oracleCircD ...` satisfying the existential quantum clauses and classical
`IBC` writer bounds listed below:
* `O(n + 1)` queries (`3×` for the clean/joint variant), `O((n + p + 1)^3)` elementary gates,
  `O(QA1 n p)` total qubits, and address buffer of `OW.width ≤ O(QA1 n p)` wires disjoint from
  the response wire;
* indexed machine generation of the serialized gate list of `D` in `O(SA2 * vA2^2) ≤ O(N^4 (n+p+1)^5)`
  bit operations, with the emitted tape directly evaluated by `BitEval.evalBits`;
* Boolean circuit size `O(SA2) ≤ O(N^4 (n+p+1)^3)` and single-bit indexed evaluation time
  `O(SA2 * vA2) ≤ O(N^4 (n+p+1)^4)`;
* all three quantum output accuracy guarantees (discarded-workspace diamond error `2^{-p}`,
  clean-isometry operator error `2^{-p}/2`, joint-channel diamond error `2^{-p}`). -/
theorem thm_main_optionR_unified :
    ∃ (P : IBC.Prog) (Cgen Ksz Keval : ℕ), ∀ n p : ℕ,
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧
      EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.looks (amp3Ops dW os) = 3 * EOps.looks os ∧
      EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * QA1 n p ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * QA1 n p ∧
      OW.width n p (rCh n p) ≤ 2 ^ 45 * QA1 n p ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
        o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        let D := WireD.oracleCircD n p (rCh n p) Uin
          (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
        IBC.Writes P (IBC.inU n p Uin)
          (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
          (Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2)) ∧
        (P.run (IBC.St.init (IBC.inU n p Uin))).cost ≤
          (16 * Cgen) * ((2 ^ n) ^ 4 * (n + p + 1) ^ 5) ∧
        (∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
          D.gates.length (List.ofFn a) (P.run (IBC.St.init (IBC.inU n p Uin))).val.out =
            BitEval.evalA2 D a) ∧
        (∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
          (BitEval.evalA2 D a).cost ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p) ∧
          (BitEval.evalA2 D a).cost ≤ (4 * Keval) * ((2 ^ n) ^ 4 * (n + p + 1) ^ 4)) ∧
        D.gates.length ≤ Ksz * IBC.SA2 n p ∧
        D.gates.length ≤ Ksz * ((2 ^ n) ^ 4 * (n + p + 1) ^ 3) ∧
        (∀ a, D.eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
              (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
              (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨P, Cgen, hGen⟩ := IBC.D11G.genA2_time_oracleCircD_all_n
  obtain ⟨Ksz, Keval, hEval⟩ := BitEval.evalA2_bound_oracleCircD_all_n
  refine ⟨P, Cgen, Ksz, Keval, fun n p => ?_⟩
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, hQ⟩ := refined_wire_sharp_channel_addr_D_all_n n p
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, fun U Uin hU => ?_⟩
  have hA : AddrP.AdmW n p Uin := ⟨U, hU⟩
  have hW := hGen n p Uin hA
  obtain ⟨hG, hEv⟩ := hEval n p Uin hA
  obtain ⟨hval, hdisc, hclean, hjoint⟩ := hQ U Uin hU
  refine ⟨hW, ?_, fun a => congrArg (BitEval.evalBits _ _ (List.ofFn a)) hW.1,
    fun a => ⟨(hEv a).1, (hEv a).2, ?_⟩, hG, ?_, hval, hdisc, hclean, hjoint⟩
  · calc (P.run (IBC.St.init (IBC.inU n p Uin))).cost
        ≤ Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2) := hW.2
      _ ≤ Cgen * (16 * ((2 ^ n) ^ 4 * (n + p + 1) ^ 5)) :=
        Nat.mul_le_mul_left Cgen (IBC.SA2_mul_vA2_sq_le_A1 n p)
      _ = (16 * Cgen) * ((2 ^ n) ^ 4 * (n + p + 1) ^ 5) := by ring
  · calc (BitEval.evalA2 _ a).cost
        ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p) := (hEv a).2
      _ ≤ Keval * (4 * ((2 ^ n) ^ 4 * (n + p + 1) ^ 4)) :=
        Nat.mul_le_mul_left Keval (IBC.SA2_mul_vA2_le_A1 n p)
      _ = (4 * Keval) * ((2 ^ n) ^ 4 * (n + p + 1) ^ 4) := by ring
  · exact hG.trans (Nat.mul_le_mul_left Ksz (IBC.SA2_le_A1 n p))

/-- **Unified lookup-based endpoint with weaker bounds at the `τ / (2N)` coordinate input promise
(all `n, p : ℕ`, including `n = 0`)**: every clause of `thm_main_optionR_unified` holds
for every dyadic input `Uin` whose real and imaginary coordinates each approximate `U`
within `Prm.tauMs n p / (2 * 2^n)`. -/
theorem thm_main_optionR_coord_tau :
    ∃ (P : IBC.Prog) (Cgen Ksz Keval : ℕ), ∀ n p : ℕ,
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os = 26 * Prm.J n + 106 ∧
      EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.looks (amp3Ops dW os) = 3 * EOps.looks os ∧
      EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * QA1 n p ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * QA1 n p ∧
      OW.width n p (rCh n p) ≤ 2 ^ 45 * QA1 n p ∧
      (∀ o ∈ amp3Ops dW os, (∃ e, o = EOp.g e) ∨
        ∃ t tgt, EOp.look t tgt ∈ os ∧ o = EOp.look t (tgt.trans inlEmb)) ∧
      (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
      (∀ o ∈ os, (∃ e, o = EOp.g e) ∨
        o = EOp.look () (respEmb W (OW.KM n p (rCh n p)) A)) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
        let D := WireD.oracleCircD n p (rCh n p) Uin
          (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
        IBC.Writes P (IBC.inU n p Uin)
          (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
          (Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2)) ∧
        (P.run (IBC.St.init (IBC.inU n p Uin))).cost ≤
          (16 * Cgen) * ((2 ^ n) ^ 4 * (n + p + 1) ^ 5) ∧
        (∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
          D.gates.length (List.ofFn a) (P.run (IBC.St.init (IBC.inU n p Uin))).val.out =
            BitEval.evalA2 D a) ∧
        (∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
          (BitEval.evalA2 D a).cost ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p) ∧
          (BitEval.evalA2 D a).cost ≤ (4 * Keval) * ((2 ^ n) ^ 4 * (n + p + 1) ^ 4)) ∧
        D.gates.length ≤ Ksz * IBC.SA2 n p ∧
        D.gates.length ≤ Ksz * ((2 ^ n) ^ 4 * (n + p + 1) ^ 3) ∧
        (∀ a, D.eval a = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
              (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
              (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨P, Cgen, Ksz, Keval, hU⟩ := thm_main_optionR_unified
  refine ⟨P, Cgen, Ksz, Keval, fun n p => ?_⟩
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, hbody⟩ := hU n p
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, fun U Uin hcoord => hbody U Uin
      ((Prm.coordinate_paper_operator (U := U) (X := Uin) hcoord).1.trans (Prm.tauMs_le_tolW n p))⟩

/-- **Fixed-accuracy corollary (`O_p(N^3 (n + 1)^4)`, all `n : ℕ`, including `n = 0`)**:
for every fixed accuracy parameter `p : ℕ`, there exist constants `Cgen_p, Ksz_p, Keval_p`
such that for every `n : ℕ` and every input meeting the `τ / (2N)` coordinate promise,
the single fixed machine `P` writes the gate list of `WireD.oracleCircD` in at most
`Cgen_p * (N^3 (n + 1)^4)` indexed bit operations, single-bit evaluation costs at most
`Keval_p * (N^3 (n + 1)^4)` bit operations, and the Boolean gate count is at most
`Ksz_p * (N^3 (n + 1)^2)`, together with all quantum and address-buffer guarantees. -/
theorem thm_main_optionR_fixed_p :
    ∃ P : IBC.Prog, ∀ p : ℕ, ∃ Cgen_p Ksz_p Keval_p : ℕ, ∀ n : ℕ,
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.looks (amp3Ops dW os) = 3 * EOps.looks os ∧
      EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * QA1 n p ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * QA1 n p ∧
      OW.width n p (rCh n p) ≤ 2 ^ 45 * QA1 n p ∧
      (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
        let D := WireD.oracleCircD n p (rCh n p) Uin
          (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
        IBC.Writes P (IBC.inU n p Uin)
          (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
          (Cgen_p * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) ∧
        (∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
          D.gates.length (List.ofFn a) (P.run (IBC.St.init (IBC.inU n p Uin))).val.out =
            BitEval.evalA2 D a) ∧
        (∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
          (BitEval.evalA2 D a).cost ≤ Keval_p * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) ∧
        D.gates.length ≤ Ksz_p * ((2 ^ n) ^ 3 * (n + 1) ^ 2) ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
              (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
              (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨P, Cgen, Ksz, Keval, hAll⟩ := thm_main_optionR_coord_tau
  refine ⟨P, fun p => ⟨Cgen * (16 * (p + 1) ^ 5), Ksz * (p + 1) ^ 3, Keval * (4 * (p + 1) ^ 4),
    fun n => ?_⟩⟩
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, -, h2, h3, h4, h5, h6, h7, h8, -, h10, h11, -,
    hbody⟩ := hAll n p
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, h2, h3, h4, h5, h6, h7, h8, h10, h11,
    fun U Uin hcoord => ?_⟩
  obtain ⟨hW, -, hbits, hEv, hG, -, -, hdisc, hclean, hjoint⟩ := hbody U Uin hcoord
  refine ⟨hW.mono ?_, hbits, fun a => ⟨(hEv a).1, ?_⟩, ?_, hdisc, hclean, hjoint⟩
  · calc Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2)
        ≤ Cgen * (16 * (p + 1) ^ 5 * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) :=
          Nat.mul_le_mul_left Cgen (IBC.SA2_mul_vA2_sq_le_fixed_p n p)
      _ = Cgen * (16 * (p + 1) ^ 5) * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by ring
  · calc (BitEval.evalA2 _ a).cost
        ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p) := (hEv a).2.1
      _ ≤ Keval * (4 * (p + 1) ^ 4 * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) :=
          Nat.mul_le_mul_left Keval (IBC.SA2_mul_vA2_le_fixed_p n p)
      _ = Keval * (4 * (p + 1) ^ 4) * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by ring
  · calc (WireD.oracleCircD n p (rCh n p) Uin (WireBA.termSlotA n p (rCh n p))
          (WireBA.colSlotA n p (rCh n p))).gates.length
        ≤ Ksz * IBC.SA2 n p := hG
      _ ≤ Ksz * ((p + 1) ^ 3 * ((2 ^ n) ^ 3 * (n + 1) ^ 2)) :=
          Nat.mul_le_mul_left Ksz (IBC.SA2_le_fixed_p n p)
      _ = Ksz * (p + 1) ^ 3 * ((2 ^ n) ^ 3 * (n + 1) ^ 2) := by ring

/-- **`1 ≤ n` lookup-based wrapper for the weaker bounds directly from `queried_generator_for_every_operator_input`**:
matches the Appendix A input model (`n ≥ 1`) directly on top of the existing
`Refined.RS.queried_generator_for_every_operator_input` declaration. -/
theorem thm_main_optionR_of_queried_generator :
    ∃ (P : IBC.Prog) (Cgen Ksz Keval : ℕ), ∀ n p : ℕ, 1 ≤ n →
    ∃ (W A : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype A) (_ : DecidableEq A)
      (os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A)))
      (sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
        Fin (OW.width n p (rCh n p)) → ZMod 2)
      (dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A)
      (aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A),
      EOps.looks os ≤ 4680 * n + 106 ∧
      EOps.looks (amp3Ops dW os) = 3 * EOps.looks os ∧
      EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      EOps.gates (amp3Ops dW os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * QA1 n p ∧
      Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * QA1 n p ∧
      OW.width n p (rCh n p) ≤ 2 ^ 45 * QA1 n p ∧
      (∀ (x : St (CW W (OW.KM n p (rCh n p)) A)) (u : Fin (OW.width n p (rCh n p))),
        sel (addrOf x) u = x (aw u)) ∧
      (∀ u, aw u ≠ respW W (OW.KM n p (rCh n p)) A) ∧
      ∀ (U : unitaryGroup (Fin (2 ^ n)) ℂ)
        (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
        (∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n)) →
        let D := WireD.oracleCircD n p (rCh n p) Uin
          (WireBA.termSlotA n p (rCh n p)) (WireBA.colSlotA n p (rCh n p))
        IBC.Writes P (IBC.inU n p Uin)
          (IBC.serial (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length) D.gates)
          (Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2)) ∧
        (P.run (IBC.St.init (IBC.inU n p Uin))).cost ≤
          (16 * Cgen) * ((2 ^ n) ^ 4 * (n + p + 1) ^ 5) ∧
        (P.run (IBC.St.init (IBC.inU n p Uin))).cost ≤
          (16 * Cgen * (p + 1) ^ 5) * ((2 ^ n) ^ 3 * (n + 1) ^ 4) ∧
        (∀ a, BitEval.evalBits (EvaluateBit.width (OW.width n p (rCh n p)) D.gates.length)
          D.gates.length (List.ofFn a) (P.run (IBC.St.init (IBC.inU n p Uin))).val.out =
            BitEval.evalA2 D a) ∧
        (∀ a, (BitEval.evalA2 D a).val = Bin.OWA.oracleBitWireA n p (rCh n p) Uin a ∧
          (BitEval.evalA2 D a).cost ≤ Keval * (IBC.SA2 n p * IBC.vA2 n p)) ∧
        D.gates.length ≤ Ksz * IBC.SA2 n p ∧
        Channels.HasDiscardedWorkspaceError
          (cleanV dW (EOps.eval (qWord fun z => D.eval (sel z)) os))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) ∧
        ‖cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
              (amp3Ops dW os)) -
            cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ p / 2 ∧
        Channels.DiamondNormLE
          (Channels.conjMap (cleanV (dWA dW) (EOps.eval
              (fun t y => qWord (fun z => D.eval (sel z)) t (y ∘ Sum.inl))
              (amp3Ops dW os))) -
            Channels.conjMap (cleanJ (dWA dW) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨P, Cgen, Ksz, Keval, hQG⟩ := queried_generator_for_every_operator_input
  refine ⟨P, Cgen, Ksz, Keval, fun n p hn => ?_⟩
  obtain ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, hlk0, hlk, hg, hq, hlk30, -, hg3, hq3, -,
    hsel, hresp, -, hU⟩ := hQG n p hn
  have hw := refined_width_le_A1 n p
  have haw : OW.width n p (rCh n p) ≤ Fintype.card (CW W (OW.KM n p (rCh n p)) A) := by
    simpa using Fintype.card_le_of_embedding aw
  obtain ⟨m, hm⟩ : ∃ m, n + p + 1 = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hJ1 : Prm.J n + 1 ≤ 180 * m := by have := Prm.J_le n; omega
  have hcl : Nat.clog 2 (n + 1) ≤ n :=
    Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := n); omega)
  have hcJ : Prm.cJ n ≤ 8 + Nat.clog 2 (n + 1) := by
    unfold Prm.cJ
    apply Nat.clog_le_of_le_pow
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) _
    rw [pow_add]; have := Prm.J_le n; omega
  have hL : Prm.L n p ≤ 18 * m := by
    unfold Prm.L
    have : (p + 10 + Prm.cJ n) / 2 ≤ p + 10 + Prm.cJ n := Nat.div_le_self _ _
    omega
  have hmm : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
  have hm23 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm1 (by norm_num)
  have hB : (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) ≤ 3420 * m ^ 3 := by
    have h1 : (n + 1) * Prm.L n p ≤ m * (18 * m) := Nat.mul_le_mul (by omega) hL
    have e1 : m * (18 * m) = 18 * m ^ 2 := by ring
    have h2 : (n + 1) * Prm.L n p + (n + p + 1) ≤ 19 * m ^ 2 := by omega
    have h3 := Nat.mul_le_mul hJ1 h2
    have e2 : 180 * m * (19 * m ^ 2) = 3420 * m ^ 3 := by ring
    omega
  have hR : rCh n p * Nat.clog 2 (Prm.L n p + 1) ≤ 2286 * m ^ 2 := by
    have h1 : rCh n p ≤ 127 * m := by have := rCh_le n p; omega
    have h2 : Nat.clog 2 (Prm.L n p + 1) ≤ 18 * m :=
      (Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := Prm.L n p); omega)).trans hL
    have h3 := Nat.mul_le_mul h1 h2
    have e : 127 * m * (18 * m) = 2286 * m ^ 2 := by ring
    omega
  obtain ⟨B, hBe⟩ : ∃ B, (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) = B := ⟨_, rfl⟩
  obtain ⟨R, hRe⟩ : ∃ R, rCh n p * Nat.clog 2 (Prm.L n p + 1) = R := ⟨_, rfl⟩
  obtain ⟨Q, hQe⟩ : ∃ Q, QA1 n p = Q := ⟨_, rfl⟩
  have hQe' : (n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)) = Q := hQe
  rw [hBe] at hB hg hq hg3 hq3 hw
  rw [hRe] at hR hg hg3
  rw [hQe'] at hw
  obtain ⟨M2, hM2⟩ : ∃ M2, m ^ 2 = M2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M3, m ^ 3 = M3 := ⟨_, rfl⟩
  rw [hM2] at hR hm23
  rw [hM3] at hB hm23
  have e32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have e34 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
  have e45 : (2 : ℕ) ^ 45 = 35184372088832 := by norm_num
  have e47 : (2 : ℕ) ^ 47 = 140737488355328 := by norm_num
  have e50 : (2 : ℕ) ^ 50 = 1125899906842624 := by norm_num
  have e52 : (2 : ℕ) ^ 52 = 4503599627370496 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  rw [e32] at hq hw
  rw [e34] at hq3
  rw [e45] at hw
  rw [e50] at hg
  rw [e52] at hg3
  have hG : EOps.gates os ≤ 2 ^ 64 * (n + p + 1) ^ 3 := by rw [hm, hM3, e64]; omega
  have hG3 : EOps.gates (amp3Ops dW os) ≤ 2 ^ 64 * (n + p + 1) ^ 3 := by rw [hm, hM3, e64]; omega
  have hC : Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 45 * QA1 n p := by
    rw [hQe, e45]; omega
  have hC3 : Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 47 * QA1 n p := by
    rw [hQe, e47]; omega
  have hWd : OW.width n p (rCh n p) ≤ 2 ^ 45 * QA1 n p := by rw [hQe, e45]; omega
  have hlk3 : EOps.looks (amp3Ops dW os) = 3 * EOps.looks os := by rw [hlk30, hlk0]; ring
  refine ⟨W, A, iW, jW, iA, jA, os, sel, dW, aw, hlk, hlk3, hG, hG3, hC, hC3, hWd, hsel, hresp,
    fun U Uin hcoord => ?_⟩
  have htol : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p :=
    (Prm.coordinate_paper_operator (U := U) (X := Uin) hcoord).1.trans (Prm.tauMs_le_tolW n p)
  obtain ⟨⟨hW, hbits⟩, hEv, -, hsz, -, hdisc, hclean, hjoint⟩ := (hU U).1 Uin htol
  refine ⟨hW, ?_, ?_, hbits, hEv, hsz, hdisc, hclean, hjoint⟩
  · calc (P.run (IBC.St.init (IBC.inU n p Uin))).cost
        ≤ Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2) := hW.2
      _ ≤ Cgen * (16 * ((2 ^ n) ^ 4 * (n + p + 1) ^ 5)) :=
        Nat.mul_le_mul_left Cgen (IBC.SA2_mul_vA2_sq_le_A1 n p)
      _ = (16 * Cgen) * ((2 ^ n) ^ 4 * (n + p + 1) ^ 5) := by ring
  · calc (P.run (IBC.St.init (IBC.inU n p Uin))).cost
        ≤ Cgen * (IBC.SA2 n p * IBC.vA2 n p ^ 2) := hW.2
      _ ≤ Cgen * (16 * (p + 1) ^ 5 * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) :=
        Nat.mul_le_mul_left Cgen (IBC.SA2_mul_vA2_sq_le_fixed_p n p)
      _ = (16 * Cgen * (p + 1) ^ 5) * ((2 ^ n) ^ 3 * (n + 1) ^ 4) := by ring

end RS

end Refined

end LinearQuerySynthesis
