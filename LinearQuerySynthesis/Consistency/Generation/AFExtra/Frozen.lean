import LinearQuerySynthesis.Consistency.Generation.AFExtra.A1Final
import LinearQuerySynthesis.Consistency.Generation.AFExtra.A2Final
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowTotal
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowBounds
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout

namespace LinearQuerySynthesis.IBC
open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- The deterministic generator with its target machine-cost and output specification. -/
theorem A1_gen : ∃ (P : Prog) (K c k : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    (P.run (St.init (inU n p Uin))).val.out =
      serial (EvaluateBit.width (Aw n p) (Gw n p Uin).length) (Gw n p Uin) ∧
    (P.run (St.init (inU n p Uin))).cost ≤
      K * ((Gw n p Uin).length + Hw n p Uin) * cB (c * Prm.Tb n p) +
        K * (p + 1) ^ k * ((2 ^ n) ^ 3 * (n + 1) ^ 4) :=
  AFIN.A1_gen_final

/-- The deterministic generator with its target machine-cost and output specification. -/
theorem genA2_time_oracleCircB :
    GenTimeA2 (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireB.oracleCircB n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) :=
  AFIN2.genA2_time_oracleCircB_of_open (AFINRow.genWRBb_A2 (by decide)) Refined.WireRB.progRB_length Refined.WireRS.progRS_length Refined.WireRB.progRB_ok Refined.WireRB.xletsSize_progRB_le ⟨_, Refined.WireRB.circRB_le_ch⟩

theorem compileA1_time : GenTimeA1 Aw Gw := by
  obtain ⟨P, K, c, k, hP⟩ := LinearQuerySynthesis.IBC.A1_gen
  obtain ⟨CH, kH, hH, -⟩ := LinearQuerySynthesis.IBC.W1k.Hw_le
  obtain ⟨CG, hG⟩ := Refined.BitEval.A1_gates_cube
  refine ⟨P, K * (CG + CH) * (4 * (2 * c + 1) ^ 2) + K, 13 + kH + 2 + k + 4,
    fun n p Uin hA => ⟨(hP n p Uin hA).1, ?_⟩⟩
  have hT : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  exact W1k.arith_A1 (a := p + 1) (b := n + 1) (X := n + p + 1) Nat.one_le_two_pow (by rw [hT]; omega)
    (by rw [hT]; omega) (by rw [hT]; omega) (by rw [hT]; omega) (hG n p Uin hA) (hH n p Uin hA)
    (hP n p Uin hA).2

theorem genA2_time_fixed : GenTimeA2Fixed Aw Gw := by
  obtain ⟨P, K, c, k, hP⟩ := LinearQuerySynthesis.IBC.A1_gen
  obtain ⟨_, _, -, hH⟩ := LinearQuerySynthesis.IBC.W1k.Hw_le
  refine ⟨P, fun p => ?_⟩
  obtain ⟨Cp, hCp⟩ := hH p
  refine ⟨K * (RS.Cch p + Cp) * (4 * (4000 * c * (p + 1) + 1) ^ 2) + K * (p + 1) ^ k,
    fun n Uin hA => ⟨(hP n p Uin hA).1, ?_⟩⟩
  have hT : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  have hc := (hP n p Uin hA).2
  rw [hT] at hc
  exact W1k.arith_A2 (Y := n + 1) (Z := n + p + 1) (q := p + 1) (by omega) (by nlinarith)
    (RS.oracleCircW_gates_ch hA) (hCp n Uin hA) hc

end LinearQuerySynthesis.IBC
