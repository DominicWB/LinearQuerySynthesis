import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsFinal
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11h.RD
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11k.AD
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G

open Refined RandomSubcubic

theorem row_gate_budget : ∃ K : ℕ, ∀ n p, (WireRD.circRD n p (RS.rCh n p)).length ≤ K * SA2 n p := by
  let K : ℕ := 857359105744134400022488578
  refine ⟨K * 98, fun n p => ?_⟩
  have h := WireD.H26_le_SA2 n p
  have : (2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2 ≤ 98 * SA2 n p := by omega
  calc
    _ ≤ K * ((2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2) := WireRD.circRD_H26_K n p
    _ ≤ K * (98 * SA2 n p) := Nat.mul_le_mul_left K this
    _ = _ := (Nat.mul_assoc _ _ _).symm

end LinearQuerySynthesis.IBC.D11G
