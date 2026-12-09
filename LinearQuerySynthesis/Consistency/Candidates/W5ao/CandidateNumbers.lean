import Mathlib.Tactic.ClearExcept
import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandidateLimits
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.Data
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin
noncomputable section
variable (x : Data)

namespace Limits
theorem nEq : x.N=x.D+65536*(c*x.F) := rfl
theorem sqEq : cFinal*x.F=4194304*(c*c*x.F) := Nat.mul_assoc 4194304 (c*c) x.F
theorem capEq : (x.rc+1)*(x.L.d*x.L.d*4)=4*((x.rc+1)*(x.L.d*x.L.d)) := by ring
theorem bndEq : bndE x.L.d x.rc (x.L.E+x.rc) =
      4*((x.rc+1)*(x.L.d*x.L.d))+24*(x.L.d*x.L.d)+16*x.L.d+4*x.rc+x.L.E+16 := by unfold bndE;ring
theorem d2Eq : 2*x.L.d*x.L.d=2*(x.L.d*x.L.d) := by ring
theorem enoughCoeff (hc : 1≤c) : c≤cFinal := (Nat.le_mul_of_pos_right _ hc).trans (Nat.le_mul_of_pos_left _ (by norm_num : 0<4194304))
theorem wordCount (hS : x.L.s*x.L.s+1≤x.S) (hV : 1≤x.V) :
    6*(x.L.s*x.L.s+1)*(x.L.V+1)≤6*x.F := by
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  change _≤x.S*x.V^3
  apply Nat.mul_le_mul hS
  have vw : x.L.V+1≤x.V := by change _ ≤ x.L.W+x.L.V+1;omega
  exact vw.trans (by simpa using Nat.pow_le_pow_right hV (by decide : 1≤3))
end Limits
end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.Data
