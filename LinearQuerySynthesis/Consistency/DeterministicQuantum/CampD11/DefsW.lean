import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampD11.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements

-- Companion helper `SA2_le_H26` for the Boolean-block row stage `WireRD.circRD`, four-slot assembly `WireD.oracleCircG`, and `WireD.oracleCircD` (defined in `DeterministicGeneration/CampD11/StatementsW.lean`, where `oracleCircB` is definitionally an instance of `oracleCircG`).

/-!
# The row stage `WireRD.circRD`, the circuit `WireD.oracleCircD`, Eq. (H.33)

the cubic compiler cost analysis in Appendix H (subsec:cubic-bits). The row stage with the bit-level decoder
`DecC.DPar.LevD` (`CampD11.Statements`), the generic four-slot assembly `oracleCircG` (`oracleCircB` is an instance, `rfl`), `oracleCircD` with the new row slot, its value (`= oracleCircB`'s),
its table (A.9), Eq. (H.33) term by term, and Theorem A.2's classical clauses.

Proves the local size helper `SA2_le_H26` (the definitions `WireRD.circRD`, `WireD.oracleCircG`, and
`WireD.oracleCircD` live in `DeterministicGeneration/CampD11/StatementsW.lean`, where `oracleCircB`
coincides definitionally with `oracleCircG` at `rowSlot`, and the stage and Eq. (H.33) theorems are
proved in the Boolean-block stage modules).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined


namespace WireRD

open SLC SLC.WExp XC Exec Bin YC

section Params

variable (n p r : ℕ)


end Params

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

end WireRD

/-! ## The assembly: generic four slots, `oracleCircD` -/

namespace WireD

open SLC SLC.WExp XC Exec Bin WireB

section Full

variable (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))


variable (T C R Q : Slot)


end Full

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-! ### Eq. (H.33) term by term -/

/-- **Eq. (A.9) gives the first two terms of Eq. (H.33)** (the comparison with Table 1 in Appendix H, read
backwards): `S_{A.2} = N²(N + p) b² ≤ 2 (N³ b² + N² (L + 1) b²)`, since `p ≤ 2 (L + 1)` for
`L = ⌊(p + 10 + c_J)/2⌋` (proved). -/
theorem SA2_le_H26 (n p : ℕ) :
    IBC.SA2 n p ≤ 2 * ((2 ^ n) ^ 3 * (n + p + 1) ^ 2 + (2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2) := by
  have hL : p ≤ 2 * (Prm.L n p + 1) := by unfold Prm.L; omega
  have e : IBC.SA2 n p = (2 ^ n) ^ 3 * (n + p + 1) ^ 2 + (2 ^ n) ^ 2 * p * (n + p + 1) ^ 2 := by
    unfold IBC.SA2; ring
  have h2 : (2 ^ n) ^ 2 * p * (n + p + 1) ^ 2 ≤ (2 ^ n) ^ 2 * (2 * (Prm.L n p + 1)) * (n + p + 1) ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL)
  have h3 : (2 ^ n) ^ 2 * (2 * (Prm.L n p + 1)) * (n + p + 1) ^ 2 =
      2 * ((2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2) := by ring
  rw [e]
  rw [h3] at h2
  generalize (2 ^ n) ^ 3 * (n + p + 1) ^ 2 = A
  generalize (2 ^ n) ^ 2 * (Prm.L n p + 1) * (n + p + 1) ^ 2 = B at h2 ⊢
  generalize (2 ^ n) ^ 2 * p * (n + p + 1) ^ 2 = Y at h2 ⊢
  omega

end WireD


namespace BitEval

open SLC Gen Exec RandomSubcubic Bin

end BitEval

end Refined

end LinearQuerySynthesis
