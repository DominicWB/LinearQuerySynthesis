import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aPatch2
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aDecP

set_option autoImplicit false

/-!
`GateFields.decode m g w` reads `g` radix digits of the number `N = bitsNatFast w`. The twin divides by
the radix `R` bit by bit, high bit first; round `i` pushes the block `blk i`: a `0` (the remainder
before the first bit), then per bit `t = K-1, …, 0` the quotient bit `qv` and the remainder `rv` of
`N / R^i / 2^t` by `R`. The quotient bits of round `i` are the bits of `N / R^(i+1)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin












/-! ## Radix division, bit by bit -/


theorem radix_eq (m : ℕ) : GateFields.radix m = 9 * (m - 1) + if 9 * (m - 1) = 0 then 1 else 0 := by
  unfold GateFields.radix; split_ifs <;> omega








/-! ## The pushed stream -/





theorem pr_length (R N K i s : ℕ) : (pr R N K i s).length = 2 := rfl










/-- The last cell of round `i`: its digit. -/
theorem strP_digit (R N K i : ℕ) (hN : N < 2 ^ K) :
    (strP R N K (i + 1)).getD (i * (2 * K + 1) + 2 * K) 0 = ((N / R ^ i % R : ℕ) : ℤ) := by
  rw [← strS_K, strS_last R N K i K le_rfl hN, Nat.sub_self]
  simp [rv]

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
