import LinearQuerySynthesis.RandomSubcubic.SetupPrime
import LinearQuerySynthesis.CheckAudit
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalIndex
import LinearQuerySynthesis.RandomSubcubic.RecordColumnRead
import LinearQuerySynthesis.RandomSubcubic.DenseInputGuarantee

open LinearQuerySynthesis.RandomSubcubic

-- The scheduled public prime is strictly above N+L, including when N+L itself is prime.
example : (SetupPrime.search 3 3).val = 13 := by decide
example : (SetupPrime.search 0 0).val = 2 := by decide

-- Consecutive zero masses give repeated prefix boundaries. Exact equality belongs
-- to the later nonempty cell. An invalid/odd encoded label maps to the last (failure) row.
private def floorTest (k : ℕ) := if k=0 then 0 else if k≤3 then 2 else 5
example : RecordTerminalIndex.pop floorTest 1 4 = 0 := by decide
example : RecordTerminalIndex.pop floorTest 2 4 = 3 := by decide
example : RecordTerminalIndex.sel (d:=4) 6 = 3 ∧ RecordTerminalIndex.sel (d:=4) 7 = 4
    ∧ RecordTerminalIndex.sel (d:=4) 8 = 4 := by decide

-- The lookup accumulator need not widen in proportion to the label count.
example (a d e : ℕ) : RecordTerminalIndex.width d a = RecordTerminalIndex.width e a := rfl

#lqs_detail
#check RecordColumnRead.both
#lqs_detail
#check DenseInputGuarantee.oracle
