import LinearQuerySynthesis.Combined.GenWrite
import LinearQuerySynthesis.CheckAudit

/-! The optional module `LinearQuerySynthesis.Combined.GenWrite`: from `n`, `p` and the input matrix,
`Gen.PrmC.genBits` computes the gate list of the refined oracle circuit and writes it as the bit string
`SerialEval.bits` that `BitEval.refinedEval` reads. In the cost model of `Gen.Basic` (an operation on
numbers below `2^Z` costs `4 (2Z + 1)²`; reads, writes and list cells are free) it costs at most
`2^71 N³ T⁴ + 2^238 N² T^17`, `T = 2000 (n + p + 1)`, so `O(N³ (n+1)⁴)` at fixed `p`. The wire fields
are written by halving (`GenWrite.bitsH`, at most `512 (v + 1)²` per field). The memory traffic of the
generator is not charged in this model. -/

open LinearQuerySynthesis Refined Gen.PrmC in
example (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    (genBits n p Uin).val = (SerialEval.bits n p Uin).val :=
  genBits_val n p Uin

#lqs_detail
#check @LinearQuerySynthesis.Gen.PrmC.genBits_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Gen.PrmC.genBits_cost_fixed
#lqs_detail
#check @LinearQuerySynthesis.Gen.PrmC.genBits_eval
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenWrite.bitsH_cost
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenWrite.emitH_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenWrite.emitH_cost

set_option maxHeartbeats 0 in
#audit_axioms [
  LinearQuerySynthesis.Refined.GenWrite.bitsC_split,
  LinearQuerySynthesis.Refined.GenWrite.bitsH_val,
  LinearQuerySynthesis.Refined.GenWrite.bitsH_cost,
  LinearQuerySynthesis.Refined.GenWrite.emitH_val,
  LinearQuerySynthesis.Refined.GenWrite.emitH_cost,
  LinearQuerySynthesis.Refined.GenWrite.pwsC_get,
  LinearQuerySynthesis.Refined.GenWrite.pwsC_cost,
  LinearQuerySynthesis.Gen.PrmC.genBits_val,
  LinearQuerySynthesis.Gen.PrmC.genBits_cost_le,
  LinearQuerySynthesis.Gen.PrmC.sep_fixed,
  LinearQuerySynthesis.Gen.PrmC.genBits_cost_fixed,
  LinearQuerySynthesis.Gen.PrmC.genBits_eval
]
