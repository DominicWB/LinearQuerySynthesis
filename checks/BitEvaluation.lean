import LinearQuerySynthesis.Combined.BitEvaluation
import LinearQuerySynthesis.CheckAudit

/-! The optional cross-check `LinearQuerySynthesis.Combined.BitEvaluation`: the serialised refined
oracle circuit `SerialEval.bits`, evaluated in the indexed bit-cost model with the wire fields read off
the tape and used as addresses, returns the refined oracle bit at every address, with at most
`A (2 v + 2) + G (6 v + 8)` indexed bit operations (`O(N³ (n+1)³)` at fixed `p`). The charge `v + 1`
of an indexed access is the walk of a binary trie of depth `v` (`Trie.rdC_eq`, `Trie.wrC_eq`).
The evaluation starts from the written bits: constructing and writing them is not counted here. -/

open LinearQuerySynthesis Refined in
example (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hA : AddrP.Adm n p Uin) (a : Fin (Bin.PrmB.width n p) → ZMod 2) :
    (BitEval.refinedEval n p Uin a).val = Bin.PrmB.oracleBit n p Uin a :=
  BitEval.refined_val hA a

#lqs_detail
#check @LinearQuerySynthesis.Refined.BitEval.refined_cost
#lqs_detail
#check @LinearQuerySynthesis.Refined.BitEval.refined_cost_fixed
#lqs_detail
#check @LinearQuerySynthesis.Refined.BitEval.evalBits_spec
#lqs_detail
#check @LinearQuerySynthesis.Refined.BitEval.stream_spec
#lqs_detail
#check @LinearQuerySynthesis.Refined.BitEval.stream_cost
#lqs_detail
#check @LinearQuerySynthesis.Refined.BitEval.Trie.rdC_eq
#lqs_detail
#check @LinearQuerySynthesis.Refined.BitEval.Trie.wrC_eq

set_option maxHeartbeats 0 in
#audit_axioms [
  LinearQuerySynthesis.Refined.BitEval.readWord_eq,
  LinearQuerySynthesis.Refined.BitEval.stepC_val,
  LinearQuerySynthesis.Refined.BitEval.stepC_cost,
  LinearQuerySynthesis.Refined.BitEval.stream_spec,
  LinearQuerySynthesis.Refined.BitEval.stream_cost,
  LinearQuerySynthesis.Refined.BitEval.load_spec,
  LinearQuerySynthesis.Refined.BitEval.load_cost,
  LinearQuerySynthesis.Refined.BitEval.run_inputs,
  LinearQuerySynthesis.Refined.BitEval.evalBits_spec,
  LinearQuerySynthesis.Refined.BitEval.Trie.rdC_eq,
  LinearQuerySynthesis.Refined.BitEval.Trie.wrC_eq,
  LinearQuerySynthesis.Refined.BitEval.refined_val,
  LinearQuerySynthesis.Refined.BitEval.refined_cost,
  LinearQuerySynthesis.Refined.BitEval.refined_cost_fixed
]
