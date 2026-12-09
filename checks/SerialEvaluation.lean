import LinearQuerySynthesis.Combined.SerialEvaluation
import LinearQuerySynthesis.CheckAudit

/-! The optional cross-check `LinearQuerySynthesis.Combined.SerialEvaluation`: the gate list of the
refined oracle circuit, written with the appendix's fixed-width encoder and run by the appendix's
counted interpreter, returns the refined oracle bit at every address. The bounds are those of a
generic interpreter on a fixed-width encoding: `O(N³ (n+1)⁵)` at fixed `p`, weaker than the
manuscript's `O(G v)` evaluation. Writing the bits starts from the constructed gate list. -/

open LinearQuerySynthesis Refined in
example (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hA : AddrP.Adm n p Uin) (a : Fin (Bin.PrmB.width n p) → ZMod 2) :
    (SerialEval.evalRun n p Uin a).val = Bin.PrmB.oracleBit n p Uin a :=
  SerialEval.evalRun_val hA a

#lqs_detail
#check @LinearQuerySynthesis.Refined.SerialEval.evalRun_cost
#lqs_detail
#check @LinearQuerySynthesis.Refined.SerialEval.bits_spec
#lqs_detail
#check @LinearQuerySynthesis.Refined.SerialEval.evalRun_cost_fixed
#lqs_detail
#check @LinearQuerySynthesis.Refined.SerialEval.bits_cost_fixed
#lqs_detail
#check @LinearQuerySynthesis.Refined.SerialEval.bits_length_fixed

set_option maxHeartbeats 0 in
#audit_axioms [
  LinearQuerySynthesis.Refined.SerialEval.out_eq,
  LinearQuerySynthesis.Refined.SerialEval.load_ofFn,
  LinearQuerySynthesis.Refined.SerialEval.evalRun_val,
  LinearQuerySynthesis.Refined.SerialEval.evalRun_cost,
  LinearQuerySynthesis.Refined.SerialEval.reads_fit,
  LinearQuerySynthesis.Refined.SerialEval.bits_spec,
  LinearQuerySynthesis.Refined.SerialEval.evalRun_cost_fixed,
  LinearQuerySynthesis.Refined.SerialEval.bits_cost_fixed,
  LinearQuerySynthesis.Refined.SerialEval.bits_length_fixed
]
