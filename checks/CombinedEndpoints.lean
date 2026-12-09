import LinearQuerySynthesis
import LinearQuerySynthesis.CheckAudit
import LinearQuerySynthesis.RandomSubcubic

/-! Integration smoke test only. The two developments have separate mathematical
assumptions, encodings and bounds. Neither root imports the other. -/
#lqs_detail
#check LinearQuerySynthesis.Refined.refined_oracle_circuit
#lqs_detail
#check LinearQuerySynthesis.Refined.GateX.oracleCircR_gates_fixed
#lqs_detail
#check LinearQuerySynthesis.Refined.GenX.asmC_val
#lqs_detail
#check LinearQuerySynthesis.Refined.RS.refined_wire_final
#lqs_detail
#check LinearQuerySynthesis.Refined.RS.refined_wire_final_poly
#lqs_detail
#check LinearQuerySynthesis.Refined.RS.refined_wire_eps
#lqs_detail
#check LinearQuerySynthesis.Refined.RS.refined_wire_channel
#lqs_detail
#check LinearQuerySynthesis.Refined.RS.oracleCircW_gates_fixed_ch
#lqs_detail
#check LinearQuerySynthesis.RandomSubcubic.DenseInputGuarantee.oracle
#lqs_detail
#check LinearQuerySynthesis.RandomSubcubic.SameFormula.quantum_and_product
#lqs_detail
#check LinearQuerySynthesis.RandomSubcubic.RecordDispatchProgram.generated
#lqs_detail
#check LinearQuerySynthesis.Gen.PrmC.genR_cost_fixed
#lqs_detail
#check LinearQuerySynthesis.Gen.PrmC.genR_cost_sep_fixed
