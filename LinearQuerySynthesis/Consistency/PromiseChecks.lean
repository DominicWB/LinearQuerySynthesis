import LinearQuerySynthesis.Consistency.PromiseCircW
import LinearQuerySynthesis.Consistency.PromiseA2Ends

/-! # Equal-register synthesis: the corollaries `_of_w`, `_op_of_w` state exactly the existing endpoints (elaboration checks) -/


namespace LinearQuerySynthesis

example : type_of% @oracle_synthesis_circuit := @oracle_synthesis_circuit_of_w
example : type_of% @oracle_synthesis_circuit_disc := @oracle_synthesis_circuit_disc_of_w
example : type_of% @oracle_synthesis_bitX := @oracle_synthesis_bitX_of_w
example : type_of% @oracle_synthesis_bit_cleanX := @oracle_synthesis_bit_cleanX_of_w
example : type_of% @oracle_synthesis_circuit_op := @oracle_synthesis_circuit_op_of_w
example : type_of% @oracle_synthesis_circuit_disc_op := @oracle_synthesis_circuit_disc_op_of_w
example : type_of% @oracle_synthesis_bitX_op := @oracle_synthesis_bitX_op_of_w
example : type_of% @oracle_synthesis_bit_cleanX_op := @oracle_synthesis_bit_cleanX_op_of_w

end LinearQuerySynthesis
