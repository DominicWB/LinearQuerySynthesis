import LinearQuerySynthesis.Consistency
import LinearQuerySynthesis.CheckAudit

/-! Extended theorem-coverage endpoints (`LinearQuerySynthesis.Consistency`, a build root of its
own): each main theorem of the new modules, by module, with the axiom audit of the release checks.
`Elem.card_wires_ge` and `Elem.no_linear_wire_bound` are a negative result (no linear wire bound for the
existing elementary dense-state circuit). Partial results are marked in `docs/FORMALISATION.md`. -/

-- LinearQuerySynthesis/Consistency/BitCircBasics.lean: The output wire of the equal-register oracle circuit is one of its wires
#lqs_detail
#check @LinearQuerySynthesis.SLC.letCirc_below
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitOut_lt

-- LinearQuerySynthesis/Consistency/BitEvaluationCost.lean: Equal-register synthesis: evaluating one bit of the written oracle circuit with memory access charged
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitEval_spec
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitEval_cost_le

-- LinearQuerySynthesis/Consistency/ElementaryQueryCost.lean: Equal-register synthesis: a closed bound on the cost of compiling the function queried by the elementary circuit
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_cost_closed
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_closed

-- LinearQuerySynthesis/Consistency/ElementaryQueryEval.lean: Equal-register synthesis: size and one-bit evaluation cost of the function queried by the elementary circuit
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_length_closed
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_spec
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_cost_le_adapter

-- LinearQuerySynthesis/Consistency/RzGenEquiv.lean: Appendix E.5: the costed rotation-synthesis interface `RzGen` follows from `RzSynth`
#lqs_detail
#check @LinearQuerySynthesis.Elem.rzGen_of_rzSynth

-- LinearQuerySynthesis/Consistency/CircuitWidthO.lean: Equal-register synthesis: an explicit qubit bound
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_O
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_O

-- LinearQuerySynthesis/Consistency/BitCircInputs.lean: Equal-register synthesis: the Boolean oracle circuit on exactly `widthX` input wires
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitCircA_spec

-- LinearQuerySynthesis/Consistency/WireEvaluation.lean: Theorem A.1: evaluation of the oracle that the wire circuit queries
#lqs_detail
#check @LinearQuerySynthesis.Refined.BitEval.wireEval_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.BitEval.wireEval_cost
#lqs_detail
#check @LinearQuerySynthesis.Refined.BitEval.wireEval_cost_fixed

-- LinearQuerySynthesis/Consistency/TableOneForms.lean: Table 1: gate and qubit counts of the refined wire route at arbitrary accuracy
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.sharp_channel_table

-- LinearQuerySynthesis/Consistency/RefinedQubitCount.lean: Eq. (H.14): the qubit count with an additive coefficient precision
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.qubitsW_H25
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.qubitsW_H25_ch

-- LinearQuerySynthesis/Consistency/ClosedMixing.lean: Theorem J.1: the quantum endpoints of the randomised appendix with the walk constant fixed once
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ClosedMixing.probability
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ClosedMixing.oracle
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ClosedMixing.strassen
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ClosedMixing.quantum_and_product

-- LinearQuerySynthesis/Consistency/IntervalPrepConclusion.lean: Lemma D.1: the conclusion for arbitrary interval lengths and phases
#lqs_detail
#check @LinearQuerySynthesis.lemma_4_1
#lqs_detail
#check @LinearQuerySynthesis.lemma_4_1_eta
#lqs_detail
#check @LinearQuerySynthesis.lemma_4_1_bool
#lqs_detail
#check @LinearQuerySynthesis.card_lemma41_reg
#lqs_detail
#check @LinearQuerySynthesis.lemma_4_1_ctrl

-- LinearQuerySynthesis/Consistency/IntervalPrepExactGates.lean: Lemma D.1: the exact form without gate hypotheses
#lqs_detail
#check @LinearQuerySynthesis.lemma_4_1_exact_two_pow

-- LinearQuerySynthesis/Consistency/RowSelectionRule.lean: Deterministic selection rule for the moving-barrier lemma
#lqs_detail
#check @LinearQuerySynthesis.Exec.lemma_2_1_rule

-- LinearQuerySynthesis/Consistency/PhaseGridFrequencies.lean: Lemma C.1: arbitrary frequencies with zeroth coordinate one
#lqs_detail
#check @LinearQuerySynthesis.lemma_3_1_freq

-- LinearQuerySynthesis/Consistency/TerminalStage.lean: Lemma E.1 and the stage recurrence with the constants of Eq. (E.19)
#lqs_detail
#check @LinearQuerySynthesis.block_after_rounds_isometry
#lqs_detail
#check @LinearQuerySynthesis.stage_bound_sharp
#lqs_detail
#check @LinearQuerySynthesis.stage_bound_of_sharp

-- LinearQuerySynthesis/Consistency/RImplAdjoint.lean: Appendix H.2 circuits: the reverse of every implemented word circuit is implemented
#lqs_detail
#check @LinearQuerySynthesis.Refined.RImp.RImpl.adj'

-- LinearQuerySynthesis/Consistency/FlagCoefficients.lean: Appendix H.2 coefficients: the flag bounds for every interval length
#lqs_detail
#check @LinearQuerySynthesis.Refined.CoefR.flagSN_err_all
#lqs_detail
#check @LinearQuerySynthesis.Refined.CoefR.flagCN_err_all

-- LinearQuerySynthesis/Consistency/AddressBuffer.lean: Equal-register elementary circuit: the query reads an address buffer written by elementary gates
#lqs_detail
#check @LinearQuerySynthesis.Elem.qWordA_congr
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_block
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_bit
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_block_rz
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_rz
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_clean1
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_amp
#lqs_detail
#check @LinearQuerySynthesis.Elem.qOracleA_compileC

-- LinearQuerySynthesis/Consistency/InputPromiseCore.lean: Equal-register synthesis: the input promise as an operator-norm tolerance (channel statements)
#lqs_detail
#check @LinearQuerySynthesis.qEval_goodTop_op
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bit_op
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bitX_op
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bit_cleanX_op
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bitX_coord
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bit_cleanX_coord
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bitX_of_op
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bit_cleanX_of_op

-- LinearQuerySynthesis/Consistency/InputPromise.lean: Equal-register synthesis: the input promise as an operator-norm tolerance (Boolean circuit and endpoints)
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_op
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_coord
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_of_op
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_op
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_coord
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_of_op

-- LinearQuerySynthesis/Consistency/DenseWireBound.lean: Corollary D.2: NEGATIVE result on the wire count of the elementary dense-state circuit
#lqs_detail
#check @LinearQuerySynthesis.Elem.card_wires_ge
#lqs_detail
#check @LinearQuerySynthesis.Elem.no_linear_wire_bound

-- LinearQuerySynthesis/Consistency/DenseGenerator.lean: Corollary D.2: the generator of the oracle with the extended record
#lqs_detail
#check @LinearQuerySynthesis.Dense.generatorX
#lqs_detail
#check @LinearQuerySynthesis.Dense.generator_of_generatorX
#lqs_detail
#check @LinearQuerySynthesis.Dense.generatorX_round
#lqs_detail
#check @LinearQuerySynthesis.Dense.generatorG
#lqs_detail
#check @LinearQuerySynthesis.Elem.generatorE
#lqs_detail
#check @LinearQuerySynthesis.Elem.cor42_elementary_gen

-- LinearQuerySynthesis/Consistency/ScanGates.lean: Lemma B.1: the gate count of the one-pass scan
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.scan_circuit
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.scanProg_size
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.scanW_ok
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.scanIn_copy
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.onePass_scan_gates

-- LinearQuerySynthesis/Consistency/CoefficientPrecision.lean: Eq. (H.12): the arithmetic of the coefficient precision
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.err_twice_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.err_twice_le_H23
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.prec_H23_le_rCh
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.err_twice_le_ch
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.err_twice_le_old

-- LinearQuerySynthesis/Consistency/ReferenceTwice.lean: Appendix H.2: the hybrid argument that pays the reference preparation twice
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.prep_telescope_approx
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.refConj_kick_impl'
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.VImpl.of_wimpl
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.VImpl.adj
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.VImpl.bound
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.ecompile_impl_ref_twice

-- LinearQuerySynthesis/Consistency/AddressWires.lean: Theorem A.1: every query reads its address from wires of the circuit
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_addr
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_addr
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_channel_addr
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_addr
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_addr
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_channel_of_addr
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_of_addr
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_of_addr
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_of_addr
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_of_addr

-- LinearQuerySynthesis/Consistency/EmissionBound.lean: Eq. (J.2): installed-circuit gate count and Exec.Cnt kernel emission bound (machine-checked RAM emission uses KernelTwin.kernel_twin_proved + GateTwin.twin_machine in SubcubicWriter/W5j/G0Lib.lean at cost W xs * Kc Z)
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.WiredExponent.kernel_emitted
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.EmissionBound.compiler_cost_closed
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.WiredExponent.kernel_of_emitted

-- LinearQuerySynthesis/Consistency/ColumnPrecision.lean: Theorem F.1: the working precision linear in the three logarithms, Eq. (F.17)
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_lin
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_main_of_one_event_lin
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_main_of_primitives_lin
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_one_event_lin
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_primitives_lin
#lqs_detail
#check @LinearQuerySynthesis.Sec6.Col.labelled_columns_one_event_of_specs_lin
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_main_of_one_event
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_main_of_primitives
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_one_event
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_primitives
#lqs_detail
#check @LinearQuerySynthesis.Sec6.Col.labelled_columns_one_event_of_specs

-- LinearQuerySynthesis/Consistency/DesignatedRegisters.lean: Equal-register synthesis: designated data and work registers
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_reg
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_reg
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_of_reg
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_of_reg

-- LinearQuerySynthesis/Consistency/ElementaryGateBound.lean: Eq. (E.34): the elementary gate bound with the rotation word length explicit
#lqs_detail
#check @LinearQuerySynthesis.Elem.gatesE_le_ms
#lqs_detail
#check @LinearQuerySynthesis.Elem.gatesE_le_ms_of_word
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_ms

-- LinearQuerySynthesis/Exec/OnePass.lean: Lemma B.1: closeness of the last `s` columns only
#lqs_detail
#check @LinearQuerySynthesis.Exec.onePassRows_spec_cols
#lqs_detail
#check @LinearQuerySynthesis.Exec.onePassRows_spec
#check @LinearQuerySynthesis.Refined.SelC.sel_perm_out_cols

#audit_axioms [
  LinearQuerySynthesis.SLC.letCirc_below,
  LinearQuerySynthesis.Prm.bitOut_lt,
  LinearQuerySynthesis.Prm.bitEval_spec,
  LinearQuerySynthesis.Prm.bitEval_cost_le,
  LinearQuerySynthesis.Gen.qOracleC_cost_closed,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_closed,
  LinearQuerySynthesis.Gen.qOracleC_length_closed,
  LinearQuerySynthesis.Gen.qEval_spec,
  LinearQuerySynthesis.Gen.qEval_cost_le,
  LinearQuerySynthesis.Gen.qEval_cost_le_adapter,
  LinearQuerySynthesis.Elem.rzGen_of_rzSynth,
  LinearQuerySynthesis.oracle_synthesis_circuit_O,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_O,
  LinearQuerySynthesis.Prm.bitCircA_spec,
  LinearQuerySynthesis.Refined.BitEval.wireEval_val,
  LinearQuerySynthesis.Refined.BitEval.wireEval_cost,
  LinearQuerySynthesis.Refined.BitEval.wireEval_cost_fixed,
  LinearQuerySynthesis.Refined.RS.sharp_channel_table,
  LinearQuerySynthesis.Refined.RS.qubitsW_H25,
  LinearQuerySynthesis.Refined.RS.qubitsW_H25_ch,
  LinearQuerySynthesis.RandomSubcubic.ClosedMixing.probability,
  LinearQuerySynthesis.RandomSubcubic.ClosedMixing.oracle,
  LinearQuerySynthesis.RandomSubcubic.ClosedMixing.strassen,
  LinearQuerySynthesis.RandomSubcubic.ClosedMixing.quantum_and_product,
  LinearQuerySynthesis.lemma_4_1,
  LinearQuerySynthesis.lemma_4_1_eta,
  LinearQuerySynthesis.lemma_4_1_bool,
  LinearQuerySynthesis.card_lemma41_reg,
  LinearQuerySynthesis.lemma_4_1_ctrl,
  LinearQuerySynthesis.lemma_4_1_exact_two_pow,
  LinearQuerySynthesis.Exec.lemma_2_1_rule,
  LinearQuerySynthesis.lemma_3_1_freq,
  LinearQuerySynthesis.block_after_rounds_isometry,
  LinearQuerySynthesis.stage_bound_sharp,
  LinearQuerySynthesis.stage_bound_of_sharp,
  LinearQuerySynthesis.Refined.RImp.RImpl.adj',
  LinearQuerySynthesis.Refined.CoefR.flagSN_err_all,
  LinearQuerySynthesis.Refined.CoefR.flagCN_err_all,
  LinearQuerySynthesis.Elem.qWordA_congr,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_block,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_bit,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_block_rz,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_rz,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_clean1,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_amp,
  LinearQuerySynthesis.Elem.qOracleA_compileC,
  LinearQuerySynthesis.qEval_goodTop_op,
  LinearQuerySynthesis.oracle_synthesis_bit_op,
  LinearQuerySynthesis.oracle_synthesis_bitX_op,
  LinearQuerySynthesis.oracle_synthesis_bit_cleanX_op,
  LinearQuerySynthesis.oracle_synthesis_bitX_coord,
  LinearQuerySynthesis.oracle_synthesis_bit_cleanX_coord,
  LinearQuerySynthesis.oracle_synthesis_bitX_of_op,
  LinearQuerySynthesis.oracle_synthesis_bit_cleanX_of_op,
  LinearQuerySynthesis.oracle_synthesis_circuit_op,
  LinearQuerySynthesis.oracle_synthesis_circuit_coord,
  LinearQuerySynthesis.oracle_synthesis_circuit_of_op,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_op,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_coord,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_of_op,
  LinearQuerySynthesis.Elem.card_wires_ge,
  LinearQuerySynthesis.Elem.no_linear_wire_bound,
  LinearQuerySynthesis.Dense.generatorX,
  LinearQuerySynthesis.Dense.generator_of_generatorX,
  LinearQuerySynthesis.Dense.generatorX_round,
  LinearQuerySynthesis.Dense.generatorG,
  LinearQuerySynthesis.Elem.generatorE,
  LinearQuerySynthesis.Elem.cor42_elementary_gen,
  LinearQuerySynthesis.Refined.SelC.scan_circuit,
  LinearQuerySynthesis.Refined.SelC.scanProg_size,
  LinearQuerySynthesis.Refined.SelC.scanW_ok,
  LinearQuerySynthesis.Refined.SelC.scanIn_copy,
  LinearQuerySynthesis.Refined.SelC.onePass_scan_gates,
  LinearQuerySynthesis.Refined.RS.err_twice_le,
  LinearQuerySynthesis.Refined.RS.err_twice_le_H23,
  LinearQuerySynthesis.Refined.RS.prec_H23_le_rCh,
  LinearQuerySynthesis.Refined.RS.err_twice_le_ch,
  LinearQuerySynthesis.Refined.RS.err_twice_le_old,
  LinearQuerySynthesis.Refined.RefTwice.prep_telescope_approx,
  LinearQuerySynthesis.Refined.RefTwice.refConj_kick_impl',
  LinearQuerySynthesis.Refined.RefTwice.VImpl.of_wimpl,
  LinearQuerySynthesis.Refined.RefTwice.VImpl.adj,
  LinearQuerySynthesis.Refined.RefTwice.VImpl.bound,
  LinearQuerySynthesis.Refined.RefTwice.ecompile_impl_ref_twice,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_addr,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_addr,
  LinearQuerySynthesis.Refined.RS.refined_wire_channel_addr,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_addr,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_addr,
  LinearQuerySynthesis.Refined.RS.refined_wire_channel_of_addr,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_of_addr,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_of_addr,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_of_addr,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_of_addr,
  LinearQuerySynthesis.RandomSubcubic.WiredExponent.kernel_emitted,
  LinearQuerySynthesis.RandomSubcubic.EmissionBound.compiler_cost_closed,
  LinearQuerySynthesis.RandomSubcubic.WiredExponent.kernel_of_emitted,
  LinearQuerySynthesis.Sec6.labelled_columns_lin,
  LinearQuerySynthesis.Sec6.labelled_columns_main_of_one_event_lin,
  LinearQuerySynthesis.Sec6.labelled_columns_main_of_primitives_lin,
  LinearQuerySynthesis.Sec6.labelled_columns_one_event_lin,
  LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_primitives_lin,
  LinearQuerySynthesis.Sec6.Col.labelled_columns_one_event_of_specs_lin,
  LinearQuerySynthesis.Sec6.labelled_columns,
  LinearQuerySynthesis.Sec6.labelled_columns_main_of_one_event,
  LinearQuerySynthesis.Sec6.labelled_columns_main_of_primitives,
  LinearQuerySynthesis.Sec6.labelled_columns_one_event,
  LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_primitives,
  LinearQuerySynthesis.Sec6.Col.labelled_columns_one_event_of_specs,
  LinearQuerySynthesis.oracle_synthesis_circuit_reg,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_reg,
  LinearQuerySynthesis.oracle_synthesis_circuit_of_reg,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_of_reg,
  LinearQuerySynthesis.Elem.gatesE_le_ms,
  LinearQuerySynthesis.Elem.gatesE_le_ms_of_word,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_ms,
  LinearQuerySynthesis.Exec.onePassRows_spec_cols,
  LinearQuerySynthesis.Exec.onePassRows_spec
]

/-! ## Matrix lift, shared phase-reference preparation, and block rotations -/

-- LinearQuerySynthesis/Consistency/RefTwiceLiftM.lean: Appendix H.2: matrices on a part of the wires, for the hybrid argument
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.liftM
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.liftM_eval
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.liftM_trans
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.Impl.subM
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.VImpl.liftPart
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.opOff_liftQ

-- LinearQuerySynthesis/Consistency/RefTwiceIdeal.lean: Appendix H.2: the ideal preparation of the phase reference, and the shared preparation within e_*·8·2^{-r} of it
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.idealU
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.idealV
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.idealV_mem
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.idealV_localOn
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.idealF_mul_dE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.kick_impl_ideal
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.bgQft_impl_ideal
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.bgQft_adj_impl_ideal
#lqs_detail
#check @LinearQuerySynthesis.Refined.RefTwice.prefX_ideal_err

-- LinearQuerySynthesis/Consistency/RefTwiceStage.lean: Appendix H.2: the cores of the grid transforms are exact on the ideal reference; a stage on the ideal reference
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.c5X_impl_ideal
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.c2X_impl_ideal
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.c6X_impl_ideal
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.xst_child_vimpl
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.xst_vimpl

-- LinearQuerySynthesis/Consistency/RefTwiceLevel.lean: Appendix H.2: the level chain on the ideal reference
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.LevelSpecXEV
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.levelSpecXEV_zero
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.levelSpecXEV_succ
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.levelSpecXEV_chain
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.levelSpecXEV_top
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.LevelSpecXEV.toI

-- LinearQuerySynthesis/Consistency/RefTwiceEndpoint.lean: Theorem A.1: the reference preparation paid twice, and the coefficient precision of Eq. (H.12)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_twice
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_addr_of_twice
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_twice
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr_of_twice
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.rH23
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.prec_le_rH23
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.rH23_le_rCh
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_H23
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.oracleCircW_gates_le_ch

-- LinearQuerySynthesis/Consistency/QueryEvalUncond.lean: Size, generation and one-bit evaluation costs for the elementary circuit's own adapter
#lqs_detail
#check @LinearQuerySynthesis.Gen.bitCircA_eval
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_query
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_closed_of_query

-- LinearQuerySynthesis/Consistency/BufferWires.lean: Evaluating the queried function on the address-buffer wires
#lqs_detail
#check @LinearQuerySynthesis.Prm.run_bitCircA
#lqs_detail
#check @LinearQuerySynthesis.Elem.qOracleB
#lqs_detail
#check @LinearQuerySynthesis.Elem.qOracleB_eq
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_buf_block
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_buf_bit
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_buf_block_rz
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_buf_bit_rz
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_buf_clean1
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_buf_amp

-- LinearQuerySynthesis/Consistency/ScanColumns.lean: Lemma B.1: the gate count of the scan under the lemma's own (column-only) hypothesis
#lqs_detail
#check @LinearQuerySynthesis.Refined.XC.xletCirc_of_fix_free
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.scanProg_varsGe
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.scan_circuit_free
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.copy_norm_cols
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.selBounds_of_copy
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.selBounds_copyMat_cols
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.onePass_scan_cols
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.onePass_scan_of_copy
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.onePass_lemma_H1
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.onePass_scan_gates_cols
#lqs_detail
#check @LinearQuerySynthesis.Refined.SelC.onePass_scan_gates_of_cols

-- LinearQuerySynthesis/Consistency/PhaseWitness.lean: Theorem F.1: a term of `Sec6.PhaseCircuits`, and the labelled-column endpoint instantiated with it
#lqs_detail
#check @LinearQuerySynthesis.Sec6.PhaseCircuits.unit
#lqs_detail
#check @LinearQuerySynthesis.Sec6.PhaseCircuits.unit_cost
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_unit
#lqs_detail
#check @LinearQuerySynthesis.Sec6.swapV
#lqs_detail
#check @LinearQuerySynthesis.Sec6.swapV_hyps
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_unit_swap

-- LinearQuerySynthesis/Consistency/GateBoundRz.lean: Eq. (E.34): the elementary gate bound with the rotation word length of the cited synthesis
#lqs_detail
#check @LinearQuerySynthesis.Elem.RzSynthWith
#lqs_detail
#check @LinearQuerySynthesis.Elem.rzSynth_iff_with
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_rz
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_rz4
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_rz_of_synth

-- LinearQuerySynthesis/Consistency/BlockRz.lean: Equal-register synthesis: the clean block with the rotation words of the cited synthesis (no supplied words)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_block_rz

open Lean Elab Command in
/-- `#no_words_ok [names]`: fails unless every named statement mentions `RzSynth` and not
`WordsOK`. -/
elab "#no_words_ok " "[" ns:ident,* "]" : command => do
  for stx in ns.getElems do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx
    let ci ← getConstInfo n
    let used := ci.type.getUsedConstantsAsSet
    if used.contains ``LinearQuerySynthesis.Elem.WordsOK then
      throwError "{n} mentions WordsOK"
    unless used.contains ``LinearQuerySynthesis.Elem.RzSynth do
      throwError "{n} does not mention RzSynth"
    logInfo m!"{n}: statement mentions RzSynth, not WordsOK"

open LinearQuerySynthesis LinearQuerySynthesis.Elem in
#no_words_ok [thm11_elementary_rz, thm11_elementary_bit_rz, thm11_elementary_clean1,
  thm11_elementary_amp, thm11_elementary_amp_gen, thm11_elementary_addr_block_rz,
  thm11_elementary_addr_bit_rz]

#audit_axioms [
  LinearQuerySynthesis.Refined.RefTwice.liftM,
  LinearQuerySynthesis.Refined.RefTwice.liftM_eval,
  LinearQuerySynthesis.Refined.RefTwice.liftM_trans,
  LinearQuerySynthesis.Refined.RefTwice.Impl.subM,
  LinearQuerySynthesis.Refined.RefTwice.VImpl.liftPart,
  LinearQuerySynthesis.Refined.RefTwice.opOff_liftQ,
  LinearQuerySynthesis.Refined.RefTwice.idealU,
  LinearQuerySynthesis.Refined.RefTwice.idealV,
  LinearQuerySynthesis.Refined.RefTwice.idealV_mem,
  LinearQuerySynthesis.Refined.RefTwice.idealV_localOn,
  LinearQuerySynthesis.Refined.RefTwice.idealF_mul_dE,
  LinearQuerySynthesis.Refined.RefTwice.kick_impl_ideal,
  LinearQuerySynthesis.Refined.RefTwice.bgQft_impl_ideal,
  LinearQuerySynthesis.Refined.RefTwice.bgQft_adj_impl_ideal,
  LinearQuerySynthesis.Refined.RefTwice.prefX_ideal_err,
  LinearQuerySynthesis.Refined.RS.c5X_impl_ideal,
  LinearQuerySynthesis.Refined.RS.c2X_impl_ideal,
  LinearQuerySynthesis.Refined.RS.c6X_impl_ideal,
  LinearQuerySynthesis.Refined.RS.xst_child_vimpl,
  LinearQuerySynthesis.Refined.RS.xst_vimpl,
  LinearQuerySynthesis.Refined.RS.LevelSpecXEV,
  LinearQuerySynthesis.Refined.RS.levelSpecXEV_zero,
  LinearQuerySynthesis.Refined.RS.levelSpecXEV_succ,
  LinearQuerySynthesis.Refined.RS.levelSpecXEV_chain,
  LinearQuerySynthesis.Refined.RS.levelSpecXEV_top,
  LinearQuerySynthesis.Refined.RS.LevelSpecXEV.toI,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_twice,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_addr_of_twice,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_twice,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr_of_twice,
  LinearQuerySynthesis.Refined.RS.rH23,
  LinearQuerySynthesis.Refined.RS.prec_le_rH23,
  LinearQuerySynthesis.Refined.RS.rH23_le_rCh,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_H23,
  LinearQuerySynthesis.Refined.RS.oracleCircW_gates_le_ch,
  LinearQuerySynthesis.Gen.bitCircA_eval,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_query,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_closed_of_query,
  LinearQuerySynthesis.Prm.run_bitCircA,
  LinearQuerySynthesis.Elem.qOracleB,
  LinearQuerySynthesis.Elem.qOracleB_eq,
  LinearQuerySynthesis.Elem.thm11_elementary_buf_block,
  LinearQuerySynthesis.Elem.thm11_elementary_buf_bit,
  LinearQuerySynthesis.Elem.thm11_elementary_buf_block_rz,
  LinearQuerySynthesis.Elem.thm11_elementary_buf_bit_rz,
  LinearQuerySynthesis.Elem.thm11_elementary_buf_clean1,
  LinearQuerySynthesis.Elem.thm11_elementary_buf_amp,
  LinearQuerySynthesis.Refined.XC.xletCirc_of_fix_free,
  LinearQuerySynthesis.Refined.SelC.scanProg_varsGe,
  LinearQuerySynthesis.Refined.SelC.scan_circuit_free,
  LinearQuerySynthesis.Refined.SelC.copy_norm_cols,
  LinearQuerySynthesis.Refined.SelC.selBounds_of_copy,
  LinearQuerySynthesis.Refined.SelC.selBounds_copyMat_cols,
  LinearQuerySynthesis.Refined.SelC.onePass_scan_cols,
  LinearQuerySynthesis.Refined.SelC.onePass_scan_of_copy,
  LinearQuerySynthesis.Refined.SelC.onePass_lemma_H1,
  LinearQuerySynthesis.Refined.SelC.onePass_scan_gates_cols,
  LinearQuerySynthesis.Refined.SelC.onePass_scan_gates_of_cols,
  LinearQuerySynthesis.Sec6.PhaseCircuits.unit,
  LinearQuerySynthesis.Sec6.PhaseCircuits.unit_cost,
  LinearQuerySynthesis.Sec6.labelled_columns_unit,
  LinearQuerySynthesis.Sec6.swapV,
  LinearQuerySynthesis.Sec6.swapV_hyps,
  LinearQuerySynthesis.Sec6.labelled_columns_unit_swap,
  LinearQuerySynthesis.Elem.RzSynthWith,
  LinearQuerySynthesis.Elem.rzSynth_iff_with,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_rz,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_rz4,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_rz_of_synth,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_block_rz
]

/-! ## Randomised walk mixing, Householder reflection bounds, and linear-width preparations -/

-- Theorem J.1 (historical diagnostic): bhh Corollary 7 and Lemma 3 interface (live derivation is in MixingBridge/MixingClosure.lean)

-- Theorem J.1 (`Published.g11_special`): the eleven slots are special unitary, inverse-closed, with algebraic entries
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.g11_special
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.g11_inverses
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.g11_algebraic

-- Theorem J.1: universality of the eleven slots, and the obstruction in the printed Corollary 7 (`Published.gateSet_false`)
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.gateSet_false
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.corollary7_holds
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.bhh_iff_lemma3
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.g11_gateSet_iff
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.g11_universalSU
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.g11_gateSetSU

-- Theorem J.1: one-step walk monotonicity (`Published.longer_step`)
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.longer_step

-- Theorem J.1 (`Published.siteGate_g11`): the published local embedding of a slot is the package's physical letter
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.siteGate_phase
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.siteGate_g11

-- Theorem J.1 (`Published.haar_absorbs`): the Haar twirl absorbs unitary conjugations; the Haar measure exists
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.haar_absorbs
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.haar_exists

-- Theorem J.1 (`Published.longer_walk`): "a longer sequence is no worse"
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.longer_walk_of_unitary
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.longer_walk

-- Theorem J.1 (`Published.published_length_le`, `published_size`): the published length sits under the package's walk length; the size condition
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.published_length_le
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.published_size

-- Theorem J.1 (`Published.mixing_of_publishedSU`, `probability_publishedSU`) (historical conditional endpoints via `BHHSU` / `Corollary7SU`; live derivation from Boykin, Bourgain–Gamburd Theorem 1, and BHH Theorem 5 item 1 is in `MixingBridge/MixingClosure.lean`)
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.diamondNormLE_sub_comm
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.walk_g11_eq
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.walk_bound
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.mixing_of_designBound
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.mixing_of_published_iff
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.mixing_of_publishedSU
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.probability_publishedSU
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.oracle_publishedSU
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.strassen_publishedSU
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.quantum_and_product_publishedSU

-- LinearQuerySynthesis/Consistency/FlaggedTermF.lean: Theorem J.1: the flagged terminal with a free attenuation and round count
#lqs_detail
#check @LinearQuerySynthesis.FreeTerminalF.termCF_boundR
#lqs_detail
#check @LinearQuerySynthesis.FreeTerminalF.termCF_bound
#lqs_detail
#check @LinearQuerySynthesis.FreeTerminalF.termCF_cutoff
#lqs_detail
#check @LinearQuerySynthesis.FreeTerminalF.termCF_eq
#lqs_detail
#check @LinearQuerySynthesis.FreeTerminalF.termCF_boundR_26
#lqs_detail
#check @LinearQuerySynthesis.FreeTerminalF.termCF_bound_26

-- LinearQuerySynthesis/Consistency/FlaggedTermFElem.lean: Theorem J.1: the flagged terminal with a free attenuation in elementary gates
#lqs_detail
#check @LinearQuerySynthesis.Elem.FreeTerminalF.trm_wimpl
#lqs_detail
#check @LinearQuerySynthesis.Elem.FreeTerminalF.trmOps_eq
#lqs_detail
#check @LinearQuerySynthesis.Elem.FreeTerminalF.trm_wimpl_26
#lqs_detail
#check @LinearQuerySynthesis.Elem.FreeTerminalF.gates_trmOps_le

-- LinearQuerySynthesis/Consistency/FlaggedBuildF.lean: Theorem J.1: the flagged randomised recursion `buildF`
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.buildF

-- LinearQuerySynthesis/Consistency/FlaggedBoundF.lean: Theorem J.1: the block error of the flagged randomised recursion
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.boundF_entries
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.fastBitE_words
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.boundF
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.mixed_stageF
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.coreWordF
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.queriesF
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.isUnitaryF
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.rangeTagsF
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.ontoF
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.ungW_gWord

-- Proposition G.1: reflection product and triangular remainder error bounds (`Householder.reflection_product_error`)
#lqs_detail
#check @LinearQuerySynthesis.Householder.reflection_product_error
#lqs_detail
#check @LinearQuerySynthesis.Householder.triangular_remainder_error

-- LinearQuerySynthesis/Consistency/HouseQRDefs.lean: Proposition G.1: the exact reflection and the fixed-point Householder QR (definitions)
#lqs_detail
#check @LinearQuerySynthesis.Householder.refl
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrStep
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrRun
#lqs_detail
#check @LinearQuerySynthesis.Householder.qH

-- LinearQuerySynthesis/Consistency/HouseDefs.lean: Proposition G.1: the Householder oracle circuit and the parameters (definitions)
#lqs_detail
#check @LinearQuerySynthesis.Householder.hhCirc
#lqs_detail
#check @LinearQuerySynthesis.Householder.hhOracle
#lqs_detail
#check @LinearQuerySynthesis.Householder.hhVecs
#lqs_detail
#check @LinearQuerySynthesis.Householder.hhPhases

-- LinearQuerySynthesis/Consistency/HouseQRRunGen.lean: Proposition G.1: the induction over the pivots of the fixed-point QR, for any single-step constant
#lqs_detail
#check @LinearQuerySynthesis.Householder.runK_inv
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrRun_spec_of_step
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrRun_entry_bounds_of_step
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrRun_grid

-- LinearQuerySynthesis/Consistency/HouseHH1.lean: Proposition G.1: the exact reflection and the total-error composition of Eq. (G.21)
#lqs_detail
#check @LinearQuerySynthesis.Householder.refl_mem_unitaryGroup
#lqs_detail
#check @LinearQuerySynthesis.Householder.refl_maps_pivot
#lqs_detail
#check @LinearQuerySynthesis.Householder.total_error_of_norm_le_one
#lqs_detail
#check @LinearQuerySynthesis.Householder.total_error_of_unitary
#lqs_detail
#check @LinearQuerySynthesis.Householder.total_error_false

-- LinearQuerySynthesis/Consistency/HouseHH2a.lean: Proposition G.1: one QR step, part a (rounded square root, norm and pivot phase)
#lqs_detail
#check @LinearQuerySynthesis.Householder.sqrtG_spec
#lqs_detail
#check @LinearQuerySynthesis.Householder.hhNu_err
#lqs_detail
#check @LinearQuerySynthesis.Householder.hhPhase_spec

-- LinearQuerySynthesis/Consistency/HouseHH2b.lean: Proposition G.1: one QR step, part b (near-unitary columns)
#lqs_detail
#check @LinearQuerySynthesis.Householder.inv_norm_of_near_unitary
#lqs_detail
#check @LinearQuerySynthesis.Householder.active_col_lower
#lqs_detail
#check @LinearQuerySynthesis.Householder.active_col_upper

-- LinearQuerySynthesis/Consistency/HouseHH2c.lean: Proposition G.1: one QR step, part c (the stored vector)
#lqs_detail
#check @LinearQuerySynthesis.Householder.vec_bounds
#lqs_detail
#check @LinearQuerySynthesis.Householder.colj_bound
#lqs_detail
#check @LinearQuerySynthesis.Householder.stS_err
#lqs_detail
#check @LinearQuerySynthesis.Householder.cm_qrStep_apply

-- LinearQuerySynthesis/Consistency/HouseHH2d.lean: Proposition G.1: one QR step, part d (the updated columns)
#lqs_detail
#check @LinearQuerySynthesis.Householder.step_const
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrStep_spec

-- LinearQuerySynthesis/Consistency/HouseHH2e.lean: Proposition G.1: one QR step with the constant 48 (`qrStep_bound`)
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrStep_bound48
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrStep_bound

-- LinearQuerySynthesis/Consistency/HouseStepIface.lean: Proposition G.1: the single-step bound in the form consumed by the QR induction
#lqs_detail
#check @LinearQuerySynthesis.Householder.stepBound_of_qrStep_bound

-- LinearQuerySynthesis/Consistency/HouseQRRun.lean: Proposition G.1: the fixed-point QR bound `qrRun_spec` and the word bounds `qrRun_words`
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrRun_spec
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrRun_words

-- LinearQuerySynthesis/Consistency/HouseCircuit.lean: Proposition G.1: the Householder oracle circuit (queries, register states, error)
#lqs_detail
#check @LinearQuerySynthesis.Householder.hhCirc_queries
#lqs_detail
#check @LinearQuerySynthesis.Householder.hhCirc_card
#lqs_detail
#check @LinearQuerySynthesis.Householder.hhCirc_error

-- LinearQuerySynthesis/Consistency/HouseMain.lean: Proposition G.1: error, query and qubit clauses (`householder_synthesis`)
#lqs_detail
#check @LinearQuerySynthesis.Householder.householder_error_of_qr
#lqs_detail
#check @LinearQuerySynthesis.Householder.householder_synthesis

-- LinearQuerySynthesis/Consistency/HouseQRLocal.lean: Proposition G.1: the structure of the fixed-point QR run used by its classical cost

-- LinearQuerySynthesis/Consistency/HouseQRCost.lean: Proposition G.1: the counted fixed-point QR step and run

-- LinearQuerySynthesis/Consistency/HouseQRCostMain.lean: Proposition G.1: the classical cost of the fixed-point QR
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrStepC_val
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrRunC_val
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrStepC_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Householder.stepB_le
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrRun_classical_cost
#lqs_detail
#check @LinearQuerySynthesis.Householder.householder_qr_classical_cost

-- LinearQuerySynthesis/Consistency/LargeFractionScan.lean: Appendix H.5: the larger-fraction scan and its potential argument
#lqs_detail
#check @LinearQuerySynthesis.Exec.LargeFraction.lfScan_G
#lqs_detail
#check @LinearQuerySynthesis.Exec.LargeFraction.lfScan_potential
#lqs_detail
#check @LinearQuerySynthesis.Exec.LargeFraction.lfScan_spec
#lqs_detail
#check @LinearQuerySynthesis.Exec.LargeFraction.lfScan_rtr_le

-- LinearQuerySynthesis/Consistency/LargeFractionRows.lean: Appendix H.5: the row choice of the larger-fraction scan and the stage dimensions
#lqs_detail
#check @LinearQuerySynthesis.Exec.lfRows_spec
#lqs_detail
#check @LinearQuerySynthesis.Exec.lfPerm_spec
#lqs_detail
#check @LinearQuerySynthesis.Exec.lfPerm_spec_128
#lqs_detail
#check @LinearQuerySynthesis.Exec.stageDim_bounds

-- LinearQuerySynthesis/Consistency/IntervalF1.lean: Appendix F.2: the computed-mass implementation of the interval estimates
#lqs_detail
#check @LinearQuerySynthesis.Sec6.tableProposal_ge_of_aug
#lqs_detail
#check @LinearQuerySynthesis.Sec6.tableProposal_ge_of_aug_corollary
#lqs_detail
#check @LinearQuerySynthesis.Sec6.interval_columns_computed

-- LinearQuerySynthesis/Consistency/IntervalF2.lean: Appendix F.2: the finite-precision interval preparation with the constant C = 6
#lqs_detail
#check @LinearQuerySynthesis.Sec6.intervalPrep_eq_intervalPrepG
#lqs_detail
#check @LinearQuerySynthesis.Sec6.splitProd_error
#lqs_detail
#check @LinearQuerySynthesis.Sec6.interval_finite_error
#lqs_detail
#check @LinearQuerySynthesis.Sec6.interval_finite_error_exact

-- LinearQuerySynthesis/Consistency/FieldGcd.lean: Appendix H.3: the gcd irreducibility test is exact
#lqs_detail
#check @LinearQuerySynthesis.Refined.GF2.pgcd_eq_one_iff
#lqs_detail
#check @LinearQuerySynthesis.Refined.GF2.gcdLoop_fst
#lqs_detail
#check @LinearQuerySynthesis.Refined.GF2.gcdTest_iff
#lqs_detail
#check @LinearQuerySynthesis.Refined.GF2.gcdTest_eq_irrTest
#lqs_detail
#check @LinearQuerySynthesis.Refined.GF2.findIrrG_eq

-- LinearQuerySynthesis/Consistency/FieldGcdC.lean: Appendix H.3: the counted gcd search
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.gcdTestC_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.findIrrGC_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.findIrrGC_cost_le

-- LinearQuerySynthesis/Consistency/PhaseCoeffsC.lean: Appendix H: the counted phase coefficients of a dyadic amplitude
#lqs_detail
#check @LinearQuerySynthesis.Refined.CoefG.phaseCoeffsC_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.CoefG.phaseCoeffsC_cost_le

-- LinearQuerySynthesis/Consistency/FieldGcdD.lean: Appendix H.3, Eq. (H.16): the counted gcd search with degree tracking, O(N(n+1)^4)
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.egcdD_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.redD_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.gcdTestD_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.gcdTestD_val_eq
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.findIrrGD_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.findIrrGD_val_eq
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.egcdD_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.redD_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.gcdTestD_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.findIrrGD_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.findIrrGD_cost_le_findIrrC
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenS.FieldC.findIrrGD_cost_le_findIrrGC

-- LinearQuerySynthesis/Consistency/SubcubicEnvelope.lean: Theorem J.1, Eq. (J.1): the envelope of the bound shape and its calculus
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.Enveloped.rpow
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.Enveloped.sum
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.Quad.env
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.Poly.pow
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.PolyN.sum
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.envelope

-- LinearQuerySynthesis/Consistency/SubcubicSchedule.lean: Theorem J.1: every public schedule quantity is polynomial, the state width N^2 poly
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.ysize_polyN
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.candidates_polyN
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.fairBits_polyN
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.exponent_polyN
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.fields_polyN
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.words_polyN
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.width_quad
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.schedule_polyC
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.linked_enveloped

-- LinearQuerySynthesis/Consistency/SubcubicAssemble.lean: Theorem J.1: generic assembly of one level body of the record circuit

-- LinearQuerySynthesis/Consistency/SubcubicLevel.lean: Theorem J.1: the concrete level body satisfies `Body.Layout` and `Body.Words` up to the payload words
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecordLevelBody.level

-- LinearQuerySynthesis/Consistency/PromiseTol.lean: Equal-register synthesis: the manuscript's input tolerance and the 16-recurrence

-- LinearQuerySynthesis/Consistency/PromiseQTreeW.lean: Equal-register synthesis: the evaluator induction with the manuscript's 16-recurrence
#lqs_detail
#check @LinearQuerySynthesis.Exec.qTree_good_tl
#lqs_detail
#check @LinearQuerySynthesis.qEval_goodTop_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bit_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bitX_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bit_cleanX_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bitX_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bitX_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bitX_op_of_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bitX_of_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bit_cleanX_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bit_cleanX_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bit_cleanX_op_of_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bit_cleanX_of_w

-- LinearQuerySynthesis/Consistency/PromiseChainW.lean: Equal-register synthesis: the Boolean-circuit chain with the manuscript's 16-recurrence
#lqs_detail
#check @LinearQuerySynthesis.Prm.chain_ok_w

-- LinearQuerySynthesis/Consistency/PromiseCircW.lean: Equal-register synthesis under the manuscript's input promise (`oracle_synthesis_circuit_coord_tau`)
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_w
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitCirc_spec_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_op_of_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_of_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_op_of_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_of_w

-- LinearQuerySynthesis/Consistency/PromiseAddrLeafW.lean: Theorem A.1: the leaves of the promise re-threading (evaluator, history circuit, address chain)
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.qTreeB_good_tl
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.PrmB.qEval_goodTop_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.ChainC.chain_parts_tl
#lqs_detail
#check @LinearQuerySynthesis.Refined.ChainC.chain_circuit_pos_tl
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.PrmB.history_circuit_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.AddrS.hist_inv_tl
#lqs_detail
#check @LinearQuerySynthesis.Refined.AddrP.Adm.admW
#lqs_detail
#check @LinearQuerySynthesis.Refined.AddrP.chain_at_w

-- LinearQuerySynthesis/Consistency/PromiseA2AddrCirc.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/AddrCirc.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WireProg.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WireProg.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WireColV.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WireColV.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WireTerm.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WireTerm.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WireColS.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WireColS.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WireColT.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WireColT.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WireColO.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WireColO.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WireMainT.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WireMainT.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WireColR.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WireColR.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WirePermV.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WirePermV.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WirePermO.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WirePermO.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WirePermR.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WirePermR.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WireRowV.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WireRowV.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WireRowS.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WireRowS.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WireRowO.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WireRowO.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WireRowR.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WireRowR.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2WireFull.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/WireFull.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2ChanW.lean: Theorem A.1 under the operator tolerance: the declarations of `Refined/ChanW.lean` re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2AddressWires.lean: Theorem A.1 under the operator tolerance: the address-wire endpoints re-threaded

-- LinearQuerySynthesis/Consistency/PromiseA2Ends.lean: Theorem A.1 under the manuscript's input promise (`..._coord_tau`) and the corollaries `..._of_w`
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_addr_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_of_addr_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_addr_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_of_addr_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_of_addr_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_addr_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_of_addr_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_channel_addr_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_channel_of_addr_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_addr_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_of_addr_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_addr_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_addr_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_addr_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_of_addr_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_of_addr_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_of_addr_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_addr_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_addr_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_addr_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_of_addr_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_of_addr_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_of_addr_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_of_addr_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_of_addr_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_of_addr_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_addr_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_addr_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_addr_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_of_addr_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_of_addr_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_of_addr_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_channel_addr_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_channel_addr_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_channel_addr_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_channel_of_addr_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_channel_of_addr_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_channel_of_addr_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_addr_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_addr_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_addr_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_of_addr_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_of_addr_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_of_addr_of_w

-- LinearQuerySynthesis/Consistency/PromiseChecks.lean: Equal-register synthesis: the corollaries `_of_w`, `_op_of_w` state exactly the existing endpoints (elaboration checks)

-- LinearQuerySynthesis/Consistency/LinGeneric.lean: Corollary D.2: multiplication-free let-programs compile with a linear number of wires
#lqs_detail
#check @LinearQuerySynthesis.Refined.LX.lin_gadget_width
#lqs_detail
#check @LinearQuerySynthesis.Refined.LX.gadget_width
#lqs_detail
#check @LinearQuerySynthesis.div_two_pow_succ
#lqs_detail
#check @LinearQuerySynthesis.refined_width_le_A1

-- LinearQuerySynthesis/Consistency/LinDecL.lean: Corollary D.2: the decoder gadget with a linear number of wires
#lqs_detail
#check @LinearQuerySynthesis.Elem.decLG_impl
#lqs_detail
#check @LinearQuerySynthesis.Elem.card_decLA

-- LinearQuerySynthesis/Consistency/ElementaryMainR.lean: Elementary gates and a coarser width bound for the circuit of Theorem A.1 (`thm_main_elementary`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.thm_main_elementary

-- LinearQuerySynthesis/Consistency/LinPhLCore.lean: Corollary D.2: the linear phase gate of a preparation (core)
#lqs_detail
#check @LinearQuerySynthesis.Elem.phLProg_spec
#lqs_detail
#check @LinearQuerySynthesis.Elem.pPhL_impl
#lqs_detail
#check @LinearQuerySynthesis.Elem.length_pPhLC_le
#lqs_detail
#check @LinearQuerySynthesis.Elem.card_PPhLA

-- LinearQuerySynthesis/Consistency/LinStatements.lean: Corollary D.2 with a linear number of wires: the gadgets
#lqs_detail
#check @LinearQuerySynthesis.Elem.lletsInB_iff
#lqs_detail
#check @LinearQuerySynthesis.Elem.card_decLA_generic
#lqs_detail
#check @LinearQuerySynthesis.Elem.decLG_lin
#lqs_detail
#check @LinearQuerySynthesis.Elem.card_wiresL_le
#lqs_detail
#check @LinearQuerySynthesis.Elem.lletsCost_subLProg_le
#lqs_detail
#check @LinearQuerySynthesis.Elem.card_AWL
#lqs_detail
#check @LinearQuerySynthesis.Elem.ppD_reg
#lqs_detail
#check @LinearQuerySynthesis.Elem.subLProg_spec
#lqs_detail
#check @LinearQuerySynthesis.Elem.subLPre_spec
#lqs_detail
#check @LinearQuerySynthesis.Elem.pSubL_lin
#lqs_detail
#check @LinearQuerySynthesis.Elem.pSubL_impl
#lqs_detail
#check @LinearQuerySynthesis.Elem.pPhL_lin
#lqs_detail
#check @LinearQuerySynthesis.Elem.subLG_lin
#lqs_detail
#check @LinearQuerySynthesis.Elem.phLG_lin

-- LinearQuerySynthesis/Consistency/LinDgLProg.lean: Corollary D.2: the programs of the linear flag rotation
#lqs_detail
#check @LinearQuerySynthesis.Elem.dgLProg_spec
#lqs_detail
#check @LinearQuerySynthesis.Elem.selLProg_spec
#lqs_detail
#check @LinearQuerySynthesis.Elem.lletsCost_dgLProg_le
#lqs_detail
#check @LinearQuerySynthesis.Elem.dgLProg_mulFree

-- LinearQuerySynthesis/Consistency/LinDgL.lean: Corollary D.2: the flag rotation of the preparation with a linear number of wires
#lqs_detail
#check @LinearQuerySynthesis.Elem.dgLG_impl
#lqs_detail
#check @LinearQuerySynthesis.Elem.crLG_impl
#lqs_detail
#check @LinearQuerySynthesis.Elem.card_DgLA_le
#lqs_detail
#check @LinearQuerySynthesis.Elem.length_dgLC_le
#lqs_detail
#check @LinearQuerySynthesis.Elem.dgLG_lin_sharp
#lqs_detail
#check @LinearQuerySynthesis.Elem.dgLG_lin
#lqs_detail
#check @LinearQuerySynthesis.Elem.crLG_lin
#lqs_detail
#check @LinearQuerySynthesis.Elem.dgLTail_spec
#lqs_detail
#check @LinearQuerySynthesis.Elem.selLProg_spec

-- LinearQuerySynthesis/Consistency/LinUdL.lean: Corollary D.2: the gate ctrl U-dagger of Lemma D.1 with a linear number of wires
#lqs_detail
#check @LinearQuerySynthesis.Elem.nLG_impl
#lqs_detail
#check @LinearQuerySynthesis.Elem.udLG_impl
#lqs_detail
#check @LinearQuerySynthesis.Elem.udLG_lin_of_cr
#lqs_detail
#check @LinearQuerySynthesis.Elem.udLG_lin_of
#lqs_detail
#check @LinearQuerySynthesis.Elem.udLG_lin

-- LinearQuerySynthesis/Consistency/LinCorL.lean: Corollary D.2 with a linear number of wires (`cor42_elementary_linear`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.dOpsL_wimpl
#lqs_detail
#check @LinearQuerySynthesis.Elem.circL_err
#lqs_detail
#check @LinearQuerySynthesis.Elem.gates_circL_linear
#lqs_detail
#check @LinearQuerySynthesis.Elem.cor42_elementary_linear
#lqs_detail
#check @LinearQuerySynthesis.Elem.lin_le_quartic
#lqs_detail
#check @LinearQuerySynthesis.Elem.cor42_elementary_some

#audit_axioms [
  LinearQuerySynthesis.RandomSubcubic.Published.g11_special,
  LinearQuerySynthesis.RandomSubcubic.Published.g11_inverses,
  LinearQuerySynthesis.RandomSubcubic.Published.g11_algebraic,
  LinearQuerySynthesis.RandomSubcubic.Published.gateSet_false,
  LinearQuerySynthesis.RandomSubcubic.Published.corollary7_holds,
  LinearQuerySynthesis.RandomSubcubic.Published.bhh_iff_lemma3,
  LinearQuerySynthesis.RandomSubcubic.Published.g11_gateSet_iff,
  LinearQuerySynthesis.RandomSubcubic.Published.g11_universalSU,
  LinearQuerySynthesis.RandomSubcubic.Published.g11_gateSetSU,
  LinearQuerySynthesis.RandomSubcubic.Published.longer_step,
  LinearQuerySynthesis.RandomSubcubic.Published.siteGate_phase,
  LinearQuerySynthesis.RandomSubcubic.Published.siteGate_g11,
  LinearQuerySynthesis.RandomSubcubic.Published.haar_absorbs,
  LinearQuerySynthesis.RandomSubcubic.Published.haar_exists,
  LinearQuerySynthesis.RandomSubcubic.Published.longer_walk_of_unitary,
  LinearQuerySynthesis.RandomSubcubic.Published.longer_walk,
  LinearQuerySynthesis.RandomSubcubic.Published.published_length_le,
  LinearQuerySynthesis.RandomSubcubic.Published.published_size,
  LinearQuerySynthesis.RandomSubcubic.Published.diamondNormLE_sub_comm,
  LinearQuerySynthesis.RandomSubcubic.Published.walk_g11_eq,
  LinearQuerySynthesis.RandomSubcubic.Published.walk_bound,
  LinearQuerySynthesis.RandomSubcubic.Published.mixing_of_designBound,
  LinearQuerySynthesis.RandomSubcubic.Published.mixing_of_published_iff,
  LinearQuerySynthesis.RandomSubcubic.Published.mixing_of_publishedSU,
  LinearQuerySynthesis.RandomSubcubic.Published.probability_publishedSU,
  LinearQuerySynthesis.RandomSubcubic.Published.oracle_publishedSU,
  LinearQuerySynthesis.RandomSubcubic.Published.strassen_publishedSU,
  LinearQuerySynthesis.RandomSubcubic.Published.quantum_and_product_publishedSU,
  LinearQuerySynthesis.FreeTerminalF.termCF_boundR,
  LinearQuerySynthesis.FreeTerminalF.termCF_bound,
  LinearQuerySynthesis.FreeTerminalF.termCF_cutoff,
  LinearQuerySynthesis.FreeTerminalF.termCF_eq,
  LinearQuerySynthesis.FreeTerminalF.termCF_boundR_26,
  LinearQuerySynthesis.FreeTerminalF.termCF_bound_26,
  LinearQuerySynthesis.Elem.FreeTerminalF.trm_wimpl,
  LinearQuerySynthesis.Elem.FreeTerminalF.trmOps_eq,
  LinearQuerySynthesis.Elem.FreeTerminalF.trm_wimpl_26,
  LinearQuerySynthesis.Elem.FreeTerminalF.gates_trmOps_le,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.buildF,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.boundF_entries,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.fastBitE_words,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.boundF,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.mixed_stageF,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.coreWordF,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.queriesF,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.isUnitaryF,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.rangeTagsF,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.ontoF,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.ungW_gWord,
  LinearQuerySynthesis.Householder.reflection_product_error,
  LinearQuerySynthesis.Householder.triangular_remainder_error,
  LinearQuerySynthesis.Householder.refl,
  LinearQuerySynthesis.Householder.qrStep,
  LinearQuerySynthesis.Householder.qrRun,
  LinearQuerySynthesis.Householder.qH,
  LinearQuerySynthesis.Householder.hhCirc,
  LinearQuerySynthesis.Householder.hhOracle,
  LinearQuerySynthesis.Householder.hhVecs,
  LinearQuerySynthesis.Householder.hhPhases,
  LinearQuerySynthesis.Householder.runK_inv,
  LinearQuerySynthesis.Householder.qrRun_spec_of_step,
  LinearQuerySynthesis.Householder.qrRun_entry_bounds_of_step,
  LinearQuerySynthesis.Householder.qrRun_grid,
  LinearQuerySynthesis.Householder.refl_mem_unitaryGroup,
  LinearQuerySynthesis.Householder.refl_maps_pivot,
  LinearQuerySynthesis.Householder.total_error_of_norm_le_one,
  LinearQuerySynthesis.Householder.total_error_of_unitary,
  LinearQuerySynthesis.Householder.total_error_false,
  LinearQuerySynthesis.Householder.sqrtG_spec,
  LinearQuerySynthesis.Householder.hhNu_err,
  LinearQuerySynthesis.Householder.hhPhase_spec,
  LinearQuerySynthesis.Householder.inv_norm_of_near_unitary,
  LinearQuerySynthesis.Householder.active_col_lower,
  LinearQuerySynthesis.Householder.active_col_upper,
  LinearQuerySynthesis.Householder.vec_bounds,
  LinearQuerySynthesis.Householder.colj_bound,
  LinearQuerySynthesis.Householder.stS_err,
  LinearQuerySynthesis.Householder.cm_qrStep_apply,
  LinearQuerySynthesis.Householder.step_const,
  LinearQuerySynthesis.Householder.qrStep_spec,
  LinearQuerySynthesis.Householder.qrStep_bound48,
  LinearQuerySynthesis.Householder.qrStep_bound,
  LinearQuerySynthesis.Householder.stepBound_of_qrStep_bound,
  LinearQuerySynthesis.Householder.qrRun_spec,
  LinearQuerySynthesis.Householder.qrRun_words,
  LinearQuerySynthesis.Householder.hhCirc_queries,
  LinearQuerySynthesis.Householder.hhCirc_card,
  LinearQuerySynthesis.Householder.hhCirc_error,
  LinearQuerySynthesis.Householder.householder_error_of_qr,
  LinearQuerySynthesis.Householder.householder_synthesis,
  LinearQuerySynthesis.Householder.qrStepC_val,
  LinearQuerySynthesis.Householder.qrRunC_val,
  LinearQuerySynthesis.Householder.qrStepC_cost_le,
  LinearQuerySynthesis.Householder.stepB_le,
  LinearQuerySynthesis.Householder.qrRun_classical_cost,
  LinearQuerySynthesis.Householder.householder_qr_classical_cost,
  LinearQuerySynthesis.Exec.LargeFraction.lfScan_G,
  LinearQuerySynthesis.Exec.LargeFraction.lfScan_potential,
  LinearQuerySynthesis.Exec.LargeFraction.lfScan_spec,
  LinearQuerySynthesis.Exec.LargeFraction.lfScan_rtr_le,
  LinearQuerySynthesis.Exec.lfRows_spec,
  LinearQuerySynthesis.Exec.lfPerm_spec,
  LinearQuerySynthesis.Exec.lfPerm_spec_128,
  LinearQuerySynthesis.Exec.stageDim_bounds,
  LinearQuerySynthesis.Sec6.tableProposal_ge_of_aug,
  LinearQuerySynthesis.Sec6.tableProposal_ge_of_aug_corollary,
  LinearQuerySynthesis.Sec6.interval_columns_computed,
  LinearQuerySynthesis.Sec6.intervalPrep_eq_intervalPrepG,
  LinearQuerySynthesis.Sec6.splitProd_error,
  LinearQuerySynthesis.Sec6.interval_finite_error,
  LinearQuerySynthesis.Sec6.interval_finite_error_exact,
  LinearQuerySynthesis.Refined.GF2.pgcd_eq_one_iff,
  LinearQuerySynthesis.Refined.GF2.gcdLoop_fst,
  LinearQuerySynthesis.Refined.GF2.gcdTest_iff,
  LinearQuerySynthesis.Refined.GF2.gcdTest_eq_irrTest,
  LinearQuerySynthesis.Refined.GF2.findIrrG_eq,
  LinearQuerySynthesis.Refined.GenS.FieldC.gcdTestC_val,
  LinearQuerySynthesis.Refined.GenS.FieldC.findIrrGC_val,
  LinearQuerySynthesis.Refined.GenS.FieldC.findIrrGC_cost_le,
  LinearQuerySynthesis.Refined.CoefG.phaseCoeffsC_val,
  LinearQuerySynthesis.Refined.CoefG.phaseCoeffsC_cost_le,
  LinearQuerySynthesis.Refined.GenS.FieldC.egcdD_val,
  LinearQuerySynthesis.Refined.GenS.FieldC.redD_val,
  LinearQuerySynthesis.Refined.GenS.FieldC.gcdTestD_val,
  LinearQuerySynthesis.Refined.GenS.FieldC.gcdTestD_val_eq,
  LinearQuerySynthesis.Refined.GenS.FieldC.findIrrGD_val,
  LinearQuerySynthesis.Refined.GenS.FieldC.findIrrGD_val_eq,
  LinearQuerySynthesis.Refined.GenS.FieldC.egcdD_cost_le,
  LinearQuerySynthesis.Refined.GenS.FieldC.redD_cost_le,
  LinearQuerySynthesis.Refined.GenS.FieldC.gcdTestD_cost_le,
  LinearQuerySynthesis.Refined.GenS.FieldC.findIrrGD_cost_le,
  LinearQuerySynthesis.Refined.GenS.FieldC.findIrrGD_cost_le_findIrrC,
  LinearQuerySynthesis.Refined.GenS.FieldC.findIrrGD_cost_le_findIrrGC,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.Enveloped.rpow,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.Enveloped.sum,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.Quad.env,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.Poly.pow,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.PolyN.sum,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.envelope,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.ysize_polyN,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.candidates_polyN,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.fairBits_polyN,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.exponent_polyN,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.fields_polyN,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.words_polyN,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.width_quad,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.schedule_polyC,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.linked_enveloped,
  LinearQuerySynthesis.RandomSubcubic.RecordLevelBody.level,
  LinearQuerySynthesis.Exec.qTree_good_tl,
  LinearQuerySynthesis.qEval_goodTop_w,
  LinearQuerySynthesis.oracle_synthesis_bit_w,
  LinearQuerySynthesis.oracle_synthesis_bitX_w,
  LinearQuerySynthesis.oracle_synthesis_bit_cleanX_w,
  LinearQuerySynthesis.oracle_synthesis_bitX_tau,
  LinearQuerySynthesis.oracle_synthesis_bitX_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_bitX_op_of_w,
  LinearQuerySynthesis.oracle_synthesis_bitX_of_w,
  LinearQuerySynthesis.oracle_synthesis_bit_cleanX_tau,
  LinearQuerySynthesis.oracle_synthesis_bit_cleanX_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_bit_cleanX_op_of_w,
  LinearQuerySynthesis.oracle_synthesis_bit_cleanX_of_w,
  LinearQuerySynthesis.Prm.chain_ok_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_w,
  LinearQuerySynthesis.Prm.bitCirc_spec_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_op_of_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_of_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_op_of_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_of_w,
  LinearQuerySynthesis.Refined.Bin.qTreeB_good_tl,
  LinearQuerySynthesis.Refined.Bin.PrmB.qEval_goodTop_w,
  LinearQuerySynthesis.Refined.ChainC.chain_parts_tl,
  LinearQuerySynthesis.Refined.ChainC.chain_circuit_pos_tl,
  LinearQuerySynthesis.Refined.Bin.PrmB.history_circuit_w,
  LinearQuerySynthesis.Refined.AddrS.hist_inv_tl,
  LinearQuerySynthesis.Refined.AddrP.Adm.admW,
  LinearQuerySynthesis.Refined.AddrP.chain_at_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_addr_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_of_addr_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_addr_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_of_addr_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_of_addr_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_addr_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_of_addr_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_channel_addr_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_channel_of_addr_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_addr_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_of_addr_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_addr_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_addr_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_addr_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_of_addr_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_of_addr_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_of_addr_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_addr_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_addr_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_addr_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_of_addr_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_of_addr_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_of_addr_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_of_addr_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_of_addr_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_of_addr_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_addr_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_addr_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_addr_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_of_addr_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_of_addr_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_of_addr_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_channel_addr_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_channel_addr_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_channel_addr_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_channel_of_addr_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_channel_of_addr_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_channel_of_addr_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_addr_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_addr_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_addr_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_of_addr_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_of_addr_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_of_addr_of_w,
  LinearQuerySynthesis.Refined.LX.lin_gadget_width,
  LinearQuerySynthesis.Refined.LX.gadget_width,
  LinearQuerySynthesis.div_two_pow_succ,
  LinearQuerySynthesis.refined_width_le_A1,
  LinearQuerySynthesis.Elem.decLG_impl,
  LinearQuerySynthesis.Elem.card_decLA,
  LinearQuerySynthesis.Refined.RS.thm_main_elementary,
  LinearQuerySynthesis.Elem.phLProg_spec,
  LinearQuerySynthesis.Elem.pPhL_impl,
  LinearQuerySynthesis.Elem.length_pPhLC_le,
  LinearQuerySynthesis.Elem.card_PPhLA,
  LinearQuerySynthesis.Elem.lletsInB_iff,
  LinearQuerySynthesis.Elem.card_decLA_generic,
  LinearQuerySynthesis.Elem.decLG_lin,
  LinearQuerySynthesis.Elem.card_wiresL_le,
  LinearQuerySynthesis.Elem.lletsCost_subLProg_le,
  LinearQuerySynthesis.Elem.card_AWL,
  LinearQuerySynthesis.Elem.ppD_reg,
  LinearQuerySynthesis.Elem.subLProg_spec,
  LinearQuerySynthesis.Elem.subLPre_spec,
  LinearQuerySynthesis.Elem.pSubL_lin,
  LinearQuerySynthesis.Elem.pSubL_impl,
  LinearQuerySynthesis.Elem.pPhL_lin,
  LinearQuerySynthesis.Elem.subLG_lin,
  LinearQuerySynthesis.Elem.phLG_lin,
  LinearQuerySynthesis.Elem.dgLProg_spec,
  LinearQuerySynthesis.Elem.selLProg_spec,
  LinearQuerySynthesis.Elem.lletsCost_dgLProg_le,
  LinearQuerySynthesis.Elem.dgLProg_mulFree,
  LinearQuerySynthesis.Elem.dgLG_impl,
  LinearQuerySynthesis.Elem.crLG_impl,
  LinearQuerySynthesis.Elem.card_DgLA_le,
  LinearQuerySynthesis.Elem.length_dgLC_le,
  LinearQuerySynthesis.Elem.dgLG_lin_sharp,
  LinearQuerySynthesis.Elem.dgLG_lin,
  LinearQuerySynthesis.Elem.crLG_lin,
  LinearQuerySynthesis.Elem.dgLTail_spec,
  LinearQuerySynthesis.Elem.nLG_impl,
  LinearQuerySynthesis.Elem.udLG_impl,
  LinearQuerySynthesis.Elem.udLG_lin_of_cr,
  LinearQuerySynthesis.Elem.udLG_lin_of,
  LinearQuerySynthesis.Elem.udLG_lin,
  LinearQuerySynthesis.Elem.dOpsL_wimpl,
  LinearQuerySynthesis.Elem.circL_err,
  LinearQuerySynthesis.Elem.gates_circL_linear,
  LinearQuerySynthesis.Elem.cor42_elementary_linear,
  LinearQuerySynthesis.Elem.lin_le_quartic,
  LinearQuerySynthesis.Elem.cor42_elementary_some
]

/-! ## Controlled elementary gates, multiply-accumulate circuits, and uniform quantum generation -/

-- LinearQuerySynthesis/Consistency/ElemJ1CtrlGate.lean: Theorem J.1 in elementary gates: an elementary gate controlled by one wire, exactly
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.Impl.of_ctrlGate

-- LinearQuerySynthesis/Consistency/ElemJ1DigitProg.lean: Theorem J.1 in elementary gates: the digit test of a stored word as a let-program
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.digBits
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.wordDigits_eq_map

-- LinearQuerySynthesis/Consistency/ElemJ1WordGate.lean: Theorem J.1 in elementary gates: one word-controlled embedded elementary gate, exactly
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.Impl.of_slot
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.slotM_eq_ctrlG

-- LinearQuerySynthesis/Consistency/ElemJ1SlotR.lean: Theorem J.1 in elementary gates: the word-controlled gate through a word reader
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.Impl.of_slotR

-- Theorem J.1 in elementary gates: factorisation of the fixed undo-gate matrix (`ElemJ1.wrap_gate_factor`)
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.wrap_gate_factor

-- LinearQuerySynthesis/Consistency/ElemJ1Wrap.lean: Theorem J.1 in elementary gates: the elementary implementation of `RecursiveBuffer.wrap`
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.WImpl.of_wrap
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.Impl.of_wrapGate
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.wrapGate_eq_slots
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.card_WW
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.length_gateC_le
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.counts_wrap

-- LinearQuerySynthesis/Consistency/ElemJ1WrapF.lean: Theorem J.1 in elementary gates: the word-buffer step in the form `RecursiveCircuitF.WrapImpl`
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.wrapImpl_holds
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.wrapImpl_of_le
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.portIfaceOf
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.WImpl.relabelE
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.WImpl.congrEnc

--

-- LinearQuerySynthesis/Consistency/ElemJ1V5Iface.lean: Theorem J.1 in elementary gates: top-level interface (`TopSpecRE`, `TopSpecT`)

-- LinearQuerySynthesis/Consistency/ElemJ1LevelRE.lean: Theorem J.1 in elementary gates: the level induction of the flagged recursion
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.levelSpecRE_base
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.levelSpecRE_next
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.levelSpecRE_chain
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.levelSpecRE_chain_of

-- LinearQuerySynthesis/Consistency/ElemJ1TopRE.lean: Theorem J.1 in elementary gates: the top level in the form `ElemJ1.TopSpecRE`
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.completeWords_of_heq
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.topSpecRE_of_levels

-- LinearQuerySynthesis/Consistency/ElemJ1V5Num.lean: Theorem J.1 in elementary gates: numeric bounds for the top-level specification
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.ppOf_ok
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.nAW_poly
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.gAW_poly
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.err_le
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.Cb_le

-- LinearQuerySynthesis/Consistency/ElemJ1V6.lean: Theorem J.1 in elementary gates: polynomial bounds on the wires and gates
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.size_poly
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.acap_poly
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.counts_poly

-- LinearQuerySynthesis/Consistency/ElemJ1V5Bridge.lean: Theorem J.1 in elementary gates: top-level specification `TopSpecT` at the public schedule
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.top_core
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.topSpecT

-- LinearQuerySynthesis/Consistency/ElemJ1V7a.lean: Theorem J.1 in elementary gates: generic pieces of the elementary circuit

-- LinearQuerySynthesis/Consistency/ElemJ1V7.lean: Theorem J.1 in elementary gates: `j1_elementary_of_top` from any `TopSpecT`
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_of_top

-- LinearQuerySynthesis/Consistency/ElemJ1V7Main.lean: Theorem J.1 in elementary gates (`ElemJ1.j1_elementary`)
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary

-- LinearQuerySynthesis/Consistency/ElemJ1V7Cor.lean: Theorem J.1 in elementary gates with the walk constant bound once (`j1_elementary_closed`)
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_closed

-- LinearQuerySynthesis/Consistency/ElemJ1V7SU.lean: Theorem J.1 in elementary gates under the published premises (`j1_elementary_publishedSU`)
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_publishedSU

-- LinearQuerySynthesis/Consistency/CitedBennettGate.lean: Theorem F.1: the package's reversible circuits in the gate model of Appendix F
#lqs_detail
#check @LinearQuerySynthesis.Gates.clRun_map_ofRG
#lqs_detail
#check @LinearQuerySynthesis.Gates.nonClifford_map_ofRG

-- LinearQuerySynthesis/Consistency/CitedMulAddArith.lean: Theorem F.1: the arithmetic of the multiply-accumulate circuit
#lqs_detail
#check @LinearQuerySynthesis.Sec6.MulAddProof.g_err
#lqs_detail
#check @LinearQuerySynthesis.Sec6.MulAddProof.fwd_circ
#lqs_detail
#check @LinearQuerySynthesis.Sec6.MulAddProof.fwd_gates
#lqs_detail
#check @LinearQuerySynthesis.Sec6.MulAddProof.bwd_in

-- LinearQuerySynthesis/Consistency/CitedSources.lean: Theorem F.1: the cited rotation-synthesis results as published, and the package form derived
#lqs_detail
#check @LinearQuerySynthesis.Cited.rzSynth_of_published

-- LinearQuerySynthesis/Consistency/CitedPublished.lean: Theorem F.1: published statements and the package forms derived (standalone checks)
#lqs_detail
#check @LinearQuerySynthesis.Cited.rademacherJLWith_twelve_of_published
#lqs_detail
#check @LinearQuerySynthesis.Cited.rademacherJL_of_published
#lqs_detail
#check @LinearQuerySynthesis.Cited.su2_sign
#lqs_detail
#check @LinearQuerySynthesis.Cited.ratSum_eq_sum
#lqs_detail
#check @LinearQuerySynthesis.Cited.formula_pad

-- LinearQuerySynthesis/Consistency/CitedSlc.lean: Theorem F.1: a straight-line Boolean circuit as a clean Appendix F circuit (Bennett)
#lqs_detail
#check @LinearQuerySynthesis.Gates.exists_circ_of_slc

-- LinearQuerySynthesis/Consistency/CitedMulAdd.lean: Theorem F.1: the reversible complex multiply-accumulate

-- LinearQuerySynthesis/Consistency/CitedMulAddMain.lean: Theorem F.1: the two passes and the multiply-accumulate circuit (`Sec6.mulAddCircuits`)
#lqs_detail
#check @LinearQuerySynthesis.Sec6.MulAddProof.cwAdd_cwAdd_neg
#lqs_detail
#check @LinearQuerySynthesis.Sec6.MulAddProof.exists_fwd
#lqs_detail
#check @LinearQuerySynthesis.Sec6.MulAddProof.exists_bwd
#lqs_detail
#check @LinearQuerySynthesis.Sec6.MulAddProof.exists_mulAdd
#lqs_detail
#check @LinearQuerySynthesis.Sec6.mulAddCircuits

-- LinearQuerySynthesis/Consistency/CitedAngleArith.lean: Theorem F.1: the error lemmas of the flag-angle arithmetic
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagAngleProof.sqrt_step
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagAngleProof.angleFloor_arg
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagAngleProof.abs_arcsin_sub_le

-- LinearQuerySynthesis/Consistency/CitedAngleDefs.lean: Theorem F.1: the definitions of the flag-angle words

-- LinearQuerySynthesis/Consistency/CitedU3Prog.lean: Theorem F.1: the let-program of the angle circuit and its values

-- LinearQuerySynthesis/Consistency/CitedU3Range.lean: Theorem F.1: ranges and size of the angle program

-- LinearQuerySynthesis/Consistency/CitedU3.lean: Theorem F.1: the angle circuit (`FlagAngleProof.exists_angle_circ`)
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagAngleProof.exists_angle_circ

-- LinearQuerySynthesis/Consistency/CitedU4.lean: Theorem F.1: the error of the flag-angle words (`angW_binCode`, `acute_err`, `clip_err`)
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagAngleProof.angW_binCode
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagAngleProof.acute_err
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagAngleProof.clip_err

-- LinearQuerySynthesis/Consistency/CitedDefs.lean: Theorem F.1: the definitions

-- LinearQuerySynthesis/Consistency/CitedU5.lean: Theorem F.1: `RzSynthesis` (gate model of Appendix F) from `Elem.RzSynth`
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagRotProof.rzSynthesis_of_rzSynth

-- LinearQuerySynthesis/Consistency/CitedU6.lean: Theorem F.1: rotation words of length O((1 + log(1/eta))^4) from the published statements
#lqs_detail
#check @LinearQuerySynthesis.Cited.rzSynthWith_four_of_published
#lqs_detail
#check @LinearQuerySynthesis.Cited.rzSynthWith_four_of_published'

-- LinearQuerySynthesis/Consistency/CitedU7.lean: Theorem J.1: `RationalNineQuarters` from [amanovMatrixPolynomials], Theorem 1.1
#lqs_detail
#check @LinearQuerySynthesis.Cited.rankBigO_three
#lqs_detail
#check @LinearQuerySynthesis.Cited.rationalNineQuarters_of_published

--
#lqs_detail
#check @LinearQuerySynthesis.Gates.exists_circ_of_slc
#lqs_detail
#check @LinearQuerySynthesis.Cited.rzGen_of_published
#lqs_detail
#check @LinearQuerySynthesis.Cited.rzSynthWith_four_of_published
#lqs_detail
#check @LinearQuerySynthesis.Cited.rzSynthWith_four_of_published'
#lqs_detail
#check @LinearQuerySynthesis.Cited.rankBigO_three
#lqs_detail
#check @LinearQuerySynthesis.Cited.rationalNineQuarters_of_published
#lqs_detail
#check @LinearQuerySynthesis.Sec6.MulAddProof.cwAdd_cwAdd_neg
#lqs_detail
#check @LinearQuerySynthesis.Sec6.MulAddProof.exists_fwd
#lqs_detail
#check @LinearQuerySynthesis.Sec6.MulAddProof.exists_bwd
#lqs_detail
#check @LinearQuerySynthesis.Sec6.MulAddProof.exists_mulAdd
#lqs_detail
#check @LinearQuerySynthesis.Sec6.mulAddCircuits
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagAngleProof.angOut_lt
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagAngleProof.angW_binCode
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagAngleProof.acute_err
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagAngleProof.clip_err
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagAngleProof.exists_angle_circ
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagRotProof.flagAngleArith
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagRotProof.rzSynthesis_of_rzSynth

-- LinearQuerySynthesis/Consistency/CitedExplicit.lean: Theorem F.1: the three primitives with their constants explicit
#lqs_detail
#check @LinearQuerySynthesis.Sec6.mulAddCircuitsWith_1000_2
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagRotProof.flagAngleArithWith_4e9_6
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagRotProof.rzSynthesisWith_of_rzSynthWith
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagRotProof.rzSynthesisWith_four_of_published
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagRotProof.rzSynthesis_of_published
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagRotProof.rzSynthesis_of_published_four
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagRotProof.flagRotCircuits_of_rzSynthesis
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagRotProof.flagRotCircuits_of_published
#lqs_detail
#check @LinearQuerySynthesis.Sec6.FlagRotProof.primitives_explicit_of_published

-- LinearQuerySynthesis/Consistency/CitedIntervalExplicit.lean: Theorem F.1: the interval variant of Appendix F.2 with c1 = 48
#lqs_detail
#check @LinearQuerySynthesis.Sec6.JLTransfer.jl_transfer_family_with
#lqs_detail
#check @LinearQuerySynthesis.Sec6.interval_columns_proved_with
#lqs_detail
#check @LinearQuerySynthesis.Sec6.interval_columns_proved_48_of_published

-- LinearQuerySynthesis/Consistency/CitedEndpointsRz.lean: Theorem F.1: the six endpoints from `RzSynthesis` alone
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_rzSynthesis
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_main_of_rzSynthesis
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_rzSynthesis_lin
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_main_of_rzSynthesis_lin
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_rzSynthesis_of_lin
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_main_of_rzSynthesis_of_lin

-- LinearQuerySynthesis/Consistency/CitedEndpoints.lean: Theorem F.1: the endpoints from the published statements only
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_published
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_main_of_published
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_published_lin
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_main_of_published_lin
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_published_of_lin
#lqs_detail
#check @LinearQuerySynthesis.Sec6.labelled_columns_main_of_published_of_lin
#lqs_detail
#check @LinearQuerySynthesis.Sec6.interval_columns_of_published
#lqs_detail
#check @LinearQuerySynthesis.Sec6.interval_columns_proved_of_published
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_rz4_of_published

-- LinearQuerySynthesis/Consistency/CitedNineQuarters.lean: Theorem J.1: the randomised compiler's nine-quarters theorems from the published one
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Exponent.emitted_at_nine_quarters_of_published
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.GateExponent.boolean_at_nine_quarters_of_published
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.GateExponent.batch_at_nine_quarters_of_published
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.GateExponent.exact_at_nine_quarters_of_published
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.GateExponent.exact_batch_of_published
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ComplexStageExponent.linked_of_published
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SameFormula.quantum_and_product_of_published
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.StageBatch.product_lengths_of_published
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.WiredExponent.kernel_of_published
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.WiredExponent.kernel_emitted_of_published
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.WiredExponent.kernel_of_emitted_of_published
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ClosedMixing.quantum_and_product_of_published

-- LinearQuerySynthesis/Consistency/LargeFractionDefs.lean: Appendix H.5: the gate count of the larger-fraction scan, definitions

-- Appendix H.5: the program of the larger-fraction scan (`Refined.LFC.step_size`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.step_size
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfProg_size
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfScanProg_size
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lf_gate_arith
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfV_step
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfV_selI

-- LinearQuerySynthesis/Consistency/LargeFractionBounds.lean: Appendix H.5: the structure `LFBounds`

-- LinearQuerySynthesis/Consistency/LargeFractionP1.lean: Appendix H.5: the numerators of one step of the larger-fraction scan
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfAccept_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfStep_G_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfStep_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfInit_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfTruth
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfAcc_truth

-- LinearQuerySynthesis/Consistency/LargeFractionP2Ok.lean: Appendix H.5: every entry of the scan program is well formed
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfProg_ok

-- LinearQuerySynthesis/Consistency/LargeFractionP2Fix.lean: Appendix H.5: the values `lfV` are the fixed point of the scan program
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfProg_ok
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfProg_fix

-- LinearQuerySynthesis/Consistency/LargeFractionP3.lean: Appendix H.5: the semantic bounds of the scan and the selection bits
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfBounds_copy
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfSel_eq

-- LinearQuerySynthesis/Consistency/LargeFractionP4Val.lean: Appendix H.5: every value of the scan program is in range
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfV_le

-- LinearQuerySynthesis/Consistency/LargeFractionP4Ent.lean: Appendix H.5: every entry of the scan program is in range
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfV_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfProg_allIn

-- LinearQuerySynthesis/Consistency/LargeFractionP5a.lean: Appendix H.5: the word length and the offset of the scan instance
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfW_ok
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.offB_ok

-- LinearQuerySynthesis/Consistency/LargeFractionP5.lean: Appendix H.5: the Boolean gate count of the larger-fraction scan (`lf_scan_gates`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lf_scan_gates
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lf_circuit
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfIn_ynum
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lfW_count

-- LinearQuerySynthesis/Consistency/PromiseBaseB.lean: Input promise: the leaves of the elementary and generator endpoints at the operator tolerance `tolW`
#lqs_detail
#check @LinearQuerySynthesis.Prm.acc_capW
#lqs_detail
#check @LinearQuerySynthesis.Gen.AsmT.Uin_le_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.levelSpecE_top_w

-- LinearQuerySynthesis/Consistency/PromiseWGenCostFinal.lean: Input promise: `Gen.CostFinal` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Gen.bitCircC_cost_final_w

-- LinearQuerySynthesis/Consistency/PromiseTGenCostFinal.lean: Input promise: the `Gen.CostFinal` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Gen.bitCircC_cost_final_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.bitCircC_cost_final_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.bitCircC_cost_final_of_w

-- LinearQuerySynthesis/Consistency/PromiseWGenCompileAll.lean: Input promise: `Gen.CompileAll` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Gen.compileC_cost_le_w
#lqs_detail
#check @LinearQuerySynthesis.Gen.compileC_spec_w

-- LinearQuerySynthesis/Consistency/PromiseTGenCompileAll.lean: Input promise: the `Gen.CompileAll` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Gen.compileC_cost_le_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.compileC_cost_le_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.compileC_cost_le_of_w
#lqs_detail
#check @LinearQuerySynthesis.Gen.compileC_spec_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.compileC_spec_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.compileC_spec_of_w

-- LinearQuerySynthesis/Consistency/PromiseWGenQOracleC.lean: Input promise: `Gen.QOracleC` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_spec_w

-- LinearQuerySynthesis/Consistency/PromiseTGenQOracleC.lean: Input promise: the `Gen.QOracleC` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_spec_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_spec_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_spec_of_w

-- LinearQuerySynthesis/Consistency/PromiseWBitCircBasics.lean: Input promise: `Consistency.BitCircBasics` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitOut_lt_w

-- LinearQuerySynthesis/Consistency/PromiseTBitCircBasics.lean: Input promise: the `Consistency.BitCircBasics` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitOut_lt_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitOut_lt_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitOut_lt_of_w

-- LinearQuerySynthesis/Consistency/PromiseWElemMainEG.lean: Input promise: `Elem.MainEG` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_block_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_rz_w

-- LinearQuerySynthesis/Consistency/PromiseTElemMainEG.lean: Input promise: the `Elem.MainEG` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_block_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_block_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_block_of_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_of_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_rz_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_rz_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_rz_of_w

-- LinearQuerySynthesis/Consistency/PromiseWElemCleanEG.lean: Input promise: `Elem.CleanEG` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_clean1_w

-- LinearQuerySynthesis/Consistency/PromiseTElemCleanEG.lean: Input promise: the `Elem.CleanEG` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_clean1_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_clean1_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_clean1_of_w

-- LinearQuerySynthesis/Consistency/PromiseWElemAmpEG.lean: Input promise: `Elem.AmpEG` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_w

-- LinearQuerySynthesis/Consistency/PromiseTElemAmpEG.lean: Input promise: the `Elem.AmpEG` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_of_w

-- LinearQuerySynthesis/Consistency/PromiseWElemUnifEG.lean: Input promise: `Elem.UnifEG` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_w

-- LinearQuerySynthesis/Consistency/PromiseTElemUnifEG.lean: Input promise: the `Elem.UnifEG` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_of_w

-- LinearQuerySynthesis/Consistency/PromiseWElementaryQueryCost.lean: Input promise: `Consistency.ElementaryQueryCost` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Gen.qZb_le_w
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_cost_closed_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_closed_w

-- LinearQuerySynthesis/Consistency/PromiseTElementaryQueryCost.lean: Input promise: the `Consistency.ElementaryQueryCost` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Gen.qZb_le_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qZb_le_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qZb_le_of_w
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_cost_closed_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_cost_closed_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_cost_closed_of_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_closed_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_closed_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_closed_of_w

-- LinearQuerySynthesis/Consistency/PromiseWElementaryGateBound.lean: Input promise: `Consistency.ElementaryGateBound` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_w

-- LinearQuerySynthesis/Consistency/PromiseTElementaryGateBound.lean: Input promise: the `Consistency.ElementaryGateBound` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_of_w

-- LinearQuerySynthesis/Consistency/PromiseWAddressBuffer.lean: Input promise: `Consistency.AddressBuffer` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_block_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.qOracleA_compileC_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_block_rz_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_rz_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_clean1_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_amp_w

-- LinearQuerySynthesis/Consistency/PromiseTAddressBuffer.lean: Input promise: the `Consistency.AddressBuffer` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_block_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_block_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_block_of_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.qOracleA_compileC_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.qOracleA_compileC_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.qOracleA_compileC_of_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_of_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_block_rz_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_block_rz_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_block_rz_of_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_rz_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_rz_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_rz_of_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_clean1_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_clean1_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_clean1_of_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_amp_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_amp_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_addr_amp_of_w

-- LinearQuerySynthesis/Consistency/PromiseWElemMainE.lean: Input promise: `Elem.MainE` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_w

-- LinearQuerySynthesis/Consistency/PromiseTElemMainE.lean: Input promise: the `Elem.MainE` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_of_w

-- LinearQuerySynthesis/Consistency/PromiseWElemCountE.lean: Input promise: `Elem.CountE` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_poly_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_rz_w

-- LinearQuerySynthesis/Consistency/PromiseTElemCountE.lean: Input promise: the `Elem.CountE` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_poly_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_poly_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_poly_of_w
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_rz_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_rz_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Elem.thm11_elementary_rz_of_w

-- LinearQuerySynthesis/Consistency/PromiseWRefinedBinMain.lean: Input promise: `Refined.BinMain` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.refined_synthesis_dyadic_w

-- LinearQuerySynthesis/Consistency/PromiseTRefinedBinMain.lean: Input promise: the `Refined.BinMain` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.refined_synthesis_dyadic_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.refined_synthesis_dyadic_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.refined_synthesis_dyadic_of_w

-- LinearQuerySynthesis/Consistency/PromiseWRefinedBinOracle.lean: Input promise: `Refined.BinOracle` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_clean_w

-- LinearQuerySynthesis/Consistency/PromiseTRefinedBinOracle.lean: Input promise: the `Refined.BinOracle` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_clean_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_clean_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_clean_of_w

-- LinearQuerySynthesis/Consistency/PromiseWBitCircInputs.lean: Input promise: `Consistency.BitCircInputs` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitCircA_spec_w

-- LinearQuerySynthesis/Consistency/PromiseTBitCircInputs.lean: Input promise: the `Consistency.BitCircInputs` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitCircA_spec_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitCircA_spec_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitCircA_spec_of_w

-- LinearQuerySynthesis/Consistency/PromiseWBitEvaluationCost.lean: Input promise: `Consistency.BitEvaluationCost` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitEval_spec_w
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitEval_cost_le_w

-- LinearQuerySynthesis/Consistency/PromiseTBitEvaluationCost.lean: Input promise: the `Consistency.BitEvaluationCost` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitEval_spec_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitEval_spec_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitEval_spec_of_w
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitEval_cost_le_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitEval_cost_le_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.bitEval_cost_le_of_w

-- LinearQuerySynthesis/Consistency/PromiseWElementaryQueryEval.lean: Input promise: `Consistency.ElementaryQueryEval` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_length_w
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_length_closed_w
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_spec_w
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_cost_le_w
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_cost_le_adapter_w

-- LinearQuerySynthesis/Consistency/PromiseTElementaryQueryEval.lean: Input promise: the `Consistency.ElementaryQueryEval` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_length_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_length_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_length_of_w
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_length_closed_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_length_closed_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qOracleC_length_closed_of_w
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_spec_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_spec_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_spec_of_w
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_cost_le_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_cost_le_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_cost_le_of_w
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_cost_le_adapter_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_cost_le_adapter_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Gen.qEval_cost_le_adapter_of_w

-- LinearQuerySynthesis/Consistency/PromiseD2W.lean: Input promise for the refined circuit (`thm_main_elementary`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.thm_main_elementary_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.thm_main_elementary_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.thm_main_elementary_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.thm_main_elementary_of_w

-- LinearQuerySynthesis/Consistency/PromiseBaseC.lean: Input promise: the leaves of the complex-input endpoints at the operator tolerance `tolW`
#lqs_detail
#check @LinearQuerySynthesis.levelSpec_top_w
#lqs_detail
#check @LinearQuerySynthesis.good_mono_nu
#lqs_detail
#check @LinearQuerySynthesis.Prm.GoodTop.goodTopW

-- LinearQuerySynthesis/Consistency/PromiseWEvalMain.lean: Input promise: `EvalMain` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_goodW
#lqs_detail
#check @LinearQuerySynthesis.exEval_goodTopW
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_exEval_w

-- LinearQuerySynthesis/Consistency/PromiseTEvalMain.lean: Input promise: the `EvalMain` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_exEval_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_exEval_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_exEval_of_w

-- LinearQuerySynthesis/Consistency/PromiseWEvalDyadic.lean: Input promise: `EvalDyadic` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_dyadic_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_evaluators_w

-- LinearQuerySynthesis/Consistency/PromiseTEvalDyadic.lean: Input promise: the `EvalDyadic` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_dyadic_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_dyadic_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_dyadic_of_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_evaluators_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_evaluators_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_evaluators_of_w

-- LinearQuerySynthesis/Consistency/PromiseWMainTheorem.lean: Input promise: `MainTheorem` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_diamond_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_clean_w

-- LinearQuerySynthesis/Consistency/PromiseTMainTheorem.lean: Input promise: the `MainTheorem` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_of_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_diamond_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_diamond_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_diamond_of_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_clean_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_clean_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_clean_of_w

-- LinearQuerySynthesis/Consistency/PromiseWCleanBit.lean: Input promise: `CleanBit` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bit_clean_w

-- LinearQuerySynthesis/Consistency/PromiseTCleanBit.lean: Input promise: the `CleanBit` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bit_clean_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bit_clean_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_bit_clean_of_w

-- LinearQuerySynthesis/Consistency/PromiseWCircuitWidthO.lean: Input promise: `Consistency.CircuitWidthO` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_O_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_O_w

-- LinearQuerySynthesis/Consistency/PromiseTCircuitWidthO.lean: Input promise: the `Consistency.CircuitWidthO` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_O_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_O_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_O_of_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_O_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_O_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_O_of_w

-- LinearQuerySynthesis/Consistency/PromiseWDesignatedRegisters.lean: Input promise: `Consistency.DesignatedRegisters` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_reg_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_reg_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_of_reg_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_of_reg_w

-- LinearQuerySynthesis/Consistency/PromiseTDesignatedRegisters.lean: Input promise: the `Consistency.DesignatedRegisters` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_reg_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_reg_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_reg_of_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_reg_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_reg_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_reg_of_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_of_reg_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_of_reg_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_of_reg_of_w
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_of_reg_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_of_reg_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.oracle_synthesis_circuit_disc_of_reg_of_w

-- LinearQuerySynthesis/Consistency/PromiseWSelCircTop.lean: Input promise: `SelCirc.Top` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.SelC.top_stage_circuit_w

-- LinearQuerySynthesis/Consistency/PromiseTSelCircTop.lean: Input promise: the `SelCirc.Top` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.SelC.top_stage_circuit_tau
#lqs_detail
#check @LinearQuerySynthesis.SelC.top_stage_circuit_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.SelC.top_stage_circuit_of_w

-- LinearQuerySynthesis/Consistency/PromiseWOracleBit.lean: Input promise: `OracleBit` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.top_rowsC_cost_w

-- LinearQuerySynthesis/Consistency/PromiseTOracleBit.lean: Input promise: the `OracleBit` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.top_rowsC_cost_tau
#lqs_detail
#check @LinearQuerySynthesis.top_rowsC_cost_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.top_rowsC_cost_of_w

-- LinearQuerySynthesis/Consistency/PromiseWFbCircOracleCirc.lean: Input promise: `FbCirc.OracleCirc` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_w

-- LinearQuerySynthesis/Consistency/PromiseTFbCircOracleCirc.lean: Input promise: the `FbCirc.OracleCirc` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_of_w

-- LinearQuerySynthesis/Consistency/PromiseWFbCircOracleSize.lean: Input promise: `FbCirc.OracleSize` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_perm_w

-- LinearQuerySynthesis/Consistency/PromiseTFbCircOracleSize.lean: Input promise: the `FbCirc.OracleSize` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_perm_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_perm_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_perm_of_w

-- LinearQuerySynthesis/Consistency/PromiseWFbCircTermBit.lean: Input promise: `FbCirc.TermBit` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit2_w
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_term_w

-- LinearQuerySynthesis/Consistency/PromiseTFbCircTermBit.lean: Input promise: the `FbCirc.TermBit` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit2_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit2_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit2_of_w
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_term_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_term_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_term_of_w

-- LinearQuerySynthesis/Consistency/PromiseWFbCircRowBit.lean: Input promise: `FbCirc.RowBit` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit3_w
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_row_w

-- LinearQuerySynthesis/Consistency/PromiseTFbCircRowBit.lean: Input promise: the `FbCirc.RowBit` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit3_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit3_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit3_of_w
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_row_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_row_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Prm.oracle_bit_circuit_row_of_w

-- LinearQuerySynthesis/Consistency/PromiseWRefinedChainWord.lean: Input promise: `Refined.ChainWord` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_table_w

-- LinearQuerySynthesis/Consistency/PromiseTRefinedChainWord.lean: Input promise: the `Refined.ChainWord` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_table_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_table_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_table_of_w

-- LinearQuerySynthesis/Consistency/PromiseWRefinedWireTop.lean: Input promise: `Refined.WireTop` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.WireA.refined_wire_logical_w

-- LinearQuerySynthesis/Consistency/PromiseTRefinedWireTop.lean: Input promise: the `Refined.WireTop` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.WireA.refined_wire_logical_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.WireA.refined_wire_logical_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.WireA.refined_wire_logical_of_w

-- LinearQuerySynthesis/Consistency/PromiseWRefinedCmpW.lean: Input promise: `Refined.CmpW` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_w

-- LinearQuerySynthesis/Consistency/PromiseTRefinedCmpW.lean: Input promise: the `Refined.CmpW` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_of_w

-- LinearQuerySynthesis/Consistency/PromiseWRefinedFinW.lean: Input promise: `Refined.FinW` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_w

-- LinearQuerySynthesis/Consistency/PromiseTRefinedFinW.lean: Input promise: the `Refined.FinW` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_of_w

-- LinearQuerySynthesis/Consistency/PromiseWRefinedEnvW.lean: Input promise: `Refined.EnvW` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_poly_w

-- LinearQuerySynthesis/Consistency/PromiseTRefinedEnvW.lean: Input promise: the `Refined.EnvW` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_poly_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_poly_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_final_poly_of_w

-- LinearQuerySynthesis/Consistency/PromiseWRefinedEpsW.lean: Input promise: `Refined.EpsW` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_eps_w

-- LinearQuerySynthesis/Consistency/PromiseTRefinedEpsW.lean: Input promise: the `Refined.EpsW` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_eps_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_eps_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_eps_of_w

-- LinearQuerySynthesis/Consistency/PromiseWRefinedLinW.lean: Input promise: `Refined.LinW` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_w

-- LinearQuerySynthesis/Consistency/PromiseTRefinedLinW.lean: Input promise: the `Refined.LinW` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_of_w
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_of_w

-- LinearQuerySynthesis/Consistency/PromiseWRefinedChanW.lean: Input promise: `Refined.ChanW` re-threaded at the operator tolerance `tolW` (`_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_channel_w

-- LinearQuerySynthesis/Consistency/PromiseTRefinedChanW.lean: Input promise: the `Refined.ChanW` endpoints at the manuscript's promise (`_tau`, `_coord_tau`, `_of_w`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_channel_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_channel_coord_tau
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.refined_wire_channel_of_w

-- LinearQuerySynthesis/Consistency/GenA2Core.lean: Theorem A.1, generation: counted generation of gate lists on numbered wires (the core)

-- Theorem A.1, generation: gate 5 of a stage on numbered wires (`Elem.GenQ.g5C_gen`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.GenQ.g5C_gen
#lqs_detail
#check @LinearQuerySynthesis.Elem.GenQ.g5C_below
#lqs_detail
#check @LinearQuerySynthesis.Elem.GenQ.g5C_cost_le

-- Theorem A.1, generation: compiled arithmetic on numbered wires (`Elem.GenQ.phaseN_val`)
#lqs_detail
#check @LinearQuerySynthesis.Elem.GenQ.phaseN_val
#lqs_detail
#check @LinearQuerySynthesis.Elem.GenQ.phaseN_cost_le

-- Theorem A.1, generation: the core of gate 5 of a stage on numbered wires (`Refined.GenQX.c5X_num`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenQX.c5X_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenQX.c5N_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.GenQX.c5N_cost_le

-- LinearQuerySynthesis/Consistency/GenA2HalfAngle6.lean: Theorem A.1: the half-angle chain at precision b >= 6
#lqs_detail
#check @LinearQuerySynthesis.Exec.halfAngle_err6
#lqs_detail
#check @LinearQuerySynthesis.Exec.halfAngle_bd6
#lqs_detail
#check @LinearQuerySynthesis.Exec.halfAngleC_cost6

-- LinearQuerySynthesis/Consistency/GenA2U2Acc.lean: Theorem A.1: the computed constants of the terminal and their accuracy
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.abE_ok
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.cosPi106_err
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.cosPi106_err_sharp

-- LinearQuerySynthesis/Consistency/GenA2U2Att.lean: Theorem A.1: the computed attenuation and Givens coefficients
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.attE_ok
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.gvE_ok
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.attE_ok'
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.gvE_ok'

-- LinearQuerySynthesis/Consistency/GenA2U2Cost.lean: Theorem A.1: counted computation of the constants
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.abEC_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.abEC_cost_poly
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.abEC_cost_cm
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.cosPi106C_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.attEC_cost_poly
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.attEC_cost_cm
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.gvEC_cost_poly
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.gvEC_cost_cm

--
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.amp3Ops_eq
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.goodA2_exists
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.looks_amp3OpsP
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.QOut.code_inj
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.num_sigma
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.gates_amp3OpsP
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.mem_amp3OpsP
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.amp3OpsP_mul_e0
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.amp3P_clean
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.amp3P_clean_joint

-- LinearQuerySynthesis/Consistency/GenA2ExDefs.lean: Theorem A.1: the definitions with the explicit orders and computed coefficients
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.subList
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.subList_nodup
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.mem_subList
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.subEquiv
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.card_subList
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.equivFinS
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.equivFinS_symm_apply
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.equivFinE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.equivFinE_apply
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.rInCX
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.rOutCX
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.ιTestX
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.ιTestX_ne_idx
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.ιTestX_ne_none
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.ampOpsX
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.rInX
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.rOutX
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.stOpsG
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.stOpsX
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.stOpsXO
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.trCX
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.ιWkX
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.ιWkX_apply
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.ιWkX_ne_idx
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.gvPC
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.tUnOpsX
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.trmOpsX
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.convA

-- LinearQuerySynthesis/Consistency/GenA2ExOrder.lean: Theorem A.1: the explicit orders, stated
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.ιTestX_apply_eq
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.ιWkX_apply_eq
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.convA_eq

-- LinearQuerySynthesis/Consistency/GenA2ExStgW4.lean: Theorem A.1: explicit copies of the lemmas of `Refined.StgW4`
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xrIn_impl
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xrOut_impl
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.ιTestX_iff

-- LinearQuerySynthesis/Consistency/GenA2ExStgW5.lean: Theorem A.1: explicit copies of the lemmas of `Refined.StgW5`
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xst_refRel
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xst_wimpl

-- LinearQuerySynthesis/Consistency/GenA2ExCntS.lean: Theorem A.1: explicit copies of the lemmas of `Refined.CntS`
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.gates_ampOpsX_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.gates_stOpsG_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.gates_stOpsXO_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.gates_stOpsX_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.length_rInX_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.length_rOutX_le

-- LinearQuerySynthesis/Consistency/GenA2ExTrmW1.lean: Theorem A.1: explicit copies of the lemmas of `Refined.TrmW1`
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xtrm_nrefl_impl
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xtrm_port_test
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xtrm_refl_diag
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xtrm_refl_impl

-- LinearQuerySynthesis/Consistency/GenA2ExTrmW3.lean: Theorem A.1: explicit copies of the lemmas of `Refined.TrmW3`
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xatt_small_impl
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xtrm_att_impl

-- LinearQuerySynthesis/Consistency/GenA2ExTrmW4.lean: Theorem A.1: explicit copies of the lemmas of `Refined.TrmW4`
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xgivP_impl
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xgiv_small_impl
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xtrm_urow_impl
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xurow_small_impl

-- LinearQuerySynthesis/Consistency/GenA2ExTrmW5.lean: Theorem A.1: explicit copies of the lemmas of `Refined.TrmW5`
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.gates_tUnOpsX_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.gates_trmOpsX_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.length_gvPC_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xtrm_un_wimpl
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.xtrm_wimpl

-- LinearQuerySynthesis/Consistency/GenA2ExCmpW.lean: Theorem A.1: explicit copies of the lemmas of `Refined.CmpW`
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.convA_spec
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.length_convA_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.Explicit.setRC_spec_list

-- LinearQuerySynthesis/Consistency/GenA2Chain.lean: Theorem A.1: the circuit `GenA2.osE` level by level (definitions)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.hTE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.hstE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.hnKE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.RE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.RWE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.WRE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.WPE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.idxEqE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.rw0E
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.EE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.ciE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.ιChE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.ciE_ι
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.hwE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.hwE_inj
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.lwE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.ιSE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.e0E
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.eE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.eoE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.PcE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.osE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.selE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.dWE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.dWE_apply
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.awE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.eRE
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.instEnumWRE

-- LinearQuerySynthesis/Consistency/GenA2{Spec,Zero,Succ,TopG,ChainS}.lean: Theorem A.1 explicit chain (level specification, base, step, generic clauses, and full chain `levelE_chain`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.levelE_chain

-- LinearQuerySynthesis/Consistency/GenA2Top.lean: Quantum guarantees of Theorem A.1 for the explicit circuit `osE` (`osE_clauses`)
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.osE_compiled
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.osE_clauses
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.osE_clauses_all
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.clausesA2_of
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.compiled_of_spec
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.levelE_chain
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.levelSpecXW_zero
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.levelSpecXW_succ
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.amp3P_clean

-- LinearQuerySynthesis/Consistency/GenA2Corr.lean: Deriving the guarantees of Theorem A.1 from the explicit circuit
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.refined_wire_sharp_channel_addr_of_osE

-- LinearQuerySynthesis/Consistency/GenA2U5a.lean: Theorem A.1: numbered, counted generators of the reference preparation and the grid cores
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.PrefGen.oneQ_eq
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.prepQA_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.prefX_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.prefX_adj_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.prefC_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.prefC_val_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.prefAdjC_val_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.prepQAC_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.prefC_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.prefAdjC_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c5X_num_g
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c2X_num_g
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c6X_num_g
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c5X_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c2X_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c6X_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c5XC_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c5XC_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c2XC_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c6XC_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.length_qftPN_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.qftLB_bg_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.qftLB_stage_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c5XC_stage_g
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c2XC_stage_g
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c6XC_stage_g
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c5XC_stage
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c2XC_stage
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c6XC_stage

-- LinearQuerySynthesis/Consistency/GenA2U5aNum.lean: Theorem A.1: the numbered arguments of the grid transforms, counted
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.num_grid_inr
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.bgLists_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.gridListsC_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.gridListsC_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.gridListsC_cost_le_grid
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.inj_off
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c5X_num_off
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c2X_num_off
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c6X_num_off
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.prefX_num_off
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c5XOC_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c2XOC_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c6XOC_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c5XOC_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c2XOC_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c6XOC_cost_le

-- LinearQuerySynthesis/Consistency/GenA2U5aChain.lean: Theorem A.1: the components at the explicit chain
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.PcE_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.PcE_adj_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.PcC_val_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.PcAdjC_val_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.PcC_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.PcAdjC_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c5E_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c2E_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.c6E_num
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.eoE_succ_eq

-- LinearQuerySynthesis/Consistency/StrongMixing.lean: Theorem J.1, mixing chain: stronger forms without unneeded hypotheses (`_strong`)
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.published_length_le_strong
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.walk_bound_strong
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.mixing_of_designBound_strong
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.longer_step_strong
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.longer_walk_of_unitary_strong
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.longer_walk_strong
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.published_size_strong

-- LinearQuerySynthesis/Consistency/StrongTerminal.lean: Theorem J.1, flagged terminal bounds: stronger forms without `1 <= d`, `0 <= e`
#lqs_detail
#check @LinearQuerySynthesis.FreeTerminalF.termCF_boundR_strong
#lqs_detail
#check @LinearQuerySynthesis.FreeTerminalF.termCF_bound_strong
#lqs_detail
#check @LinearQuerySynthesis.FreeTerminalF.termCF_boundR_26_strong
#lqs_detail
#check @LinearQuerySynthesis.FreeTerminalF.termCF_bound_26_strong

-- LinearQuerySynthesis/Consistency/StrongFlaggedStage.lean: Theorem J.1, flagged level bound: `mixed_stageF_strong` without `0 <= alpha`
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.mixed_stageF_strong

-- LinearQuerySynthesis/Consistency/StrongHouse.lean: Proposition G.1: stronger forms of `vec_bounds`, `householder_error_of_qr`
#lqs_detail
#check @LinearQuerySynthesis.Householder.vec_bounds_strong
#lqs_detail
#check @LinearQuerySynthesis.Householder.householder_error_of_qr_strong

-- LinearQuerySynthesis/Consistency/StrongHouseRun.lean: Proposition G.1: the fixed-point QR induction without `0 <= K`
#lqs_detail
#check @LinearQuerySynthesis.Householder.runK_inv_strong
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrRun_spec_of_step_strong
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrRun_entry_bounds_of_step_strong

-- LinearQuerySynthesis/Consistency/StrongHouseCost.lean: Proposition G.1, classical cost: `qrStepC_cost_le_strong` without `1 <= N`
#lqs_detail
#check @LinearQuerySynthesis.Householder.qrStepC_cost_le_strong

-- LinearQuerySynthesis/Consistency/StrongLinQuartic.lean: Corollary D.2: `lin_le_quartic_strong` for every `K`
#lqs_detail
#check @LinearQuerySynthesis.Elem.lin_le_quartic_strong

-- LinearQuerySynthesis/Consistency/StrongInterval.lean: Appendix F.2: the computed-mass proposal bound without `0 <= zeta`
#lqs_detail
#check @LinearQuerySynthesis.Sec6.tableProposal_ge_of_aug_strong
#lqs_detail
#check @LinearQuerySynthesis.Sec6.tableProposal_ge_of_aug_corollary_strong

-- LinearQuerySynthesis/Consistency/StrongIntervalCols.lean: Appendix F.2: `interval_columns_computed_strong` without `1 <= k`, `0 < zeta`
#lqs_detail
#check @LinearQuerySynthesis.Sec6.interval_columns_computed_strong

-- LinearQuerySynthesis/Consistency/StrongFieldStage.lean: Appendices H.5 and H.3: stronger forms of the gcd test and the stage dimensions
#lqs_detail
#check @LinearQuerySynthesis.Refined.GF2.gcdTest_iff_strong
#lqs_detail
#check @LinearQuerySynthesis.Refined.GF2.gcdTest_eq_irrTest_strong
#lqs_detail
#check @LinearQuerySynthesis.Refined.GF2.pgcd_eq_one_iff'
#lqs_detail
#check @LinearQuerySynthesis.Refined.GF2.gcdLoop_fst'
#lqs_detail
#check @LinearQuerySynthesis.Exec.stageDim_bounds_strong

-- LinearQuerySynthesis/Consistency/StrongLfRows.lean: Appendix H.5: the larger-fraction row choice for every `s`
#lqs_detail
#check @LinearQuerySynthesis.Exec.lfRows_spec_strong
#lqs_detail
#check @LinearQuerySynthesis.Exec.lfPerm_spec_strong
#lqs_detail
#check @LinearQuerySynthesis.Exec.lfPerm_spec_128_strong

-- LinearQuerySynthesis/Consistency/StrongPromiseLeaf.lean: Input promise: the promise leaves without two implied hypotheses
#lqs_detail
#check @LinearQuerySynthesis.Exec.qTree_good_tl_strong
#lqs_detail
#check @LinearQuerySynthesis.Refined.Bin.qTreeB_good_tl_strong

#audit_axioms [
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.Impl.of_ctrlGate,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.digBits,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.wordDigits_eq_map,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.Impl.of_slot,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.slotM_eq_ctrlG,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.Impl.of_slotR,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.wrap_gate_factor,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.WImpl.of_wrap,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.Impl.of_wrapGate,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.wrapGate_eq_slots,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.card_WW,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.length_gateC_le,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.counts_wrap,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.wrapImpl_holds,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.wrapImpl_of_le,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.portIfaceOf,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.WImpl.relabelE,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.WImpl.congrEnc,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.levelSpecRE_base,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.levelSpecRE_next,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.levelSpecRE_chain,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.levelSpecRE_chain_of,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.completeWords_of_heq,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.topSpecRE_of_levels,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.ppOf_ok,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.nAW_poly,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.gAW_poly,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.err_le,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.Cb_le,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.size_poly,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.acap_poly,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.counts_poly,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.top_core,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.topSpecT,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_of_top,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_closed,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_publishedSU,
  LinearQuerySynthesis.Gates.clRun_map_ofRG,
  LinearQuerySynthesis.Gates.nonClifford_map_ofRG,
  LinearQuerySynthesis.Sec6.MulAddProof.g_err,
  LinearQuerySynthesis.Sec6.MulAddProof.fwd_circ,
  LinearQuerySynthesis.Sec6.MulAddProof.fwd_gates,
  LinearQuerySynthesis.Sec6.MulAddProof.bwd_in,
  LinearQuerySynthesis.Cited.rzSynth_of_published,
  LinearQuerySynthesis.Cited.rademacherJLWith_twelve_of_published,
  LinearQuerySynthesis.Cited.rademacherJL_of_published,
  LinearQuerySynthesis.Cited.su2_sign,
  LinearQuerySynthesis.Cited.ratSum_eq_sum,
  LinearQuerySynthesis.Cited.formula_pad,
  LinearQuerySynthesis.Gates.exists_circ_of_slc,
  LinearQuerySynthesis.Sec6.MulAddProof.cwAdd_cwAdd_neg,
  LinearQuerySynthesis.Sec6.MulAddProof.exists_fwd,
  LinearQuerySynthesis.Sec6.MulAddProof.exists_bwd,
  LinearQuerySynthesis.Sec6.MulAddProof.exists_mulAdd,
  LinearQuerySynthesis.Sec6.mulAddCircuits,
  LinearQuerySynthesis.Sec6.FlagAngleProof.sqrt_step,
  LinearQuerySynthesis.Sec6.FlagAngleProof.angleFloor_arg,
  LinearQuerySynthesis.Sec6.FlagAngleProof.abs_arcsin_sub_le,
  LinearQuerySynthesis.Sec6.FlagAngleProof.exists_angle_circ,
  LinearQuerySynthesis.Sec6.FlagAngleProof.angW_binCode,
  LinearQuerySynthesis.Sec6.FlagAngleProof.acute_err,
  LinearQuerySynthesis.Sec6.FlagAngleProof.clip_err,
  LinearQuerySynthesis.Sec6.FlagRotProof.rzSynthesis_of_rzSynth,
  LinearQuerySynthesis.Cited.rzSynthWith_four_of_published,
  LinearQuerySynthesis.Cited.rzSynthWith_four_of_published',
  LinearQuerySynthesis.Cited.rankBigO_three,
  LinearQuerySynthesis.Cited.rationalNineQuarters_of_published,
  LinearQuerySynthesis.Cited.rzGen_of_published,
  LinearQuerySynthesis.Sec6.FlagAngleProof.angOut_lt,
  LinearQuerySynthesis.Sec6.FlagRotProof.flagAngleArith,
  LinearQuerySynthesis.Sec6.mulAddCircuitsWith_1000_2,
  LinearQuerySynthesis.Sec6.FlagRotProof.flagAngleArithWith_4e9_6,
  LinearQuerySynthesis.Sec6.FlagRotProof.rzSynthesisWith_of_rzSynthWith,
  LinearQuerySynthesis.Sec6.FlagRotProof.rzSynthesisWith_four_of_published,
  LinearQuerySynthesis.Sec6.FlagRotProof.rzSynthesis_of_published,
  LinearQuerySynthesis.Sec6.FlagRotProof.rzSynthesis_of_published_four,
  LinearQuerySynthesis.Sec6.FlagRotProof.flagRotCircuits_of_rzSynthesis,
  LinearQuerySynthesis.Sec6.FlagRotProof.flagRotCircuits_of_published,
  LinearQuerySynthesis.Sec6.FlagRotProof.primitives_explicit_of_published,
  LinearQuerySynthesis.Sec6.JLTransfer.jl_transfer_family_with,
  LinearQuerySynthesis.Sec6.interval_columns_proved_with,
  LinearQuerySynthesis.Sec6.interval_columns_proved_48_of_published,
  LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_rzSynthesis,
  LinearQuerySynthesis.Sec6.labelled_columns_main_of_rzSynthesis,
  LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_rzSynthesis_lin,
  LinearQuerySynthesis.Sec6.labelled_columns_main_of_rzSynthesis_lin,
  LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_rzSynthesis_of_lin,
  LinearQuerySynthesis.Sec6.labelled_columns_main_of_rzSynthesis_of_lin,
  LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_published,
  LinearQuerySynthesis.Sec6.labelled_columns_main_of_published,
  LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_published_lin,
  LinearQuerySynthesis.Sec6.labelled_columns_main_of_published_lin,
  LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_published_of_lin,
  LinearQuerySynthesis.Sec6.labelled_columns_main_of_published_of_lin,
  LinearQuerySynthesis.Sec6.interval_columns_of_published,
  LinearQuerySynthesis.Sec6.interval_columns_proved_of_published,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_rz4_of_published,
  LinearQuerySynthesis.RandomSubcubic.Exponent.emitted_at_nine_quarters_of_published,
  LinearQuerySynthesis.RandomSubcubic.GateExponent.boolean_at_nine_quarters_of_published,
  LinearQuerySynthesis.RandomSubcubic.GateExponent.batch_at_nine_quarters_of_published,
  LinearQuerySynthesis.RandomSubcubic.GateExponent.exact_at_nine_quarters_of_published,
  LinearQuerySynthesis.RandomSubcubic.GateExponent.exact_batch_of_published,
  LinearQuerySynthesis.RandomSubcubic.ComplexStageExponent.linked_of_published,
  LinearQuerySynthesis.RandomSubcubic.SameFormula.quantum_and_product_of_published,
  LinearQuerySynthesis.RandomSubcubic.StageBatch.product_lengths_of_published,
  LinearQuerySynthesis.RandomSubcubic.WiredExponent.kernel_of_published,
  LinearQuerySynthesis.RandomSubcubic.WiredExponent.kernel_emitted_of_published,
  LinearQuerySynthesis.RandomSubcubic.WiredExponent.kernel_of_emitted_of_published,
  LinearQuerySynthesis.RandomSubcubic.ClosedMixing.quantum_and_product_of_published,
  LinearQuerySynthesis.Refined.LFC.step_size,
  LinearQuerySynthesis.Refined.LFC.lfProg_size,
  LinearQuerySynthesis.Refined.LFC.lfScanProg_size,
  LinearQuerySynthesis.Refined.LFC.lf_gate_arith,
  LinearQuerySynthesis.Refined.LFC.lfV_step,
  LinearQuerySynthesis.Refined.LFC.lfV_selI,
  LinearQuerySynthesis.Refined.LFC.lfAccept_num,
  LinearQuerySynthesis.Refined.LFC.lfStep_G_num,
  LinearQuerySynthesis.Refined.LFC.lfStep_num,
  LinearQuerySynthesis.Refined.LFC.lfInit_num,
  LinearQuerySynthesis.Refined.LFC.lfTruth,
  LinearQuerySynthesis.Refined.LFC.lfAcc_truth,
  LinearQuerySynthesis.Refined.LFC.lfProg_ok,
  LinearQuerySynthesis.Refined.LFC.lfProg_fix,
  LinearQuerySynthesis.Refined.LFC.lfBounds_copy,
  LinearQuerySynthesis.Refined.LFC.lfSel_eq,
  LinearQuerySynthesis.Refined.LFC.lfV_le,
  LinearQuerySynthesis.Refined.LFC.lfProg_allIn,
  LinearQuerySynthesis.Refined.LFC.lfW_ok,
  LinearQuerySynthesis.Refined.LFC.offB_ok,
  LinearQuerySynthesis.Refined.LFC.lf_scan_gates,
  LinearQuerySynthesis.Refined.LFC.lf_circuit,
  LinearQuerySynthesis.Refined.LFC.lfIn_ynum,
  LinearQuerySynthesis.Refined.LFC.lfW_count,
  LinearQuerySynthesis.Prm.acc_capW,
  LinearQuerySynthesis.Gen.AsmT.Uin_le_w,
  LinearQuerySynthesis.Elem.levelSpecE_top_w,
  LinearQuerySynthesis.Gen.bitCircC_cost_final_w,
  LinearQuerySynthesis.Gen.bitCircC_cost_final_tau,
  LinearQuerySynthesis.Gen.bitCircC_cost_final_coord_tau,
  LinearQuerySynthesis.Gen.bitCircC_cost_final_of_w,
  LinearQuerySynthesis.Gen.compileC_cost_le_w,
  LinearQuerySynthesis.Gen.compileC_spec_w,
  LinearQuerySynthesis.Gen.compileC_cost_le_tau,
  LinearQuerySynthesis.Gen.compileC_cost_le_coord_tau,
  LinearQuerySynthesis.Gen.compileC_cost_le_of_w,
  LinearQuerySynthesis.Gen.compileC_spec_tau,
  LinearQuerySynthesis.Gen.compileC_spec_coord_tau,
  LinearQuerySynthesis.Gen.compileC_spec_of_w,
  LinearQuerySynthesis.Gen.qOracleC_spec_w,
  LinearQuerySynthesis.Gen.qOracleC_spec_tau,
  LinearQuerySynthesis.Gen.qOracleC_spec_coord_tau,
  LinearQuerySynthesis.Gen.qOracleC_spec_of_w,
  LinearQuerySynthesis.Prm.bitOut_lt_w,
  LinearQuerySynthesis.Prm.bitOut_lt_tau,
  LinearQuerySynthesis.Prm.bitOut_lt_coord_tau,
  LinearQuerySynthesis.Prm.bitOut_lt_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_block_w,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_w,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_rz_w,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_block_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_block_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_block_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_rz_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_rz_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_rz_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_clean1_w,
  LinearQuerySynthesis.Elem.thm11_elementary_clean1_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_clean1_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_clean1_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_w,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_w,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_of_w,
  LinearQuerySynthesis.Gen.qZb_le_w,
  LinearQuerySynthesis.Gen.qOracleC_cost_closed_w,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_closed_w,
  LinearQuerySynthesis.Gen.qZb_le_tau,
  LinearQuerySynthesis.Gen.qZb_le_coord_tau,
  LinearQuerySynthesis.Gen.qZb_le_of_w,
  LinearQuerySynthesis.Gen.qOracleC_cost_closed_tau,
  LinearQuerySynthesis.Gen.qOracleC_cost_closed_coord_tau,
  LinearQuerySynthesis.Gen.qOracleC_cost_closed_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_closed_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_closed_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_closed_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_w,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_bit_ms_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_block_w,
  LinearQuerySynthesis.Elem.qOracleA_compileC_w,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_w,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_block_rz_w,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_rz_w,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_clean1_w,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_amp_w,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_block_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_block_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_block_of_w,
  LinearQuerySynthesis.Elem.qOracleA_compileC_tau,
  LinearQuerySynthesis.Elem.qOracleA_compileC_coord_tau,
  LinearQuerySynthesis.Elem.qOracleA_compileC_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_block_rz_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_block_rz_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_block_rz_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_rz_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_rz_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_rz_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_clean1_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_clean1_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_clean1_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_amp_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_amp_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_amp_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_w,
  LinearQuerySynthesis.Elem.thm11_elementary_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_poly_w,
  LinearQuerySynthesis.Elem.thm11_elementary_rz_w,
  LinearQuerySynthesis.Elem.thm11_elementary_poly_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_poly_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_poly_of_w,
  LinearQuerySynthesis.Elem.thm11_elementary_rz_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_rz_coord_tau,
  LinearQuerySynthesis.Elem.thm11_elementary_rz_of_w,
  LinearQuerySynthesis.Refined.Bin.refined_synthesis_dyadic_w,
  LinearQuerySynthesis.Refined.Bin.refined_synthesis_dyadic_tau,
  LinearQuerySynthesis.Refined.Bin.refined_synthesis_dyadic_coord_tau,
  LinearQuerySynthesis.Refined.Bin.refined_synthesis_dyadic_of_w,
  LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_w,
  LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_clean_w,
  LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_tau,
  LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_coord_tau,
  LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_of_w,
  LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_clean_tau,
  LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_clean_coord_tau,
  LinearQuerySynthesis.Refined.Bin.refined_synthesis_bit_clean_of_w,
  LinearQuerySynthesis.Prm.bitCircA_spec_w,
  LinearQuerySynthesis.Prm.bitCircA_spec_tau,
  LinearQuerySynthesis.Prm.bitCircA_spec_coord_tau,
  LinearQuerySynthesis.Prm.bitCircA_spec_of_w,
  LinearQuerySynthesis.Prm.bitEval_spec_w,
  LinearQuerySynthesis.Prm.bitEval_cost_le_w,
  LinearQuerySynthesis.Prm.bitEval_spec_tau,
  LinearQuerySynthesis.Prm.bitEval_spec_coord_tau,
  LinearQuerySynthesis.Prm.bitEval_spec_of_w,
  LinearQuerySynthesis.Prm.bitEval_cost_le_tau,
  LinearQuerySynthesis.Prm.bitEval_cost_le_coord_tau,
  LinearQuerySynthesis.Prm.bitEval_cost_le_of_w,
  LinearQuerySynthesis.Gen.qOracleC_length_w,
  LinearQuerySynthesis.Gen.qOracleC_length_closed_w,
  LinearQuerySynthesis.Gen.qEval_spec_w,
  LinearQuerySynthesis.Gen.qEval_cost_le_w,
  LinearQuerySynthesis.Gen.qEval_cost_le_adapter_w,
  LinearQuerySynthesis.Gen.qOracleC_length_tau,
  LinearQuerySynthesis.Gen.qOracleC_length_coord_tau,
  LinearQuerySynthesis.Gen.qOracleC_length_of_w,
  LinearQuerySynthesis.Gen.qOracleC_length_closed_tau,
  LinearQuerySynthesis.Gen.qOracleC_length_closed_coord_tau,
  LinearQuerySynthesis.Gen.qOracleC_length_closed_of_w,
  LinearQuerySynthesis.Gen.qEval_spec_tau,
  LinearQuerySynthesis.Gen.qEval_spec_coord_tau,
  LinearQuerySynthesis.Gen.qEval_spec_of_w,
  LinearQuerySynthesis.Gen.qEval_cost_le_tau,
  LinearQuerySynthesis.Gen.qEval_cost_le_coord_tau,
  LinearQuerySynthesis.Gen.qEval_cost_le_of_w,
  LinearQuerySynthesis.Gen.qEval_cost_le_adapter_tau,
  LinearQuerySynthesis.Gen.qEval_cost_le_adapter_coord_tau,
  LinearQuerySynthesis.Gen.qEval_cost_le_adapter_of_w,
  LinearQuerySynthesis.Refined.RS.thm_main_elementary_w,
  LinearQuerySynthesis.Refined.RS.thm_main_elementary_tau,
  LinearQuerySynthesis.Refined.RS.thm_main_elementary_coord_tau,
  LinearQuerySynthesis.Refined.RS.thm_main_elementary_of_w,
  LinearQuerySynthesis.levelSpec_top_w,
  LinearQuerySynthesis.good_mono_nu,
  LinearQuerySynthesis.Prm.GoodTop.goodTopW,
  LinearQuerySynthesis.oracle_synthesis_goodW,
  LinearQuerySynthesis.exEval_goodTopW,
  LinearQuerySynthesis.oracle_synthesis_exEval_w,
  LinearQuerySynthesis.oracle_synthesis_exEval_tau,
  LinearQuerySynthesis.oracle_synthesis_exEval_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_exEval_of_w,
  LinearQuerySynthesis.oracle_synthesis_dyadic_w,
  LinearQuerySynthesis.oracle_synthesis_evaluators_w,
  LinearQuerySynthesis.oracle_synthesis_dyadic_tau,
  LinearQuerySynthesis.oracle_synthesis_dyadic_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_dyadic_of_w,
  LinearQuerySynthesis.oracle_synthesis_evaluators_tau,
  LinearQuerySynthesis.oracle_synthesis_evaluators_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_evaluators_of_w,
  LinearQuerySynthesis.oracle_synthesis_w,
  LinearQuerySynthesis.oracle_synthesis_diamond_w,
  LinearQuerySynthesis.oracle_synthesis_clean_w,
  LinearQuerySynthesis.oracle_synthesis_tau,
  LinearQuerySynthesis.oracle_synthesis_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_of_w,
  LinearQuerySynthesis.oracle_synthesis_diamond_tau,
  LinearQuerySynthesis.oracle_synthesis_diamond_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_diamond_of_w,
  LinearQuerySynthesis.oracle_synthesis_clean_tau,
  LinearQuerySynthesis.oracle_synthesis_clean_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_clean_of_w,
  LinearQuerySynthesis.oracle_synthesis_bit_clean_w,
  LinearQuerySynthesis.oracle_synthesis_bit_clean_tau,
  LinearQuerySynthesis.oracle_synthesis_bit_clean_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_bit_clean_of_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_O_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_O_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_O_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_O_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_O_of_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_O_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_O_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_O_of_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_reg_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_reg_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_of_reg_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_of_reg_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_reg_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_reg_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_reg_of_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_reg_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_reg_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_reg_of_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_of_reg_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_of_reg_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_of_reg_of_w,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_of_reg_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_of_reg_coord_tau,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_of_reg_of_w,
  LinearQuerySynthesis.SelC.top_stage_circuit_w,
  LinearQuerySynthesis.SelC.top_stage_circuit_tau,
  LinearQuerySynthesis.SelC.top_stage_circuit_coord_tau,
  LinearQuerySynthesis.SelC.top_stage_circuit_of_w,
  LinearQuerySynthesis.top_rowsC_cost_w,
  LinearQuerySynthesis.top_rowsC_cost_tau,
  LinearQuerySynthesis.top_rowsC_cost_coord_tau,
  LinearQuerySynthesis.top_rowsC_cost_of_w,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_w,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_tau,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_coord_tau,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_of_w,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_perm_w,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_perm_tau,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_perm_coord_tau,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_perm_of_w,
  LinearQuerySynthesis.Prm.oracle_bit_circuit2_w,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_term_w,
  LinearQuerySynthesis.Prm.oracle_bit_circuit2_tau,
  LinearQuerySynthesis.Prm.oracle_bit_circuit2_coord_tau,
  LinearQuerySynthesis.Prm.oracle_bit_circuit2_of_w,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_term_tau,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_term_coord_tau,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_term_of_w,
  LinearQuerySynthesis.Prm.oracle_bit_circuit3_w,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_row_w,
  LinearQuerySynthesis.Prm.oracle_bit_circuit3_tau,
  LinearQuerySynthesis.Prm.oracle_bit_circuit3_coord_tau,
  LinearQuerySynthesis.Prm.oracle_bit_circuit3_of_w,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_row_tau,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_row_coord_tau,
  LinearQuerySynthesis.Prm.oracle_bit_circuit_row_of_w,
  LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_w,
  LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_table_w,
  LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_tau,
  LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_coord_tau,
  LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_of_w,
  LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_table_tau,
  LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_table_coord_tau,
  LinearQuerySynthesis.Refined.Bin.PrmB.history_gates_table_of_w,
  LinearQuerySynthesis.Refined.WireA.refined_wire_logical_w,
  LinearQuerySynthesis.Refined.WireA.refined_wire_logical_tau,
  LinearQuerySynthesis.Refined.WireA.refined_wire_logical_coord_tau,
  LinearQuerySynthesis.Refined.WireA.refined_wire_logical_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_poly_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_poly_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_poly_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_final_poly_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_eps_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_eps_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_eps_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_eps_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_of_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_channel_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_channel_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_channel_coord_tau,
  LinearQuerySynthesis.Refined.RS.refined_wire_channel_of_w,
  LinearQuerySynthesis.Elem.GenQ.g5C_gen,
  LinearQuerySynthesis.Elem.GenQ.g5C_below,
  LinearQuerySynthesis.Elem.GenQ.g5C_cost_le,
  LinearQuerySynthesis.Elem.GenQ.phaseN_val,
  LinearQuerySynthesis.Elem.GenQ.phaseN_cost_le,
  LinearQuerySynthesis.Refined.GenQX.c5X_num,
  LinearQuerySynthesis.Refined.GenQX.c5N_val,
  LinearQuerySynthesis.Refined.GenQX.c5N_cost_le,
  LinearQuerySynthesis.Exec.halfAngle_err6,
  LinearQuerySynthesis.Exec.halfAngle_bd6,
  LinearQuerySynthesis.Exec.halfAngleC_cost6,
  LinearQuerySynthesis.Refined.RS.GenA2.abE_ok,
  LinearQuerySynthesis.Refined.RS.GenA2.cosPi106_err,
  LinearQuerySynthesis.Refined.RS.GenA2.cosPi106_err_sharp,
  LinearQuerySynthesis.Refined.RS.GenA2.attE_ok,
  LinearQuerySynthesis.Refined.RS.GenA2.gvE_ok,
  LinearQuerySynthesis.Refined.RS.GenA2.attE_ok',
  LinearQuerySynthesis.Refined.RS.GenA2.gvE_ok',
  LinearQuerySynthesis.Refined.RS.GenA2.abEC_val,
  LinearQuerySynthesis.Refined.RS.GenA2.abEC_cost_poly,
  LinearQuerySynthesis.Refined.RS.GenA2.abEC_cost_cm,
  LinearQuerySynthesis.Refined.RS.GenA2.cosPi106C_cost_le,
  LinearQuerySynthesis.Refined.RS.GenA2.attEC_cost_poly,
  LinearQuerySynthesis.Refined.RS.GenA2.attEC_cost_cm,
  LinearQuerySynthesis.Refined.RS.GenA2.gvEC_cost_poly,
  LinearQuerySynthesis.Refined.RS.GenA2.gvEC_cost_cm,
  LinearQuerySynthesis.Refined.RS.GenA2.amp3Ops_eq,
  LinearQuerySynthesis.Refined.RS.GenA2.goodA2_exists,
  LinearQuerySynthesis.Refined.RS.GenA2.looks_amp3OpsP,
  LinearQuerySynthesis.Refined.RS.GenA2.QOut.code_inj,
  LinearQuerySynthesis.Refined.RS.GenA2.num_sigma,
  LinearQuerySynthesis.Refined.RS.GenA2.gates_amp3OpsP,
  LinearQuerySynthesis.Refined.RS.GenA2.mem_amp3OpsP,
  LinearQuerySynthesis.Refined.RS.GenA2.amp3OpsP_mul_e0,
  LinearQuerySynthesis.Refined.RS.GenA2.amp3P_clean,
  LinearQuerySynthesis.Refined.RS.GenA2.amp3P_clean_joint,
  LinearQuerySynthesis.Refined.RS.Explicit.subList,
  LinearQuerySynthesis.Refined.RS.Explicit.subList_nodup,
  LinearQuerySynthesis.Refined.RS.Explicit.mem_subList,
  LinearQuerySynthesis.Refined.RS.Explicit.subEquiv,
  LinearQuerySynthesis.Refined.RS.Explicit.card_subList,
  LinearQuerySynthesis.Refined.RS.Explicit.equivFinS,
  LinearQuerySynthesis.Refined.RS.Explicit.equivFinS_symm_apply,
  LinearQuerySynthesis.Refined.RS.Explicit.equivFinE,
  LinearQuerySynthesis.Refined.RS.Explicit.equivFinE_apply,
  LinearQuerySynthesis.Refined.RS.Explicit.rInCX,
  LinearQuerySynthesis.Refined.RS.Explicit.rOutCX,
  LinearQuerySynthesis.Refined.RS.Explicit.ιTestX,
  LinearQuerySynthesis.Refined.RS.Explicit.ιTestX_ne_idx,
  LinearQuerySynthesis.Refined.RS.Explicit.ιTestX_ne_none,
  LinearQuerySynthesis.Refined.RS.Explicit.ampOpsX,
  LinearQuerySynthesis.Refined.RS.Explicit.rInX,
  LinearQuerySynthesis.Refined.RS.Explicit.rOutX,
  LinearQuerySynthesis.Refined.RS.Explicit.stOpsG,
  LinearQuerySynthesis.Refined.RS.Explicit.stOpsX,
  LinearQuerySynthesis.Refined.RS.Explicit.stOpsXO,
  LinearQuerySynthesis.Refined.RS.Explicit.trCX,
  LinearQuerySynthesis.Refined.RS.Explicit.ιWkX,
  LinearQuerySynthesis.Refined.RS.Explicit.ιWkX_apply,
  LinearQuerySynthesis.Refined.RS.Explicit.ιWkX_ne_idx,
  LinearQuerySynthesis.Refined.RS.Explicit.gvPC,
  LinearQuerySynthesis.Refined.RS.Explicit.tUnOpsX,
  LinearQuerySynthesis.Refined.RS.Explicit.trmOpsX,
  LinearQuerySynthesis.Refined.RS.Explicit.convA,
  LinearQuerySynthesis.Refined.RS.Explicit.ιTestX_apply_eq,
  LinearQuerySynthesis.Refined.RS.Explicit.ιWkX_apply_eq,
  LinearQuerySynthesis.Refined.RS.Explicit.convA_eq,
  LinearQuerySynthesis.Refined.RS.Explicit.xrIn_impl,
  LinearQuerySynthesis.Refined.RS.Explicit.xrOut_impl,
  LinearQuerySynthesis.Refined.RS.Explicit.ιTestX_iff,
  LinearQuerySynthesis.Refined.RS.Explicit.xst_refRel,
  LinearQuerySynthesis.Refined.RS.Explicit.xst_wimpl,
  LinearQuerySynthesis.Refined.RS.Explicit.gates_ampOpsX_le,
  LinearQuerySynthesis.Refined.RS.Explicit.gates_stOpsG_le,
  LinearQuerySynthesis.Refined.RS.Explicit.gates_stOpsXO_le,
  LinearQuerySynthesis.Refined.RS.Explicit.gates_stOpsX_le,
  LinearQuerySynthesis.Refined.RS.Explicit.length_rInX_le,
  LinearQuerySynthesis.Refined.RS.Explicit.length_rOutX_le,
  LinearQuerySynthesis.Refined.RS.Explicit.xtrm_nrefl_impl,
  LinearQuerySynthesis.Refined.RS.Explicit.xtrm_port_test,
  LinearQuerySynthesis.Refined.RS.Explicit.xtrm_refl_diag,
  LinearQuerySynthesis.Refined.RS.Explicit.xtrm_refl_impl,
  LinearQuerySynthesis.Refined.RS.Explicit.xatt_small_impl,
  LinearQuerySynthesis.Refined.RS.Explicit.xtrm_att_impl,
  LinearQuerySynthesis.Refined.RS.Explicit.xgivP_impl,
  LinearQuerySynthesis.Refined.RS.Explicit.xgiv_small_impl,
  LinearQuerySynthesis.Refined.RS.Explicit.xtrm_urow_impl,
  LinearQuerySynthesis.Refined.RS.Explicit.xurow_small_impl,
  LinearQuerySynthesis.Refined.RS.Explicit.gates_tUnOpsX_le,
  LinearQuerySynthesis.Refined.RS.Explicit.gates_trmOpsX_le,
  LinearQuerySynthesis.Refined.RS.Explicit.length_gvPC_le,
  LinearQuerySynthesis.Refined.RS.Explicit.xtrm_un_wimpl,
  LinearQuerySynthesis.Refined.RS.Explicit.xtrm_wimpl,
  LinearQuerySynthesis.Refined.RS.Explicit.convA_spec,
  LinearQuerySynthesis.Refined.RS.Explicit.length_convA_le,
  LinearQuerySynthesis.Refined.RS.Explicit.setRC_spec_list,
  LinearQuerySynthesis.Refined.RS.GenA2.hTE,
  LinearQuerySynthesis.Refined.RS.GenA2.hstE,
  LinearQuerySynthesis.Refined.RS.GenA2.hnKE,
  LinearQuerySynthesis.Refined.RS.GenA2.RE,
  LinearQuerySynthesis.Refined.RS.GenA2.RWE,
  LinearQuerySynthesis.Refined.RS.GenA2.WRE,
  LinearQuerySynthesis.Refined.RS.GenA2.WPE,
  LinearQuerySynthesis.Refined.RS.GenA2.idxEqE,
  LinearQuerySynthesis.Refined.RS.GenA2.rw0E,
  LinearQuerySynthesis.Refined.RS.GenA2.EE,
  LinearQuerySynthesis.Refined.RS.GenA2.ciE,
  LinearQuerySynthesis.Refined.RS.GenA2.ιChE,
  LinearQuerySynthesis.Refined.RS.GenA2.ciE_ι,
  LinearQuerySynthesis.Refined.RS.GenA2.hwE,
  LinearQuerySynthesis.Refined.RS.GenA2.hwE_inj,
  LinearQuerySynthesis.Refined.RS.GenA2.lwE,
  LinearQuerySynthesis.Refined.RS.GenA2.ιSE,
  LinearQuerySynthesis.Refined.RS.GenA2.e0E,
  LinearQuerySynthesis.Refined.RS.GenA2.eE,
  LinearQuerySynthesis.Refined.RS.GenA2.eoE,
  LinearQuerySynthesis.Refined.RS.GenA2.PcE,
  LinearQuerySynthesis.Refined.RS.GenA2.osE,
  LinearQuerySynthesis.Refined.RS.GenA2.selE,
  LinearQuerySynthesis.Refined.RS.GenA2.dWE,
  LinearQuerySynthesis.Refined.RS.GenA2.dWE_apply,
  LinearQuerySynthesis.Refined.RS.GenA2.awE,
  LinearQuerySynthesis.Refined.RS.GenA2.eRE,
  LinearQuerySynthesis.Refined.RS.GenA2.instEnumWRE,
  LinearQuerySynthesis.Refined.RS.GenA2.levelE_chain,
  LinearQuerySynthesis.Refined.RS.GenA2.osE_compiled,
  LinearQuerySynthesis.Refined.RS.GenA2.osE_clauses,
  LinearQuerySynthesis.Refined.RS.GenA2.osE_clauses_all,
  LinearQuerySynthesis.Refined.RS.GenA2.clausesA2_of,
  LinearQuerySynthesis.Refined.RS.GenA2.compiled_of_spec,
  LinearQuerySynthesis.Refined.RS.GenA2.levelSpecXW_zero,
  LinearQuerySynthesis.Refined.RS.GenA2.levelSpecXW_succ,
  LinearQuerySynthesis.Refined.RS.GenA2.refined_wire_sharp_channel_addr_of_osE,
  LinearQuerySynthesis.Refined.RS.GenA2.PrefGen.oneQ_eq,
  LinearQuerySynthesis.Refined.RS.GenA2.prepQA_num,
  LinearQuerySynthesis.Refined.RS.GenA2.prefX_num,
  LinearQuerySynthesis.Refined.RS.GenA2.prefX_adj_num,
  LinearQuerySynthesis.Refined.RS.GenA2.prefC_val,
  LinearQuerySynthesis.Refined.RS.GenA2.prefC_val_num,
  LinearQuerySynthesis.Refined.RS.GenA2.prefAdjC_val_num,
  LinearQuerySynthesis.Refined.RS.GenA2.prepQAC_cost_le,
  LinearQuerySynthesis.Refined.RS.GenA2.prefC_cost_le,
  LinearQuerySynthesis.Refined.RS.GenA2.prefAdjC_cost_le,
  LinearQuerySynthesis.Refined.RS.GenA2.c5X_num_g,
  LinearQuerySynthesis.Refined.RS.GenA2.c2X_num_g,
  LinearQuerySynthesis.Refined.RS.GenA2.c6X_num_g,
  LinearQuerySynthesis.Refined.RS.GenA2.c5X_num,
  LinearQuerySynthesis.Refined.RS.GenA2.c2X_num,
  LinearQuerySynthesis.Refined.RS.GenA2.c6X_num,
  LinearQuerySynthesis.Refined.RS.GenA2.c5XC_val,
  LinearQuerySynthesis.Refined.RS.GenA2.c5XC_cost_le,
  LinearQuerySynthesis.Refined.RS.GenA2.c2XC_cost_le,
  LinearQuerySynthesis.Refined.RS.GenA2.c6XC_cost_le,
  LinearQuerySynthesis.Refined.RS.GenA2.length_qftPN_le,
  LinearQuerySynthesis.Refined.RS.GenA2.qftLB_bg_le,
  LinearQuerySynthesis.Refined.RS.GenA2.qftLB_stage_le,
  LinearQuerySynthesis.Refined.RS.GenA2.c5XC_stage_g,
  LinearQuerySynthesis.Refined.RS.GenA2.c2XC_stage_g,
  LinearQuerySynthesis.Refined.RS.GenA2.c6XC_stage_g,
  LinearQuerySynthesis.Refined.RS.GenA2.c5XC_stage,
  LinearQuerySynthesis.Refined.RS.GenA2.c2XC_stage,
  LinearQuerySynthesis.Refined.RS.GenA2.c6XC_stage,
  LinearQuerySynthesis.Refined.RS.GenA2.num_grid_inr,
  LinearQuerySynthesis.Refined.RS.GenA2.bgLists_num,
  LinearQuerySynthesis.Refined.RS.GenA2.gridListsC_val,
  LinearQuerySynthesis.Refined.RS.GenA2.gridListsC_cost_le,
  LinearQuerySynthesis.Refined.RS.GenA2.gridListsC_cost_le_grid,
  LinearQuerySynthesis.Refined.RS.GenA2.inj_off,
  LinearQuerySynthesis.Refined.RS.GenA2.c5X_num_off,
  LinearQuerySynthesis.Refined.RS.GenA2.c2X_num_off,
  LinearQuerySynthesis.Refined.RS.GenA2.c6X_num_off,
  LinearQuerySynthesis.Refined.RS.GenA2.prefX_num_off,
  LinearQuerySynthesis.Refined.RS.GenA2.c5XOC_val,
  LinearQuerySynthesis.Refined.RS.GenA2.c2XOC_val,
  LinearQuerySynthesis.Refined.RS.GenA2.c6XOC_val,
  LinearQuerySynthesis.Refined.RS.GenA2.c5XOC_cost_le,
  LinearQuerySynthesis.Refined.RS.GenA2.c2XOC_cost_le,
  LinearQuerySynthesis.Refined.RS.GenA2.c6XOC_cost_le,
  LinearQuerySynthesis.Refined.RS.GenA2.PcE_num,
  LinearQuerySynthesis.Refined.RS.GenA2.PcE_adj_num,
  LinearQuerySynthesis.Refined.RS.GenA2.PcC_val_num,
  LinearQuerySynthesis.Refined.RS.GenA2.PcAdjC_val_num,
  LinearQuerySynthesis.Refined.RS.GenA2.PcC_cost_le,
  LinearQuerySynthesis.Refined.RS.GenA2.PcAdjC_cost_le,
  LinearQuerySynthesis.Refined.RS.GenA2.c5E_num,
  LinearQuerySynthesis.Refined.RS.GenA2.c2E_num,
  LinearQuerySynthesis.Refined.RS.GenA2.c6E_num,
  LinearQuerySynthesis.Refined.RS.GenA2.eoE_succ_eq,
  LinearQuerySynthesis.RandomSubcubic.Published.published_length_le_strong,
  LinearQuerySynthesis.RandomSubcubic.Published.walk_bound_strong,
  LinearQuerySynthesis.RandomSubcubic.Published.mixing_of_designBound_strong,
  LinearQuerySynthesis.RandomSubcubic.Published.longer_step_strong,
  LinearQuerySynthesis.RandomSubcubic.Published.longer_walk_of_unitary_strong,
  LinearQuerySynthesis.RandomSubcubic.Published.longer_walk_strong,
  LinearQuerySynthesis.RandomSubcubic.Published.published_size_strong,
  LinearQuerySynthesis.FreeTerminalF.termCF_boundR_strong,
  LinearQuerySynthesis.FreeTerminalF.termCF_bound_strong,
  LinearQuerySynthesis.FreeTerminalF.termCF_boundR_26_strong,
  LinearQuerySynthesis.FreeTerminalF.termCF_bound_26_strong,
  LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF.mixed_stageF_strong,
  LinearQuerySynthesis.Householder.vec_bounds_strong,
  LinearQuerySynthesis.Householder.householder_error_of_qr_strong,
  LinearQuerySynthesis.Householder.runK_inv_strong,
  LinearQuerySynthesis.Householder.qrRun_spec_of_step_strong,
  LinearQuerySynthesis.Householder.qrRun_entry_bounds_of_step_strong,
  LinearQuerySynthesis.Householder.qrStepC_cost_le_strong,
  LinearQuerySynthesis.Elem.lin_le_quartic_strong,
  LinearQuerySynthesis.Sec6.tableProposal_ge_of_aug_strong,
  LinearQuerySynthesis.Sec6.tableProposal_ge_of_aug_corollary_strong,
  LinearQuerySynthesis.Sec6.interval_columns_computed_strong,
  LinearQuerySynthesis.Refined.GF2.gcdTest_iff_strong,
  LinearQuerySynthesis.Refined.GF2.gcdTest_eq_irrTest_strong,
  LinearQuerySynthesis.Refined.GF2.pgcd_eq_one_iff',
  LinearQuerySynthesis.Refined.GF2.gcdLoop_fst',
  LinearQuerySynthesis.Exec.stageDim_bounds_strong,
  LinearQuerySynthesis.Exec.lfRows_spec_strong,
  LinearQuerySynthesis.Exec.lfPerm_spec_strong,
  LinearQuerySynthesis.Exec.lfPerm_spec_128_strong,
  LinearQuerySynthesis.Exec.qTree_good_tl_strong,
  LinearQuerySynthesis.Refined.Bin.qTreeB_good_tl_strong
]

-- GateSetSU.injective, the Lemma 18 range in
-- Corollary7SU, Appendix H.5 under the column hypothesis, the refined circuit under both input promises.

-- LinearQuerySynthesis/Consistency/LargeFractionCols.lean: Appendix H.5 gate count under the column hypothesis
#lqs_detail
#check @LinearQuerySynthesis.Refined.LFC.lf_scan_gates_cols

-- LinearQuerySynthesis/Consistency/ElementaryPromises.lean: The refined circuit in elementary gates: one witness under both input promises
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.thm_main_elementary_promises

-- LinearQuerySynthesis/Consistency/LargeFractionRows.lean: Appendix H.5 row choice under the column hypothesis
#lqs_detail
#check @LinearQuerySynthesis.Exec.lfRows_spec_cols

-- Theorem J.1: the eleven slots are distinct (`GateSetSU.injective`, `Published.g11_injective`)
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.Published.g11_injective

#audit_axioms [
  LinearQuerySynthesis.RandomSubcubic.Published.g11_injective,
  LinearQuerySynthesis.RandomSubcubic.Published.g11_gateSetSU,
  LinearQuerySynthesis.RandomSubcubic.Published.mixing_of_publishedSU,
  LinearQuerySynthesis.Exec.lfRows_spec_cols,
  LinearQuerySynthesis.Exec.lfRows_spec_cols_strong,
  LinearQuerySynthesis.Exec.lfRows_spec,
  LinearQuerySynthesis.Exec.lfPerm_spec_cols,
  LinearQuerySynthesis.Exec.lfPerm_spec_128_cols,
  LinearQuerySynthesis.Refined.LFC.lfCopy_norm_le_cols,
  LinearQuerySynthesis.Refined.LFC.lfBounds_copy_cols,
  LinearQuerySynthesis.Refined.LFC.lf_scan_gates_cols,
  LinearQuerySynthesis.Refined.RS.thm_main_elementary_promises
]

--
-- in elementary gates with the three-traversal circuit named, and the all-phase-histories event stated.

-- LinearQuerySynthesis/Consistency/ElemJ1Amp3.lean: Theorem J.1 in elementary gates, the three-traversal circuit `Elem.amp3Ops dW ops` named
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_amp3

-- LinearQuerySynthesis/Consistency/ElemJ1Amp3.lean: Theorem J.1 in elementary gates on the all-phase-histories event
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_allPaths

-- LinearQuerySynthesis/Consistency/ElemJ1Amp3.lean: the output event on all phase histories, query model
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.JointOutputSchedule.supplied_allPaths

#audit_axioms [
  LinearQuerySynthesis.RandomSubcubic.JointOutputSchedule.allPaths_count,
  LinearQuerySynthesis.RandomSubcubic.JointOutputSchedule.supplied_allPaths,
  LinearQuerySynthesis.RandomSubcubic.JointOutputSchedule.supplied_of_allPaths,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_allPaths_of_top,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_allPaths,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_allPaths_closed,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_allPaths_publishedSU,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_amp3_of_top,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_amp3,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_amp3_closed,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_amp3_publishedSU,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_of_amp3
]

-- Record payload and emitted-gate bounds, followed by both deterministic generator endpoints.
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.PayFree.payload_count_frames
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.payload_count
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.count_eval_of
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.count_eval
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.gate_count
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.eval_cost
#lqs_detail
#check @LinearQuerySynthesis.IBC.A1_gen
#lqs_detail
#check @LinearQuerySynthesis.IBC.genA2_time_oracleCircB
#lqs_detail
#check @LinearQuerySynthesis.IBC.compileA1_time
#lqs_detail
#check @LinearQuerySynthesis.IBC.genA2_time_fixed

#audit_axioms [
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.PayFree.payload_count_frames,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.payload_count,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.count_eval_of,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.count_eval,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.gate_count,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.eval_cost,
  LinearQuerySynthesis.IBC.A1_gen,
  LinearQuerySynthesis.IBC.genA2_time_oracleCircB,
  LinearQuerySynthesis.IBC.compileA1_time,
  LinearQuerySynthesis.IBC.genA2_time_fixed
]


namespace LinearQuerySynthesis.RandomSubcubic
example : TermTwin.stack_twin_statement := TermTwin.stack_twin_joined
example : RowTwin.reads_twinJ_statement := RowTwin.row_reads_and_input_pins.1
example : RowTwin.inPins_twinJ_statement := RowTwin.row_reads_and_input_pins.2
example : RowTwin.rowNums_twinJ_statement := RowTwin.RowNumbers.rowNums_twinJ
example : RowTwin.rowMg_twinJ_statement := RowTwin.RowNumbers.rowMg_twinJ
example : RowTwin.rowPre_twinJ_statement := RowTwin.RowNumbers.rowPre_twinJ
example : RowTwin.layPins_twin_statement := RowTwin.layPins_checked

end LinearQuerySynthesis.RandomSubcubic

namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin
open IBC IBC.LP SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin

example : ∃ (T : LProg) (C : ℕ), ∀ (Cf : Config) (L : WiredRowsCandidate.Layout Cf)
    (m g w₀ : ℕ) (src : ℕ → List ℕ) (aU aP aR : ℕ), CandOK L m g w₀ src →
    IsTwin T 18 (fun xs mm => xs = candArgs L m g w₀ aU aP aR ∧ CandHeap L src aU aP aR mm)
      (fun _ _ => encGtL L.front)
      (fun _ => C * candWork L g) (fun _ => (candNums L w₀ + C * candWork L g).size + C) := Candidate.front_twin


example : ∃ (T : LProg) (C : ℕ), ∀ (Cf : Config) (L : WiredRowsCandidate.Layout Cf)
    (m g w₀ : ℕ) (src : ℕ → List ℕ) (aU aP aR V' : ℕ), CandOK L m g w₀ src →
    IsTwin T 19 (fun xs mm => xs = candArgs L m g w₀ aU aP aR ++ [(V' : ℤ)] ∧ CandHeap L src aU aP aR mm)
      (fun _ _ => encAP fun x y c => WiredScreen.resize (L.full x y c) V')
      (fun _ => C * (candWork L g + L.d * L.d * (V' + 1)))
      (fun _ => (candNums L w₀ + V' + C * (candWork L g + L.d * L.d * (V' + 1))).size + C) := Candidate.full_twin


example : ∃ (T : LProg) (C : ℕ), ∀ (Cf : Config) (L : WiredRowsCandidate.Layout Cf)
    (m g w₀ : ℕ) (src : ℕ → List ℕ) (aU aP aR : ℕ), CandOK L m g w₀ src →
    IsTwin T 18 (fun xs mm => xs = candArgs L m g w₀ aU aP aR ∧ CandHeap L src aU aP aR mm)
      (fun _ _ => encPort L.V L.P)
      (fun _ => C * candWork L g) (fun _ => (candNums L w₀ + C * candWork L g).size + C) := Candidate.port_twin


end LinearQuerySynthesis.RandomSubcubic.RowsTwin

#audit_axioms [
  LinearQuerySynthesis.RandomSubcubic.ConnTwin.connector_twinW',
  LinearQuerySynthesis.RandomSubcubic.TermTwin.E3.stack_twin_of,
  LinearQuerySynthesis.RandomSubcubic.TermTwin.stack_twin_joined,
  LinearQuerySynthesis.RandomSubcubic.TermTwin.terminal_twin_v3_pf,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.terminalC_machine_v3_pf,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.termSize_poly_pf,
  LinearQuerySynthesis.RandomSubcubic.RowTwin.RowNumbers.rowNums_twinJ,
  LinearQuerySynthesis.RandomSubcubic.RowTwin.RowNumbers.rowMg_twinJ,
  LinearQuerySynthesis.RandomSubcubic.RowTwin.RowNumbers.rowPre_twinJ,
  LinearQuerySynthesis.RandomSubcubic.RowTwin.ReadsR.rows_join_of,
  LinearQuerySynthesis.RandomSubcubic.RowTwin.row_reads_and_input_pins,
  LinearQuerySynthesis.RandomSubcubic.RowTwin.layPins_checked,
  LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.front_twin,
  LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.full_twin,
  LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.port_twin,
  LinearQuerySynthesis.Refined.WireM.oracleCircW_WF_w,
  LinearQuerySynthesis.Refined.BitEval.wire_reads_fit_w,
  LinearQuerySynthesis.Refined.BitEval.wireEval_val_w,
  LinearQuerySynthesis.Refined.BitEval.wireEval_cost_w,
  LinearQuerySynthesis.Refined.BitEval.wireEval_cost_fixed_w
]

example : LinearQuerySynthesis.Refined.RS.GenA2.PrepLeaf := LinearQuerySynthesis.Refined.RS.GenA2.prepLeaf

#audit_axioms [
  LinearQuerySynthesis.oracle_synthesis_bit_w_exact_queries,
  LinearQuerySynthesis.oracle_synthesis_bitX_w_exact_queries,
  LinearQuerySynthesis.oracle_synthesis_bit_cleanX_w_exact_queries,
  LinearQuerySynthesis.oracle_synthesis_circuit_disc_w_exact_queries,
  LinearQuerySynthesis.oracle_synthesis_circuit_w_exact_queries,
  LinearQuerySynthesis.oracle_synthesis_circuit_paired,
  LinearQuerySynthesis.Refined.RS.GenA2.prepLeaf
]


namespace LinearQuerySynthesis.RandomSubcubic.BodyTwin
open IBC IBC.LP SLC TwinRC GateTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload

example : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J → IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b) (fun _ _ => encGtL ((p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).gates b)) (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := rowGates_twin_lt

example : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ) (k : Fin 8), i < (final C₀ n p).J → IsTwin T 28 (fun xs _ => xs = partArgs C₀ n p i b ++ [((k : ℕ) : ℤ)]) (fun _ _ => encL ((p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).pins b k)) (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := rowPins_twin_lt

end LinearQuerySynthesis.RandomSubcubic.BodyTwin

namespace LinearQuerySynthesis.RandomSubcubic.RowTwin
open IBC IBC.LP SLC TwinRC GateTwin OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin

example : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J → IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b) (fun _ _ => encGtL (rowLay C₀ n p i).gs) (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := W5bgF.layGs_checked

example : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ) (k : Fin 8), i < (final C₀ n p).J → IsTwin T 28 (fun xs _ => xs = partArgs C₀ n p i b ++ [((k : ℕ) : ℤ)]) (fun _ _ => encL (if k = 2 then (rowLay C₀ n p i).D.leftPins else (rowLay C₀ n p i).D.rightPins)) (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := W5bgF.prefixPins_checked

example : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J → IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b) (fun _ _ => encL [(rowLay C₀ n p i).freqEnd, (rowLay C₀ n p i).pins.length + (rowLay C₀ n p i).D.gateList.length]) (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := W5bgF.layNums_checked

end LinearQuerySynthesis.RandomSubcubic.RowTwin

#audit_axioms [
  LinearQuerySynthesis.RandomSubcubic.BodyTwin.rowGates_twin_lt,
  LinearQuerySynthesis.RandomSubcubic.BodyTwin.rowPins_twin_lt,
  LinearQuerySynthesis.RandomSubcubic.W5bgF.layGs_checked,
  LinearQuerySynthesis.RandomSubcubic.W5bgF.prefixPins_checked,
  LinearQuerySynthesis.RandomSubcubic.W5bgF.layNums_checked
]

#audit_axioms [LinearQuerySynthesis.Refined.SelC.sel_perm_out_cols]

#audit_axioms [
  LinearQuerySynthesis.Refined.RS.oracleCircW_gates_le_ch_w,
  LinearQuerySynthesis.Refined.RS.refined_wire_compiled_ref_twice_of,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_twice_of,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_H23_coord_tau
]

#audit_axioms [
  LinearQuerySynthesis.Channels.diamondNorm_krausMap,
  LinearQuerySynthesis.Channels.traceNorm_of_posSemidef
]

namespace LinearQuerySynthesis.IBC.D11G
example : GenTimeA2 (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireD.oracleCircD n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) := genA2_time_oracleCircD
end LinearQuerySynthesis.IBC.D11G

#audit_axioms [
  LinearQuerySynthesis.IBC.D11G.genA2_time_oracleCircD,
  LinearQuerySynthesis.Refined.WireD.circuitD_answer,
  LinearQuerySynthesis.Refined.WireD.circuitD_classical,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr_D,
  LinearQuerySynthesis.Refined.RS.queried_generator_at_operator_promise,
  LinearQuerySynthesis.Prm.requested_grid_le,
  LinearQuerySynthesis.Prm.certify_dense_input,
  LinearQuerySynthesis.Prm.roundedInput_certified,
  LinearQuerySynthesis.Prm.CertifiedDenseInput.read_charge,
  LinearQuerySynthesis.Prm.CertifiedDenseInput.row_sum_fits,
  LinearQuerySynthesis.Prm.CertifiedDenseInput.dense_read_cost
]

#audit_axioms [
  LinearQuerySynthesis.IBC.D11G.genA2_time_oracleCircD_of_operator,
  LinearQuerySynthesis.Refined.RS.queried_generator_for_every_operator_input,
  LinearQuerySynthesis.Prm.coordinate_paper_operator,
  LinearQuerySynthesis.Prm.modulus_paper_operator,
  LinearQuerySynthesis.IBC.W11aa.g5_oddPowersA,
  LinearQuerySynthesis.IBC.W11aa.g5_oddPowersA_fits,
  LinearQuerySynthesis.IBC.W11aa.g5_oddPowersA_sharp,
  LinearQuerySynthesis.IBC.W11aa.g5_oddPowersA_sharpE,
  LinearQuerySynthesis.IBC.D11G.findIrr_window,
  LinearQuerySynthesis.Cited.vmwPolyTimeGen_of_published,
  LinearQuerySynthesis.Cited.vmwPolyTimeGen_bits_charged,
  LinearQuerySynthesis.Cited.vmwPolyTimeGen_real,
  LinearQuerySynthesis.Cited.rzSynth_of_vmwPolyTimeGen,
  LinearQuerySynthesis.Cited.rzSynthesis_of_vmwPolyTimeGen,
  LinearQuerySynthesis.Cited.rzGen_of_vmwPolyTimeGen,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_gen_closed_w_of_vmwPolyTimeGen,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_amp_w_of_vmwPolyTimeGen,
  LinearQuerySynthesis.Elem.thm11_elementary_addr_bit_rz_w_of_vmwPolyTimeGen,
  LinearQuerySynthesis.Elem.thm11_elementary_amp_query_of_vmwPolyTimeGen,
  LinearQuerySynthesis.Elem.cor42_elementary_gen_of_vmwPolyTimeGen,
  LinearQuerySynthesis.Sec6.labelled_columns_main_of_vmwPolyTimeGen,
  LinearQuerySynthesis.Sec6.labelled_columns_one_event_of_vmwPolyTimeGen,
  LinearQuerySynthesis.Sec6.labelled_columns_main_lin_of_vmwPolyTimeGen,
  LinearQuerySynthesis.Sec6.labelled_columns_one_event_lin_of_vmwPolyTimeGen,
  LinearQuerySynthesis.IBC.D11G.genA2_time_oracleCircD_all_n,
  LinearQuerySynthesis.Refined.WireD.oracleCircD_table_all_n,
  LinearQuerySynthesis.Refined.BitEval.width_le_SA2_all_n,
  LinearQuerySynthesis.Refined.BitEval.evalA2_bound_oracleCircD_all_n,
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr_D_all_n,
  LinearQuerySynthesis.Refined.RS.thm_main_optionR_unified,
  LinearQuerySynthesis.Refined.RS.thm_main_optionR_coord_tau,
  LinearQuerySynthesis.Refined.RS.thm_main_optionR_fixed_p,
  LinearQuerySynthesis.Refined.RS.thm_main_optionR_of_queried_generator,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.table_legal,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.manuscript_costs_of_rationalNineQuarters,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.manuscript_costs
]

#audit_axioms [
  LinearQuerySynthesis.RandomSubcubic.Published.cliffordTUniversal_of_boykin,
  LinearQuerySynthesis.RandomSubcubic.Published.zariskiDense_of_dense_su,
  LinearQuerySynthesis.RandomSubcubic.Published.integral_unitary_eq_specialUnitary,
  LinearQuerySynthesis.RandomSubcubic.Published.g11_bg_gap,
  LinearQuerySynthesis.RandomSubcubic.Published.local_spectral_comparison,
  LinearQuerySynthesis.RandomSubcubic.Published.global_contraction_of_haar_gap,
  LinearQuerySynthesis.RandomSubcubic.Published.walk_hsOpNorm_le,
  LinearQuerySynthesis.RandomSubcubic.Published.diamondNormLE_of_hsOpNorm,
  LinearQuerySynthesis.RandomSubcubic.Published.globalHaarOp_contraction_of_bhh5,
  LinearQuerySynthesis.RandomSubcubic.Published.mixingHolds_of_published,
  LinearQuerySynthesis.RandomSubcubic.Published.probability_of_published,
  LinearQuerySynthesis.RandomSubcubic.Published.oracle_of_published,
  LinearQuerySynthesis.RandomSubcubic.Published.strassen_of_published,
  LinearQuerySynthesis.RandomSubcubic.Published.quantum_and_product_of_published,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_of_published
]

#audit_axioms [
  LinearQuerySynthesis.Refined.RS.GenA2.UniformQGen.mono,
  LinearQuerySynthesis.Refined.RS.GenA2.ec_twin_of,
  LinearQuerySynthesis.Refined.RS.GenA2.ec_twin,
  LinearQuerySynthesis.Refined.RS.GenA2.perm_twin_of,
  LinearQuerySynthesis.Refined.RS.GenA2.perm_twin,
  LinearQuerySynthesis.Refined.RS.GenA2.refined_width_le_qA1,
  LinearQuerySynthesis.Refined.RS.GenA2.goodA2_goodA1_pf,
  LinearQuerySynthesis.Refined.RS.GenA2.thm_main_gen_of,
  LinearQuerySynthesis.Refined.RS.GenA2.oE_twin_pf,
  LinearQuerySynthesis.Refined.RS.GenA2.genA2_machine_u5_pf,
  LinearQuerySynthesis.Refined.RS.GenA2.twinRows_pf,
  LinearQuerySynthesis.Refined.RS.GenA2.oE_twin_final,
  LinearQuerySynthesis.Refined.RS.GenA2.genA2_machine_final,
  LinearQuerySynthesis.Refined.RS.GenA2.refined_wire_gen_pf,
  LinearQuerySynthesis.Refined.RS.GenA2.thm_main_gen_pf,
  LinearQuerySynthesis.Refined.RS.GenA2.KE_poly_pf,
  LinearQuerySynthesis.Refined.RS.GenA2.locW_poly_pf,
  LinearQuerySynthesis.Refined.RS.GenA2.J_poly_pf,
  LinearQuerySynthesis.Refined.RS.GenA2.gNT_twin_pf,
  LinearQuerySynthesis.Refined.RS.GenA2.pTgtT_twin_pf,
  LinearQuerySynthesis.Refined.RS.GenA2.U5I.schedParamsC_val,
  LinearQuerySynthesis.Refined.RS.GenA2.U5I.schedParamsC_cost_le,
  LinearQuerySynthesis.Refined.RS.GenA2.U5I.coeffTablesC_cf,
  LinearQuerySynthesis.Refined.RS.GenA2.U5I.coeffTablesC_ab_length,
  LinearQuerySynthesis.Refined.RS.GenA2.U5I.coeffTablesC_ab,
  LinearQuerySynthesis.Refined.RS.GenA2.U5I.coeffTablesC_cost_le
]

-- LinearQuerySynthesis/Consistency/UniformQGen/W3j/U5Inst.lean: standalone counted schedule/precision and combined coefficient tables
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.U5I.schedParamsC_val
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.U5I.schedParamsC_cost_le
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.U5I.coeffTablesC_cf
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.U5I.coeffTablesC_ab_length
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.U5I.coeffTablesC_ab
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.U5I.coeffTablesC_cost_le

-- LinearQuerySynthesis/Consistency/SubcubicWriter/W5w/G6Final.lean: indexed-machine kernel emission and lookup-hit certificates
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.G6.kernel_emitted_machine
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.G6.wiredProductOutput_read_hits
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.G6.recordCostFront_read_hits

section G6KernelMachineSignatureCheck
open LinearQuerySynthesis
open LinearQuerySynthesis.RandomSubcubic
open LinearQuerySynthesis.RandomSubcubic.SubcubicFile
open LinearQuerySynthesis.RandomSubcubic.Exponent

-- Explicit signature check: requires fixed sixth power `^ (6 : ℕ)` and full run-fit execution width (incl. `T.WS 4`)
example (rankInput : RationalNineQuarters) (γ : ℝ) (hg : 0 < γ) :
    ∃ (f : Fixed (9/4+γ)) (C s : ℕ) (B : ℝ) (T : IBC.LP.LProg) (cZ : ℕ), 0 < B ∧
      ∀ (d h w : ℕ), 1 ≤ d → f.k ^ h ≤ d * f.k →
        let k := WiredExponent.impl (9/4+γ) f C s h w
        let xs : List ℤ := [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ)]
        let m₀ : IBC.LP.Mem := ⟨[], []⟩
        let s₀ := G6.initSt xs m₀
        ∃ Z : ℕ, Z ≤ cZ * (w + h + 1) ∧
          ComplexWireChain.Certified k ∧
          (k.cost : ℝ) ≤ B * (d : ℝ) ^ (9/4+γ) * ((w : ℝ) + h + 1) ^ 3 ∧
          IBC.LP.EnvB Z xs ∧
          T.WS 4 ∧
          T.Fits Z xs m₀ ∧
          T.lmax ≤ Z ∧
          T.Lit Z ∧
          3 + 4 + T.depth < 2 ^ Z ∧
          (T.run xs m₀).buf =
            TwinRC.encGtL k.gs ++ HornerTwin.encPort k.W (HornerTwin.kOut k) ∧
          IBC.LP.Inv xs (T.run xs m₀) ((IBC.LP.comp 4 T).run s₀).val ∧
          IBC.LP.MemB Z (T.run xs m₀) ∧
          ((IBC.LP.comp 4 T).run s₀).val.out = [] ∧
          (((IBC.LP.comp 4 T).run s₀).cost : ℝ) ≤
            B * (d : ℝ) ^ (9/4+γ) * ((w : ℝ) + h + 1) ^ (6 : ℕ) :=
  G6.kernel_emitted_machine rankInput γ hg
end G6KernelMachineSignatureCheck

#audit_axioms [
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.G6.classical_claim_machine,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.G6.kernel_emitted_machine,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.G6.wiredProductOutput_read_hits,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.G6.recordCostFront_read_hits,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.G6.bodyRuns,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.G6.termRuns,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.G6.rootRuns,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.G6.codesRuns,
  LinearQuerySynthesis.RandomSubcubic.BodyTwin.body_twin,
  LinearQuerySynthesis.RandomSubcubic.BodyTwin.colGates_twin_lt,
  LinearQuerySynthesis.RandomSubcubic.BodyTwin.colPins_twin_lt,
  LinearQuerySynthesis.RandomSubcubic.SubcubicJoin.body_twin_uncond,
  LinearQuerySynthesis.RandomSubcubic.SubcubicJoin.bodyC_spec_uncond,
  LinearQuerySynthesis.RandomSubcubic.SubcubicJoin.colGates_twin_lt_uncond,
  LinearQuerySynthesis.RandomSubcubic.SubcubicJoin.colPins_twin_lt_uncond,
  LinearQuerySynthesis.RandomSubcubic.KernelTwin.prog_twin_proved,
  LinearQuerySynthesis.RandomSubcubic.KernelTwin.gates_twin_proved,
  LinearQuerySynthesis.RandomSubcubic.KernelTwin.kout_twin_proved,
  LinearQuerySynthesis.RandomSubcubic.KernelTwin.kernel_twin_proved
]

#audit_axioms [
  LinearQuerySynthesis.Elem.egNotOn,
  LinearQuerySynthesis.Elem.ecompile_notOn_ctrl,
  LinearQuerySynthesis.Elem.lemma_4_1_elementary_linear,
  LinearQuerySynthesis.Elem.lemma_4_1_elementary_linear_ctrl,
  LinearQuerySynthesis.MinorCov.denseCircL_length,
  LinearQuerySynthesis.MinorCov.denseCircL_wf,
  LinearQuerySynthesis.MinorCov.denseCircL_eval,
  LinearQuerySynthesis.MinorCov.denseCircL_bitEval,
  LinearQuerySynthesis.MinorCov.denseGenProg_writes,
  LinearQuerySynthesis.MinorCov.cor42_elementary_linear_ibc,
  LinearQuerySynthesis.MinorCov.householder_elementary_of_vecs,
  LinearQuerySynthesis.MinorCov.householder_elementary_synthesis,
  LinearQuerySynthesis.MinorCov.hhBoolCircOf_length,
  LinearQuerySynthesis.MinorCov.hhBoolCircOf_wf,
  LinearQuerySynthesis.MinorCov.hhBoolCircOf_eval,
  LinearQuerySynthesis.MinorCov.hhBoolCircOf_bitEval,
  LinearQuerySynthesis.MinorCov.hhBoolCircOfC,
  LinearQuerySynthesis.MinorCov.hhBoolCircOfC_val,
  LinearQuerySynthesis.MinorCov.hhBoolCircOfC_cost_le,
  LinearQuerySynthesis.MinorCov.hhCompileC_val,
  LinearQuerySynthesis.MinorCov.hhCompileC_cost_le,
  LinearQuerySynthesis.MinorCov.householder_elementary_complete
]

-- LinearQuerySynthesis/Consistency/UniformDBridge.lean: Theorem A.1 at fixed accuracy: evaluating the deterministic oracle `WireD.oracleCircD` at one address in `O_p(N^3 (n + 1)^3)`
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.thm_main_gen_D_eval_fixed_p

-- LinearQuerySynthesis/Consistency/FixedPJoint.lean: Theorem A.1 at fixed accuracy: one compiler writing `WireD.oracleCircD` in `O_p(N^3 (n + 1)^4)` whose written list is evaluated at one address in `O_p(N^3 (n + 1)^3)`
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.thm_main_gen_D_fixed_p_joint

-- LinearQuerySynthesis/Consistency/FixedPHeader.lean: Theorem A.1 at fixed accuracy: the written list of `thm_main_gen_D_fixed_p_joint` with a header carrying the operand width and gate count, evaluated by `BitEval.evalBitsH`, whose only inputs are the file and the address, in `O_p(N^3 (n + 1)^3)`
#lqs_detail
#check @LinearQuerySynthesis.Refined.RS.GenA2.thm_main_gen_D_fixed_p_header

-- LinearQuerySynthesis/Consistency/SubcubicHeader.lean: Theorem J.1, Appendix J: the self-describing oracle file (a header with the gate count and operand-index width) and its evaluator `SubcubicHeader.evaluateH`, whose only inputs are the file and the address
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicHeader.correct_cost_header
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicHeader.spec_header
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicHeader.writeH_val
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicHeader.writeH_cost
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.count_eval_header
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.manuscript_costs_operator_header
#lqs_detail
#check @LinearQuerySynthesis.RandomSubcubic.SubcubicFile.manuscript_costs_of_tauMs_header

#audit_axioms [
  LinearQuerySynthesis.Refined.RS.refined_wire_sharp_channel_addr_D_sharp_all_n,
  LinearQuerySynthesis.Refined.RS.queried_generator_for_every_operator_input_all_n,
  LinearQuerySynthesis.oracle_synthesis_circuit_paired_reg,
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.j1_elementary_amp3_of_published,
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.j1_elementary_amp3_of_vmw_published,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_amp3_of_published,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_amp3_of_vmw_published,
  LinearQuerySynthesis.Refined.RS.GenA2.levelE_chain_wA,
  LinearQuerySynthesis.Refined.RS.GenA2.osE_compiled_wA,
  LinearQuerySynthesis.Refined.RS.GenA2.osE_clausesD_all,
  LinearQuerySynthesis.Refined.RS.GenA2.goodA2D_oE,
  LinearQuerySynthesis.Refined.RS.GenA2.goodA2D_goodA1D,
  LinearQuerySynthesis.Refined.RS.GenA2.refined_wire_gen_D,
  LinearQuerySynthesis.Refined.RS.GenA2.thm_main_gen_D,
  LinearQuerySynthesis.Refined.RS.GenA2.goodA2D_coord_and_dense,
  LinearQuerySynthesis.Refined.RS.GenA2.thm_main_gen_D_fixed_p_tolW,
  LinearQuerySynthesis.Refined.RS.GenA2.thm_main_gen_D_fixed_p,
  LinearQuerySynthesis.Refined.RS.GenA2.thm_main_gen_D_eval_fixed_p,
  LinearQuerySynthesis.Refined.RS.GenA2.thm_main_gen_D_fixed_p_joint,
  LinearQuerySynthesis.Refined.RS.GenA2.thm_main_gen_D_fixed_p_header
]

#audit_axioms [
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.fit_of_op_norm,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.manuscript_costs_operator_of_rationalNineQuarters,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.manuscript_costs_operator,
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.quantum_and_product_of_published_op,
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.quantum_and_product_of_published_avz_op,
  LinearQuerySynthesis.RandomSubcubic.Published.quantum_and_product_of_published_op,
  LinearQuerySynthesis.RandomSubcubic.Published.quantum_and_product_of_published_avz_op
]

#audit_axioms [
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_block_of_top,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.usesE_phys,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.usesE_phys_of_block,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_amp3_phys_closed,
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.j1_elementary_amp3_phys_of_published,
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.j1_elementary_amp3_phys_of_published_vmw,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_amp3_phys_of_published,
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_amp3_phys_of_published_vmw
]

#audit_axioms [
  LinearQuerySynthesis.RandomSubcubic.ElemJ1.j1_elementary_localGood_of_top,
  LinearQuerySynthesis.RandomSubcubic.ManuscriptTol.etaMs,
  LinearQuerySynthesis.RandomSubcubic.ManuscriptTol.LMs,
  LinearQuerySynthesis.RandomSubcubic.ManuscriptTol.eMatMs,
  LinearQuerySynthesis.RandomSubcubic.ManuscriptTol.tauMs,
  LinearQuerySynthesis.RandomSubcubic.ManuscriptTol.tauMs256,
  LinearQuerySynthesis.RandomSubcubic.ManuscriptTol.tauMs256_lt_tauMs,
  LinearQuerySynthesis.RandomSubcubic.ManuscriptTol.tauMs256_le_tauMs,
  LinearQuerySynthesis.RandomSubcubic.ManuscriptTol.supplied_manuscript_tol,
  LinearQuerySynthesis.RandomSubcubic.ManuscriptTol.probability_manuscript_tol_closed,
  LinearQuerySynthesis.RandomSubcubic.ManuscriptTol.probability_manuscript_tol,
  LinearQuerySynthesis.RandomSubcubic.ManuscriptTol.event_of_allPaths_ms,
  LinearQuerySynthesis.RandomSubcubic.ManuscriptTol.allPaths_manuscript_tol,
  LinearQuerySynthesis.RandomSubcubic.Published.quantum_and_product_of_published_ms,
  LinearQuerySynthesis.RandomSubcubic.Published.quantum_and_product_of_published_ms_avz,
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.j1_elementary_amp3_phys_of_published_ms,
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.j1_elementary_amp3_phys_of_published_ms_vmw,
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.j1_elementary_amp3_phys_allPaths_of_published_ms,
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.j1_elementary_amp3_phys_allPaths_of_published_ms_vmw,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.manuscript_costs_of_tauMs,
  LinearQuerySynthesis.RandomSubcubic.SubcubicHeader.correct_cost_header,
  LinearQuerySynthesis.RandomSubcubic.SubcubicHeader.spec_header,
  LinearQuerySynthesis.RandomSubcubic.SubcubicHeader.writeH_val,
  LinearQuerySynthesis.RandomSubcubic.SubcubicHeader.writeH_cost,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.count_eval_header,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.manuscript_costs_operator_header,
  LinearQuerySynthesis.RandomSubcubic.SubcubicFile.manuscript_costs_of_tauMs_header
]
