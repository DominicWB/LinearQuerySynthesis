import LinearQuerySynthesis.RandomSubcubic
import LinearQuerySynthesis.CheckAudit

open LinearQuerySynthesis.RandomSubcubic
#lqs_detail
#check SelectedOracle.Inputs
#lqs_detail
#check SelectedOracle.simultaneous
#lqs_detail
#check HaarMatrix.setup
#lqs_detail
#check LocalDesign.screen
#lqs_detail
#check Walk.fair_word_seeds_half
#lqs_detail
#check TraceQC.screened_feedback
#lqs_detail
#check TracePath.screened_path
#lqs_detail
#check ExactQArr.feedback_eq
#lqs_detail
#check Exponent.RationalNineQuarters
#lqs_detail
#check ExactProduct.circuit
#lqs_detail
#check GateExponent.exact_at_nine_quarters
#lqs_detail
#check GateExponent.exact_batch
#lqs_detail
#check BilinearEmit.select_exact
#lqs_detail
#check Depth.query_bound
#lqs_detail
#check LookupUndo.inverse_on_reference
#lqs_detail
#check WordNumerics.word_error
#lqs_detail
#check SelectArray.select_spec
#lqs_detail
#check PhysicalEmission.product_emission
#lqs_detail
#check IndexCost.field_cost
#lqs_detail
#check IndexCost.table_cost

#lqs_detail
#check PublicCutoff.tail
#lqs_detail
#check PublicWalk.readWord_eq_sample
#lqs_detail
#check PublicSelection.simultaneous
#lqs_detail
#check SampledCodes.sampled_action
#lqs_detail
#check SampledRecords.choose_contracts
#lqs_detail
#check SampledRecords.good_tape_fraction
#lqs_detail
#check GateRows.word_action
#lqs_detail
#check GateBank.mixed_accurate
#lqs_detail
#check PrecisionSchedule.actual_accuracy
#lqs_detail
#check OracleRecords.bit_addrMap
#lqs_detail
#check OracleRecords.fastBit_eq
#lqs_detail
#check RecordHistory.invariant
#lqs_detail
#check RecordHistory.follow_all
#lqs_detail
#check StageArithmetic.stage_spec
#lqs_detail
#check StageWidths.public_horner
#lqs_detail
#check StageWidths.feedback_bits
#lqs_detail
#check StageBatch.product_lengths
#lqs_detail
#check IndexCost.field_reads_generated
#lqs_detail
#check IndexCost.rootSweep_cost
#lqs_detail
#check IndexCost.rootSweep_reads
#lqs_detail
#check QuantumAssembly.stage_bound
#lqs_detail
#check QuantumAssembly.clean_joint
#lqs_detail
#check SlotInterpreter.recovery_counts
#lqs_detail
#check RecordRecovery.joint
#lqs_detail
#check FixedTerminal.reader_cutoff
#lqs_detail
#check PhysicalBank.fast_oracle
#lqs_detail
#check PhysicalBank.numerical_synthesis
#lqs_detail
#check FiniteHorizon.step_of_design
#lqs_detail
#check FiniteHorizon.selected_failure
#lqs_detail
#check SlotTwirl.actual_bhh_walk
#lqs_detail
#check WalkParams.design_size
#lqs_detail
#check WalkParams.steps_bound
#lqs_detail
#check GateFactor.actual_target_fin
#lqs_detail
#check GateFactor.fin_inputs
#lqs_detail
#check JoinedHistory.all_paths
#lqs_detail
#check SampledCodeBank.selected_failure
#lqs_detail
#check RadixSlots.decoded_recovery
#lqs_detail
#check SharedParityPort.sequential
#lqs_detail
#check ProductEmitter.run_value
#lqs_detail
#check ProductEmitter.run_cost
#lqs_detail
#check ProductSetup.compiler_value
#lqs_detail
#check ProductSetup.compiler_cost
#lqs_detail
#check PublicDepth.stage
#lqs_detail
#check PublicDepth.top
#lqs_detail
#check PrefixComparator.exact_factor
#lqs_detail
#check PhysicalComparator.coarse_close
#lqs_detail
#check PhysicalDesign.terminal
#lqs_detail
#check BHHLift.walkInput
#lqs_detail
#check ScheduledBank.seed_terminal
#lqs_detail
#check ScheduledBank.wordBits_bound
#lqs_detail
#check ProductSerial.field_width
#lqs_detail
#check ProductSerial.product
#lqs_detail
#check ProjectedAddress.stageWordN_project
#lqs_detail
#check ProjectedAddress.fast_three_call
#lqs_detail
#check TerminalFamily.failure

-- Scheduled root (query model) and concrete fixed formula.
#lqs_detail
#check RecursiveSchedule.strassen
#lqs_detail
#check RecursiveSchedule.compiled
#lqs_detail
#check RecursiveSchedule.inputBits_bound
#lqs_detail
#check RecursiveAccuracy.calls
#lqs_detail
#check StageRecordPaths.of_allPaths
-- Actual bounded-fan-in components and the all-address file interface.
#lqs_detail
#check WiredProductOutput.compiler_spec
#lqs_detail
#check WiredScreenCandidate.Public.selector
#lqs_detail
#check ComplexFeedbackArrays.Layout.child_spec
#lqs_detail
#check WiredScreenNumber.Stage.level
#lqs_detail
#check ComplexStageSchedule.kernelWidth
#lqs_detail
#check ComplexStageExponent.linked
#lqs_detail
#check WiredArrayCap.physical
#lqs_detail
#check WiredExponent.kernel
#lqs_detail
#check LocalRecordWords.advance_eq
#lqs_detail
#check ColumnCache.data_cost
#lqs_detail
#check WiredTerminal.numeric_eq
#lqs_detail
#check WiredTerminalFloor.circuit
#lqs_detail
#check WiredTerminalDigits.circuit
#lqs_detail
#check WiredChainOracle.finite
#lqs_detail
#check WiredChainEmit.serialises
#lqs_detail
#check PublishedBit.spec
#lqs_detail
#check EvaluateBit.correct_cost
#lqs_detail
#check PublishedQuery.same
#lqs_detail
#check RecursiveSchedule.top_dim
#lqs_detail
#check RecursiveSchedule.successful
#lqs_detail
#check ScheduledAddress.step
#lqs_detail
#check AddressedStep.level
#lqs_detail
#check WiredScreenStep.physical
#lqs_detail
#check WiredPhaseAddress.Source.from_register
#lqs_detail
#check ComplexScheduledLevel.Args.resources
#lqs_detail
#check WiredColumnIndex.seed_circuit
#lqs_detail
#check WiredColumnIndex.from_one
#lqs_detail
#check RecursiveTape.count
#lqs_detail
#check RecursiveTape.denominator
#lqs_detail
#check RecursiveTape.legal_fair_bits

-- Same sampled Boolean function, the prescribed dyadic input, and both output conventions.
#lqs_detail
#check OutputReadout.discard
#lqs_detail
#check JointOutputRoot.whole
#lqs_detail
#check JointOutputSchedule.probability
#lqs_detail
#check DenseInputGuarantee.oracle
#lqs_detail
#check QuantumRegisterCount.registers
#lqs_detail
#check SetupPrime.scheduled
#lqs_detail
#check SameFormula.quantum_and_product

-- Concrete local gates and guarded generation, valid even on bad tapes.
#lqs_detail
#check RecordRoot.sched_address
#lqs_detail
#check RecordRoot.ChildFrame.child_words
#lqs_detail
#check RecordWordUndo.addressed
#lqs_detail
#check RecordWordPermBank.Inputs.spec
#lqs_detail
#check RecordWordRowJoined.Layout.joined
#lqs_detail
#check RecordColumn.Arrays.Route.live_floors
#lqs_detail
#check RecordColumnRead.physical
#lqs_detail
#check RecordTerminalIndex.index_circuit
#lqs_detail
#check RecordTerminalColumn.read
#lqs_detail
#check RecordTerminalStack.complete
#lqs_detail
#check RecordDispatchKinds.output
#lqs_detail
#check RecordDispatchStage.Body.assembled
#lqs_detail
#check RecordDispatchStage.published
#lqs_detail
#check RecordDispatchStage.joint_file_iff
#lqs_detail
#check RecordDispatchEmit.after_spec
#lqs_detail
#check RecordDispatchProgram.generated
#lqs_detail
#check RecordCostLedger.linking
#lqs_detail
#check RecordCostPoly.polynomial
