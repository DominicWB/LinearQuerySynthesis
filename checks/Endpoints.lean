import LinearQuerySynthesis
import LinearQuerySynthesis.CheckAudit

/-!
# Hypothesis and axiom report for the named endpoints

With `lqs.verboseChecks` enabled, each endpoint report prints

* the hypotheses among the leading binders of its statement (the binders before the first
  `∃`, `∧` or other connective; hypotheses stated further inside, such as the input promise
  `∀ U U_in, (entries of U_in within 2^{-800(n+p+1)}) → …`, are part of the statement shown by
  `#check`),
* the listed assumption names that occur directly in the type of the declaration (`RzSynth`, `RzGen`,
  and the hypotheses for preparing labelled columns),
* the axioms used by its proof (as `#print axioms`).

A hypothesis supplied as an argument is distinct from an axiom used by the proof. The
assumption-name list is explicit; this report does not infer hypotheses hidden inside definitions.
-/

open Lean Elab Command Meta

/-- `#endpoint_report [a₁, …] [e₁, …]`: report on the endpoints `eᵢ`, with the external
assumptions `aⱼ`. -/
elab "#endpoint_report " "[" as:ident,* "]" "[" es:ident,* "]" : command => do
  let assm ← as.getElems.mapM fun a => liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  for e in es.getElems do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo e
    let ci ← getConstInfo n
    let used := ci.type.getUsedConstantsAsSet
    let ext := assm.filter used.contains
    let axs ← collectAxioms n
    let hyps ← liftTermElabM do
      forallTelescope ci.type fun xs _ => do
        let mut acc : Array MessageData := #[]
        for x in xs do
          let t ← inferType x
          if ← isProp t then
            acc := acc.push m!"\n    {← ppExpr t}"
        return acc
    let hm : MessageData :=
      if hyps.isEmpty then m!" none" else MessageData.joinSep hyps.toList m!""
    let em : MessageData := if ext.isEmpty then m!"none" else m!"{ext.toList}"
    logInfo m!"{n}\n  leading hypotheses:{hm}\n  external assumptions in the statement: {em}\n  axioms: {axs.toList}"

open LinearQuerySynthesis LinearQuerySynthesis.Elem LinearQuerySynthesis.Sec6
  LinearQuerySynthesis.Sec6.FlagRotProof

#lqs_detail
#endpoint_report
  [RzSynth, RzGen, MulAddCircuits, FlagRotCircuits, PhaseCircuits, RademacherJL,
    FlagRotProof.RzSynthesis, FlagRotProof.FlagAngleArith]
  [ -- Synthesis in the logical register model (fixed unitary matrices between queries)
    oracle_synthesis, oracle_synthesis_clean, oracle_synthesis_bit, oracle_synthesis_bit_clean,
    oracle_synthesis_circuit, oracle_synthesis_circuit_disc,
    -- the counted deterministic Boolean-oracle compiler
    Prm.oracleBitC_val, Prm.oracleBitC_cost_split, Prm.oracleBitC_cost_le,
    Prm.oracle_bit_circuit_all, Prm.bitCirc_spec, Gen.compileC_val, Gen.compileC_spec,
    -- elementary synthesis in H, T, T†, CNOT with the compiled Boolean oracle
    -- (`thm11_elementary_bit_block` takes the rotation words as a hypothesis, `WordsOK`; it is
    -- discharged from `RzSynth` in `thm11_elementary_bit_rz`)
    Elem.thm11_elementary_rz, Elem.thm11_elementary_bit_rz, Elem.thm11_elementary_bit_block,
    Elem.thm11_elementary_clean1, Elem.thm11_elementary_amp,
    -- the public modulus and oracle compiler for supplied encoding coefficients
    Prm.KM_spec, Gen.qOracleC_spec, Elem.thm11_elementary_amp_gen, Elem.RzGen.rzSynth,
    -- row selection, phase encoding and two-query state preparation
    lemma_2_1, lemma_3_1, Dense.corollary_4_2, Dense.generator, Elem.cor42_elementary,
    -- labelled columns of a fixed family
    Sec6.labelled_columns, Sec6.interval_columns, Sec6.labelled_columns_one_event,
    Sec6.FlagRotProof.flagRotCircuits_of_primitives]

-- Refined route (Theorem A.1): components verified so far. Lemma B.1 (one-pass row selection,
-- correctness part) and the reduction step and evaluator with a row-selector argument. These are
-- not the endpoints of Theorem A.1.
#lqs_detail
#endpoint_report
  []
  [Exec.OnePass.opScan_spec, Exec.OnePass.opScan_words, Exec.onePassRows_spec, Exec.onePassPerm_spec,
    Exec.reduceStep_spec_sel, Exec.qTreeSel_good, Exec.qTreeSel_greedy]

-- Refined route (Theorem A.1): the binary phase grid and its decoder (Appendix H.1), over the
-- computable field F_{2^m}, m = max(1, n), with labels the binary expansions of 1, ..., s. The
-- decoder is total; its specification covers every address of the grid.
#lqs_detail
#check @Refined.gridFreq
#lqs_detail
#check @Refined.gridDecode
#lqs_detail
#check @Refined.erasureAt
#lqs_detail
#endpoint_report
  []
  [Refined.gridDecode_eq_some_iff, Refined.gridDecode_eq_none_iff, Refined.gridDecode_neg_eq_some_iff,
    Refined.gridDecode_freq, Refined.gridFreq_injective, Refined.gridFreq_ne_of_card_ne,
    Refined.sum_chiB_mul_star, Refined.sum_eu_lt, Refined.sum_eu_sq_lt, Refined.estar_le,
    Refined.erasureAt_eq_some_iff, Refined.length_erasureLabels, Refined.nodup_erasureLabels]

-- Refined route (Theorem A.1): the gadgets of the shorter-register circuit (Appendix H.2), as
-- operators on the gadget's registers.
#lqs_detail
#endpoint_report
  []
  [Refined.Gadget.coefRot_clean_error, Refined.Gadget.prep_telescope,
    Refined.Gadget.ctrl_clean_error, Refined.Gradient.qftG_mul_refPort,
    Refined.Coeffs.flag_clean_error, Refined.Coeffs.phase_clean_error]

-- Refined route (Theorem A.1): the same two gadgets as lists of H, T, T† and CNOT gates on wires
-- (Appendix H.2). `CoefG.roundW_impl`: one amplification round of the coefficient-selected rotation,
-- with the coefficients read from record wires, implements the rotation of every record to
-- `8·2^{-r}` on the clean workspace (`2666r + 4396` gates, `10r + 13` workspace wires);
-- `GradG.qftWS_mul_refJ`: the Fourier transform by controlled modular additions into the reference
-- is exact on the ideal phase-gradient reference (`O(k²)` gates on `k` wires, `9E + 1` workspace
-- wires). These endpoints concern the gadgets; for their use in the assembled circuit and its
-- resource bounds, see the final sharp-channel endpoint group below.
#lqs_detail
#endpoint_report
  []
  [Refined.CoefG.cmpG_spec, Refined.CoefG.roundW_mul, Refined.CoefG.roundW_impl,
    Refined.CoefG.roundW_adj_impl, Refined.CoefG.length_roundW_le, Refined.GradG.addRC_perm,
    Refined.GradG.qftW_mul_refJ, Refined.GradG.qftWS_mul_refJ, Refined.GradG.length_qftW_le,
    Refined.GradG.length_qftWS_le]

-- Refined route (Theorem A.1): the phase-gradient reference prepared in the same gates (Appendix H.2),
-- one Hadamard and one coefficient rotation by `c_j I - i s_j Z` per reference qubit, with the
-- coefficients given as `r`-bit integers satisfying the hypothesis `RefP.CoefOK` (`RefP.abR_ok`: the
-- exact rounded values `RefP.abR` satisfy it; their exact computation is not formalised in `RefPrep`, whereas computed admissible coefficients `GenA2.abE` are proved in `Consistency/GenA2U2{Acc,Cost}.lean`). `RefP.refConj_impl`: a
-- circuit acting as `C'` on the ideal reference, conjugated by the preparation, implements `C'` on the
-- data with every other wire clean to `2·E·8·2^{-r}` (the preparation error paid twice);
-- `RefP.refQft_impl`, `RefP.refQftS_impl`: the Fourier transforms in elementary gates on clean
-- references, with `2E(2742r + 4587)` gates besides the transform and `|X| + 9E + 12r + 18` wires.
#lqs_detail
#endpoint_report
  []
  [Refined.RefP.rotQ_impl, Refined.RefP.stepJ_impl, Refined.RefP.prod_uJ, Refined.RefP.prepW_impl,
    Refined.RefP.prep_err, Refined.RefP.refConj_impl, Refined.RefP.refQft_impl,
    Refined.RefP.refQftS_impl, Refined.RefP.abR_ok, Refined.RefP.length_refConj_le,
    Refined.RefP.card_Wf]

-- Refined route (Theorem A.1): the product Fourier transform of the binary grid in the same gates
-- (Appendix H.2). `GridQ.Kick.append`, `GridQ.Kick.adj`, `GridQ.kick_data`: actions on the ideal
-- reference compose, reverse, and pass circuits on the data wires, so `GridQ.refConj_kick_impl` pays
-- the preparation error twice for any number of transforms. `GridQ.fourM_bgrid`: on the binary
-- encoding of the grid the transforms of the registers are `Bin.fourierMat`, the grid transform of the
-- refined encoders; `GridQ.refGridQft_impl`: with the prepared reference, error `2·e_*·8·2^{-r}` on
-- clean wires; `GridQ.length_refGridQft_le`: `2e_*(2742r + 4587) + 675(e_*² + 6mL) + 618(e_* + 2mL)`
-- gates, from `∑_u e_u² < 6L`; `GridQ.card_gridWf`: `10e_* + 2mL + 12r + 18` wires.
#lqs_detail
#endpoint_report
  []
  [Refined.GridQ.Kick.append, Refined.GridQ.Kick.adj, Refined.GridQ.kick_data,
    Refined.GridQ.refConj_kick_impl, Refined.GridQ.kick_qftP, Refined.GridQ.fourM_bgrid,
    Refined.GridQ.refGridQft_impl, Refined.GridQ.length_refGridQft_le, Refined.GridQ.card_gridWf]

-- Refined route (Theorem A.1): the coefficient rotation with its record written into clean record
-- wires by a lookup and erased by the same lookup (Appendix H.2). `CoefL.lookRound_impl`: if every
-- word of the lookup on the clean codes is the record word of valid coefficients, the unit implements
-- `⊕_ρ D_ρ` on every superposition of records to `8·2^{-r}`; `CoefL.lookRound_adj_impl`: the reversed
-- round gives `⊕_ρ D_ρ†`. The hypothesis on the words is stated explicitly for every record.
#lqs_detail
#endpoint_report
  []
  [Refined.CoefL.look_clean, Refined.CoefL.lookRound_impl, Refined.CoefL.lookRound_adj_impl,
    Refined.CoefL.lookE_looks, Refined.CoefL.lookE_roundW_gates]

-- Refined route (Theorem A.1): operations conditioned on a bit (Appendix H.2). `CtrlG.calH_Z`:
-- `𝓗 σ_z 𝓗† = H` for `𝓗 = (SH)T(SH)†`; `CtrlG.ctrlC_mul`: every circuit of `H`, `T`, `T†` and CNOT
-- gates, controlled gate by gate with one clean ancilla, is exactly `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ c`;
-- `CtrlG.length_ctrlC_le`: at most `39` gates per gate; `CtrlG.Impl.ctrlC`: implementations carry
-- over with the same error; `CtrlG.ctrlRound_impl`: the conditioned coefficient rotation.
#lqs_detail
#endpoint_report
  []
  [Refined.CtrlG.calH_Z, Refined.CtrlG.ctrlG_mul, Refined.CtrlG.ctrlC_mul,
    Refined.CtrlG.length_ctrlC_le, Refined.CtrlG.Impl.ctrlC, Refined.CtrlG.ctrlRound_impl,
    Refined.CtrlG.length_ctrlRound_le]

-- Refined route (Theorem A.1): one amplified stage with coefficient records (Appendix H.2).
-- `PrepX.prepCircX_approx`, `PrepX.stdPrepS_cleanR`: Lemma D.1 with a flag register (flag and
-- rotation workspace); the interval unitaries and phase gates need only be within `ε_U`, `ε_Φ` of their
-- targets on the clean input at the record words of nonempty labels, and the workspace is not reset
-- exactly. `CoefR.flagCN_err`, `CoefR.flagSN_err`, `CoefR.phCN_err`, `CoefR.phSN_err`: the integer
-- coefficients of the new record words are within `2^{-r}`; `CoefR.cRecC_val`, `CoefR.cRec_recCode`:
-- the counted generator of the new fields. `IvC.oaaRound_clean`: an amplification round uses its
-- preparation forward, reversed and forward, the reversed use bounded by unitarity, so it is within
-- `3δ` on the clean workspace; `IvC.ivW_col`, `IvC.phW_col`, `IvC.famX`: the interval unitary and the
-- phase from the coefficient gadget, `ε_U = 24·2^{-r}`, `ε_Φ = 8·2^{-r}`. `Bin.stageCX_boundR`,
-- `Bin.stageCX_boundR_adj`, `CoefS.stageCoef_bound`, `CoefS.stageCoef_bound_adj`: with an abstract child
-- within `α'`, the stage and the reversed stage are within `α' + 16(4^{-L} + η + 256·2^{-r})` of `π V` and
-- `(π V)†` on the data port; `CoefS.stageCoef_queries`: `26` queries plus the child's in either
-- direction; `CoefS.card_encRegX_le`: the local registers fit in `6K₁ + 4K_W + 1 + e_* + m∑e_u + 2(r+2)`
-- qubits. `CoefO.PrmC.oracleBitC`: the Boolean oracle with coefficient records; `CoefO.PrmC.oracleC_site`,
-- `CoefO.PrmC.oracleC_flagSite`, `CoefO.wordF₁_famCE`, `CoefO.wordF₂_famCE`: its bit at the interval-flag
-- site is the parity of the mask with the coefficient record word of the owning (nonempty) label, and
-- at the second lookup the word of any decoded label (identity flag fields for an empty one);
-- `CoefS.stageCoef_words`: the stage reads exactly these words. The direct-wire elementary assembly and its gate count
-- are covered by later reports in this file.
#lqs_detail
#endpoint_report
  []
  [Refined.PrepX.prepCircX_approx, Refined.PrepX.stdPrepS_cleanR, Refined.CoefR.flagCN_err,
    Refined.CoefR.flagSN_err, Refined.CoefR.phCN_err, Refined.CoefR.phSN_err,
    Refined.CoefR.cRecC_val, Refined.CoefR.cRec_recCode, Refined.IvC.oaaRound_clean,
    Refined.IvC.ivW_col, Refined.IvC.phW_col, Refined.Bin.stageCX_boundR,
    Refined.Bin.stageCX_boundR_adj, Refined.Bin.CoefS.stageCoef_bound,
    Refined.Bin.CoefS.stageCoef_bound_adj, Refined.Bin.CoefS.stageCoef_queries,
    Refined.Bin.CoefS.stageCoef_words, Refined.Bin.CoefS.card_encRegX_le,
    Refined.Bin.CoefO.wordF₁_famCE, Refined.Bin.CoefO.wordF₂_famCE,
    Refined.Bin.CoefO.PrmC.oracleBitC_apply, Refined.Bin.CoefO.PrmC.oracleC_site,
    Refined.Bin.CoefO.PrmC.oracleC_flagSite]

-- Refined route (Theorem A.1): the stage with local reflections (Appendix H.2). `Bin.stageCL` reflects on
-- the encoder registers of the stage only (`liftR reflInL`, `liftR reflOutL`), never on the child's
-- register. The unamplified encoders act as the identity on the child register, so on the clean-child
-- slice the full and local reflections give the same amplified encoder (`Bin.oaa_withZero`,
-- `Bin.evalW_ampC_liftR`); `Bin.stageCL_block`, `Bin.stageCL_block_adj`: the compressed block of the stage
-- (and of the reversed stage) on its data port is that of `stageCX`; `Bin.stageCL_boundR`,
-- `Bin.stageCL_boundR_adj`, `Bin.stageCoefL_bound`, `Bin.stageCoefL_bound_adj`: the bounds therefore
-- hold for the local stage; `Bin.stageCoefL_queries`: `26` queries plus the child's in either direction.
-- `Bin.gate₆_mul_gate₅`: the output encoder's Fourier transform followed by `z ↦ -z` is the inverse
-- transform. Later reports in this file cover the direct-wire elementary assembly and its gate count.
#lqs_detail
#endpoint_report
  []
  [Refined.Bin.stageCL_block, Refined.Bin.stageCL_block_adj, Refined.Bin.stageCL_boundR,
    Refined.Bin.stageCL_boundR_adj, Refined.Bin.stageCoefL_bound, Refined.Bin.stageCoefL_bound_adj,
    Refined.Bin.stageCoefL_queries, Refined.Bin.isUnitary_stageCL, Refined.Bin.gate₆_mul_gate₅]

-- Refined route (Theorem A.1): counting and precision lemmas used in the bit cost of the cubic
-- compiler (Appendix H.3). The Boolean circuit of the refined evaluator and its gate count are the
-- reports `Refined.refined_oracle_circuit` and `Refined.GateX.oracleCircR_gates_le` below.
#lqs_detail
#endpoint_report
  []
  [Refined.Numerics.sum_decRank_cube_le, Refined.Numerics.sum_decRank_lt,
    Refined.Numerics.table_error, Refined.Numerics.table_error_le, Refined.Numerics.halfAngle_error,
    Refined.Numerics.normalEq_bounds]

-- Refined route (Theorem A.1): Lemma C.1 (field maps and the sandwich bound, Eq. (C.16)) and the
-- selected blocks of the input and output encoders (Appendix D.1) on the binary grid, for an
-- abstract field of characteristic two with labels and binary coordinates (`Refined.Bin.Code`).
#lqs_detail
#endpoint_report
  []
  [Refined.lemma_3_1_binary, Refined.Bin.inEncoderBlock_eq, Refined.Bin.outEncoderBlock_eq,
    Refined.Bin.prep_norm_sq_le_four_ninths, Refined.Bin.rowAmp_norm_sq,
    Refined.Bin.inEncoderBlock_eq_gf, Refined.Bin.outEncoderBlock_eq_gf]

-- Refined route (Theorem A.1): one binary recursion level. The stage circuit `stageCF` on the
-- binary grid reads the column and erasure records, calls the child coherently (its words read
-- at the stage's phase register, a history wire of the address) and undoes the row permutation:
-- `26` queries besides the child's; its own lookups ignore the child's register, whatever it
-- holds. `stageCF_boundR` and `one_level` take the accuracy of the supplied records as
-- hypotheses (`haIn`, `haOut`, `haR`); `stageCF_bound` discharges them for the records of
-- Corollary D.2 of a computed matrix `V_w` with `‖V_w - V‖ ≤ e`.
#lqs_detail
#endpoint_report
  []
  [Refined.Bin.stage_bound, Refined.Bin.stage_bound_child, Refined.Bin.physical_in_encoder,
    Refined.Bin.physical_out_encoder, Refined.Bin.encoder_registers,
    Refined.Bin.encoder_registers_out, Refined.Bin.stage_registers,
    Refined.Bin.discRecs_colVec_good, Refined.Bin.discRecs_rowState_good,
    Refined.Bin.queries_stageCF, Refined.Bin.stageWordRF_suffix, Refined.Bin.stageCF_boundR,
    Refined.Bin.stageCF_bound, Refined.Bin.one_level]

-- Refined route (Theorem A.1): end-to-end logical synthesis. The mathematical evaluator
-- specification `Refined.Bin.PrmB.qEval` (one-pass row selection of Lemma B.1 and binary-phase
-- column records; execution and cost belong to the generated Boolean circuits) meets the column
-- and terminal tolerances along every addressed history (`PrmB.qEval_goodTop`), while the separate
-- binary erasure-record family `RR` is supplied and discharged by `PrmB.RR_good` (`Refined/BinMain.lean`, applied in `refined_synthesis_dyadic`).
-- The refined Boolean oracle `PrmB.oracleBit` (paired with `AddrM.oracleCircR` in `Refined/AddrMainR.lean:158`) gives the discarded-output
-- theorem and, with the same oracle, the clean and joint-output theorem. The parameters are those
-- of the equal-register construction (`Prm`) with the binary phase grid; `PrmB.oracleBit` is a noncomputable
-- definition because its record words are read through the preparation family `Prm.famF`.
#lqs_detail
#check @Refined.Bin.PrmB.oracleBit
#lqs_detail
#endpoint_report
  []
  [Refined.Bin.levelSpecG_chain, Refined.Bin.qTreeB_good, Refined.Bin.PrmB.qEval_goodTop,
    Refined.Bin.refined_synthesis_good, Refined.Bin.refined_synthesis_dyadic,
    Refined.Bin.PrmB.oracleBit_apply, Refined.Bin.refined_synthesis_bit,
    Refined.Bin.refined_synthesis_bit_clean, Refined.Bin.refined_synthesis_bit_round,
    Refined.Bin.refined_synthesis_bit_clean_round]

-- Refined route (Theorem A.1), Appendix H.3: the rounded Cholesky factorisation of the feedback
-- normal equations and the solve for all right-hand sides together, for any roundings `rq` (of
-- quotients) and `rs` (of square roots) within `h`. Positive pivots and the factor residual
-- (`chol_spec`), the residuals of the two substitutions (`solve_spec`) and the forward error of
-- each column, a fixed polynomial in `d` times `h` (`solve_forward`); `chol_normalEq(_solve)`
-- specialise to `G = (I - M)†(I - M)` with `‖M‖ ≤ 5/8`. The evaluator of the refined construction
-- solves its feedback systems this way (see the next-but-one block).
#lqs_detail
#endpoint_report
  []
  [Refined.Chol.chol_spec, Refined.Chol.solve_spec, Refined.Chol.solve_forward,
    Refined.Chol.chol_normalEq, Refined.Chol.chol_normalEq_solve]

-- Refined route (Theorem A.1), Appendix H.3: the Boolean circuit of the fixed-point Cholesky solve.
-- `udiv_spec` and `usqrt_spec` are restoring division and square root with `O(W²)` gates;
-- `xletCirc_spec` compiles let-programs with these two operations (at most `32W²` gates per
-- instruction). `chol_circuit` and `chol_circuit_out`: under the word-range hypotheses `Ranges`
-- (explicit bounds on the integer values of the computation), positive pivots and nonnegative
-- pivot arguments, the circuit holds the integer parts (scale `2^f`) of the factor and of both
-- substitutions of `fac (rqF f) (rsF f) G`, with at most `2 + 32W²(4d + 5)(d(2 + 10d) + 20dk)`
-- gates. `rqF_err` and `rsF_err` give the rounding errors `2·2^{-f}` needed by `chol_spec`.
-- `ranges_of_cond` derives `Ranges`, positive pivots and nonnegative pivot arguments from the
-- conditioning hypotheses `Cond` (those of `chol_spec`, with right-hand sides bounded by `β`) when
-- `W ≥ 3` and `4^f Kb < 2^{W-1}`; `chol_bits` is the resulting standalone theorem.
#lqs_detail
#endpoint_report
  []
  [Refined.XC.udiv_spec, Refined.XC.usqrt_spec, Refined.XC.xletCirc_spec,
    Refined.CholC.rqF_err, Refined.CholC.rsF_err, Refined.CholC.chol_circuit,
    Refined.CholC.chol_circuit_out, Refined.Chol.solve_bound, Refined.CholC.ranges_of_cond,
    Refined.CholC.chol_bits]

-- Refined route (Theorem A.1), Appendix H.3: the feedback solve of the evaluator. `feedbackC` rounds
-- `M = D'Z̃` and `C'` down to the mesh `2^{-f}`, forms the normal equations exactly at scale `4^{-f}`
-- (`ofNum_g`, `ofNum_b`) and solves them with `rqF`, `rsF` (`cm_solveC`: the solution is read from
-- the integer parts that `chol_bits` computes). `feedbackC_err`: for `‖Z‖ ≤ 1`, outer blocks of norm
-- at most `17/16`, `‖D'‖ ≤ 9/16`, `‖Z̃ - Z‖ ≤ 1/16` and `(k+s)2^{-f} ≤ 2^{-16}`, the update is within
-- `20‖Z̃ - Z‖ + 2000(k+s)²2^{-f} + 2k·2^{-b}` of `F_{W'}(Z)`. `reduceStepB_of_blkD` is the step of
-- the refined evaluator with this solve and `f = cholBits k s t` (`stepC_params`).
#lqs_detail
#endpoint_report
  []
  [Refined.CholE.feedbackC_err, Refined.CholE.stepC_params, Refined.CholE.cm_solveC,
    Refined.Bin.reduceStepB_of_blkD]

-- Refined route (Theorem A.1), Appendix H.3: the Boolean circuit of one feedback update. The
-- let-program `childProg` reads the numerators of the stored matrix `V` (scale `2^e`) and of the
-- phases `Z̃` (scale `2^q`), forms `M̂ = rnd_f(D'Z̃)`, `Ĉ = rnd_f(C')` and the normal equations,
-- runs the Cholesky program on them and computes `rnd_b(A' + B'Z̃X)`. `feedbackC_num`: these are
-- the numerators of the evaluator's child matrix `CholE.feedbackC b f V Z̃`. `child_circuit_gates`:
-- under the hypotheses of `feedbackC_err` with `s ≥ 1` (`Norms`) and for a word length `w` with
-- `(k+s+1)⁴ 2^{e+q+2f+b+16} < 2^{w-1}`, the circuit is well formed, has at most
-- `2 + 12800 w² (k+s+1)³` gates and its output words hold those numerators.
#lqs_detail
#endpoint_report
  []
  [Refined.ChildC.child_circuit_gates, Refined.ChildC.feedbackC_num, Refined.ChildC.child_cond]

-- Refined route (Theorem A.1), Appendix H.3: the Boolean circuit of the phases of one stage. On the
-- words `z_0 = z.1`, `z_{1+um+h} = z_{u,h}` of a point of the binary grid, the program computes for
-- every label `j` the exponent `(pairB (freqB j) z).val` (`cV_grid`), its bits, and the rounded
-- powering of the half-angle root from the top bit; `phB_circuit`: for `b ≥ 9`, the step condition
-- `4^{e_*}·30·2^{-b} ≤ 1/8` and a word length with `(1 + Lm + 1)·2^{2e_*+3b+8} < 2^{W-1}`, the
-- output words hold the numerators of the diagonal of the evaluator's `phaseQB b Kc z`.
#lqs_detail
#endpoint_report
  []
  [Refined.PhaseC.phB_circuit, Refined.PhaseC.ph_circuit]

-- Refined route (Theorem A.1), Appendix H.3: one stage of the evaluator as one Boolean circuit. The
-- program `stProg` runs the phase program on the words of a grid point, lays out the diagonal phase
-- matrix next to the numerators of the permuted stored matrix, and runs the feedback program on
-- them. `childQB_circuit`: for the supplied matrix `V'` (entries at scale `2^e`), a row permutation
-- `π` and a point `z` of the binary grid, under the hypotheses of `reduceStepB_of_blkD` with
-- `s ≥ 1` and a word length `w` meeting `Bd < 2^{w-1}` and `Tph < 2^{w-1}` at the evaluator's bit
-- parameters, the circuit is well formed, has at most
-- `2 + 32w²(38 s (1 + Lm + e_* + 1) + 404 (k+s+1)³)` gates, and on the numerators of `P_π⁻¹ V'` and
-- the words of `z` its output words hold the numerators of the evaluator's `childQB V' π Kc t z`.
#lqs_detail
#endpoint_report
  []
  [Refined.StageC.childQB_circuit, Refined.StageC.stage_circuit_gates]

-- Refined route (Theorem A.1), Lemma B.1 and Appendix H.3: the one-pass selection and the row
-- permutation as one Boolean circuit. The program `selProg` computes the selection copy, runs the
-- scan of `Exec.OnePass.opScan` in integer numerators (the Sherman–Morrison update rounded Hermitian with
-- floor quotients by the positive denominator, `opStep_num`), counts the accepted rows, selects the
-- first `s`, computes the position of every row under `permOfList`, and forms the permuted matrix
-- with sign-tested indicators. `sel_circuit`: under the size hypotheses `SelBounds`, the offset
-- condition and a word length with `(2d + 6) Mv² < 2^{W-1}`, the circuit is well formed and its
-- output words hold `Σ_u [pos(u) = p] V'_{u,y}`.
#lqs_detail
#endpoint_report
  []
  [Refined.SelC.sel_circuit, Refined.SelC.opStep_num]

-- `sel_perm_out`: at the bits of Lemma B.1 and under its hypotheses (`s ≥ 1`, `64 s ≤ d`, a
-- contraction within `ε ≤ 1/16` of the supplied matrix with entries at scale `2^e`), the size
-- hypotheses hold (`selBounds`, `offset_ok`) and the output words are the numerators of
-- `permRowsQ (onePassPerm V') V'`: the positions of the scan are those of `permOfList` of the first
-- `s` accepted rows (`perm_sum`, `ix_perm`).
#lqs_detail
#endpoint_report
  []
  [Refined.SelC.sel_perm_out]

-- Refined route (Theorem A.1), Appendix H.3: one level of the evaluator as one Boolean circuit. The
-- program `lvProg` runs the selection program on the numerators of the supplied matrix, lays out
-- the permuted matrix and the grid words in an adapter block, and runs the stage program.
-- `level_circuit`: for the supplied matrix `V'` of a stage (entries at scale `2^e`) within
-- `ε ≤ 1/16` of a unitary, `d ≥ 256`, `s = ⌊d/128⌋`, a grid point `z` and a word length meeting the
-- selection and stage conditions, the circuit holds the numerators of the evaluator's child matrix
-- `childQB V' (onePassPerm V') Kc t z` on the words of `z` and the numerators of `V'`.
#lqs_detail
#endpoint_report
  []
  [Refined.LevelC.level_circuit]

-- Refined route, Appendix H.3: the levels along an addressed history as one Boolean circuit.
-- `chain_circuit`: the program `chP` runs the programs of the levels `i+1, …, 1` one after the
-- other, each reading the words of its grid point and the child words of the level above through
-- an adapter of copies. On a schedule with `d ≥ 256`, `s = ⌊d/128⌋` at every level, children at
-- their `stepBits` scales, a word length meeting the conditions of every level (`LvW`) and a
-- supplied matrix within `2^{-Dτ} 17^{-(i+1)} ≤ 1/16` of a unitary, the circuit holds the values
-- of the chain, and these hold the words of the matrix of every level along the history
-- (`ChOut`), the matrices of `qTreeB` with the one-pass selector (`qTreeB_child`).
-- `chain_gates`: at most `2 + 32 W² ∑_l (604 (d_{l+1}+1)³ + 38 s_{l+1}(2 + L m + e_*))` gates.
#lqs_detail
#endpoint_report
  []
  [Refined.ChainC.chain_circuit, Refined.ChainC.chain_gates]

-- Refined route (Theorem A.1), Appendix H.3: the history of the refined evaluator as one Boolean
-- circuit at an explicit word length. `lvW_all`: the word length `Wh n p = O(n + p)` meets the
-- conditions of every level of the construction (`tb_le`, `bd_le`, `tph_le`). `history_circuit`:
-- for `n ≥ 8` (at least one stage), every unitary `U`, every admissible input `U_in` and every
-- history `zs` of grid points, the circuit of the `J` levels holds the words of the matrix of every
-- level of `qEval` along `zs`, with at most `2 + 32 Wh² ∑_l (604 (d_{l+1}+1)³ + 38 s_{l+1}(…))` gates.
-- `history_gates`: the schedule shrinks by `255/256` per level (`shrink`), so the cubes of the
-- dimensions sum to at most `86 N³` (`sum_cube_le`) and the circuit has at most
-- `2 + 32 Wh² (415552 N³ + 38 N (2 + L m + e_*))` gates: `O(N³ n²)` at fixed accuracy, while at
-- fixed `n` the second term grows like `p³`. `history_gates_table`: with `Wh ≤ 11182 (n + p + 1)`
-- (`Wh_le`) the bound is at most `C N² (N + p + 1) (n + p + 1)²`, the form of the evaluator size `S` of Eq. (A.8) at
-- arbitrary accuracy.
#lqs_detail
#endpoint_report
  [Refined.Bin.PrmB.lvW_all, Refined.Bin.PrmB.Wh_le]
  [Refined.Bin.PrmB.history_circuit, Refined.Bin.PrmB.history_gates,
    Refined.Bin.PrmB.history_gates_table]

-- Refined route: the address number has `O(n² log(n/ε))` bits, more than the word length
-- `O(n + p)`; its mixed-radix fields are decoded by schoolbook division one bit at a time.
-- `mix_circuit`: on the bits of `N < 2^A`, the circuit of the divisions by `R_0, …, R_{F-1}`
-- (`1 ≤ R_f`, `2R_f < 2^{W-1}`) holds every digit `⌊N/(R_0 ⋯ R_{f-1})⌋ mod R_f`, with at most
-- `2 + 32 W² · 15 A F` gates.
#lqs_detail
#endpoint_report
  []
  [Refined.DivC.mix_circuit]

-- Refined route: the Boolean circuit of the refined oracle bit on raw addresses (first part).
-- The address fields are decoded in Lean's own enumeration order (`Dig.digits_enc`,
-- `Dig.digits_term`: the digits of the register number in the radices of the encoder registers of
-- all levels, `enumPiEquiv` big-endian); `AddrS.WB_desc`: the word of a site of level `l` is the
-- word of the level-`l` tree of the matrix reached along the grid points of the address;
-- `AddrS.oracle_site`, `AddrS.oracle_idle`: the oracle bit at a lookup site and away from them.
-- `AddrP.oracleCirc n p Uin`: one Boolean circuit on the `PrmB.width n p` address bits with the
-- input matrix hard-wired (the decoder, the validity test, the chain of levels on the history of
-- the address, the permutation blocks and the selection, compiled at the word length `Wh` and
-- relocated to read the address bits). `oracleCirc_bit`: for every admissible input and every
-- address whose tag is not a lookup site, is a site `(0, c)` with `c ≥ 2`, or is a permutation site
-- `(l, 6)` or `(l, 7)` of a level `1 ≤ l ≤ J`, the output is `PrmB.oracleBit n p Uin a`. The
-- column, row and terminal sites are not covered by this circuit; `AddrM.oracleCircR_bit` (below)
-- covers every address.
#lqs_detail
#endpoint_report
  [Refined.Dig.digits_enc, Refined.Dig.digits_term, Refined.AddrS.WB_desc,
    Refined.AddrS.oracle_site, Refined.AddrS.oracle_idle, Refined.AddrS.hist_inv,
    Refined.AddrS.posT_perm, Refined.AddrP.radOK, SLC.run_relocate]
  [Refined.AddrP.prog_circuit, Refined.AddrP.oracleCirc_eval, Refined.AddrP.oracleCirc_bit,
    Refined.AddrP.oracleCirc_gates]

-- Refined route: the raw-address circuit with the terminal stage. `SLC.run_compose`: a compiled
-- word circuit appended to a running circuit, reading its input bits from given wires, computes its
-- own wire values; `SLC.bit_ext`: sign extension and truncation of two's-complement words.
-- `AddrT.progT`: a word program (word length `AddrT.WT`) reading the mask, the validity bit, the tag
-- digits, three digits of the terminal register and the words of the level-`0` matrix from the
-- first stage, rebuilding the register number of the terminal block `TmC` (with the little-endian
-- value of the label word, `AddrT.word_bit`), running it, and outputting validity times its
-- tag-selected parity. `AddrM.oracleCircT n p Uin`: the first stage, the terminal stage and an
-- `XOR`. `oracleCircT_bit`: for every admissible input and every address that is not a lookup site,
-- is any site `(0, c)` of level `0` (including the terminal records `(0, 0)`, `(0, 1)`), or is a
-- permutation site, the output is `PrmB.oracleBit n p Uin a`; `oracleCircT_bit_J0`: when `J = 0`
-- this covers every address. The column and erasure-record sites of the levels `l ≥ 1` are not
-- covered by this circuit; `AddrM.oracleCircR_bit` (below) covers every address.
#lqs_detail
#endpoint_report
  [SLC.run_compose, SLC.bit_ext, Refined.XC.xletCirc_below, Refined.AddrT.word_bit,
    Refined.AddrT.tInT, Refined.AddrT.term_bit, Refined.AddrT.term_zero, Refined.AddrM.compose_C1]
  [Refined.AddrT.stage_circuit, Refined.AddrM.oracleCircT_eval, Refined.AddrM.oracleCircT_bit,
    Refined.AddrM.oracleCircT_bit_J0, Refined.AddrM.oracleCircT_gates]

-- Refined route: the raw-address circuit with the column stage. `AddrC.progC`: a word program
-- (word length `AddrC.WC`) reading from the first stage the mask, the validity bit, the tag digits
-- and, for every level `i + 1 ≤ J`, the label, offset and label word of the encoder register, the
-- numerators of the permuted matrix `P_π⁻¹ V` of the level (the input words of its stage block) and
-- the bits of the phase exponents `c_j` of the grid point (computed by its phase block). For every
-- level it rebuilds the register number of the column-word block `ClC.CPar.Col`, runs it with the
-- phase matrix `phaseQB b_Z K z` (`col_setup`: inputs, specification, mass bound, ranges), and
-- selects its parity by the tag; the output is validity times the sum of the selections.
-- `col_bit`: at every column site `(l, c)`, `c ∈ {0, 1, 4, 5}`, the output is the refined oracle
-- bit; `col_zero`: elsewhere it is `0`. `AddrM.oracleCircC n p Uin`: the first stage, the terminal
-- stage, the column stage and two `XOR`s. `oracleCircC_bit`: for every admissible input and every
-- address that is not an erasure site `(l, 2)`, `(l, 3)` of a level `1 ≤ l ≤ J`, the output is
-- `PrmB.oracleBit n p Uin a`. The erasure sites are not covered by this circuit;
-- `AddrM.oracleCircR_bit` (below) covers every address.
#lqs_detail
#endpoint_report
  [ClC.CPar.CIn2.col_par1Z, ClC.CPar.CIn2.col_par2Z, Refined.ColB.colMassQB_sum_le,
    Refined.ColB.colRecsQB_eq, Refined.AddrS.WB_col, Refined.AddrC.G_stage, Refined.AddrC.col_setup,
    Refined.AddrC.col_par, Refined.AddrC.col_zero, Refined.AddrM.compose_C1']
  [Refined.AddrC.col_bit, Refined.AddrC.stage_circuitC, Refined.AddrM.oracleCircC_eval,
    Refined.AddrM.oracleCircC_bit, Refined.AddrM.oracleCircC_gates]

-- Refined route: the erasure stage and the raw-address circuit at every address.
-- `DecC.DPar.Lev`: a word program that decodes the frequency `-z` of a grid point of the binary
-- grid exactly as `Decoder.decodeB` over `𝔽_{2^m}` (field elements as `m` bits; products through the
-- bits of `e_u e_v`, inverses as `x^{2^m-2}`; the Gaussian elimination of `Gauss.rref` as an
-- oblivious column sweep, `GaussO.new_eq`, `GaussO.mem_rref_piv`): `LIn.ok_val` (acceptance),
-- `LIn.sd_val` (size), `LIn.u_val` (memberships), `LIn.decodeB_some`; `Lev_ok`, `LIn.Lev_allIn`
-- (let-program, ranges for `128 (X_L + 2)^2 < 2^{W-1}`). `RowSB.FN_eq_flI`: the floors of the
-- row-word block `RwC.RPar.Row` fed with these outputs are the floors of the erasure records
-- `rowRecsB`; `RowSB.par1_gen`, `RowSB.par2_gen`: its parities are those of the complete record
-- words. `AddrS.WB_row`: the words of the erasure sites. `AddrR.progR`: a word program (word length
-- `AddrR.WR`) reading from the first stage the mask, the validity bit, the tag digits and, for every
-- level, the offset, label word, retained index and degree of the encoder register and the words of
-- its grid point; `row_bit`: at every erasure site `(l, 2)`, `(l, 3)` the output is the refined
-- oracle bit; `row_zero`: elsewhere it is `0`. `AddrM.oracleCircR n p Uin`: the four stages and three
-- `XOR`s. `oracleCircR_bit` (`refined_oracle_circuit`): for every admissible input `U_in` and every
-- address `a`, `eval (oracleCircR n p U_in) a = PrmB.oracleBit n p U_in a`.
#lqs_detail
#endpoint_report
  [Refined.GaussO.new_eq, Refined.GaussO.mem_rref_piv, Refined.DecC.DPar.LIn.ok_val,
    Refined.DecC.DPar.LIn.sd_val, Refined.DecC.DPar.LIn.u_val, Refined.DecC.DPar.LIn.Lev_allIn,
    Refined.RowSB.FN_eq_flI, Refined.RowSB.par1_gen, Refined.RowSB.par2_gen, Refined.AddrS.WB_row,
    Refined.AddrR.row_par, Refined.AddrR.row_zero]
  [Refined.AddrR.row_bit, Refined.AddrR.stage_circuitR, Refined.AddrM.oracleCircR_eval,
    Refined.AddrM.oracleCircR_bit, Refined.AddrM.oracleCircR_gates, Refined.refined_oracle_circuit]

-- The Boolean gate count of the circuit of `refined_oracle_circuit`. `DecC.DPar.letsSize_Lev`,
-- `AddrR.progR_size`, `AddrC.progC_size`, `AddrP.prog_size`, `AddrT.progT_size`: the sizes of the
-- four stage programs; `GateX.env`: every length parameter is at most `U = 16384 (n + p + 1)`;
-- `GateX.WR_le`, `WC_le`, `WT_le`: the word lengths are at most `256 U²`; `GateX.S1_le`, `ST_le`,
-- `SC_le`, `SR_le`: the program sizes in `U` and `N = 2^n`. `GateX.oracleCircR_gates_le`: for every
-- admissible input the circuit `AddrM.oracleCircR n p U_in` has at most
-- `2^51 (n+p+1)² N³ + 2^218 (n+p+1)^13 N²` gates; `GateX.oracleCircR_gates_fixed`: for each `p`
-- there is `C` with at most `C N³ (n+1)²` gates for every `n`.
#lqs_detail
#endpoint_report
  [Refined.DecC.DPar.letsSize_Lev, Refined.AddrR.progR_size, Refined.AddrC.progC_size,
    Refined.AddrP.prog_size, Refined.AddrT.progT_size, Refined.GateX.env, Refined.GateX.S1_le,
    Refined.GateX.SC_le, Refined.GateX.SR_le, Refined.GateX.ST_le]
  [Refined.GateX.gates_le_U, Refined.GateX.oracleCircR_gates_le,
    Refined.GateX.oracleCircR_gates_fixed]

-- The gate list of the circuit of `refined_oracle_circuit`: `AddrM.oracleCircR_WF`, every gate
-- reads only the address bits and earlier wires; `GateX.oracleCircR_write_le`, writing the list
-- (each gate as its kind and the binary digits of the wires it reads, `SelC.writeCost`) takes at
-- most `gateB n p (6n + 26 size(n+p+1) + 440)` bits; `GateX.oracleCircR_write_fixed`, for each `p`
-- at most `C N³ (n+1)³` bits.
#lqs_detail
#endpoint_report
  [Refined.GateX.gateB_fixed, Refined.GateX.width_le]
  [Refined.AddrM.oracleCircR_WF, Refined.GateX.oracleCircR_write_le,
    Refined.GateX.oracleCircR_write_fixed]

-- Counted generation of the gate list: the compilers and the assembly (the end-to-end generator is
-- `genR`, below). `GenX.xwcircC_val`, `GenX.xletsProgC_val`: the
-- counted compilers of extended let-programs and word programs (with the counted division and
-- square-root circuits `udivC_val`, `usqrtC_val`) emit `xwcirc` and `xletsProg`; `xwcircC_cost_le`,
-- `xletsProgC_cost_le`: their costs in the model of `Gen.Basic`. `GenX.asmC_val`: from the four
-- programs and counted source maps, the counted assembly emits the gate list of
-- `AddrM.oracleCircR n p U_in`; `stageC_cost_le` (source-map costs bounded only at the indices a
-- stage reads), `asmC_cost_reached` and `asmC_cost_stages` (each appended stage bounded at the
-- offset the assembly reaches): its cost. `asmC_cost_le` is kept, but its hypotheses (one bound
-- at every offset) cannot be met by `stageC`.
#lqs_detail
#endpoint_report
  [Refined.GenX.udivC_val, Refined.GenX.usqrtC_val, Refined.GenX.xwcircC_val,
    Refined.GenX.xletsProgC_val, Refined.GenX.mapRelocC_val, Refined.GenX.stageC_val_snd]
  [Refined.GenX.xwcircC_cost_le, Refined.GenX.xletsProgC_cost_le, Refined.GenX.asmC_val,
    Refined.GenX.stageC_cost_le, Refined.GenX.asmC_cost_reached, Refined.GenX.asmC_cost_stages,
    Refined.GenX.asmC_cost_le]

-- Counted generation of the stage programs from supplied parameter lists. `RT.XP.evalC_val`, `RT.XP.cost_le_of_cdA`:
-- templates of extended entries (`RT.XP`: left- and right-nested sums, division and square-root
-- entries, flattening loops) evaluate, in the model of `Gen.Basic`, to their entry lists at cost at
-- most `ob · cB Z` when `bd M cdA < 2^Z`; `RT.XP.ob_mono`. From public parameter lists and tables
-- that are supplied as arguments (`genR`, below, computes them):
-- `GenS.progTC_val`, `progTC_cost_le` (the terminal program `AddrT.progT`), `GenS.progCC_val`,
-- `progCC_cost_le` (the column program `AddrC.progC`), `GenS.progRC_val`, `progRC_cost_le` (the
-- erasure-decoding program `AddrR.progR`, with the visit decoder `GenS.DecT.levX_eval`), and the three
-- source maps `GenS.srcTC_val`, `srcCC_val`, `srcRC_val` with `srcTC_cost_le`, `srcCC_cost_le`,
-- `srcRC_cost_le`. The end-to-end generation (value and time) is `genR`, below.
#lqs_detail
#endpoint_report
  [Refined.RT.XP.evalC_val, Refined.RT.XP.cost_le_of_cdA, Refined.RT.XP.ob_mono,
    Refined.GenS.DecT.levX_eval, Refined.GenS.DecT.levX_cost_le]
  [Refined.GenS.progTC_val, Refined.GenS.progTC_cost_le, Refined.GenS.srcTC_val,
    Refined.GenS.srcTC_cost_le, Refined.GenS.progCC_val, Refined.GenS.progCC_cost_le,
    Refined.GenS.srcCC_val, Refined.GenS.srcCC_cost_le, Refined.GenS.progRC_val,
    Refined.GenS.progRC_cost_le, Refined.GenS.srcRC_val, Refined.GenS.srcRC_cost_le]

-- Counted generation of the first-stage program, from supplied parameter lists and
-- tables. Templates for the selection (`GenS.SelT.selX_eval`: `SelC.selProg`), the phases
-- (`GenS.PhT.phX_eval`: `PhaseC.phProg`), the Cholesky solve (`GenS.CholT.cholX_eval`:
-- `CholC.prog`), the feedback update (`GenS.ChT.childC_val`: `ChildC.childProg`), a stage
-- (`GenS.LvT.stC_val`: `StageC.stProg`), a level (`GenS.LvT.lvC_val`: `LevelC.lvProg`) and the chain
-- of levels (`GenS.LvT.chC_val`: `ChainC.chP`), and for the decoder, the validity test, the inputs of
-- the chain, the permutation blocks and the selection of the first stage; `GenS.FirstT.prog1C_val`:
-- the counted first stage emits `AddrP.prog n p M`; `GenS.FirstT.prog1C_cost_le`: its cost. The
-- parameter lists and tables are arguments whose intended values are hypotheses (`genR` computes them).
#lqs_detail
#endpoint_report
  [Refined.GenS.SelT.selX_eval, Refined.GenS.PhT.phX_eval, Refined.GenS.CholT.cholX_eval,
    Refined.GenS.ChT.childC_val, Refined.GenS.LvT.stC_val, Refined.GenS.LvT.lvC_val,
    Refined.GenS.LvT.chC_cost_le, Refined.GenS.FirstT.decX_eval, Refined.GenS.FirstT.permX_eval]
  [Refined.GenS.LvT.chC_val, Refined.GenS.FirstT.prog1C_val, Refined.GenS.FirstT.prog1C_cost_le]

-- Counted generation of the refined oracle circuit from the input (value). `Gen.PrmC.genR n p U_in`
-- computes, from `n`, `p` and the dyadic input alone, the schedule, the radices of the address and the
-- number of register values (`radsC_val`), the modulus of `𝔽_{2^m}`, the data of the levels of the
-- chain, the four stage programs (`prog1R_val`: `AddrP.prog n p (AddrP.Mtop n p U_in)`;
-- `stageTR_val`, `stageCR_val`, `stageRR_val`: the terminal, column and erasure programs with their
-- numbers and the numbers of their source maps), the three source maps and the numbers of the
-- assembly, and assembles the gates; `genR_val`: its value is the gate list of
-- `AddrM.oracleCircR n p U_in`. No program, table, parameter or source map is supplied. Its cost is
-- the next endpoint.
#lqs_detail
#endpoint_report
  [Refined.GenS.FirstT.prog1C_val, Refined.GenX.asmC_val]
  [Gen.PrmC.radsC_val, Gen.PrmC.prog1R_val, Gen.PrmC.stageTR_val, Gen.PrmC.stageCR_val,
    Gen.PrmC.stageRR_val, Gen.PrmC.genR_val]

-- Counted generation of the refined oracle circuit from the input (time, fixed accuracy). In the
-- cost model of `Gen.Basic` (an operation on numbers below `2^Z` costs `cB Z = 4 (2Z + 1)²`), with
-- `N = 2^n` and `T = Tb n p = 2000 (n + p + 1)`: `prog1R_cost` (the first stage, from the matrix, the
-- radices and the data of the levels, for an admissible `U_in`), `stageT_cost`, `stageC_cost`,
-- `stageR_cost` (the terminal, column and erasure stages with their numbers, tables and source-map
-- numbers), `asm_cost` (the assembly: the word circuits of the four let-programs, their relocation and
-- the three source maps, at `Z_a = 21000 T²`); `genR_cost_le`: for every admissible `U_in`,
-- `cost (genR n p U_in) ≤ 2^121 N³ T^17`; `genR_cost_fixed`: for each fixed `p`, at most
-- `C N³ (n + 1)^17`. The exponent of `N` is 3 at every fixed accuracy; the power of `T` is not
-- optimised (the erasure program has `O(N² T⁹)` instructions on words of `O(T²)` bits). This is a
-- fixed-accuracy bound, not the arbitrary-accuracy entry of Table 1.
#lqs_detail
#endpoint_report
  []
  [Gen.PrmC.prog1R_cost, Gen.PrmC.stageT_cost, Gen.PrmC.stageC_cost, Gen.PrmC.stageR_cost,
    Gen.PrmC.asm_cost, Gen.PrmC.genR_cost_le, Gen.PrmC.genR_cost_fixed]

-- The separated estimate of the same generator in the same model. `asmC_cost_stages2` charges the
-- compilation of the first stage at its own number size `Z_g = 12000 T + 16` (one operation at most
-- `2^32 T²`) and the three appended stages at `Z_a = 21000 T²`; the operations of the chain and of the
-- column-word blocks are summed geometrically over the levels (`chOps_J`, `colSum_le`), and the program of
-- the column stage has a length quadratic in `N` (`progC_len_sep`). `genR_cost_sep`: for every admissible
-- `U_in`, `cost (genR n p U_in) ≤ 2^67 N³ T⁴ + 2^121 N² T^17`; `genR_cost_sep_fixed`: for each fixed `p`, at
-- most `C N³ (n + 1)⁴`. This is still a fixed-accuracy bound in the cost model of `Gen.Basic` (reads and writes free), not the bit-cost entry
-- of Table 1.
#lqs_detail
#endpoint_report
  []
  [Gen.PrmC.prog1R_cost_sep, Gen.PrmC.stageC_cost_sep, Gen.PrmC.asm_cost_sep, Gen.PrmC.genR_cost_sep,
    Gen.PrmC.genR_cost_sep_fixed]

-- The wire oracle and its classical circuit. `Bin.OW.oracleBitWire n p r U_in` addresses a lookup by
-- the mask, a binary depth field, a three-bit kind field, a local field (index, degree, output index,
-- offset and label word) and the retained phase history `z_J, …, z_1` as raw bits; its record words
-- `CoefW.cwW` store `l`, `d` and `k` in fixed-width binary fields followed by the coefficient fields
-- (`cwW_same`: both layouts decode to the same record and coefficient fields). `oracleBitWire_suffix`:
-- a site of level `j ≥ 1` does not read the history below `j`. `WireM.oracleCircW n p r U_in` is the
-- first stage on the address bits followed by the terminal, column, row and permutation stages and
-- three `XOR` gates; `oracleCircW_bit`: for every admissible input it computes `oracleBitWire` at
-- every raw address (every depth, including depths above `J`, every kind, and indices and targets out
-- of range); `oracleCircW_gates_le`: its gate count, with `N = 2^n`, `U = 16384 (n + p + 1)` and
-- `V = U + r`; `oracleCircW_gates_fixed`: for fixed `p` and `r`, at most `C N³ (n + 1)²` gates. The
-- elementary quantum circuit that queries this oracle is the next report.
#lqs_detail
#endpoint_report
  []
  [Refined.CoefW.cwW_same, Refined.Bin.OW.oracleBitWire_suffix, Refined.Bin.OW.oracleBitWire_term,
    Refined.WireT.term_bit, Refined.WireT.term_zero, Refined.WireM.oracleCircWT_bit,
    Refined.WireM.oracleCircWT_gates_le, Refined.WireC.col_bit, Refined.WireC.col_zero,
    Refined.WireR.row_bit, Refined.WireR.row_zero, Refined.WireQ.perm_bit, Refined.WireQ.perm_zero,
    Refined.WireM.oracleCircW_bit, Refined.WireM.oracleCircW_gates, Refined.WireM.oracleCircW_gates_le,
    Refined.WireM.oracleCircW_gates_fixed]

-- The elementary quantum circuit on the wire oracle. `WireA.refined_wire_logical`: the logical word
-- circuit of Appendix H.2 at the parameters of Theorem A.1, unitary, with `26 J + 106` lookups that read
-- the words of `oracleBitWire` at the wire addresses `WireA.addrAt`; for every input within
-- `2^{-800(n+p+1)}` of a unitary `U` its block is within `2^{-(p+1)}/8 + (32 L_26 + 4096 J) 2^{-r}` of
-- `U`. `RS.levelSpecXE_zero`, `RS.levelSpecXE_succ`, `RS.levelSpecXE_chain`, `RS.levelSpecXE_top`: every
-- level is implemented by a list of `H`, `T`, `T†` and `CNOT` gates and lookups on wires (the encoder
-- Fourier transforms with a prepared phase-gradient register, the preparations with the wire words, the
-- terminal rotations by coefficient gadgets), within `53 d₀·8·2^{-r} + i·24·2 e_*·8·2^{-r}` on clean
-- workspace, with at most `wRX + wPX` wires and `gCX` gates (the terminal plus `i` stages).
-- `RS.refined_wire_compiled`: each lookup compiled to one query of `oracleBitWire` at the address
-- `sel` (the mask, the depth, kind and local field written on address wires, and the retained phase
-- history read in place); `26 J + 106` queries, at most `gatesW n p r` gates and `qubitsW n p r` wires,
-- block error `2^{-(p+1)}/8 + (32 L_26 + 4096 J) 2^{-r} + (53 d₀ + 48 e_* J)·8·2^{-r}`.
-- `RS.refined_wire_final`: the same circuit together with the classical circuit of the same oracle:
-- for every input within the promise, `WireM.oracleCircW n p r U_in` computes `oracleBitWire` at every
-- address with the stated number of Boolean gates, and the bound holds with the queries answered by
-- `oracleBitWire` or by running that circuit. The counts `gatesW` and `qubitsW` are explicit
-- expressions in the parameters; `RS.gatesW_le` and `RS.qubitsW_le` bound them by `2^31 V^5` and
-- `2^13 V^5` with `V = 16384 (n + p + 1) + r`, and `RS.refined_wire_final_poly` restates the final
-- theorem with these bounds. They are not the asymptotic gate and qubit bounds in Appendix H or Table 1.
-- `RS.err_le_eps`, `RS.refined_wire_eps`: with `r ≥ p + 93 + 2 ⌈log₂(16384 (n + p + 1))⌉` (the only
-- leading hypothesis) the block error is at most `2^{-p}`, with at most `4680 n + 106` queries.
#lqs_detail
#endpoint_report
  []
  [Refined.WireA.refined_wire_logical, Refined.RS.levelSpecXE_zero, Refined.RS.levelSpecXE_succ,
    Refined.RS.levelSpecXE_chain, Refined.RS.levelSpecXE_top, Refined.RS.refined_wire_compiled,
    Refined.RS.refined_wire_final, Refined.RS.gatesW_le, Refined.RS.qubitsW_le,
    Refined.RS.refined_wire_final_poly, Refined.RS.err_le_eps, Refined.RS.refined_wire_eps]

-- Channel guarantees for the wire circuit. `RS.refined_wire_compiled` now exposes `n` data wires
-- `dW`: the clean code of the data `a` holds its binary digits on `dW` and `0` on every other wire
-- (the clean data port `0` of every level is all-zero, a property carried by `LevelSpecXE`).
-- `RS.err_le_ch`: at the precision `rCh n p = p + 97 + 2 ⌈log₂(16384 (n + p + 1))⌉` (four bits above
-- that of `RS.refined_wire_eps`; same `p`, same input promise) the block error is at most `2^{-p}/8`.
-- `RS.refined_wire_channel`: one traversal (`26 J + 106` queries) has a workspace-discarding
-- channel within diamond norm `2^{-p}` of `ρ ↦ U ρ U†` (`channel_error_le_four_mul`); the three-call
-- circuit `amp3Ops` (`78 J + 318` queries, every lookup a lookup of the traversal) has a clean
-- isometry within `2^{-p}/2` and a joint channel within `2^{-p}` (`amp3_clean`,
-- `isometric_channel_error`); all queries are answered by `oracleBitWire` at the precision `rCh`,
-- which the classical circuit computes at every address with at most `Cch p · N³ (n + 1)²` Boolean
-- gates (`RS.oracleCircW_gates_ch`, `RS.oracleCircW_gates_fixed_ch`: `O_p(N³ (n + 1)²)` at the
-- precision used; no bound on the time to generate the gate list).
#lqs_detail
#endpoint_report
  []
  [Refined.RS.err_le_ch, Refined.RS.oracleCircW_gates_ch, Refined.RS.oracleCircW_gates_fixed_ch,
    Refined.RS.refined_wire_channel]

-- The Appendix H gate and qubit bounds for the wire circuit. `RS.refined_wire_compiled_ref`: the circuit
-- of `refined_wire_compiled` with the phase reference of the grid transforms prepared once (its
-- preparation, the circuit with the cores of all transforms, the unpreparation), with the same
-- queries, error and data wires and at most `gatesWR n p r` gates (`RefC.RefRel.eval_once`,
-- `ecompile_impl_ref`). `RS.gatesWR_lin`, `RS.qubitsW_lin`: at most
-- `2^43 (J+1)((n+1) L + b + r) + 5484 r ⌈log₂(L+1)⌉` gates and `2^25 (J+1)((n+1) L + b + r)` qubits,
-- `b = n + p + 1`. `RS.refined_wire_sharp`: `refined_wire_eps` for this circuit with these counts.
-- `RS.refined_wire_sharp_channel`: `refined_wire_channel` for this circuit at the precision `rCh`,
-- with at most `2^50 (J+1)((n+1) L + b) + 5484 rCh ⌈log₂(L+1)⌉` gates and `2^32 (J+1)((n+1) L + b)`
-- qubits (three calls: `2^52 …`, `16452 …`, `2^34 …`). `RS.gatesWR_fixed`, `RS.qubitsW_fixed`,
-- `RS.sharp_channel_fixed`: at fixed `p` these are `O_p((n+1)² ⌈log₂(n+2)⌉)`. For general `r` the
-- qubit count has `(J+1) r` in place of the additive `r` of Eq. (H.14) (every level keeps its own
-- coefficient-word scratch). These are not the full resource statement of Table 1.
#lqs_detail
#endpoint_report
  []
  [Refined.RS.refined_wire_compiled_ref, Refined.RS.gatesWR_lin, Refined.RS.qubitsW_lin,
    Refined.RS.refined_wire_sharp, Refined.RS.refined_wire_sharp_channel, Refined.RS.gatesWR_fixed,
    Refined.RS.qubitsW_fixed, Refined.RS.sharp_channel_fixed]
