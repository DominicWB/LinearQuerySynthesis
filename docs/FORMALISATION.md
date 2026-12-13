# Formalisation guide

This guide maps the manuscript *Linear-query unitary synthesis with a classically computable Boolean oracle* to the Lean statements. Declaration names below are relative to `LinearQuerySynthesis`. Write $N=2^n$ for the matrix dimension and $p=\lceil\log_2(1/\varepsilon)\rceil$ for the requested precision.

[Deterministic bounds](#extended-theorem-coverage-exact-bounds-and-uniform-generation) · [Supporting proofs](#finding-the-supporting-proofs) · [Randomised compiler](#appendix-j-randomised-synthesis-with-fast-matrix-multiplication) · [Source index](#source-index)

## Extended theorem coverage, exact bounds, and uniform generation

**Deterministic synthesis (Appendices A and H; Table 1).**

Start with [`Refined.RS.GenA2.refined_wire_gen_D`](../LinearQuerySynthesis/Consistency/UniformDBridge.lean). It combines two algorithms: a uniform, target-independent generator of numbered elementary quantum circuits, and a fixed classical program that receives the target matrix on the prescribed dyadic grid and writes the Boolean gate list for `WireD.oracleCircD`. Evaluating that list at **every** address gives the oracle bit used on the designated wires of that quantum circuit. This agreement is what allows the classical and quantum resource bounds to be read together. The [input lemmas](../LinearQuerySynthesis/Consistency/DeterministicQuantum/CertifiedInput.lean) relate the manuscript’s coordinate-accuracy and operator-norm promises to the formal one. The theorem assumes a sufficiently accurate input; it does not charge for obtaining the matrix from an external source.

One traversal uses $26J+106$ queries, where $J$ is the number of dimension reductions, and achieves full diamond-norm error at most $2^{-p}$ on the data after the workspace is discarded. The three-traversal circuit uses three times as many queries with the same oracle. It approximates the clean isometry in operator norm and the joint output channel in diamond norm. The qubit totals include the address wires; the elementary gate counts exclude the implementation of the oracle itself. The refined elementary construction needs no rotation-synthesis hypothesis. Theorem A.1 corresponds to `refined_wire_gen_D`. The same module derives weaker resource bounds for this circuit in `thm_main_gen_D`. The suffixes `A2` and `A1` in Lean names distinguish the refined and auxiliary bounds, respectively.

| Deterministic resource | Arbitrary accuracy | Fixed accuracy |
|---|---|---|
| Boolean oracle queries | $\mathcal O(n)$ | $\mathcal O(n)$ |
| Total qubits | $\mathcal O(n^2\log(n/\varepsilon))$ | $\mathcal O(n^2\log(n+1))$ |
| Elementary gates outside the oracle | $\mathcal O((n^2+\log\log(n/\varepsilon))\log(n/\varepsilon))$ | $\mathcal O(n^2\log(n+1))$ |
| Gates in the Boolean oracle | $\mathcal O(S)$ | $\mathcal O_p(N^3(n+1)^2)$ |
| Bit operations to evaluate at one address | $\mathcal O(Sv)$ | $\mathcal O_p(N^3(n+1)^3)$ |
| Bit operations to generate and write the gate list | $\mathcal O(Sv^2)$ | $\mathcal O_p(N^3(n+1)^4)$ |

Here $S=N^2(N+p)(n+p+1)^2$ and $v=\Theta(n+\log(n+p+2))$. The displayed asymptotics refer to the manuscript range $n,p\geq 1$. The subscript $p$ permits a constant depending on the fixed precision. [`thm_main_gen_D_fixed_p_joint`](../LinearQuerySynthesis/Consistency/FixedPJoint.lean) proves the three fixed-accuracy classical bounds for **one** writer. The cost of generating the gate list is incurred once per target, not at every evaluation.

For a reversed circuit, [`Refined.RImp.RImpl.adj'`](../LinearQuerySynthesis/Consistency/RImplAdjoint.lean) proves that the reversed elementary operations implement the adjoint word circuit, without a separate unitarity hypothesis.

There are two relevant file interfaces. In the joint theorem the evaluator is given the gate count and operand width as well as the payload. [`thm_main_gen_D_fixed_p_header`](../LinearQuerySynthesis/Consistency/FixedPHeader.lean) instead lets the evaluator read these fields from a header, given only the file and address. Reading the header preserves the cubic power of $n+1$ for evaluation. The writer’s indexed time bound in this theorem is for the **payload**: the header is prepended to its output, not written by the costed program. The [indexed machine](../LinearQuerySynthesis/Consistency/Generation/Camp/D1/Machine.lean) and the [bit evaluator](../LinearQuerySynthesis/Combined/BitEvaluation.lean) define the charges; a helper returning an `Exec.Cnt` arithmetic-operation count does not on that basis prove an indexed file-writing bound.

## Finding the supporting proofs

| Manuscript location | Where to look and what to use it for |
|---|---|
| B: selecting a contracting block | For Lemma B.1 see the [one-pass scan](../LinearQuerySynthesis/Exec/OnePass.lean) and its [Boolean implementation](../LinearQuerySynthesis/Refined/SelEval.lean). [`lemma_2_1_rule`](../LinearQuerySynthesis/Consistency/RowSelectionRule.lean) gives an auxiliary selection rule using a moving barrier. |
| C: recovering the target from feedback | [Field maps](../LinearQuerySynthesis/FieldMaps.lean) and the [binary-grid version of Lemma C.1](../LinearQuerySynthesis/Refined/BinaryField.lean) give the identities and bounds used by the encoders. |
| D: interval and state preparation | [`lemma_4_1_elementary_linear_ctrl`](../LinearQuerySynthesis/Consistency/MinorCov/IntervalLinElem.lean) implements two-query interval preparation and preserves the control wires. [`MinorCov.cor42_elementary_linear_ibc`](../LinearQuerySynthesis/Consistency/MinorCov/DenseLinIBCGen.lean) joins the linear-width elementary state-preparation circuit to its indexed Boolean oracle writer and evaluator. These elementary variants take a rotation-synthesis hypothesis. |
| E: recursive circuit and output guarantees | [Assembly](../LinearQuerySynthesis/Assembly.lean) develops the accumulated error and clean-isometry estimates. [Circuit synthesis](../LinearQuerySynthesis/CircuitSynthesis.lean) connects the equal-register logical circuit to its Boolean oracle; the joint elementary result used for Table 1 is the refined theorem above. |
| F: labelled column preparation | [Theorem F.1](../LinearQuerySynthesis/PaperRoute/Theorem61.lean) and [the common success event](../LinearQuerySynthesis/PaperRoute/S5/OneEvent.lean) specify which randomness is shared: for a fixed family of columns, the same successful Walsh signs support all requested accuracies. The [computed interval table](../LinearQuerySynthesis/Consistency/IntervalF1.lean) and [perturbation bound](../LinearQuerySynthesis/Consistency/IntervalF2.lean) assume input masses and approximate split/acceptance rotations within the stated tolerances. These statements do not synthesise those rotations from the input bits. |
| G: Householder and scalar alternatives | Under the stated input and rotation-synthesis hypotheses, [`MinorCov.householder_elementary_complete`](../LinearQuerySynthesis/Consistency/MinorCov/HouseElemOracle.lean) gives an elementary circuit with $4N+2$ queries and $\mathcal O(n+p+1)$ qubits. Its gate bound retains the single-qubit synthesis-word length factor. Indexed evaluation of the Boolean oracle is proved; its construction has an arithmetic cost, not a whole-file indexed writer. The theorem does not give a uniform generator for the elementary quantum circuit. [Scalar reduction](../LinearQuerySynthesis/ScalarReduction.lean) proves the exact factorisation in Eq. (G.32), not the complete circuit in Eq. (G.34). |
| H: short Fourier registers and classical costs | [`refined_wire_sharp_channel`](../LinearQuerySynthesis/Refined/LinW.lean) gives quantum resource estimates using the phase reference shared within a traversal. [`refined_wire_gen_D`](../LinearQuerySynthesis/Consistency/UniformDBridge.lean) joins these estimates to the matching amplitude-record Boolean implementation and its indexed compiler. Other gate lists implementing related record formats need not have these costs. |
| I: scope of verification | The manuscript gives a short summary. The declarations linked here and the [endpoint audit](../checks/ConsistencyEndpoints.lean) identify individual mathematical results and their hypotheses. |

**External inputs and trust.** Some auxiliary theorems are implications from named published results. For example, the [random-sign bound](../LinearQuerySynthesis/Consistency/CitedPublished.lean) is derived from the stated Achlioptas lemma, and the [rotation-synthesis bridge](../LinearQuerySynthesis/Consistency/VMWPolyTimeGen.lean) states its source results and input representation explicitly. The latter counts an indexed generator on fixed-point matrix entries, not the conversion of a symbolic angle to those entries. The [audit implementation](../LinearQuerySynthesis/CheckAudit.lean) checks that transitive axiom dependencies of the audited declarations lie in `propext`, `Classical.choice` and `Quot.sound`. A published assumption appearing in a theorem’s type remains an assumption; an axiom audit does not establish it.

## Appendix J: randomised synthesis with fast matrix multiplication

Appendix J replaces deterministic row selection by sampling and testing a basis, so the classical compiler can use fast matrix multiplication. It uses a different oracle from the deterministic construction. Its definitions are in [`RandomSubcubic`](../LinearQuerySynthesis/RandomSubcubic.lean); the theorems below also use the [`Consistency` modules](../LinearQuerySynthesis/Consistency.lean). In this section declaration names omit the prefix `LinearQuerySynthesis.RandomSubcubic`. Write $N=2^n$, with target error $2^{-p}$ and failure probability at most $2^{-r}$.

**Quantum guarantee.** For each fixed unitary and sufficiently accurate dense dyadic input, one draw of the random tape works simultaneously for all phase histories with probability at least $1-2^{-r}$. The successful tapes may depend on the target and its supplied approximation. The elementary circuit makes $\mathcal O(n+1)$ Boolean queries and uses polynomially many qubits and elementary gates. One traversal gives data-channel diamond error at most $2^{-p}$ after discarding the workspace. The three-traversal circuit gives clean-isometry operator error at most $2^{-p}/2$ and joint-channel diamond error at most $2^{-p}$, on the same successful tape. These polynomial quantum bounds are distinct from the sharper deterministic bounds in Table 1.

- [`Published.mixingHolds_of_published`](../LinearQuerySynthesis/Consistency/MixingBridge/MixingClosure.lean) derives mixing of the eleven-slot Clifford+$T$ walk from the stated Boykin, Bourgain–Gamburd and Brandão–Harrow–Horodecki hypotheses. The [operator-tolerance theorems](../LinearQuerySynthesis/Consistency/SubcubicManuscriptTol.lean) apply on the prescribed input grid with operator error at most `ManuscriptTol.tauMs n p`; this also covers the stricter joint-output tolerance `tauMs256`.
- `ManuscriptTol.probability_manuscript_tol` concerns the logical oracle (`fastBit`, schedule precision $p$). In the same [module](../LinearQuerySynthesis/Consistency/SubcubicManuscriptTol.lean), `MixingBridge.j1_elementary_amp3_phys_of_published_ms` proves the physical data-register and joint-output guarantees for the extended oracle (`fastBitE`, schedule precision $p+1$), assuming single-qubit rotation synthesis in addition to the mixing inputs. The `_vmw` variant takes the published rotation-generation hypothesis in the project's cost model. The corresponding `allPaths` statements use complete tapes of the scheduled length.

**Classical gate count and evaluation.** For every fixed $\gamma>0$, the number of Boolean gates and the indexed cost of evaluating their file at one address are each bounded by $C_\gamma N^{9/4+\gamma}(1+n+p+r)^{c_\gamma}$. These are worst-case bounds over tapes and hold on every address. [`SubcubicFile.manuscript_costs_of_tauMs_header`](../LinearQuerySynthesis/Consistency/SubcubicHeader.lean) assumes the stated matrix-multiplication exponent result **over the rationals** and gives these bounds for the ordinary-record oracle `PhysicalBank.oracle` (`fastBit`). The [header reader](../LinearQuerySynthesis/Consistency/SubcubicHeader/File.lean) reads the operand width and gate count from the file itself; its inputs are the file and the address. The [operator-norm version](../LinearQuerySynthesis/Consistency/SubcubicOperatorBridge.lean) permits operator error up to three for the file-size and evaluation estimates alone. This looser tolerance gives no quantum accuracy guarantee.

**What is formalised about generation.** [`SubcubicFile.G6.classical_claim_machine`](../LinearQuerySynthesis/Consistency/SubcubicWriter/W5w/G6Final.lean) gives four indexed programs for the root, terminal, body and tape decoding, on specified prepared inputs. The same module proves indexed emission of a standalone matrix-product kernel. The header writer and outer linker also have bounds in the separate `Exec.Cnt` cost model. The following claims of the paper have no corresponding end-to-end theorem here:

- A subcubic Boolean file and indexed one-address evaluation bound for the **extended** elementary oracle, whose record also carries the interval-width and flag-rotation fields.
- A single indexed program that prepares the tape and public data, installs the kernels, links the components and writes the entire randomised oracle file within the stated time.
- Uniform polynomial-time generation of the elementary quantum circuit family.

## Source index

For a theorem-level starting point, use the links above. The lists below link directly to individual Lean modules. Paths are relative to the project root.

<details>
<summary>Import roots and checks</summary>

- [`LinearQuerySynthesis.lean`](../LinearQuerySynthesis.lean)
- [`LinearQuerySynthesis/Combined/BitEvaluation.lean`](../LinearQuerySynthesis/Combined/BitEvaluation.lean)
- [`LinearQuerySynthesis/Combined/GenWrite.lean`](../LinearQuerySynthesis/Combined/GenWrite.lean)
- [`LinearQuerySynthesis/Combined/SerialEvaluation.lean`](../LinearQuerySynthesis/Combined/SerialEvaluation.lean)
- [`LinearQuerySynthesis/Consistency.lean`](../LinearQuerySynthesis/Consistency.lean)
- [`LinearQuerySynthesis/RandomSubcubic.lean`](../LinearQuerySynthesis/RandomSubcubic.lean)
- [`checks/Axioms.lean`](../checks/Axioms.lean)
- [`checks/BinaryGridExample.lean`](../checks/BinaryGridExample.lean)
- [`checks/ConsistencyEndpoints.lean`](../checks/ConsistencyEndpoints.lean)
- [`checks/Endpoints.lean`](../checks/Endpoints.lean)
- [`checks/OnePassExample.lean`](../checks/OnePassExample.lean)

</details>

<details>
<summary>Analytic and circuit building blocks</summary>

- [`LinearQuerySynthesis/Channels/KrausDiamond.lean`](../LinearQuerySynthesis/Channels/KrausDiamond.lean)
- [`LinearQuerySynthesis/CircuitSynthesis.lean`](../LinearQuerySynthesis/CircuitSynthesis.lean)
- [`LinearQuerySynthesis/DenseState.lean`](../LinearQuerySynthesis/DenseState.lean)
- [`LinearQuerySynthesis/Elem/AmpEG.lean`](../LinearQuerySynthesis/Elem/AmpEG.lean)
- [`LinearQuerySynthesis/Elem/Classical.lean`](../LinearQuerySynthesis/Elem/Classical.lean)
- [`LinearQuerySynthesis/Elem/CleanEG.lean`](../LinearQuerySynthesis/Elem/CleanEG.lean)
- [`LinearQuerySynthesis/Elem/Compile.lean`](../LinearQuerySynthesis/Elem/Compile.lean)
- [`LinearQuerySynthesis/Elem/DenseMain.lean`](../LinearQuerySynthesis/Elem/DenseMain.lean)
- [`LinearQuerySynthesis/Elem/MainEG.lean`](../LinearQuerySynthesis/Elem/MainEG.lean)
- [`LinearQuerySynthesis/Elem/QFT.lean`](../LinearQuerySynthesis/Elem/QFT.lean)
- [`LinearQuerySynthesis/Elem/UnifEG.lean`](../LinearQuerySynthesis/Elem/UnifEG.lean)
- [`LinearQuerySynthesis/EvalMain.lean`](../LinearQuerySynthesis/EvalMain.lean)
- [`LinearQuerySynthesis/Exec/OnePass.lean`](../LinearQuerySynthesis/Exec/OnePass.lean)
- [`LinearQuerySynthesis/Exec/QEvalSel.lean`](../LinearQuerySynthesis/Exec/QEvalSel.lean)
- [`LinearQuerySynthesis/Exec/Selector.lean`](../LinearQuerySynthesis/Exec/Selector.lean)
- [`LinearQuerySynthesis/FieldMaps.lean`](../LinearQuerySynthesis/FieldMaps.lean)
- [`LinearQuerySynthesis/GateCost.lean`](../LinearQuerySynthesis/GateCost.lean)
- [`LinearQuerySynthesis/GatePrep.lean`](../LinearQuerySynthesis/GatePrep.lean)
- [`LinearQuerySynthesis/PaperRoute/S5/Assembly.lean`](../LinearQuerySynthesis/PaperRoute/S5/Assembly.lean)
- [`LinearQuerySynthesis/PaperRoute/S5/FlagRotRoot.lean`](../LinearQuerySynthesis/PaperRoute/S5/FlagRotRoot.lean)
- [`LinearQuerySynthesis/PaperRoute/S5/OneEvent.lean`](../LinearQuerySynthesis/PaperRoute/S5/OneEvent.lean)
- [`LinearQuerySynthesis/PaperRoute/Theorem61.lean`](../LinearQuerySynthesis/PaperRoute/Theorem61.lean)
- [`LinearQuerySynthesis/ScalarReduction.lean`](../LinearQuerySynthesis/ScalarReduction.lean)

</details>

<details>
<summary>Refined deterministic circuits</summary>

- [`LinearQuerySynthesis/Refined/AddrFields.lean`](../LinearQuerySynthesis/Refined/AddrFields.lean)
- [`LinearQuerySynthesis/Refined/AddrMain.lean`](../LinearQuerySynthesis/Refined/AddrMain.lean)
- [`LinearQuerySynthesis/Refined/AddrMainC.lean`](../LinearQuerySynthesis/Refined/AddrMainC.lean)
- [`LinearQuerySynthesis/Refined/AddrMainR.lean`](../LinearQuerySynthesis/Refined/AddrMainR.lean)
- [`LinearQuerySynthesis/Refined/AddrMainT.lean`](../LinearQuerySynthesis/Refined/AddrMainT.lean)
- [`LinearQuerySynthesis/Refined/AddrProg.lean`](../LinearQuerySynthesis/Refined/AddrProg.lean)
- [`LinearQuerySynthesis/Refined/ArithCirc.lean`](../LinearQuerySynthesis/Refined/ArithCirc.lean)
- [`LinearQuerySynthesis/Refined/BinConcrete.lean`](../LinearQuerySynthesis/Refined/BinConcrete.lean)
- [`LinearQuerySynthesis/Refined/BinEncoder.lean`](../LinearQuerySynthesis/Refined/BinEncoder.lean)
- [`LinearQuerySynthesis/Refined/BinEncoderNorms.lean`](../LinearQuerySynthesis/Refined/BinEncoderNorms.lean)
- [`LinearQuerySynthesis/Refined/BinEncoderPhysical.lean`](../LinearQuerySynthesis/Refined/BinEncoderPhysical.lean)
- [`LinearQuerySynthesis/Refined/BinEncoderRegisters.lean`](../LinearQuerySynthesis/Refined/BinEncoderRegisters.lean)
- [`LinearQuerySynthesis/Refined/BinEvaluator.lean`](../LinearQuerySynthesis/Refined/BinEvaluator.lean)
- [`LinearQuerySynthesis/Refined/BinExec.lean`](../LinearQuerySynthesis/Refined/BinExec.lean)
- [`LinearQuerySynthesis/Refined/BinFourier.lean`](../LinearQuerySynthesis/Refined/BinFourier.lean)
- [`LinearQuerySynthesis/Refined/BinMain.lean`](../LinearQuerySynthesis/Refined/BinMain.lean)
- [`LinearQuerySynthesis/Refined/BinOracle.lean`](../LinearQuerySynthesis/Refined/BinOracle.lean)
- [`LinearQuerySynthesis/Refined/BinStage.lean`](../LinearQuerySynthesis/Refined/BinStage.lean)
- [`LinearQuerySynthesis/Refined/BinStageCircuitF.lean`](../LinearQuerySynthesis/Refined/BinStageCircuitF.lean)
- [`LinearQuerySynthesis/Refined/BinStageData.lean`](../LinearQuerySynthesis/Refined/BinStageData.lean)
- [`LinearQuerySynthesis/Refined/BinStageWireF.lean`](../LinearQuerySynthesis/Refined/BinStageWireF.lean)
- [`LinearQuerySynthesis/Refined/BinaryField.lean`](../LinearQuerySynthesis/Refined/BinaryField.lean)
- [`LinearQuerySynthesis/Refined/BinaryGrid.lean`](../LinearQuerySynthesis/Refined/BinaryGrid.lean)
- [`LinearQuerySynthesis/Refined/ChainProg.lean`](../LinearQuerySynthesis/Refined/ChainProg.lean)
- [`LinearQuerySynthesis/Refined/ChainWord.lean`](../LinearQuerySynthesis/Refined/ChainWord.lean)
- [`LinearQuerySynthesis/Refined/ChainX.lean`](../LinearQuerySynthesis/Refined/ChainX.lean)
- [`LinearQuerySynthesis/Refined/ChanW.lean`](../LinearQuerySynthesis/Refined/ChanW.lean)
- [`LinearQuerySynthesis/Refined/ChildBool.lean`](../LinearQuerySynthesis/Refined/ChildBool.lean)
- [`LinearQuerySynthesis/Refined/ChildProg.lean`](../LinearQuerySynthesis/Refined/ChildProg.lean)
- [`LinearQuerySynthesis/Refined/ChildVal.lean`](../LinearQuerySynthesis/Refined/ChildVal.lean)
- [`LinearQuerySynthesis/Refined/ChnW.lean`](../LinearQuerySynthesis/Refined/ChnW.lean)
- [`LinearQuerySynthesis/Refined/CholBits.lean`](../LinearQuerySynthesis/Refined/CholBits.lean)
- [`LinearQuerySynthesis/Refined/CholBool.lean`](../LinearQuerySynthesis/Refined/CholBool.lean)
- [`LinearQuerySynthesis/Refined/CholBound.lean`](../LinearQuerySynthesis/Refined/CholBound.lean)
- [`LinearQuerySynthesis/Refined/CholChild.lean`](../LinearQuerySynthesis/Refined/CholChild.lean)
- [`LinearQuerySynthesis/Refined/CholFix.lean`](../LinearQuerySynthesis/Refined/CholFix.lean)
- [`LinearQuerySynthesis/Refined/CholProg.lean`](../LinearQuerySynthesis/Refined/CholProg.lean)
- [`LinearQuerySynthesis/Refined/CholRange.lean`](../LinearQuerySynthesis/Refined/CholRange.lean)
- [`LinearQuerySynthesis/Refined/Cholesky.lean`](../LinearQuerySynthesis/Refined/Cholesky.lean)
- [`LinearQuerySynthesis/Refined/CmpW.lean`](../LinearQuerySynthesis/Refined/CmpW.lean)
- [`LinearQuerySynthesis/Refined/CntS.lean`](../LinearQuerySynthesis/Refined/CntS.lean)
- [`LinearQuerySynthesis/Refined/CoefBlk.lean`](../LinearQuerySynthesis/Refined/CoefBlk.lean)
- [`LinearQuerySynthesis/Refined/CoefGates.lean`](../LinearQuerySynthesis/Refined/CoefGates.lean)
- [`LinearQuerySynthesis/Refined/CoefGen.lean`](../LinearQuerySynthesis/Refined/CoefGen.lean)
- [`LinearQuerySynthesis/Refined/CoefLook.lean`](../LinearQuerySynthesis/Refined/CoefLook.lean)
- [`LinearQuerySynthesis/Refined/CoefOracle.lean`](../LinearQuerySynthesis/Refined/CoefOracle.lean)
- [`LinearQuerySynthesis/Refined/CoefProg.lean`](../LinearQuerySynthesis/Refined/CoefProg.lean)
- [`LinearQuerySynthesis/Refined/CoefRec.lean`](../LinearQuerySynthesis/Refined/CoefRec.lean)
- [`LinearQuerySynthesis/Refined/CoefWf.lean`](../LinearQuerySynthesis/Refined/CoefWf.lean)
- [`LinearQuerySynthesis/Refined/Coeffs.lean`](../LinearQuerySynthesis/Refined/Coeffs.lean)
- [`LinearQuerySynthesis/Refined/ColStageP.lean`](../LinearQuerySynthesis/Refined/ColStageP.lean)
- [`LinearQuerySynthesis/Refined/ColW.lean`](../LinearQuerySynthesis/Refined/ColW.lean)
- [`LinearQuerySynthesis/Refined/CtrlGates.lean`](../LinearQuerySynthesis/Refined/CtrlGates.lean)
- [`LinearQuerySynthesis/Refined/DecProg.lean`](../LinearQuerySynthesis/Refined/DecProg.lean)
- [`LinearQuerySynthesis/Refined/Decoder.lean`](../LinearQuerySynthesis/Refined/Decoder.lean)
- [`LinearQuerySynthesis/Refined/DecoderGF.lean`](../LinearQuerySynthesis/Refined/DecoderGF.lean)
- [`LinearQuerySynthesis/Refined/DivProg.lean`](../LinearQuerySynthesis/Refined/DivProg.lean)
- [`LinearQuerySynthesis/Refined/EnvW.lean`](../LinearQuerySynthesis/Refined/EnvW.lean)
- [`LinearQuerySynthesis/Refined/EpsW.lean`](../LinearQuerySynthesis/Refined/EpsW.lean)
- [`LinearQuerySynthesis/Refined/Erasure.lean`](../LinearQuerySynthesis/Refined/Erasure.lean)
- [`LinearQuerySynthesis/Refined/FinW.lean`](../LinearQuerySynthesis/Refined/FinW.lean)
- [`LinearQuerySynthesis/Refined/GF2.lean`](../LinearQuerySynthesis/Refined/GF2.lean)
- [`LinearQuerySynthesis/Refined/GadgetReg.lean`](../LinearQuerySynthesis/Refined/GadgetReg.lean)
- [`LinearQuerySynthesis/Refined/Gadgets.lean`](../LinearQuerySynthesis/Refined/Gadgets.lean)
- [`LinearQuerySynthesis/Refined/GateCount.lean`](../LinearQuerySynthesis/Refined/GateCount.lean)
- [`LinearQuerySynthesis/Refined/Gauss.lean`](../LinearQuerySynthesis/Refined/Gauss.lean)
- [`LinearQuerySynthesis/Refined/GenAll.lean`](../LinearQuerySynthesis/Refined/GenAll.lean)
- [`LinearQuerySynthesis/Refined/GenAsm.lean`](../LinearQuerySynthesis/Refined/GenAsm.lean)
- [`LinearQuerySynthesis/Refined/GenChild.lean`](../LinearQuerySynthesis/Refined/GenChild.lean)
- [`LinearQuerySynthesis/Refined/GenChol.lean`](../LinearQuerySynthesis/Refined/GenChol.lean)
- [`LinearQuerySynthesis/Refined/GenColS.lean`](../LinearQuerySynthesis/Refined/GenColS.lean)
- [`LinearQuerySynthesis/Refined/GenCostA1.lean`](../LinearQuerySynthesis/Refined/GenCostA1.lean)
- [`LinearQuerySynthesis/Refined/GenCostA5.lean`](../LinearQuerySynthesis/Refined/GenCostA5.lean)
- [`LinearQuerySynthesis/Refined/GenCostAll.lean`](../LinearQuerySynthesis/Refined/GenCostAll.lean)
- [`LinearQuerySynthesis/Refined/GenCostG.lean`](../LinearQuerySynthesis/Refined/GenCostG.lean)
- [`LinearQuerySynthesis/Refined/GenCostT.lean`](../LinearQuerySynthesis/Refined/GenCostT.lean)
- [`LinearQuerySynthesis/Refined/GenDec.lean`](../LinearQuerySynthesis/Refined/GenDec.lean)
- [`LinearQuerySynthesis/Refined/GenFirst.lean`](../LinearQuerySynthesis/Refined/GenFirst.lean)
- [`LinearQuerySynthesis/Refined/GenLevel.lean`](../LinearQuerySynthesis/Refined/GenLevel.lean)
- [`LinearQuerySynthesis/Refined/GenParA.lean`](../LinearQuerySynthesis/Refined/GenParA.lean)
- [`LinearQuerySynthesis/Refined/GenParB.lean`](../LinearQuerySynthesis/Refined/GenParB.lean)
- [`LinearQuerySynthesis/Refined/GenParC.lean`](../LinearQuerySynthesis/Refined/GenParC.lean)
- [`LinearQuerySynthesis/Refined/GenParD.lean`](../LinearQuerySynthesis/Refined/GenParD.lean)
- [`LinearQuerySynthesis/Refined/GenParE.lean`](../LinearQuerySynthesis/Refined/GenParE.lean)
- [`LinearQuerySynthesis/Refined/GenParF.lean`](../LinearQuerySynthesis/Refined/GenParF.lean)
- [`LinearQuerySynthesis/Refined/GenParG.lean`](../LinearQuerySynthesis/Refined/GenParG.lean)
- [`LinearQuerySynthesis/Refined/GenParH.lean`](../LinearQuerySynthesis/Refined/GenParH.lean)
- [`LinearQuerySynthesis/Refined/GenPhase.lean`](../LinearQuerySynthesis/Refined/GenPhase.lean)
- [`LinearQuerySynthesis/Refined/GenReloc.lean`](../LinearQuerySynthesis/Refined/GenReloc.lean)
- [`LinearQuerySynthesis/Refined/GenRowS.lean`](../LinearQuerySynthesis/Refined/GenRowS.lean)
- [`LinearQuerySynthesis/Refined/GenSel.lean`](../LinearQuerySynthesis/Refined/GenSel.lean)
- [`LinearQuerySynthesis/Refined/GenSepA.lean`](../LinearQuerySynthesis/Refined/GenSepA.lean)
- [`LinearQuerySynthesis/Refined/GenSepAll.lean`](../LinearQuerySynthesis/Refined/GenSepAll.lean)
- [`LinearQuerySynthesis/Refined/GenTermS.lean`](../LinearQuerySynthesis/Refined/GenTermS.lean)
- [`LinearQuerySynthesis/Refined/GenTmpl.lean`](../LinearQuerySynthesis/Refined/GenTmpl.lean)
- [`LinearQuerySynthesis/Refined/GenX.lean`](../LinearQuerySynthesis/Refined/GenX.lean)
- [`LinearQuerySynthesis/Refined/GenXCost.lean`](../LinearQuerySynthesis/Refined/GenXCost.lean)
- [`LinearQuerySynthesis/Refined/GradGates.lean`](../LinearQuerySynthesis/Refined/GradGates.lean)
- [`LinearQuerySynthesis/Refined/GridQft.lean`](../LinearQuerySynthesis/Refined/GridQft.lean)
- [`LinearQuerySynthesis/Refined/IvBin.lean`](../LinearQuerySynthesis/Refined/IvBin.lean)
- [`LinearQuerySynthesis/Refined/IvCoef.lean`](../LinearQuerySynthesis/Refined/IvCoef.lean)
- [`LinearQuerySynthesis/Refined/LevelProg.lean`](../LinearQuerySynthesis/Refined/LevelProg.lean)
- [`LinearQuerySynthesis/Refined/LevelSize.lean`](../LinearQuerySynthesis/Refined/LevelSize.lean)
- [`LinearQuerySynthesis/Refined/LinAct.lean`](../LinearQuerySynthesis/Refined/LinAct.lean)
- [`LinearQuerySynthesis/Refined/LinDeg.lean`](../LinearQuerySynthesis/Refined/LinDeg.lean)
- [`LinearQuerySynthesis/Refined/LinMD.lean`](../LinearQuerySynthesis/Refined/LinMD.lean)
- [`LinearQuerySynthesis/Refined/LinMix.lean`](../LinearQuerySynthesis/Refined/LinMix.lean)
- [`LinearQuerySynthesis/Refined/LinPort.lean`](../LinearQuerySynthesis/Refined/LinPort.lean)
- [`LinearQuerySynthesis/Refined/LinSwap.lean`](../LinearQuerySynthesis/Refined/LinSwap.lean)
- [`LinearQuerySynthesis/Refined/LinW.lean`](../LinearQuerySynthesis/Refined/LinW.lean)
- [`LinearQuerySynthesis/Refined/LinX.lean`](../LinearQuerySynthesis/Refined/LinX.lean)
- [`LinearQuerySynthesis/Refined/LvlW.lean`](../LinearQuerySynthesis/Refined/LvlW.lean)
- [`LinearQuerySynthesis/Refined/Numerics.lean`](../LinearQuerySynthesis/Refined/Numerics.lean)
- [`LinearQuerySynthesis/Refined/ParamX.lean`](../LinearQuerySynthesis/Refined/ParamX.lean)
- [`LinearQuerySynthesis/Refined/PermBlk.lean`](../LinearQuerySynthesis/Refined/PermBlk.lean)
- [`LinearQuerySynthesis/Refined/PhaseGradient.lean`](../LinearQuerySynthesis/Refined/PhaseGradient.lean)
- [`LinearQuerySynthesis/Refined/PhaseProg.lean`](../LinearQuerySynthesis/Refined/PhaseProg.lean)
- [`LinearQuerySynthesis/Refined/PrepG1.lean`](../LinearQuerySynthesis/Refined/PrepG1.lean)
- [`LinearQuerySynthesis/Refined/PrepG2.lean`](../LinearQuerySynthesis/Refined/PrepG2.lean)
- [`LinearQuerySynthesis/Refined/PrepGW.lean`](../LinearQuerySynthesis/Refined/PrepGW.lean)
- [`LinearQuerySynthesis/Refined/PrepGW3.lean`](../LinearQuerySynthesis/Refined/PrepGW3.lean)
- [`LinearQuerySynthesis/Refined/PrepGW4.lean`](../LinearQuerySynthesis/Refined/PrepGW4.lean)
- [`LinearQuerySynthesis/Refined/PrepGW5.lean`](../LinearQuerySynthesis/Refined/PrepGW5.lean)
- [`LinearQuerySynthesis/Refined/PrepScr.lean`](../LinearQuerySynthesis/Refined/PrepScr.lean)
- [`LinearQuerySynthesis/Refined/RImpl.lean`](../LinearQuerySynthesis/Refined/RImpl.lean)
- [`LinearQuerySynthesis/Refined/RefCancel.lean`](../LinearQuerySynthesis/Refined/RefCancel.lean)
- [`LinearQuerySynthesis/Refined/RefPrep.lean`](../LinearQuerySynthesis/Refined/RefPrep.lean)
- [`LinearQuerySynthesis/Refined/RowStageP.lean`](../LinearQuerySynthesis/Refined/RowStageP.lean)
- [`LinearQuerySynthesis/Refined/RowW.lean`](../LinearQuerySynthesis/Refined/RowW.lean)
- [`LinearQuerySynthesis/Refined/SelEval.lean`](../LinearQuerySynthesis/Refined/SelEval.lean)
- [`LinearQuerySynthesis/Refined/SelFix.lean`](../LinearQuerySynthesis/Refined/SelFix.lean)
- [`LinearQuerySynthesis/Refined/SelPerm.lean`](../LinearQuerySynthesis/Refined/SelPerm.lean)
- [`LinearQuerySynthesis/Refined/SelProg.lean`](../LinearQuerySynthesis/Refined/SelProg.lean)
- [`LinearQuerySynthesis/Refined/SelRange.lean`](../LinearQuerySynthesis/Refined/SelRange.lean)
- [`LinearQuerySynthesis/Refined/SelVal.lean`](../LinearQuerySynthesis/Refined/SelVal.lean)
- [`LinearQuerySynthesis/Refined/StageBd.lean`](../LinearQuerySynthesis/Refined/StageBd.lean)
- [`LinearQuerySynthesis/Refined/StageCoef.lean`](../LinearQuerySynthesis/Refined/StageCoef.lean)
- [`LinearQuerySynthesis/Refined/StageLoc.lean`](../LinearQuerySynthesis/Refined/StageLoc.lean)
- [`LinearQuerySynthesis/Refined/StageProg.lean`](../LinearQuerySynthesis/Refined/StageProg.lean)
- [`LinearQuerySynthesis/Refined/StageX.lean`](../LinearQuerySynthesis/Refined/StageX.lean)
- [`LinearQuerySynthesis/Refined/StgW1.lean`](../LinearQuerySynthesis/Refined/StgW1.lean)
- [`LinearQuerySynthesis/Refined/StgW2.lean`](../LinearQuerySynthesis/Refined/StgW2.lean)
- [`LinearQuerySynthesis/Refined/StgW3.lean`](../LinearQuerySynthesis/Refined/StgW3.lean)
- [`LinearQuerySynthesis/Refined/StgW4.lean`](../LinearQuerySynthesis/Refined/StgW4.lean)
- [`LinearQuerySynthesis/Refined/StgW5.lean`](../LinearQuerySynthesis/Refined/StgW5.lean)
- [`LinearQuerySynthesis/Refined/TermStage.lean`](../LinearQuerySynthesis/Refined/TermStage.lean)
- [`LinearQuerySynthesis/Refined/TermW.lean`](../LinearQuerySynthesis/Refined/TermW.lean)
- [`LinearQuerySynthesis/Refined/TermX.lean`](../LinearQuerySynthesis/Refined/TermX.lean)
- [`LinearQuerySynthesis/Refined/TrmW1.lean`](../LinearQuerySynthesis/Refined/TrmW1.lean)
- [`LinearQuerySynthesis/Refined/TrmW2.lean`](../LinearQuerySynthesis/Refined/TrmW2.lean)
- [`LinearQuerySynthesis/Refined/TrmW3.lean`](../LinearQuerySynthesis/Refined/TrmW3.lean)
- [`LinearQuerySynthesis/Refined/TrmW4.lean`](../LinearQuerySynthesis/Refined/TrmW4.lean)
- [`LinearQuerySynthesis/Refined/TrmW5.lean`](../LinearQuerySynthesis/Refined/TrmW5.lean)
- [`LinearQuerySynthesis/Refined/WireAddr.lean`](../LinearQuerySynthesis/Refined/WireAddr.lean)
- [`LinearQuerySynthesis/Refined/WireColO.lean`](../LinearQuerySynthesis/Refined/WireColO.lean)
- [`LinearQuerySynthesis/Refined/WireColP.lean`](../LinearQuerySynthesis/Refined/WireColP.lean)
- [`LinearQuerySynthesis/Refined/WireFull.lean`](../LinearQuerySynthesis/Refined/WireFull.lean)
- [`LinearQuerySynthesis/Refined/WireOracle.lean`](../LinearQuerySynthesis/Refined/WireOracle.lean)
- [`LinearQuerySynthesis/Refined/WirePermP.lean`](../LinearQuerySynthesis/Refined/WirePermP.lean)
- [`LinearQuerySynthesis/Refined/WireProg.lean`](../LinearQuerySynthesis/Refined/WireProg.lean)
- [`LinearQuerySynthesis/Refined/WireRowP.lean`](../LinearQuerySynthesis/Refined/WireRowP.lean)
- [`LinearQuerySynthesis/Refined/WireTerm.lean`](../LinearQuerySynthesis/Refined/WireTerm.lean)
- [`LinearQuerySynthesis/Refined/WireTop.lean`](../LinearQuerySynthesis/Refined/WireTop.lean)
- [`LinearQuerySynthesis/Refined/WordX.lean`](../LinearQuerySynthesis/Refined/WordX.lean)
- [`LinearQuerySynthesis/Refined/WriteCost.lean`](../LinearQuerySynthesis/Refined/WriteCost.lean)
- [`LinearQuerySynthesis/Refined/XCompose.lean`](../LinearQuerySynthesis/Refined/XCompose.lean)

</details>

<details>
<summary>Uniform generation and indexed costs</summary>

- [`LinearQuerySynthesis/Consistency/DeterministicGeneration/CampW11aa/G5b.lean`](../LinearQuerySynthesis/Consistency/DeterministicGeneration/CampW11aa/G5b.lean)
- [`LinearQuerySynthesis/Consistency/DeterministicGeneration/Generator.lean`](../LinearQuerySynthesis/Consistency/DeterministicGeneration/Generator.lean)
- [`LinearQuerySynthesis/Consistency/Generation/Camp/D4/ExactSize.lean`](../LinearQuerySynthesis/Consistency/Generation/Camp/D4/ExactSize.lean)
- [`LinearQuerySynthesis/Consistency/UniformQGen/D3/D3Final.lean`](../LinearQuerySynthesis/Consistency/UniformQGen/D3/D3Final.lean)
- [`LinearQuerySynthesis/Consistency/UniformQGen/D3/Statements.lean`](../LinearQuerySynthesis/Consistency/UniformQGen/D3/Statements.lean)
- [`LinearQuerySynthesis/Consistency/UniformQGen/D3/U8.lean`](../LinearQuerySynthesis/Consistency/UniformQGen/D3/U8.lean)
- [`LinearQuerySynthesis/Consistency/UniformQGen/W3j/U5Inst.lean`](../LinearQuerySynthesis/Consistency/UniformQGen/W3j/U5Inst.lean)
- [`LinearQuerySynthesis/Gen/CompileAll.lean`](../LinearQuerySynthesis/Gen/CompileAll.lean)
- [`LinearQuerySynthesis/Gen/QOracleC.lean`](../LinearQuerySynthesis/Gen/QOracleC.lean)

</details>

<details>
<summary>Connections between circuit, compiler and mathematical statements</summary>

- [`LinearQuerySynthesis/Consistency/AddressBuffer.lean`](../LinearQuerySynthesis/Consistency/AddressBuffer.lean)
- [`LinearQuerySynthesis/Consistency/AddressWires.lean`](../LinearQuerySynthesis/Consistency/AddressWires.lean)
- [`LinearQuerySynthesis/Consistency/BitCircBasics.lean`](../LinearQuerySynthesis/Consistency/BitCircBasics.lean)
- [`LinearQuerySynthesis/Consistency/BitCircInputs.lean`](../LinearQuerySynthesis/Consistency/BitCircInputs.lean)
- [`LinearQuerySynthesis/Consistency/BitEvaluationCost.lean`](../LinearQuerySynthesis/Consistency/BitEvaluationCost.lean)
- [`LinearQuerySynthesis/Consistency/BlockRz.lean`](../LinearQuerySynthesis/Consistency/BlockRz.lean)
- [`LinearQuerySynthesis/Consistency/BufferWires.lean`](../LinearQuerySynthesis/Consistency/BufferWires.lean)
- [`LinearQuerySynthesis/Consistency/CircuitWidthO.lean`](../LinearQuerySynthesis/Consistency/CircuitWidthO.lean)
- [`LinearQuerySynthesis/Consistency/CitedEndpoints.lean`](../LinearQuerySynthesis/Consistency/CitedEndpoints.lean)
- [`LinearQuerySynthesis/Consistency/CitedEndpointsRz.lean`](../LinearQuerySynthesis/Consistency/CitedEndpointsRz.lean)
- [`LinearQuerySynthesis/Consistency/CitedExplicit.lean`](../LinearQuerySynthesis/Consistency/CitedExplicit.lean)
- [`LinearQuerySynthesis/Consistency/CitedIntervalExplicit.lean`](../LinearQuerySynthesis/Consistency/CitedIntervalExplicit.lean)
- [`LinearQuerySynthesis/Consistency/CitedMulAddMain.lean`](../LinearQuerySynthesis/Consistency/CitedMulAddMain.lean)
- [`LinearQuerySynthesis/Consistency/CitedNineQuarters.lean`](../LinearQuerySynthesis/Consistency/CitedNineQuarters.lean)
- [`LinearQuerySynthesis/Consistency/CitedPublished.lean`](../LinearQuerySynthesis/Consistency/CitedPublished.lean)
- [`LinearQuerySynthesis/Consistency/CitedSlc.lean`](../LinearQuerySynthesis/Consistency/CitedSlc.lean)
- [`LinearQuerySynthesis/Consistency/CitedSources.lean`](../LinearQuerySynthesis/Consistency/CitedSources.lean)
- [`LinearQuerySynthesis/Consistency/CitedStatements.lean`](../LinearQuerySynthesis/Consistency/CitedStatements.lean)
- [`LinearQuerySynthesis/Consistency/CitedU5.lean`](../LinearQuerySynthesis/Consistency/CitedU5.lean)
- [`LinearQuerySynthesis/Consistency/CitedU6.lean`](../LinearQuerySynthesis/Consistency/CitedU6.lean)
- [`LinearQuerySynthesis/Consistency/CitedU7.lean`](../LinearQuerySynthesis/Consistency/CitedU7.lean)
- [`LinearQuerySynthesis/Consistency/ClosedMixing.lean`](../LinearQuerySynthesis/Consistency/ClosedMixing.lean)
- [`LinearQuerySynthesis/Consistency/DenseGenerator.lean`](../LinearQuerySynthesis/Consistency/DenseGenerator.lean)
- [`LinearQuerySynthesis/Consistency/DenseWireBound.lean`](../LinearQuerySynthesis/Consistency/DenseWireBound.lean)
- [`LinearQuerySynthesis/Consistency/DesignatedRegisters.lean`](../LinearQuerySynthesis/Consistency/DesignatedRegisters.lean)
- [`LinearQuerySynthesis/Consistency/DeterministicQuantum/QueriedGenerator.lean`](../LinearQuerySynthesis/Consistency/DeterministicQuantum/QueriedGenerator.lean)
- [`LinearQuerySynthesis/Consistency/ElementaryGateBound.lean`](../LinearQuerySynthesis/Consistency/ElementaryGateBound.lean)
- [`LinearQuerySynthesis/Consistency/ElementaryMainR.lean`](../LinearQuerySynthesis/Consistency/ElementaryMainR.lean)
- [`LinearQuerySynthesis/Consistency/ElementaryPromises.lean`](../LinearQuerySynthesis/Consistency/ElementaryPromises.lean)
- [`LinearQuerySynthesis/Consistency/ElementaryQueryCost.lean`](../LinearQuerySynthesis/Consistency/ElementaryQueryCost.lean)
- [`LinearQuerySynthesis/Consistency/ElementaryQueryEval.lean`](../LinearQuerySynthesis/Consistency/ElementaryQueryEval.lean)
- [`LinearQuerySynthesis/Consistency/EmissionBound.lean`](../LinearQuerySynthesis/Consistency/EmissionBound.lean)
- [`LinearQuerySynthesis/Consistency/FieldGcd.lean`](../LinearQuerySynthesis/Consistency/FieldGcd.lean)
- [`LinearQuerySynthesis/Consistency/FieldGcdC.lean`](../LinearQuerySynthesis/Consistency/FieldGcdC.lean)
- [`LinearQuerySynthesis/Consistency/FieldGcdD.lean`](../LinearQuerySynthesis/Consistency/FieldGcdD.lean)
- [`LinearQuerySynthesis/Consistency/FixedPHeader.lean`](../LinearQuerySynthesis/Consistency/FixedPHeader.lean)
- [`LinearQuerySynthesis/Consistency/FixedPJoint.lean`](../LinearQuerySynthesis/Consistency/FixedPJoint.lean)
- [`LinearQuerySynthesis/Consistency/FlagCoefficients.lean`](../LinearQuerySynthesis/Consistency/FlagCoefficients.lean)
- [`LinearQuerySynthesis/Consistency/FlaggedBoundF.lean`](../LinearQuerySynthesis/Consistency/FlaggedBoundF.lean)
- [`LinearQuerySynthesis/Consistency/FlaggedBuildF.lean`](../LinearQuerySynthesis/Consistency/FlaggedBuildF.lean)
- [`LinearQuerySynthesis/Consistency/FlaggedTermF.lean`](../LinearQuerySynthesis/Consistency/FlaggedTermF.lean)
- [`LinearQuerySynthesis/Consistency/FlaggedTermFElem.lean`](../LinearQuerySynthesis/Consistency/FlaggedTermFElem.lean)
- [`LinearQuerySynthesis/Consistency/GateBoundRz.lean`](../LinearQuerySynthesis/Consistency/GateBoundRz.lean)
- [`LinearQuerySynthesis/Consistency/GenA2Chain.lean`](../LinearQuerySynthesis/Consistency/GenA2Chain.lean)
- [`LinearQuerySynthesis/Consistency/GenA2Corr.lean`](../LinearQuerySynthesis/Consistency/GenA2Corr.lean)
- [`LinearQuerySynthesis/Consistency/GenA2ExCmpW.lean`](../LinearQuerySynthesis/Consistency/GenA2ExCmpW.lean)
- [`LinearQuerySynthesis/Consistency/GenA2Statements.lean`](../LinearQuerySynthesis/Consistency/GenA2Statements.lean)
- [`LinearQuerySynthesis/Consistency/GenA2Top.lean`](../LinearQuerySynthesis/Consistency/GenA2Top.lean)
- [`LinearQuerySynthesis/Consistency/GenA2TopG.lean`](../LinearQuerySynthesis/Consistency/GenA2TopG.lean)
- [`LinearQuerySynthesis/Consistency/GenA2U2Acc.lean`](../LinearQuerySynthesis/Consistency/GenA2U2Acc.lean)
- [`LinearQuerySynthesis/Consistency/GenA2U2Att.lean`](../LinearQuerySynthesis/Consistency/GenA2U2Att.lean)
- [`LinearQuerySynthesis/Consistency/GenA2U2Cost.lean`](../LinearQuerySynthesis/Consistency/GenA2U2Cost.lean)
- [`LinearQuerySynthesis/Consistency/GenA2U5aChain.lean`](../LinearQuerySynthesis/Consistency/GenA2U5aChain.lean)
- [`LinearQuerySynthesis/Consistency/GenA2U5aNum.lean`](../LinearQuerySynthesis/Consistency/GenA2U5aNum.lean)
- [`LinearQuerySynthesis/Consistency/HouseCircuit.lean`](../LinearQuerySynthesis/Consistency/HouseCircuit.lean)
- [`LinearQuerySynthesis/Consistency/HouseHH1.lean`](../LinearQuerySynthesis/Consistency/HouseHH1.lean)
- [`LinearQuerySynthesis/Consistency/HouseHH2e.lean`](../LinearQuerySynthesis/Consistency/HouseHH2e.lean)
- [`LinearQuerySynthesis/Consistency/HouseMain.lean`](../LinearQuerySynthesis/Consistency/HouseMain.lean)
- [`LinearQuerySynthesis/Consistency/HouseQRCostMain.lean`](../LinearQuerySynthesis/Consistency/HouseQRCostMain.lean)
- [`LinearQuerySynthesis/Consistency/HouseQRRun.lean`](../LinearQuerySynthesis/Consistency/HouseQRRun.lean)
- [`LinearQuerySynthesis/Consistency/HouseQRRunGen.lean`](../LinearQuerySynthesis/Consistency/HouseQRRunGen.lean)
- [`LinearQuerySynthesis/Consistency/InputPromise.lean`](../LinearQuerySynthesis/Consistency/InputPromise.lean)
- [`LinearQuerySynthesis/Consistency/InputPromiseCore.lean`](../LinearQuerySynthesis/Consistency/InputPromiseCore.lean)
- [`LinearQuerySynthesis/Consistency/IntervalF1.lean`](../LinearQuerySynthesis/Consistency/IntervalF1.lean)
- [`LinearQuerySynthesis/Consistency/IntervalF2.lean`](../LinearQuerySynthesis/Consistency/IntervalF2.lean)
- [`LinearQuerySynthesis/Consistency/IntervalPrepConclusion.lean`](../LinearQuerySynthesis/Consistency/IntervalPrepConclusion.lean)
- [`LinearQuerySynthesis/Consistency/IntervalPrepExactGates.lean`](../LinearQuerySynthesis/Consistency/IntervalPrepExactGates.lean)
- [`LinearQuerySynthesis/Consistency/LargeFractionCols.lean`](../LinearQuerySynthesis/Consistency/LargeFractionCols.lean)
- [`LinearQuerySynthesis/Consistency/LargeFractionP1.lean`](../LinearQuerySynthesis/Consistency/LargeFractionP1.lean)
- [`LinearQuerySynthesis/Consistency/LargeFractionP2Fix.lean`](../LinearQuerySynthesis/Consistency/LargeFractionP2Fix.lean)
- [`LinearQuerySynthesis/Consistency/LargeFractionP3.lean`](../LinearQuerySynthesis/Consistency/LargeFractionP3.lean)
- [`LinearQuerySynthesis/Consistency/LargeFractionP4Val.lean`](../LinearQuerySynthesis/Consistency/LargeFractionP4Val.lean)
- [`LinearQuerySynthesis/Consistency/LargeFractionP5.lean`](../LinearQuerySynthesis/Consistency/LargeFractionP5.lean)
- [`LinearQuerySynthesis/Consistency/LargeFractionRows.lean`](../LinearQuerySynthesis/Consistency/LargeFractionRows.lean)
- [`LinearQuerySynthesis/Consistency/LargeFractionScan.lean`](../LinearQuerySynthesis/Consistency/LargeFractionScan.lean)
- [`LinearQuerySynthesis/Consistency/LinCorL.lean`](../LinearQuerySynthesis/Consistency/LinCorL.lean)
- [`LinearQuerySynthesis/Consistency/LinDecL.lean`](../LinearQuerySynthesis/Consistency/LinDecL.lean)
- [`LinearQuerySynthesis/Consistency/LinDgL.lean`](../LinearQuerySynthesis/Consistency/LinDgL.lean)
- [`LinearQuerySynthesis/Consistency/LinDgLProg.lean`](../LinearQuerySynthesis/Consistency/LinDgLProg.lean)
- [`LinearQuerySynthesis/Consistency/LinGeneric.lean`](../LinearQuerySynthesis/Consistency/LinGeneric.lean)
- [`LinearQuerySynthesis/Consistency/LinPhLCore.lean`](../LinearQuerySynthesis/Consistency/LinPhLCore.lean)
- [`LinearQuerySynthesis/Consistency/LinStatements.lean`](../LinearQuerySynthesis/Consistency/LinStatements.lean)
- [`LinearQuerySynthesis/Consistency/LinUdL.lean`](../LinearQuerySynthesis/Consistency/LinUdL.lean)
- [`LinearQuerySynthesis/Consistency/MinorCov/DenseLinIBCGen.lean`](../LinearQuerySynthesis/Consistency/MinorCov/DenseLinIBCGen.lean)
- [`LinearQuerySynthesis/Consistency/MinorCov/HouseElemOracle.lean`](../LinearQuerySynthesis/Consistency/MinorCov/HouseElemOracle.lean)
- [`LinearQuerySynthesis/Consistency/MinorCov/IntervalLinElem.lean`](../LinearQuerySynthesis/Consistency/MinorCov/IntervalLinElem.lean)
- [`LinearQuerySynthesis/Consistency/MixingPublished.lean`](../LinearQuerySynthesis/Consistency/MixingPublished.lean)
- [`LinearQuerySynthesis/Consistency/MixingU1.lean`](../LinearQuerySynthesis/Consistency/MixingU1.lean)
- [`LinearQuerySynthesis/Consistency/MixingU2.lean`](../LinearQuerySynthesis/Consistency/MixingU2.lean)
- [`LinearQuerySynthesis/Consistency/MixingU3.lean`](../LinearQuerySynthesis/Consistency/MixingU3.lean)
- [`LinearQuerySynthesis/Consistency/MixingU4.lean`](../LinearQuerySynthesis/Consistency/MixingU4.lean)
- [`LinearQuerySynthesis/Consistency/MixingU5.lean`](../LinearQuerySynthesis/Consistency/MixingU5.lean)
- [`LinearQuerySynthesis/Consistency/MixingU6.lean`](../LinearQuerySynthesis/Consistency/MixingU6.lean)
- [`LinearQuerySynthesis/Consistency/MixingU7.lean`](../LinearQuerySynthesis/Consistency/MixingU7.lean)
- [`LinearQuerySynthesis/Consistency/OptionRA1Endpoint.lean`](../LinearQuerySynthesis/Consistency/OptionRA1Endpoint.lean)
- [`LinearQuerySynthesis/Consistency/PhaseCoeffsC.lean`](../LinearQuerySynthesis/Consistency/PhaseCoeffsC.lean)
- [`LinearQuerySynthesis/Consistency/PhaseGridFrequencies.lean`](../LinearQuerySynthesis/Consistency/PhaseGridFrequencies.lean)
- [`LinearQuerySynthesis/Consistency/PhaseWitness.lean`](../LinearQuerySynthesis/Consistency/PhaseWitness.lean)
- [`LinearQuerySynthesis/Consistency/CoefficientPrecision.lean`](../LinearQuerySynthesis/Consistency/CoefficientPrecision.lean)
- [`LinearQuerySynthesis/Consistency/PromiseA2AddressWires.lean`](../LinearQuerySynthesis/Consistency/PromiseA2AddressWires.lean)
- [`LinearQuerySynthesis/Consistency/PromiseA2Ends.lean`](../LinearQuerySynthesis/Consistency/PromiseA2Ends.lean)
- [`LinearQuerySynthesis/Consistency/PromiseAddrLeafW.lean`](../LinearQuerySynthesis/Consistency/PromiseAddrLeafW.lean)
- [`LinearQuerySynthesis/Consistency/PromiseBaseB.lean`](../LinearQuerySynthesis/Consistency/PromiseBaseB.lean)
- [`LinearQuerySynthesis/Consistency/PromiseBaseC.lean`](../LinearQuerySynthesis/Consistency/PromiseBaseC.lean)
- [`LinearQuerySynthesis/Consistency/PromiseChainW.lean`](../LinearQuerySynthesis/Consistency/PromiseChainW.lean)
- [`LinearQuerySynthesis/Consistency/PromiseChecks.lean`](../LinearQuerySynthesis/Consistency/PromiseChecks.lean)
- [`LinearQuerySynthesis/Consistency/PromiseCircW.lean`](../LinearQuerySynthesis/Consistency/PromiseCircW.lean)
- [`LinearQuerySynthesis/Consistency/PromiseD2W.lean`](../LinearQuerySynthesis/Consistency/PromiseD2W.lean)
- [`LinearQuerySynthesis/Consistency/PromiseQTreeW.lean`](../LinearQuerySynthesis/Consistency/PromiseQTreeW.lean)
- [`LinearQuerySynthesis/Consistency/PromiseTCircuitWidthO.lean`](../LinearQuerySynthesis/Consistency/PromiseTCircuitWidthO.lean)
- [`LinearQuerySynthesis/Consistency/PromiseTCleanBit.lean`](../LinearQuerySynthesis/Consistency/PromiseTCleanBit.lean)
- [`LinearQuerySynthesis/Consistency/PromiseTDesignatedRegisters.lean`](../LinearQuerySynthesis/Consistency/PromiseTDesignatedRegisters.lean)
- [`LinearQuerySynthesis/Consistency/PromiseTElemMainE.lean`](../LinearQuerySynthesis/Consistency/PromiseTElemMainE.lean)
- [`LinearQuerySynthesis/Consistency/PromiseTEvalDyadic.lean`](../LinearQuerySynthesis/Consistency/PromiseTEvalDyadic.lean)
- [`LinearQuerySynthesis/Consistency/PromiseTEvalMain.lean`](../LinearQuerySynthesis/Consistency/PromiseTEvalMain.lean)
- [`LinearQuerySynthesis/Consistency/PromiseTMainTheorem.lean`](../LinearQuerySynthesis/Consistency/PromiseTMainTheorem.lean)
- [`LinearQuerySynthesis/Consistency/PromiseTol.lean`](../LinearQuerySynthesis/Consistency/PromiseTol.lean)
- [`LinearQuerySynthesis/Consistency/RefinedQubitCount.lean`](../LinearQuerySynthesis/Consistency/RefinedQubitCount.lean)
- [`LinearQuerySynthesis/Consistency/QueryEvalUncond.lean`](../LinearQuerySynthesis/Consistency/QueryEvalUncond.lean)
- [`LinearQuerySynthesis/Consistency/RImplAdjoint.lean`](../LinearQuerySynthesis/Consistency/RImplAdjoint.lean)
- [`LinearQuerySynthesis/Consistency/RefTwiceEndpoint.lean`](../LinearQuerySynthesis/Consistency/RefTwiceEndpoint.lean)
- [`LinearQuerySynthesis/Consistency/RefTwiceIdeal.lean`](../LinearQuerySynthesis/Consistency/RefTwiceIdeal.lean)
- [`LinearQuerySynthesis/Consistency/RefTwiceLevel.lean`](../LinearQuerySynthesis/Consistency/RefTwiceLevel.lean)
- [`LinearQuerySynthesis/Consistency/RefTwiceLiftM.lean`](../LinearQuerySynthesis/Consistency/RefTwiceLiftM.lean)
- [`LinearQuerySynthesis/Consistency/RefTwiceStage.lean`](../LinearQuerySynthesis/Consistency/RefTwiceStage.lean)
- [`LinearQuerySynthesis/Consistency/ReferenceTwice.lean`](../LinearQuerySynthesis/Consistency/ReferenceTwice.lean)
- [`LinearQuerySynthesis/Consistency/RowLayout/W5bh/Row.lean`](../LinearQuerySynthesis/Consistency/RowLayout/W5bh/Row.lean)
- [`LinearQuerySynthesis/Consistency/RowSelectionRule.lean`](../LinearQuerySynthesis/Consistency/RowSelectionRule.lean)
- [`LinearQuerySynthesis/Consistency/RzGenEquiv.lean`](../LinearQuerySynthesis/Consistency/RzGenEquiv.lean)
- [`LinearQuerySynthesis/Consistency/ScanColumns.lean`](../LinearQuerySynthesis/Consistency/ScanColumns.lean)
- [`LinearQuerySynthesis/Consistency/ScanGates.lean`](../LinearQuerySynthesis/Consistency/ScanGates.lean)
- [`LinearQuerySynthesis/Consistency/StrongFieldStage.lean`](../LinearQuerySynthesis/Consistency/StrongFieldStage.lean)
- [`LinearQuerySynthesis/Consistency/StrongFlaggedStage.lean`](../LinearQuerySynthesis/Consistency/StrongFlaggedStage.lean)
- [`LinearQuerySynthesis/Consistency/StrongHouse.lean`](../LinearQuerySynthesis/Consistency/StrongHouse.lean)
- [`LinearQuerySynthesis/Consistency/StrongHouseCost.lean`](../LinearQuerySynthesis/Consistency/StrongHouseCost.lean)
- [`LinearQuerySynthesis/Consistency/StrongHouseRun.lean`](../LinearQuerySynthesis/Consistency/StrongHouseRun.lean)
- [`LinearQuerySynthesis/Consistency/StrongInterval.lean`](../LinearQuerySynthesis/Consistency/StrongInterval.lean)
- [`LinearQuerySynthesis/Consistency/StrongIntervalCols.lean`](../LinearQuerySynthesis/Consistency/StrongIntervalCols.lean)
- [`LinearQuerySynthesis/Consistency/StrongLfRows.lean`](../LinearQuerySynthesis/Consistency/StrongLfRows.lean)
- [`LinearQuerySynthesis/Consistency/StrongLinQuartic.lean`](../LinearQuerySynthesis/Consistency/StrongLinQuartic.lean)
- [`LinearQuerySynthesis/Consistency/StrongMixing.lean`](../LinearQuerySynthesis/Consistency/StrongMixing.lean)
- [`LinearQuerySynthesis/Consistency/StrongPromiseLeaf.lean`](../LinearQuerySynthesis/Consistency/StrongPromiseLeaf.lean)
- [`LinearQuerySynthesis/Consistency/StrongTerminal.lean`](../LinearQuerySynthesis/Consistency/StrongTerminal.lean)
- [`LinearQuerySynthesis/Consistency/TableOneForms.lean`](../LinearQuerySynthesis/Consistency/TableOneForms.lean)
- [`LinearQuerySynthesis/Consistency/TerminalPrep/TW13/Leaf.lean`](../LinearQuerySynthesis/Consistency/TerminalPrep/TW13/Leaf.lean)
- [`LinearQuerySynthesis/Consistency/TerminalStage.lean`](../LinearQuerySynthesis/Consistency/TerminalStage.lean)
- [`LinearQuerySynthesis/Consistency/UniformDBridge.lean`](../LinearQuerySynthesis/Consistency/UniformDBridge.lean)
- [`LinearQuerySynthesis/Consistency/VMWPolyTimeGen.lean`](../LinearQuerySynthesis/Consistency/VMWPolyTimeGen.lean)
- [`LinearQuerySynthesis/Consistency/WireEvaluation.lean`](../LinearQuerySynthesis/Consistency/WireEvaluation.lean)

</details>

<details>
<summary>Randomised synthesis and shared results</summary>

- [`LinearQuerySynthesis/Consistency/ElemJ1Amp3.lean`](../LinearQuerySynthesis/Consistency/ElemJ1Amp3.lean)
- [`LinearQuerySynthesis/Consistency/ElemJ1LevelRE.lean`](../LinearQuerySynthesis/Consistency/ElemJ1LevelRE.lean)
- [`LinearQuerySynthesis/Consistency/ElemJ1V5Bridge.lean`](../LinearQuerySynthesis/Consistency/ElemJ1V5Bridge.lean)
- [`LinearQuerySynthesis/Consistency/ElemJ1V7.lean`](../LinearQuerySynthesis/Consistency/ElemJ1V7.lean)
- [`LinearQuerySynthesis/Consistency/ElemJ1V7Cor.lean`](../LinearQuerySynthesis/Consistency/ElemJ1V7Cor.lean)
- [`LinearQuerySynthesis/Consistency/ElemJ1V7Main.lean`](../LinearQuerySynthesis/Consistency/ElemJ1V7Main.lean)
- [`LinearQuerySynthesis/Consistency/ElemJ1V7SU.lean`](../LinearQuerySynthesis/Consistency/ElemJ1V7SU.lean)
- [`LinearQuerySynthesis/Consistency/ElemJ1WrapF.lean`](../LinearQuerySynthesis/Consistency/ElemJ1WrapF.lean)
- [`LinearQuerySynthesis/Consistency/ElementaryPhysicalReadout.lean`](../LinearQuerySynthesis/Consistency/ElementaryPhysicalReadout.lean)
- [`LinearQuerySynthesis/Consistency/MixingBridge/CliffordT2Q.lean`](../LinearQuerySynthesis/Consistency/MixingBridge/CliffordT2Q.lean)
- [`LinearQuerySynthesis/Consistency/MixingBridge/MixingClosure.lean`](../LinearQuerySynthesis/Consistency/MixingBridge/MixingClosure.lean)
- [`LinearQuerySynthesis/Consistency/SharpPairedEndpoints.lean`](../LinearQuerySynthesis/Consistency/SharpPairedEndpoints.lean)
- [`LinearQuerySynthesis/Consistency/SubcubicAssemble.lean`](../LinearQuerySynthesis/Consistency/SubcubicAssemble.lean)
- [`LinearQuerySynthesis/Consistency/SubcubicCounts/MCount.lean`](../LinearQuerySynthesis/Consistency/SubcubicCounts/MCount.lean)
- [`LinearQuerySynthesis/Consistency/SubcubicEnvelope.lean`](../LinearQuerySynthesis/Consistency/SubcubicEnvelope.lean)
- [`LinearQuerySynthesis/Consistency/SubcubicHeader.lean`](../LinearQuerySynthesis/Consistency/SubcubicHeader.lean)
- [`LinearQuerySynthesis/Consistency/SubcubicHeader/File.lean`](../LinearQuerySynthesis/Consistency/SubcubicHeader/File.lean)
- [`LinearQuerySynthesis/Consistency/SubcubicLevel.lean`](../LinearQuerySynthesis/Consistency/SubcubicLevel.lean)
- [`LinearQuerySynthesis/Consistency/SubcubicManuscriptCosts.lean`](../LinearQuerySynthesis/Consistency/SubcubicManuscriptCosts.lean)
- [`LinearQuerySynthesis/Consistency/SubcubicManuscriptTol.lean`](../LinearQuerySynthesis/Consistency/SubcubicManuscriptTol.lean)
- [`LinearQuerySynthesis/Consistency/SubcubicOperatorBridge.lean`](../LinearQuerySynthesis/Consistency/SubcubicOperatorBridge.lean)
- [`LinearQuerySynthesis/Consistency/SubcubicSchedule.lean`](../LinearQuerySynthesis/Consistency/SubcubicSchedule.lean)
- [`LinearQuerySynthesis/Consistency/SubcubicWriter/SubcubicJoin/BodyUncond.lean`](../LinearQuerySynthesis/Consistency/SubcubicWriter/SubcubicJoin/BodyUncond.lean)
- [`LinearQuerySynthesis/Consistency/SubcubicWriter/W5o/KOutT.lean`](../LinearQuerySynthesis/Consistency/SubcubicWriter/W5o/KOutT.lean)
- [`LinearQuerySynthesis/Consistency/SubcubicWriter/W5w/G6Final.lean`](../LinearQuerySynthesis/Consistency/SubcubicWriter/W5w/G6Final.lean)

</details>
