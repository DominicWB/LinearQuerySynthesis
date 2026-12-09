import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aIface
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.G1bIface
import LinearQuerySynthesis.RandomSubcubic.RecordRootFront

set_option autoImplicit false

/-!
# Level-front interface: definitions and twin statements for `ChildFrame.front`

Shared encodings used across the front and body twins: ports `HornerTwin.encPort`, arrays of pin
words `HornerTwin.encAP`, the kernel output table `HornerTwin.kOut`, wire lists `IBC.LP.encL`, gate
lists `TwinRC.encGtL`, and code words `RowsTwin.encBits`.

**Components and delivered proofs.** The front of level `i` is (`RecordRootFront`,
`RecordRootChild`, `RecordRootStage`)
`H.front = (Q.qG ++ WiredScreenStep.gates …) ++ remG … ++ (capG ++ [and capBit pass])` where
* `Q.qG` is the address quotient (`AddressedStep.src`, `WiredPhaseQuot.gates`): statements
  `quot_twin_stmt` and `quotRefs_twin_stmt` below, proved by `quot_twin_pf`
  (`SubcubicWriter/W5u/CompGates.lean`) and `quotRefs_twin_pf`
  (`SubcubicWriter/W5u/CompRefs2.lean`);
* `WiredScreenStep.gates A b grid us V = A.gs b grid us ++ finish`: the phase array
  (`WiredPhase.Layout.numbered`), the Horner and feedback circuits (with `complete_twin'` in
  `SubcubicWriter/W5ai/CompleteMain.lean` and `gate_twin'` in `SubcubicWriter/W5l/Gate.lean`), and
  the guard `WiredScreenGuard.gs` (`guard_twin_ns` and `guard_twin_of_ns` in
  `SubcubicWriter/W5ax/GuardNS.lean`);
* `remG` is the register remainder (`RecordRootRemainder.remG`): `rem_twin_pf`
  (`SubcubicWriter/W5u/CompGates.lean`) and `remPins_twin_pf` (`SubcubicWriter/W5u/CompRefs2.lean`);
* `capG` is the parent cap `WiredArrayCap.gates` on the state matrix (`cap_twin_pf_concrete` and
  `capFlag_twin_pf_concrete` in `SubcubicWriter/W5ax/CapExact.lean`).

The whole-front statements `front_twin_stmt`, `ports_twin_stmt`, and `chosen_twin_stmt` below are
proved respectively by `FrontTwin.FrW.front_checked` (`SubcubicWriter/W5ax/FrontChecked.lean`),
`FrontTwin.PortW.ports_checked` (`SubcubicWriter/W5ay/PhasePorts.lean`), and `chosen_twin_pf`
(`SubcubicWriter/W5ay/PChosen.lean`), alongside `regW_eq_pf` (`SubcubicWriter/W5u/Pure.lean`) for
the register width; together they give the wires read by `RecordLevelBody.levelBody` and the payload
stage: `H.active`, `H.flag`, `H.winner`, `H.fullChild`, `H.chosen`, `H.regW`.

**Cost model.** A twin is a list program with `IBC.LP.IsTwin`, lowered to the indexed bit-cost
machine by `GateTwin.twin_machine` (`SubcubicWriter/W5j/G0Lib.lean`) at cost `work · Kc Z`.

**Constants.** Several let-programs of the front carry constants that do not fit a machine word of
`Z ≤ c (n + log (n+p+r+2) + 1)` bits: `2^(e+1)` of every cap (`WiredOverflow.expr`, `e ≥ n + 10`,
mixing grid `b ≥ 4p`), the division constants `2^d m`, `⌈2^(5d)/m⌉` (for positive `m`), `2^d` of the address
quotient and of the remainder (`d` an address width, polynomial in `n, p`), and the root numerators
`rootRe`, `rootIm` of the phase circuit (`phaseBits` bits). The twins never hold these constants in
machine words: programs are compiled with these constants zeroed and the constant gates are patched
in order from bit lists computed by bit-serial arithmetic. The fit widths below therefore contain no
such constant; the only literal term is `6 u + WiredScreen.gramE e u` (the trace-test constants
`8^(2u)` and `3^(2u) 2^e` of `complete_twin'`), which `front_twin_stmt` inherits.

**Inputs of the front.** The scalar parameters of the level (`frontPub`, supplied precomputed in
registers alongside the remaining body parameters — 64 body scalar arguments in total, and 9
terminal scalar arguments for the terminal runner; computing these scalar arguments from
`C₀, n, p, i` together with the tape-window row length `H.ds.length` — which enters `frontPub` and
depends on the supplied seed tape — including the prime search `SetupPrime.scheduled`, is outside
the charged runner executions), the kernel emission on the heap
(`encGtL K.gs ++ encPort K.W (kOut K)` at `aK`, matching the output format of
`KernelTwin.kernel_twin_proved` in `SubcubicWriter/W5o/KOutT.lean`), and the level's code list on
the heap (`ds.flatMap RowsTwin.encBits` at `aU`; running `KernelTwin.kernel_twin_proved` per level
and transferring the code and kernel producers' outputs into `FrontHeap` at `(aK, aU)` are not
separately compiled or charged inside the body twin or the `ClaimAt` totals). Hypotheses (`FrontOK`):
the recipe's row permutation is the public front permutation (true for `SubcubicFile.recipe` by
`rfl`) and the kernel is certified (`front_count` in `SubcubicCounts/FrontCount.lean` gives it).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

noncomputable section

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

/-! ## Definitions of the level front -/

section Level

variable {C₀ n p i : ℕ}

/-- **The scalar parameters of the front of level `i`**, in this order: `i`, `d = dim (i+1)`, `dim i`,
`s = drop (i+1)`, `W`, `D`, `e = exponent (i+1)`, `exponent i`, `base = cap d W e`, `card i`,
`divisor i`, the quotient width `Q.d`, `C.K`, `C.L`, `C.prime`, `tolerance i + 1`, `mixBits i`,
`testBits i`, `power i`, the layout's `w`, `outW`, `c`, the window `V`, the walk length of level
`i`, the code wires `GateBank.wires`, the code width `K₁ + K₂`, the tape-window row length
`H.ds.length`, the kernel's `k^h`, `W`, `p`, `H.F.K.gs.length`, `w`, the feedback iterations and
grid (`stepIters`, `stepBits`), the candidate word width and the phase word width. -/
def frontPub (H : ChildFrame C₀ n p i (final C₀ n p)) : List ℕ :=
  [i, H.d, dim H.C i, H.C.drop (i + 1), H.W, AssembledBit.D H.C, H.e, exponent C₀ n p i, H.base,
    card H.C i, WiredPhaseAddressIndex.divisor H.C i, H.Q.d, H.C.K, H.C.L, H.C.prime,
    H.C.tolerance i + 1, H.C.mixBits i, H.C.testBits i, power H.C i, H.F.layout.w, H.F.layout.outW,
    H.F.layout.c, H.V, ScheduledBank.steps (scheduled C₀ n p) C₀ i, GateBank.wires H.C i,
    H.C.K₁ + H.C.K₂, H.ds.length, H.F.K.k ^ H.F.K.h, H.F.K.W, H.F.K.p, H.F.K.gs.length, H.F.K.w,
    Exec.stepIters (H.C.tolerance i + 1), Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1),
    WiredRowsFinish.width H.F.layout.w (H.C.mixBits i) (ScheduledBank.steps (scheduled C₀ n p) C₀ i),
    (WiredScreenNumber.Stage.template H.F.layout 0).W]

/-- **The parameters of the front twin**: the public numbers, then the heap addresses of the kernel
emission (`aK`) and of the code list (`aU`). -/
def frontArgs (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) : List ℤ :=
  encL (frontPub H) ++ [(aK : ℤ), (aU : ℤ)]

/-- **The heap of the front**: kernel emission (`KernelTwin.kernel_twin_proved` format) at `aK`,
and the level's codes at `aU`. -/
def FrontHeap (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) (mm : Mem) : Prop :=
  HeapAt mm aK (encGtL H.F.K.gs ++ encPort H.F.K.W (kOut H.F.K)) ∧
    HeapAt mm aU (H.ds.flatMap RowsTwin.encBits)

/-- **What the front twin assumes**: the public front permutation and a certified kernel. -/
structure FrontOK (H : ChildFrame C₀ n p i (final C₀ n p)) : Prop where
  perm : H.recipe.perm = GateFactor.front (final C₀ n p)
  cert : Certified H.F.K

/-- Counts of the front (polynomial in `n, p, r` on legal tapes): codes, products per candidate,
feedback iterations, walk length, code wires and width, phase grid. -/
def frontCnt (H : ChildFrame C₀ n p i (final C₀ n p)) : ℕ :=
  H.ds.length + power H.C i + Exec.stepIters (H.C.tolerance i + 1) +
    ScheduledBank.steps (scheduled C₀ n p) C₀ i + GateBank.wires H.C i + H.C.K + H.C.L + H.C.K₁ +
    H.C.K₂ + 4

/-- The kernel scale: one product wired to two ports (`gate_twin'`) and the kernel cost. -/
def frontKer (H : ChildFrame C₀ n p i (final C₀ n p)) : ℕ :=
  (H.F.K.k ^ H.F.K.h + 1) ^ 2 * (H.F.K.W + 1) + H.F.K.cost

/-- The dimensions of the front. -/
def frontDim (H : ChildFrame C₀ n p i (final C₀ n p)) : ℕ := H.d + H.C.drop (i + 1) + 1

/-- The word widths of the front (each polynomial in `n, p`). -/
def frontWid (H : ChildFrame C₀ n p i (final C₀ n p)) : ℕ :=
  H.W + AssembledBit.D H.C + H.e + exponent C₀ n p i + H.Q.d + (H.C.tolerance i + 1) + H.C.mixBits i +
    H.C.testBits i + H.F.layout.w + H.F.layout.outW + H.F.layout.c + H.V + H.F.K.W + H.F.K.w +
    Exec.stepBits (dim H.C i) (H.C.drop (i + 1)) (H.C.tolerance i + 1) +
    WiredRowsFinish.width H.F.layout.w (H.C.mixBits i) (ScheduledBank.steps (scheduled C₀ n p) C₀ i) +
    (WiredScreenNumber.Stage.template H.F.layout 0).W +
    WiredScreen.width (H.C.drop (i + 1)) (WiredScreen.gramE (H.C.testBits i) (power H.C i)) (power H.C i)
      (WiredScreen.numBits (H.C.testBits i)
        (WiredRowsFinish.width H.F.layout.w (H.C.mixBits i) (ScheduledBank.steps (scheduled C₀ n p) C₀ i))
        H.F.layout.c (power H.C i)) + 1

/-- **The work measure of the front**: the kernel scale enters linearly (times counts), the
dimensions quadratically (times widths); no product of the kernel scale with a dimension. -/
def frontWork (H : ChildFrame C₀ n p i (final C₀ n p)) : ℕ :=
  frontCnt H ^ 4 * (frontKer H + frontDim H ^ 2 * (frontWid H + 1) ^ 4)

/-- The numbers of the front a fit width must cover beyond its work measure. -/
def frontNum (H : ChildFrame C₀ n p i (final C₀ n p)) : ℕ := (frontPub H).sum

/-- The literal part of the fit width (trace-test constants of `complete_twin'`). -/
def frontLit (H : ChildFrame C₀ n p i (final C₀ n p)) : ℕ :=
  6 * power H.C i + WiredScreen.gramE (H.C.testBits i) (power H.C i)

/-- **The ports of the front** read by the level body: the first free wire after the front, the
active bit, the child flag, then the winner word and the child state pins. -/
def portList (H : ChildFrame C₀ n p i (final C₀ n p)) : List ℕ :=
  [H.base + H.front.length, H.active, H.flag] ++ H.winner ++ H.fullChild

/-- The parameter list has 38 entries. -/
theorem frontArgs_length (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) :
    (frontArgs H aK aU).length = 38 := by
  simp only [frontArgs, frontPub, encL, List.length_append, List.length_map, List.length_cons,
    List.length_nil]

end Level

/-! ## The front as a whole (statements for the level body and classical claims) -/

abbrev front_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU : ℕ), FrontOK H →
    IsTwin T 38 (fun xs mm => xs = frontArgs H aK aU ∧ FrontHeap H aK aU mm)
      (fun _ _ => encGtL H.front)
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + C * frontWork H).size + frontLit H + C)

abbrev ports_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU : ℕ), FrontOK H →
    IsTwin T 38 (fun xs mm => xs = frontArgs H aK aU ∧ FrontHeap H aK aU mm)
      (fun _ _ => encL (portList H))
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + C * frontWork H).size + frontLit H + C)

abbrev chosen_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU : ℕ), FrontOK H →
    IsTwin T 38 (fun xs mm => xs = frontArgs H aK aU ∧ FrontHeap H aK aU mm)
      (fun _ _ => encAP H.chosen)
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + C * frontWork H).size + frontLit H + C)


/-! ## Components -/

abbrev quot_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (base d m : ℕ) (ws : List ℕ) (a : ℕ),
    IsTwin T 5 (fun xs mm => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (ws.length : ℤ)] ∧
        HeapAt mm a (encL ws))
      (fun _ _ => encGtL (WiredPhaseQuot.gates base d m ws))
      (fun _ => C * (ws.length + (d + 1) ^ 2))
      (fun _ => (base + 4 * m + ws.length + C * (d + 1) ^ 2).size + C)

abbrev quotRefs_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (base d m B : ℕ) (ws : List ℕ),
    IsTwin T 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (B : ℤ)])
      (fun _ _ => encL (WiredPhaseQuot.refs base d m B ws))
      (fun _ => C * (d + 1) ^ 3)
      (fun _ => (base + 4 * m + B + C * (d + 1) ^ 3).size + C)








end

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
