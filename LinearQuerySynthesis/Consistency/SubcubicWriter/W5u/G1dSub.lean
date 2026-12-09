import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.G1dIface

set_option autoImplicit false

/-!
# Sub-units

**Big constants** (`G1dIface` docstring): a let-program whose constants do not fit `MemB Z` is compiled
with its constants zeroed (`RowsTwin.zeroCst`, `wcircLets_twin`) and its constant gates are then
patched in order (`RowsTwin.patch`) from the bit list `wbits W es` (the two constant wires of `wcirc`,
then the low `W` bits of every constant, left to right in post-order, as `natG` writes them):
`wcirc_patch_stmt` (proved as `wcirc_patch_pf` in `SubcubicWriter/W5y/PPure.lean`, analogous to
`comp_patch`, `letsProg_zeroCst`, `noC_compIns`, and `patch_natG` for `SLC.comp` in `Candidates/W5k/G1aPure.lean`).

**Literal width.** Fit widths use `frontLit H` (the trace-test literals) only through `lit_le`, so that
a restated trace-test literal bound changes `frontLit` and `lit_le`
only.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

noncomputable section

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

/-!  ## P: the patch kit -/

/-- The constants of an expression, left to right in post-order (the order of `WExp.comp`). -/
def csts : WExp → List ℤ
  | .var _ => []
  | .cst c => [c]
  | .add a b => csts a ++ csts b
  | .sub a b => csts a ++ csts b
  | .mul a b => csts a ++ csts b
  | .sar a _ => csts a

/-- The low `W` bits of an integer (two's complement), bit `0` first: what `natG W ((c % 2^W).toNat)`
writes for the constant `c`. -/
def cbits (W : ℕ) (c : ℤ) : List ℕ := (List.range W).map fun t => (c % 2 ^ W).toNat / 2 ^ t % 2

/-- **The patch bits of a word circuit** `wcirc W n (letsProg n es)`: its two constant wires, then the
bits of every constant of `es` in program order. -/
def wbits (W : ℕ) (es : List WExp) : List ℕ := [0, 1] ++ es.flatMap fun e => (csts e).flatMap (cbits W)

abbrev wcirc_patch_stmt : Prop := ∀ (W n : ℕ) (es : List WExp),
  wcirc W n (letsProg n es) =
      RowsTwin.patch (fun j => (((wbits W es).getD j 0 : ℕ) : ZMod 2)) 0
        (wcirc W n (letsProg n (es.map RowsTwin.zeroCst)))

abbrev wout_zeroCst_stmt : Prop := ∀ (W n : ℕ) (es : List WExp) (u : ℕ),
  wout W n (letsProg n (es.map RowsTwin.zeroCst)) (letsReg n (es.map RowsTwin.zeroCst) u) =
      wout W n (letsProg n es) (letsReg n es u)

abbrev patchL_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (gs : List Gt) (bs : List ℕ) (aG aB : ℕ),
    IsTwin T 4 (fun xs mm => xs = [(aG : ℤ), (gs.length : ℤ), (aB : ℤ), (bs.length : ℤ)] ∧
        HeapAt mm aG (encGtL gs) ∧ HeapAt mm aB (encL bs))
      (fun _ _ => encGtL (RowsTwin.patch (fun j => ((bs.getD j 0 : ℕ) : ZMod 2)) 0 gs))
      (fun _ => C * (gs.length + 1)) (fun _ => C)




/-! ## Address divisions (constants `2^d m`, `⌈2^(5d)/m⌉` for positive `m`, `2^d`) -/

abbrev quotPrim_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (d m : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)])
      (fun _ _ => encGtL (WiredPhaseQuot.prim d m))
      (fun _ => C * (d + 1) ^ 2) (fun _ => (4 * m + d + 2).size + C)

abbrev quotOut_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (d m : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)])
      (fun _ _ => encL (WiredPhaseQuot.out d m))
      (fun _ => C * (d + 1) ^ 3) (fun _ => (4 * m + d + 2).size + C)

abbrev remBody_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (d m : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)])
      (fun _ _ => encGtL (remBody d m))
      (fun _ => C * (d + 1) ^ 2) (fun _ => (4 * m + d + 2).size + C)

abbrev remOut_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (d m : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(d : ℤ), (m : ℤ)])
      (fun _ _ => encL (AddressKernel.output d m m 1 3))
      (fun _ => C * (d + 1) ^ 3) (fun _ => (4 * m + d + 2).size + C)



/-!  ## Ph: the phase circuit -/

/-- The parameters of a phase layout read through the numbered register word `ws` (at `aW`). -/
def phArgs (A : WiredPhase.Layout) (aW : ℕ) (ws : List ℕ) : List ℤ :=
  [(A.K : ℤ), (A.L : ℤ), (A.s : ℤ), (A.P : ℤ), (A.t : ℤ), (A.base : ℤ), (A.z₀ : ℤ), (aW : ℤ),
    (ws.length : ℤ)]

/-- The work measure of a phase circuit. -/
def phWork (A : WiredPhase.Layout) : ℕ := (A.s + 1) ^ 2 * (A.L + A.K + 2) * (A.W + 1) ^ 3

abbrev phaseGates_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (A : WiredPhase.Layout) (ws : List ℕ) (aW : ℕ),
    IsTwin T 9 (fun xs mm => xs = phArgs A aW ws ∧ HeapAt mm aW (encL ws))
      (fun _ _ => encGtL (A.numbered ws).gates)
      (fun _ => C * phWork A)
      (fun _ => (A.base + A.z₀ + A.P + A.t + C * phWork A).size + C)

abbrev phaseRefs_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (A : WiredPhase.Layout) (ws : List ℕ) (aW : ℕ),
    IsTwin T 9 (fun xs mm => xs = phArgs A aW ws ∧ HeapAt mm aW (encL ws))
      (fun _ _ => encAP (fun i j a => (A.numbered ws).refs i j a))
      (fun _ => C * phWork A)
      (fun _ => (A.base + A.z₀ + A.P + A.t + C * phWork A).size + C)

/-! ## Shared level-frame work measure (`candW`) and builder state (`BuildQ`) -/

section Level

variable {C₀ n p i : ℕ}


/--  The work measure of one candidate (the candidate, the complete screen, its lane). -/
def candW (H : ChildFrame C₀ n p i (final C₀ n p)) : ℕ :=
  frontCnt H ^ 2 * (frontKer H + frontDim H ^ 2 * (frontWid H + 1) ^ 4)

/--
 **The caller state of the builder** (caller state `Q` of the candidate-selection twin `selGates_twin`, `k0 = 39`): the front's
parameters with the address `aS` of the source words of the level (`H.F.layout.source`, `cells d d`
words), and the front's heap with those words.
-/
def BuildQ (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS : ℕ) (ys : List ℤ) (mm : Mem) : Prop :=
  ys = frontArgs H aK aU ++ [(aS : ℤ)] ∧ FrontHeap H aK aU mm ∧
    HeapAt mm aS (RowsTwin.encWords (WiredRows.cells H.d H.d) H.F.layout.source)

end Level

/-! ## Candidate-builder specifications (`make_twin_stmt`, `lane_twin_stmt`) -/

abbrev make_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS : ℕ), FrontOK H →
    IsTwin T 41 (fun xs mm => ∃ (ys : List ℤ) (b j : ℕ), xs = ys ++ [(b : ℤ), (j : ℤ)] ∧
        BuildQ H aK aU aS ys mm ∧ j < H.ds.length)
      (fun xs _ => encGtL (H.F.layout.make (TW5.px xs 39) (H.ds.getD (TW5.px xs 40) 0)).gs)
      (fun _ => C * candW H)
      (fun xs => (frontNum H + TW5.px xs 39 + C * candW H).size + frontLit H + C)

abbrev lane_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS : ℕ), FrontOK H →
    IsTwin T 41 (fun xs mm => ∃ (ys : List ℤ) (b j : ℕ), xs = ys ++ [(b : ℤ), (j : ℤ)] ∧
        BuildQ H aK aU aS ys mm ∧ j < H.ds.length)
      (fun xs _ => encL (ScreenTwin.encLane ((H.F.layout.make (TW5.px xs 39)
        (H.ds.getD (TW5.px xs 40) 0)).lane (H.ds.getD (TW5.px xs 40) 0))))
      (fun _ => C * candW H)
      (fun xs => (frontNum H + TW5.px xs 39 + C * candW H).size + frontLit H + C)

/-!  ## H: the Horner assembly -/

section Horner

variable {C₀ n p i : ℕ}

/-- The parameters of the Horner assembly: the builder's caller state, the base `b`, the address and
the length of the grid word `grid` (`Q.qr`). -/
def horArgs (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b aG : ℕ) (grid : List ℕ) : List ℤ :=
  frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (aG : ℤ), (grid.length : ℤ)]

/-- The heap of the Horner assembly. -/
def HorHeap (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS aG : ℕ) (grid : List ℕ) (mm : Mem) :
    Prop :=
  BuildQ H aK aU aS (frontArgs H aK aU ++ [(aS : ℤ)]) mm ∧ HeapAt mm aG (encL grid)

end Horner

abbrev muxPins_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS b : ℕ), FrontOK H →
    IsTwin T 40 (fun xs mm => xs = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ∧
        BuildQ H aK aU aS (frontArgs H aK aU ++ [(aS : ℤ)]) mm)
      (fun _ _ => encL (H.F.layout.mux b H.ds).pins)
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + b + C * frontWork H).size + frontLit H + C)

abbrev circ_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS b aG : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 42 (fun xs mm => xs = horArgs H aK aU aS b aG grid ∧ HorHeap H aK aU aS aG grid mm)
      (fun _ _ => encGtL ((H.F.stage.hor b grid).circ
        (WiredScreenNumber.Stage.next H.F.layout b grid) H.ds))
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + b + C * frontWork H).size + frontLit H + C)

abbrev afterPins_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS b aG : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 42 (fun xs mm => xs = horArgs H aK aU aS b aG grid ∧ HorHeap H aK aU aS aG grid mm)
      (fun _ _ => encAP ((H.F.stage.hor b grid).afterPins
        (WiredScreenNumber.Stage.next H.F.layout b grid) H.ds H.V))
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + b + C * frontWork H).size + frontLit H + C)



end

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
