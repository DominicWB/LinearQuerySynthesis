import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.PayDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W5af.RowLets
set_option autoImplicit false

/-!
The row part at `b` (`RecordRowKinds.block C es i qQ b`, `C = final C₀ n p`,
`es = exponent C₀ n p`, `qQ = SubcubicFile.rowQ n p`) is `rowReads b ++ link rb inPins lay.gs`, where
`rowReads` are the `L + 2` field reads (`FieldRead.gates`) of the level-`i+1` register word, and
`lay.gs = F.gateList ++ link freqEnd pins (D.gs ++ [const 0])` compiles the two let-programs whose
encodings `dec_twin` and `pre_twin` write from the numbers and tables below.

| component | statements | value |
| --- | --- | --- |
| Decoder parameters | `fqPrms_twin_le` (`fqPrms_twinC`) | the 19 numbers `FqT.prms` of the decoder (`2^KM`, `tq = A + Nat.clog 2 P`, `(2^tq + P - 1) / P` via Lean natural division — matching `⌈log₂ P⌉` and `⌈2^tq / P⌉` for `0 < P` — and offsets) |
| Decoder tables | `fqTab_twin_W5bb` (`fqTab_twin_strong`) | the decoder's tables (points, coordinates, inverses modulo the prime `P`), flattened |
| Row-stage parameters | `rowNums_twinJ_statement`, `rowPre_twinJ_statement`, `rowMg_twinJ_statement` | `W C i qQ`, `A C`, the divisors and moduli of the reads; the numbers of `RowT.prms` the prefix reads; the table `RowT.mgL` |
| Port remapping | `portMap_twin_W5ba` (`portMap_twinC`) | a heap-held wire list through two `WiredProduct.port` maps |
| Field reads | `fieldGatesR_twin`, `fieldPinsR_twin`, `regPins_eq` | the field reads and `word_reg`, restated over `FieldRead` |

The decoder-parameter, decoder-table, port-remapping, and field-read twins carry explicit preconditions
alongside their work and width bounds (`P ≤ 2^(KM + A)` for `fqPrms_twin_le` in `RowLayout/W5ba/FqPrms.lean:354`,
`P.Prime` for `fqTab_twin_W5bb` in `RowLayout/W5bb/FqTabFrozen.lean:20`, and the encoded input list present at
the supplied heap address for the port-remapping and field-read twins); the row-stage parameter twins are specialized to
levels `i < J` with work `tailWork` and fit width `(b + tailWork).size + c (tailSmall + 1)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

open IBC IBC.LP SLC TwinRC GateTwin OracleRecords RecordDispatchStage RecursiveSchedule BodyTwin
open IBC.LP.TC

attribute [-instance] Refined.instEnumPiFin

noncomputable section

/-! ## Definitions -/

/--  The row parameters of level `i` (`RecordRowKinds.par` at the scheduled configuration). -/
def rowPar (C₀ n p i : ℕ) : RwC.RPar := RecordRowKinds.par (final C₀ n p) i (SubcubicFile.rowQ n p)

/--  The joined row layout of level `i` (`RecordRowKinds.lay`). -/
def rowLay (C₀ n p i : ℕ) : RecordWordRowJoined.Layout :=
  RecordRowKinds.lay (final C₀ n p) i (SubcubicFile.rowQ n p)


/-- The numbers of `RowT.prms` the prefix template reads (`preIdx`), `0` elsewhere, for the prefix
of the layout (`D.q, D.m, D.u, D.ok, D.o`). -/
def preList (C₀ n p i : ℕ) : List ℕ :=
  (List.range 47).map fun x => if x ∈ preIdx then
    (Gen.RowT.prms (rowLay C₀ n p i).D.R (rowLay C₀ n p i).D.q (rowLay C₀ n p i).D.m (rowLay C₀ n p i).D.u
      (rowLay C₀ n p i).D.ok (rowLay C₀ n p i).D.o).getD x 0 else 0

/-- The word width and the exponent of the row circuit, then the divisor and the modulus of each of
the `L + 2` field reads. -/
def rowNums (C₀ n p i : ℕ) : List ℕ :=
  [RecordRowKinds.W (final C₀ n p) i (SubcubicFile.rowQ n p), RecordRowKinds.A (final C₀ n p)] ++
    (List.range ((final C₀ n p).L + 2)).flatMap fun j =>
      [RecordRowKinds.divs (final C₀ n p) i j, RecordRowKinds.inMod (final C₀ n p) i j]

/-! Decoder parameter twins (`fqPrms_twin_le`, `fqPrms_twinC`) are proved in `RowLayout/W5ba/FqPrms.lean`. -/


/-! Decoder table twins: `fqTab_twin_strong` is proved in `RowLayout/W5bb/FqTabTwin.lean:33` and `fqTab_twin_W5bb` in `RowLayout/W5bb/FqTabFrozen.lean:20`. -/


/-! ## Row-stage parameter statements -/

abbrev rowNums_twinJ_statement : Prop := ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J → IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b) (fun _ _ => encL (rowNums C₀ n p i)) (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

abbrev rowPre_twinJ_statement : Prop := ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J → IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b) (fun _ _ => encL (preList C₀ n p i)) (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

abbrev rowMg_twinJ_statement : Prop := ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J → IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b) (fun _ _ => encL (Gen.RowT.mgL (rowPar C₀ n p i))) (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

/-! Port-remapping twins (`portMap_twin_W5ba`, `portMap_twinC`) are proved in `RowLayout/W5ba/PortMap.lean`. -/


/-! ## Field-read register statement -/


abbrev regPins_eq_statement : Prop := ∀ (d W e : ℕ), RecordRoot.word (@RecordRoot.reg d W e) = (List.range W).map fun t => 2 + W + t

end

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis
