import LinearQuerySynthesis.Consistency.SubcubicWriter.W5w.G6Poly
import LinearQuerySynthesis.Consistency.TerminalRows.W5an.G3eFin

/-! Classical claims of Theorem J.1 in machine form, for the counted leaf generators
`bodyC` (level bodies), `terminalC` (terminal circuit), `RootTwin.rootC` (root pins), and
`codesC` (sampled code-list decoder).

**Widths.** `ClaimAt` exports five input-independent width functions `Z, Zr, Zb, Zt, Zc : ℕ → ℕ → ℕ → ℕ`.
`Z n p r ≤ c (n + log₂(n + p + r + 2) + 1)` is the wire-identifier width of `RecordDispatchProgram.list`,
so every wire identifier of the written gate list and of every level body is below `2^Z`. The four leaf
runners hold data words (dyadic root-matrix numerators, public radices, cardinalities, seeds, trace-test
constants) and use the explicit polynomial data widths `Zr, Zb, Zt, Zc ≤ c (1 + n + p + r)^c` for input
bounds (initial `EnvB`/`MemB`, plus final `MemB` for `Tb`) and cost accounting (`work · Kc width`); the
four run clauses in `ClaimAt` export initial input bounds, output, and cost rather than intermediate `Fits`.

**Costs and compiled runs.** The `Exec.Cnt` outer linking and serialization totals are bounded by
`(lvl + Σ_i (cb (frontWork_i + 1) + tailWork_i) + 1) · Q` with `Q` polynomial (`total_le`),
enveloped — both unweighted and with the identifier-width factor `(Z + 1)` multiplying the
outer `Exec.Cnt` linking/serialization count (absorbing the wire-identifier width per unit-cost gate copy in
`WiredChainEmit.prependC` into the polynomial factor) — by `K N^{9/4+γ} (1 + n + p + r)^c` once
`frontWork` is (`FrontEnv`). For every legal input matrix `X` and legal seed tape `tape`, `ClaimAt`
constructs concrete initial memories and machine states for all four compiled leaf runners:
* `Tr` at `Zr` on `rootIn (es C.J) X` (with 4 precomputed scalar register arguments),
* `Tt` at `Zt` on empty memory (with 9 precomputed scalar register arguments),
* `Tc` at `Zc` on the last `min(tape.length, C.J)` stored rows of `tape` in their existing storage
  order (`tape.drop (tape.length - C.J)`, flattened at canonical heap address `aT = 0`) together with
  the public walk table `tbl` at `aW = tape'.flatten.length` (with 7 precomputed scalar register
  arguments), and
* `Tb` at `Zb` for every level `i < C.J` on an explicit `FrontHeap` memory holding the level's kernel
  gates/ports at canonical heap address `aK = 0` and code bits at
  `aU = (TwinRC.encGtL H.F.K.gs ++ HornerTwin.encPort H.F.K.W (HornerTwin.kOut H.F.K)).length`
  (with 64 precomputed scalar register arguments).
External random-bit sampling, per-level kernel production runs (`KernelTwin.kernel_twin_proved` lowered
to `IBC.Prog` via `GateTwin.twin_machine` with width factor `Kc Z`), buffer-to-`FrontHeap` transfer from
the kernel and code producers, the output-side buffer bridge from the flat `encPins`/`encCirc`/`encBody`
buffers to the typed inputs of `RecordDispatchProgram.list`, the uncharged `WiredProductTables.{exprs,gates}`
list appends `pure (r.1 ++ s.1, s.2)` in `Exec.Cnt`, and computation of the supplied scalar register
arguments (including `SetupPrime.scheduled` and the outer linker's pre-evaluated arguments) are outside
the charged `ClaimAt` totals. -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ

namespace G6

/-- **Per-level sizes of the counted level generator** (the front work measure and the body fit
width), on legal tapes: the work is enveloped and the fit width polynomial. -/
def FrontEnv (γ : ℝ) {x : ℝ} (f : Fixed x) (cf S cb jb : ℕ) : Prop :=
  ∀ C₀ : ℕ, ∃ (K : ℝ) (c M : ℕ), ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J)
    (tape : Pipeline.SeedPrefix), LegalTape C₀ n p r tape → ∀ i<(final C₀ n p).J,
    ((FrontTwin.frontWork (frame f cf S C₀ n p X tape i) : ℕ):ℝ) ≤ envelope K c γ n p r ∧
    BodyTwin.bodyFit (recipe f cf S C₀ n p X tape) i cb jb ≤ M*(1+n+p+r)^c

/-- The root data width: wire-identifier width plus grid exponent and constant headroom so all
dyadic input words of `rootIn (es C.J) X` and the root runner's memory fit below `2 ^ zR`. -/
def zR (Mz cr C₀ n p r : ℕ) : ℕ :=
  zW Mz n p r + exponent C₀ n p (final C₀ n p).J + 4 + cr

/-- The body data width: polynomial fit bound plus room for `FrontHeap`, `pubArgs`, `frontWork`,
`tailWork`, and the program's literals and depth. -/
def zB (Tb : IBC.LP.LProg) (cb jb MF cF MFw KS cS n p r : ℕ) : ℕ :=
  MF * (1 + n + p + r) ^ cF +
  zW MFw n p r +
  KS * (1 + n + p + r) ^ cS +
  jb * (KS * (1 + n + p + r) ^ cS + 1).size +
  2 * n + cb + Tb.lmax + Tb.depth + 80

/-- The terminal data width: polynomial parameter size with room for the runner's work, literals, and depth. -/
def zT (Tt : IBC.LP.LProg) (ct jt C₀ n p : ℕ) : ℕ :=
  (ct+jt+1)*(TermTwin.termSize (final C₀ n p) (exponent C₀ n p)+1)+ct+Tt.lmax+Tt.depth+12

/-- The code-decoder data width: `codesB` plus logarithmic room for the active tape, table, work,
and the program's literals and depth. -/
def zC (Tc : IBC.LP.LProg) (KC cC C₀ n p r : ℕ) : ℕ :=
  SampleTwin.codesB (final C₀ n p).J (ScheduledBank.seedBits C₀ n) (GateBank.wires (final C₀ n p))
    (walk C₀ n p) +
    (KC * (1 + n + p + r) ^ cC + (final C₀ n p).J +
      ((final C₀ n p).K₁ + (final C₀ n p).K₂) + RecursiveTape.candidates C₀ n p r + 4).size +
    Tc.lmax + Tc.depth + 14

/-- Canonical machine state holding parameter list `xs` and memory `m` with empty output tape. -/
def initSt (xs : List ℤ) (m : IBC.LP.Mem) : IBC.St :=
  { reg := fun r =>
      if r = 0 then (m.buf.length : ℤ)
      else if r = 1 then (m.heap.length : ℤ)
      else if r < 3 then 0
      else xs.getD (r - 3) 0
    arr := fun a j =>
      if a = 0 then m.buf.getD j 0
      else if a = 1 then m.heap.getD j 0
      else 0
    out := [] }

theorem initSt_inv (xs : List ℤ) (m : IBC.LP.Mem) : IBC.LP.Inv xs m (initSt xs m) := by
  refine ⟨fun i _ => ?_, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  unfold initSt
  simp only [show 3 + i ≠ 0 by omega, show 3 + i ≠ 1 by omega, show ¬(3 + i < 3) by omega,
    ↓reduceIte, Nat.add_sub_cancel_left]

/-- **The classical claims of Theorem J.1 at one walk constant, machine form** (constants `K, c`).
Exports five input-independent width functions `Z, Zr, Zb, Zt, Zc : ℕ → ℕ → ℕ → ℕ` (with
`Z n p r ≤ c (n + log₂(n + p + r + 2) + 1)` and `Zr, Zb, Zt, Zc ≤ c (1 + n + p + r)^c`), and
for every legal dyadic input `X` and legal seed tape `tape` establishes: well-formedness and gate
count; all wire identifiers below `2^Z` and the four leaf fit conditions; the four value clauses;
the generated gate list and written bitstream; concrete compiled machine executions of `Tr` (at `Zr`
from `rootIn (es C.J) X`), `Tt` (at `Zt` from empty memory), `Tc` (at `Zc` from the last
`min(tape.length, C.J)` stored rows of `tape` in existing storage order at `aT = 0` and `tbl` at
`aW = tape'.flatten.length`), and `Tb` (at `Zb` for every level `i < C.J` from an explicit
`FrontHeap` state); both unweighted and `(Z + 1)`-width-weighted outer `Exec.Cnt` linking and
serialization cost bounds at `Z, Zr, Zb, Zt, Zc` (excluding external random-bit sampling, extracting the length-`min(tape.length, C.J)` suffix `tape.drop (tape.length - C.J)`, flattening it, preloading `encL` and `tbl` into initial heap memory, per-level kernel production runs via
`KernelTwin.kernel_twin_proved` / `GateTwin.twin_machine`, transfer of kernel and code-decoder
outputs into `FrontHeap`, computation of supplied leaf and outer-linker scalar arguments including
`SetupPrime.scheduled`, the output-side buffer bridge from `encPins`/`encCirc`/`encBody` to the
typed inputs of `RecordDispatchProgram.list`, and uncharged host / `pure` list and array operations
in `WiredProductTables.{exprs,gates}` and `Gen/Compile.lean`); and
explicit gate-list evaluation. -/
def ClaimAt (γ : ℝ) {x : ℝ} (f : Fixed x) (cf S : ℕ) (Tb : IBC.LP.LProg) (cb jb : ℕ)
    (Tt : IBC.LP.LProg) (ct jt : ℕ) (Tr : IBC.LP.LProg) (cr : ℕ) (Tc : IBC.LP.LProg)
    (C₀ : ℕ) (K : ℝ) (c : ℕ) : Prop :=
  ∃ (Z Zr Zb Zt Zc : ℕ → ℕ → ℕ → ℕ),
    (∀ n p r,
      Z n p r ≤ c * (n + Nat.log2 (n + p + r + 2) + 1) ∧
      Zr n p r ≤ c * (1 + n + p + r) ^ c ∧
      Zb n p r ≤ c * (1 + n + p + r) ^ c ∧
      Zt n p r ≤ c * (1 + n + p + r) ^ c ∧
      Zc n p r ≤ c * (1 + n + p + r) ^ c) ∧
    ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      StageWidths.Fits (exponent C₀ n p (final C₀ n p).J) 2 X.get → LegalTape C₀ n p r tape →
      let C := final C₀ n p
      let es := exponent C₀ n p
      let R := recipe f cf S C₀ n p X tape
      let gl := gateList C es X (bodies R) (terminal R)
      let G := gl.length
      let w := EvaluateBit.width (AssembledBit.K C+AssembledBit.A C) G
      let Z := Z n p r
      let Zr := Zr n p r
      let Zb := Zb n p r
      let Zt := Zt n p r
      let Zc := Zc n p r
      WF (AssembledBit.K C+AssembledBit.A C) gl ∧
      (G:ℝ)≤envelope K c γ n p r ∧
      AssembledBit.K C+AssembledBit.A C+G+1<2^Z ∧
      (∀ i<C.J, width C es (i+1)+(bodies R i).code.length<2^Z) ∧
      (2*dim C C.J*dim C C.J+AssembledBit.W C+es C.J).size+cr≤Zr ∧
      (∀ i<C.J, BodyTwin.bodyFit R i cb jb≤Zb) ∧ Tb.lmax≤Zb ∧ 3+64+Tb.depth<2^Zb ∧
      ct*(TermTwin.termSize C es+1)≤Zt ∧ Tt.lmax≤Zt ∧ 3+9+Tt.depth<2^Zt ∧
      SampleTwin.codesB C.J (ScheduledBank.seedBits C₀ n) (GateBank.wires C) (walk C₀ n p)≤Zc ∧
        Tc.lmax≤Zc ∧ 3+7+Tc.depth<2^Zc ∧
      let gs := RecordDispatchProgram.list C Z es (fun i => bodyC R i cb jb Zb) (terminalC R ct jt Zt)
        (RootTwin.rootC cr Zr (AssembledBit.W C) (es C.J) X)
      let fl := RecordCostOracle.write (AssembledBit.K C) (AssembledBit.A C) gs
      (∀ i, (bodyC R i cb jb Zb).val=bodies R i) ∧ (terminalC R ct jt Zt).val=terminal R ∧
      (codesC C₀ n p tape Zc).val=(List.range C.J).map (tapeBank C₀ n p X tape).codes ∧
      gs.val=gl ∧ fl.val=(encoded C es X (bodies R) (terminal R)).val ∧
      (∃ (m_r : IBC.LP.Mem) (s_r : IBC.St),
        let xs_r : List ℤ := [(AssembledBit.W C : ℤ), (es C.J : ℤ), (dim C C.J : ℤ), 0]
        IBC.LP.HeapAt m_r 0 (RootTwin.rootIn (es C.J) X) ∧
        IBC.LP.EnvB Zr xs_r ∧ IBC.LP.MemB Zr m_r ∧ IBC.LP.Inv xs_r m_r s_r ∧
        (Tr.run xs_r m_r).buf = m_r.buf ++ RootTwin.encPins (RootTwin.rootC cr Zr (AssembledBit.W C) (es C.J) X).val ∧
        IBC.LP.Inv xs_r (Tr.run xs_r m_r) ((IBC.LP.comp 4 Tr).run s_r).val ∧
        ((IBC.LP.comp 4 Tr).run s_r).val.out = s_r.out ∧
        ((IBC.LP.comp 4 Tr).run s_r).cost ≤ (RootTwin.rootC cr Zr (AssembledBit.W C) (es C.J) X).cost) ∧
      (∃ (m_t : IBC.LP.Mem) (s_t : IBC.St),
        let xs_t := TermTwin.termArgs C es
        m_t = ⟨[], []⟩ ∧
        IBC.LP.EnvB Zt xs_t ∧ IBC.LP.MemB Zt m_t ∧ IBC.LP.Inv xs_t m_t s_t ∧
        (Tt.run xs_t m_t).buf = m_t.buf ++ TermTwin.encCirc (terminalC R ct jt Zt).val ∧
        IBC.LP.Inv xs_t (Tt.run xs_t m_t) ((IBC.LP.comp 9 Tt).run s_t).val ∧
        ((IBC.LP.comp 9 Tt).run s_t).val.out = s_t.out ∧
        ((IBC.LP.comp 9 Tt).run s_t).cost ≤ (terminalC R ct jt Zt).cost) ∧
      (∃ (aT aW : ℕ) (m_c : IBC.LP.Mem) (s_c : IBC.St),
        let tape' := tape.drop (tape.length - C.J)
        let xs_c := SampleTwin.args C.J (C.K₁ + C.K₂) (ScheduledBank.seedBits C₀ n)
          (tapeR tape') tape'.length aT aW
        aT = 0 ∧ aW = tape'.flatten.length ∧
        IBC.LP.HeapAt m_c aT (IBC.LP.encL tape'.flatten) ∧
        IBC.LP.HeapAt m_c aW (SampleTwin.tbl C.J (GateBank.wires C) (walk C₀ n p)) ∧
        IBC.LP.EnvB Zc xs_c ∧ IBC.LP.MemB Zc m_c ∧ IBC.LP.Inv xs_c m_c s_c ∧
        (Tc.run xs_c m_c).buf = m_c.buf ++ SampleTwin.encCodes (codesC C₀ n p tape Zc).val ∧
        IBC.LP.Inv xs_c (Tc.run xs_c m_c) ((IBC.LP.comp 7 Tc).run s_c).val ∧
        ((IBC.LP.comp 7 Tc).run s_c).val.out = s_c.out ∧
        ((IBC.LP.comp 7 Tc).run s_c).cost ≤ (codesC C₀ n p tape Zc).cost) ∧
      (∀ (i : ℕ), i < C.J → ∃ (aK aU : ℕ) (m_b : IBC.LP.Mem) (s_b : IBC.St),
        let H : ChildFrame C₀ n p i C := ⟨R, R.lists i⟩
        let xs_b := FrontTwin.frontArgs H aK aU ++ BodyTwin.pubArgs C₀ n p i
        aK = 0 ∧ aU = (TwinRC.encGtL H.F.K.gs ++ HornerTwin.encPort H.F.K.W (HornerTwin.kOut H.F.K)).length ∧
        FrontTwin.FrontHeap H aK aU m_b ∧
        IBC.LP.EnvB Zb xs_b ∧ IBC.LP.MemB Zb m_b ∧
        m_b.buf.length + (cb * (FrontTwin.frontWork H + 1) + BodyTwin.tailWork C₀ n p i cb jb) < 2 ^ Zb ∧
        m_b.heap.length + (cb * (FrontTwin.frontWork H + 1) + BodyTwin.tailWork C₀ n p i cb jb) < 2 ^ Zb ∧
        IBC.LP.Inv xs_b m_b s_b ∧
        (Tb.run xs_b m_b).buf = m_b.buf ++ BodyTwin.encBody (bodyC R i cb jb Zb).val ∧
        IBC.LP.Inv xs_b (Tb.run xs_b m_b) ((IBC.LP.comp 64 Tb).run s_b).val ∧
        IBC.LP.MemB Zb (Tb.run xs_b m_b) ∧
        ((IBC.LP.comp 64 Tb).run s_b).val.out = s_b.out ∧
        ((IBC.LP.comp 64 Tb).run s_b).cost ≤ (bodyC R i cb jb Zb).cost) ∧
      (((codesC C₀ n p tape Zc).cost+gs.cost : ℕ):ℝ)≤envelope K c γ n p r ∧
      (((codesC C₀ n p tape Zc).cost+fl.cost : ℕ):ℝ)≤envelope K c γ n p r ∧
      (((Z+1)*((codesC C₀ n p tape Zc).cost+gs.cost) : ℕ):ℝ)≤envelope K c γ n p r ∧
      (((Z+1)*((codesC C₀ n p tape Zc).cost+fl.cost) : ℕ):ℝ)≤envelope K c γ n p r ∧
      ∀ a, let ans := EvaluateBit.evaluate w G fl.val (PublishedBit.cells a)
        ans.val=PhysicalBank.oracle C (walk C₀ n p) (ScheduledBank.seedBits C₀ n) X tape a ∧
        (ans.cost:ℝ)≤envelope K c γ n p r

/-! ### Initial-state and leaf-input fit lemmas -/

theorem heapAt_prefix (l₁ l₂ : List ℤ) :
    IBC.LP.HeapAt ⟨[], l₁ ++ l₂⟩ 0 l₁ := by
  refine ⟨by simp, fun j hj => ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem heapAt_suffix (l₁ l₂ : List ℤ) :
    IBC.LP.HeapAt ⟨[], l₁ ++ l₂⟩ l₁.length l₂ := by
  refine ⟨by simp, fun j hj => ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]

theorem word_natAbs_lt {e : ℕ} {q : ℚ} (hq : |(q : ℝ)| ≤ 4) :
    (DyadicM10b.word e q).natAbs < 2 ^ (e + 3) := by
  have h1 : (-4 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 := abs_le.mp hq
  have hq1 : (-4 : ℚ) ≤ q := by exact_mod_cast h1.1
  have hq2 : q ≤ (4 : ℚ) := by exact_mod_cast h1.2
  have hpow : (0 : ℚ) ≤ (2 : ℚ) ^ e := by positivity
  have hlo : ((-((4 * 2 ^ e : ℕ) : ℤ) : ℚ)) ≤ q * (2 : ℚ) ^ e := by
    push_cast; nlinarith
  have hhi : q * (2 : ℚ) ^ e ≤ (((4 * 2 ^ e : ℕ) : ℤ) : ℚ) := by
    push_cast; nlinarith
  have hf1 : -((4 * 2 ^ e : ℕ) : ℤ) ≤ DyadicM10b.word e q :=
    Int.le_floor.mpr hlo
  have hf2 : DyadicM10b.word e q < ((4 * 2 ^ e : ℕ) : ℤ) + 1 :=
    Int.floor_lt.mpr (by push_cast at hhi ⊢; linarith)
  have hpow3 : 2 ^ (e + 3) = 8 * 2 ^ e := by rw [pow_add]; ring
  have hpos : 0 < 2 ^ e := Nat.two_pow_pos e
  omega

theorem rootIn_length {d : ℕ} (e : ℕ) (X : Exec.QArr d d) :
    (RootTwin.rootIn e X).length = 2 * d * d := by
  unfold RootTwin.rootIn
  rw [List.length_flatMap]
  have hinner : ∀ i : Fin d, ((List.finRange d).flatMap fun j =>
      [DyadicM10b.word e (X.get i j).re, DyadicM10b.word e (X.get i j).im]).length = 2 * d := by
    intro i
    rw [List.length_flatMap]
    simp [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  simp [hinner, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

theorem rootIn_mem_lt {d e : ℕ} {X : Exec.QArr d d} (fits : StageWidths.Fits e 2 X.get) :
    ∀ x ∈ RootTwin.rootIn e X, x.natAbs < 2 ^ (e + 3) := by
  intro x hx
  unfold RootTwin.rootIn at hx
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨i, -, j, -, rfl | rfl⟩ := hx
  · have hbd : ‖QC.toC (X.get i j)‖ ≤ 4 := by
      have h := (fits i j).2; norm_num at h; exact h
    exact word_natAbs_lt ((Complex.abs_re_le_norm (QC.toC (X.get i j))).trans hbd)
  · have hbd : ‖QC.toC (X.get i j)‖ ≤ 4 := by
      have h := (fits i j).2; norm_num at h; exact h
    exact word_natAbs_lt ((Complex.abs_im_le_norm (QC.toC (X.get i j))).trans hbd)

theorem seedsAt_drop (tape : Pipeline.SeedPrefix) (k j : ℕ) (hj : j + k < tape.length) :
    SampledCodeBank.seedsAt (tape.drop k) j = SampledCodeBank.seedsAt tape j := by
  induction k generalizing tape with
  | zero => simp
  | succ k ih =>
    cases tape with
    | nil => simp at hj
    | cons xs p =>
      simp only [List.length_cons] at hj
      have hne : j ≠ p.length := by omega
      simp only [List.drop_succ_cons, SampledCodeBank.seedsAt, hne, ↓reduceIte]
      exact ih p (by omega)

theorem seedsAt_active (tape : Pipeline.SeedPrefix) (J j : ℕ) (hj : j < J) :
    SampledCodeBank.seedsAt (tape.drop (tape.length - J)) j = SampledCodeBank.seedsAt tape j := by
  by_cases h : tape.length ≤ J
  · rw [Nat.sub_eq_zero_of_le h, List.drop_zero]
  · exact seedsAt_drop tape (tape.length - J) j (by omega)

theorem sampled_active (J K sb : ℕ) (ms gs : ℕ → ℕ) (tape : Pipeline.SeedPrefix) :
    SampleTwin.sampled J K sb ms gs (tape.drop (tape.length - J)) =
      SampleTwin.sampled J K sb ms gs tape := by
  unfold SampleTwin.sampled
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [seedsAt_active tape J (J - (i + 1)) (by omega)]

theorem tapeR_active_le (C₀ n p r : ℕ) (tape : Pipeline.SeedPrefix) (hL : LegalTape C₀ n p r tape) :
    let tape' := tape.drop (tape.length - (final C₀ n p).J)
    (∀ w ∈ tape', w.length = tapeR tape') ∧
    tapeR tape' ≤ tapeR tape ∧
    tapeR tape' ≤ RecursiveTape.candidates C₀ n p r := by
  dsimp only
  have hsub : ∀ w ∈ tape.drop (tape.length - (final C₀ n p).J), w ∈ tape :=
    fun w hw => List.mem_of_mem_drop hw
  rcases h : tape.drop (tape.length - (final C₀ n p).J) with _ | ⟨w0, ws⟩
  · refine ⟨(fun _ hw => nomatch hw), ?_, ?_⟩
    · simp [tapeR]
    · simp [tapeR]
  · have hw0 : w0 ∈ tape := hsub w0 (by simp [h])
    have hw0len : w0.length = RecursiveTape.candidates C₀ n p r := (hL w0 hw0).1
    have htr' : tapeR (w0 :: ws) = RecursiveTape.candidates C₀ n p r := by
      simp [tapeR, hw0len]
    have htr : tapeR tape = RecursiveTape.candidates C₀ n p r := by
      cases ht : tape with
      | nil => rw [ht] at hw0; cases hw0
      | cons u us =>
        have hu : u.length = RecursiveTape.candidates C₀ n p r := (hL u (by simp [ht])).1
        simp [tapeR, hu]
    refine ⟨fun w hw => ?_, ?_, ?_⟩
    · rw [htr']; exact (hL w (hsub w (by simpa [h] using hw))).1
    · rw [htr', htr]
    · rw [htr']

theorem flatten_length_of_const {R : ℕ} (ls : List (List ℕ)) (hR : ∀ w ∈ ls, w.length = R) :
    ls.flatten.length = ls.length * R := by
  induction ls with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      hR w (List.mem_cons_self ..), ih (fun u hu => hR u (List.mem_cons_of_mem _ hu))]
    ring

theorem codesW_mono_R {J K sb R₁ R₂ : ℕ} (gs : ℕ → ℕ) (hR : R₁ ≤ R₂) :
    SampleTwin.codesW J K sb R₁ gs ≤ SampleTwin.codesW J K sb R₂ gs := by
  unfold SampleTwin.codesW
  have hsum : ∑ i ∈ Finset.range J, (R₁ + 1) * (gs i + K + 2) ≤
      ∑ i ∈ Finset.range J, (R₂ + 1) * (gs i + K + 2) :=
    Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_right _ (by omega)
  omega

theorem mul_le_codesW (J K sb R : ℕ) (gs : ℕ → ℕ) :
    J * R ≤ SampleTwin.codesW J K sb R gs := by
  unfold SampleTwin.codesW
  have hsum : J * R ≤ ∑ i ∈ Finset.range J, (R + 1) * (gs i + K + 2) := by
    calc J * R = ∑ _i ∈ Finset.range J, R := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range J, (R + 1) * (gs i + K + 2) :=
        Finset.sum_le_sum fun _ _ => by nlinarith
  omega

theorem tbl_length (J : ℕ) (ms gs : ℕ → ℕ) : (SampleTwin.tbl J ms gs).length = 2 * J := by
  unfold SampleTwin.tbl IBC.LP.encL
  rw [List.length_map, List.length_flatMap]
  simp [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]

theorem tbl_mem_lt (J sb : ℕ) (ms gs : ℕ → ℕ) :
    ∀ x ∈ SampleTwin.tbl J ms gs, x.natAbs < 2 ^ SampleTwin.codesB J sb ms gs := by
  intro x hx
  unfold SampleTwin.tbl IBC.LP.encL at hx
  simp only [List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨v, ⟨i, hi, hv⟩, rfl⟩ := hx
  rw [Int.natAbs_natCast]
  have hsup : (gs i + 1) * (16 * ms i + 16).size ≤ SampleTwin.codesB J sb ms gs :=
    (Finset.le_sup (f := fun j => (gs j + 1) * (16 * ms j + 16).size) (Finset.mem_range.mpr hi)).trans
      (by unfold SampleTwin.codesB; omega)
  have hsz_ge : 0 < (16 * ms i + 16).size := Nat.size_pos.mpr (by omega)
  rcases hv with rfl | rfl
  · have h1 : ms i < 2 ^ (16 * ms i + 16).size :=
      lt_of_lt_of_le (by omega) (Nat.lt_size_self (16 * ms i + 16)).le
    have h2 : (16 * ms i + 16).size ≤ SampleTwin.codesB J sb ms gs := by
      have : 1 * (16 * ms i + 16).size ≤ (gs i + 1) * (16 * ms i + 16).size :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
  · have h2 : gs i < SampleTwin.codesB J sb ms gs := by nlinarith
    exact lt_trans h2 Nat.lt_two_pow_self

/-! ### Standalone leaf-runner instantiation lemmas -/

private theorem mkRunR {d W e cr Z Zr : ℕ} {X : Exec.QArr d d} {Tr : IBC.LP.LProg}
    (hr : ∀ (d W e : ℕ) (X : Exec.QArr d d) (aX Z : ℕ) (m : IBC.LP.Mem) (s : IBC.St),
      IBC.LP.HeapAt m aX (RootTwin.rootIn e X) → (2 * d * d + W + e).size + cr ≤ Z →
      IBC.LP.EnvB Z [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] → IBC.LP.MemB Z m →
      m.buf.length + cr * (RecordRoot.cap d W e + 1) < 2 ^ Z →
      m.heap.length + cr * (RecordRoot.cap d W e + 1) < 2 ^ Z →
      IBC.LP.Inv [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] m s →
      (RootTwin.rootC cr Z W e X).val = RecordRoot.rootPorts W e X ∧
        (Tr.run [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] m).buf = m.buf ++ RootTwin.encPins (RootTwin.rootC cr Z W e X).val ∧
        IBC.LP.Inv [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] (Tr.run [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] m)
          ((IBC.LP.comp 4 Tr).run s).val ∧
        ((IBC.LP.comp 4 Tr).run s).val.out = s.out ∧
        ((IBC.LP.comp 4 Tr).run s).cost ≤ (RootTwin.rootC cr Z W e X).cost)
    (fits : StageWidths.Fits e 2 X.get) (hd : 0 < d)
    (hcap : 2 * d * d + W + e ≤ RecordRoot.cap d W e)
    (hcapZ : RecordRoot.cap d W e + 1 < 2 ^ Z)
    (hZr : Zr = Z + e + 4 + cr)
    (hrootFit : (2 * d * d + W + e).size + cr ≤ Zr) :
    ∃ (m_r : IBC.LP.Mem) (s_r : IBC.St),
      let xs_r : List ℤ := [(W : ℤ), (e : ℤ), (d : ℤ), 0]
      IBC.LP.HeapAt m_r 0 (RootTwin.rootIn e X) ∧
      IBC.LP.EnvB Zr xs_r ∧ IBC.LP.MemB Zr m_r ∧ IBC.LP.Inv xs_r m_r s_r ∧
      (Tr.run xs_r m_r).buf = m_r.buf ++ RootTwin.encPins (RootTwin.rootC cr Zr W e X).val ∧
      IBC.LP.Inv xs_r (Tr.run xs_r m_r) ((IBC.LP.comp 4 Tr).run s_r).val ∧
      ((IBC.LP.comp 4 Tr).run s_r).val.out = s_r.out ∧
      ((IBC.LP.comp 4 Tr).run s_r).cost ≤ (RootTwin.rootC cr Zr W e X).cost := by
  let xs_r : List ℤ := [(W : ℤ), (e : ℤ), (d : ℤ), 0]
  let m_r : IBC.LP.Mem := ⟨[], RootTwin.rootIn e X⟩
  let s_r : IBC.St := initSt xs_r m_r
  have hZleZr : 2 ^ Z ≤ 2 ^ Zr := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hHeap : IBC.LP.HeapAt m_r 0 (RootTwin.rootIn e X) := by
    simpa [m_r] using heapAt_prefix (RootTwin.rootIn e X) []
  have hd_le : d ≤ 2 * d * d := by
    calc d = d * 1 := (Nat.mul_one d).symm
      _ ≤ d * (2 * d) := Nat.mul_le_mul_left d (by omega)
      _ = 2 * d * d := by ring
  have hEnv : IBC.LP.EnvB Zr xs_r := by
    intro x hx
    simp only [xs_r, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> (simp only [Int.natAbs_natCast, Int.natAbs_zero]; omega)
  have hlenR : m_r.heap.length = 2 * d * d := rootIn_length e X
  have hMem : IBC.LP.MemB Zr m_r := by
    refine ⟨(fun _ hx => nomatch hx), fun x hx => ?_, by simp [m_r], by omega⟩
    exact lt_of_lt_of_le (rootIn_mem_lt fits x hx) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hWorkR : m_r.heap.length + cr * (RecordRoot.cap d W e + 1) < 2 ^ Zr := by
    have h1 : cr + 1 < 2 ^ (cr + 1) := Nat.lt_two_pow_self
    have h3 : (cr + 1) * (RecordRoot.cap d W e + 1) < 2 ^ (cr + 1) * 2 ^ Z :=
      Nat.mul_lt_mul_of_lt_of_lt h1 hcapZ
    have h4 : 2 ^ (cr + 1) * 2 ^ Z = 2 ^ (cr + 1 + Z) := (Nat.pow_add 2 (cr + 1) Z).symm
    have h5 : 2 ^ (cr + 1 + Z) ≤ 2 ^ Zr := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 : m_r.heap.length + cr * (RecordRoot.cap d W e + 1) ≤
        (cr + 1) * (RecordRoot.cap d W e + 1) := by
      have : m_r.heap.length ≤ RecordRoot.cap d W e + 1 := by omega
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have hBufR : m_r.buf.length + cr * (RecordRoot.cap d W e + 1) < 2 ^ Zr := by
    simp [m_r]; omega
  have hInv : IBC.LP.Inv xs_r m_r s_r := initSt_inv xs_r m_r
  obtain ⟨-, r2, r3, r4, r5⟩ := hr d W e X 0 Zr m_r s_r hHeap hrootFit hEnv hMem hBufR hWorkR hInv
  exact ⟨m_r, s_r, hHeap, hEnv, hMem, hInv, r2, r3, r4, r5⟩

private theorem mkRunT {C₀ n p ct jt Zt : ℕ} {R : Recipe (final C₀ n p)} {Tt : IBC.LP.LProg}
    (ht : ∀ (C₀ n p : ℕ) (R : Recipe (final C₀ n p)) (Z : ℕ) (m : IBC.LP.Mem) (s : IBC.St),
      ct * (TermTwin.termSize (final C₀ n p) (exponent C₀ n p) + 1) ≤ Z → Tt.lmax ≤ Z →
      3 + 9 + Tt.depth < 2 ^ Z → IBC.LP.EnvB Z (TermTwin.termArgs (final C₀ n p) (exponent C₀ n p)) → IBC.LP.MemB Z m →
      m.buf.length + ct * (TermTwin.termSize (final C₀ n p) (exponent C₀ n p) + 1) ^ jt < 2 ^ Z →
      m.heap.length + ct * (TermTwin.termSize (final C₀ n p) (exponent C₀ n p) + 1) ^ jt < 2 ^ Z →
      IBC.LP.Inv (TermTwin.termArgs (final C₀ n p) (exponent C₀ n p)) m s →
      let xs := TermTwin.termArgs (final C₀ n p) (exponent C₀ n p)
      IBC.LP.Inv xs (Tt.run xs m) ((IBC.LP.comp 9 Tt).run s).val ∧
        (Tt.run xs m).buf = m.buf ++ TermTwin.encCirc (terminalC R ct jt Z).val ∧
        ((IBC.LP.comp 9 Tt).run s).val.out = s.out ∧ ((IBC.LP.comp 9 Tt).run s).cost ≤ (terminalC R ct jt Z).cost)
    (hZt : Zt = (ct + jt + 1) * (TermTwin.termSize (final C₀ n p) (exponent C₀ n p) + 1) + ct + Tt.lmax + Tt.depth + 12) :
    ∃ (m_t : IBC.LP.Mem) (s_t : IBC.St),
      let xs_t := TermTwin.termArgs (final C₀ n p) (exponent C₀ n p)
      m_t = ⟨[], []⟩ ∧
      IBC.LP.EnvB Zt xs_t ∧ IBC.LP.MemB Zt m_t ∧ IBC.LP.Inv xs_t m_t s_t ∧
      (Tt.run xs_t m_t).buf = m_t.buf ++ TermTwin.encCirc (terminalC R ct jt Zt).val ∧
      IBC.LP.Inv xs_t (Tt.run xs_t m_t) ((IBC.LP.comp 9 Tt).run s_t).val ∧
      ((IBC.LP.comp 9 Tt).run s_t).val.out = s_t.out ∧
      ((IBC.LP.comp 9 Tt).run s_t).cost ≤ (terminalC R ct jt Zt).cost := by
  let C := final C₀ n p
  let es := exponent C₀ n p
  let xs_t := TermTwin.termArgs C es
  let m_t : IBC.LP.Mem := ⟨[], []⟩
  let s_t : IBC.St := initSt xs_t m_t
  have hZt' : Zt = (ct + jt + 1) * (TermTwin.termSize C es + 1) + ct + Tt.lmax + Tt.depth + 12 := hZt
  have hts_le : TermTwin.termSize C es + 1 ≤ Zt := by
    have : 1 * (TermTwin.termSize C es + 1) ≤ (ct + jt + 1) * (TermTwin.termSize C es + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hzt1 : ct * (TermTwin.termSize C es + 1) ≤ Zt := by
    have : ct * (TermTwin.termSize C es + 1) ≤ (ct + jt + 1) * (TermTwin.termSize C es + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hts_pow : TermTwin.termSize C es + 1 < 2 ^ Zt := lt_of_le_of_lt hts_le Nat.lt_two_pow_self
  have hQ_lt : C.Q < 2 ^ Zt := by
    have h1 : C.Q < 2 ^ C.Q.size := Nat.lt_size_self C.Q
    have h2 : C.Q.size ≤ Zt := by unfold TermTwin.termSize at hts_le; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
  have hEnvT : IBC.LP.EnvB Zt xs_t := by
    intro x hx
    unfold xs_t TermTwin.termArgs at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    unfold TermTwin.termSize at hts_pow
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; exact hQ_lt
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
  have hMemT : IBC.LP.MemB Zt m_t :=
    ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx), by simp [m_t], by simp [m_t]⟩
  have hWorkT : ct * (TermTwin.termSize C es + 1) ^ jt < 2 ^ Zt := by
    have h1 : ct < 2 ^ ct := Nat.lt_two_pow_self
    have h2 : (TermTwin.termSize C es + 1) ^ jt ≤ (2 ^ (TermTwin.termSize C es + 1)) ^ jt :=
      Nat.pow_le_pow_left Nat.lt_two_pow_self.le jt
    have h3 : (2 ^ (TermTwin.termSize C es + 1)) ^ jt = 2 ^ ((TermTwin.termSize C es + 1) * jt) :=
      (Nat.pow_mul 2 _ jt).symm
    have h4 : ct * (TermTwin.termSize C es + 1) ^ jt < 2 ^ ct * 2 ^ ((TermTwin.termSize C es + 1) * jt) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left ct (h2.trans h3.le))
        (Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _))
    have h5 : 2 ^ ct * 2 ^ ((TermTwin.termSize C es + 1) * jt) =
        2 ^ (ct + (TermTwin.termSize C es + 1) * jt) := (Nat.pow_add 2 _ _).symm
    have h6 : ct + (TermTwin.termSize C es + 1) * jt ≤ Zt := by
      have : jt * (TermTwin.termSize C es + 1) ≤ (ct + jt + 1) * (TermTwin.termSize C es + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm (TermTwin.termSize C es + 1) jt]
      omega
    exact lt_of_lt_of_le (h4.trans_eq h5) (Nat.pow_le_pow_right (by norm_num) h6)
  have hInvT : IBC.LP.Inv xs_t m_t s_t := initSt_inv xs_t m_t
  obtain ⟨t1, t2, t3, t4⟩ := ht C₀ n p R Zt m_t s_t hzt1 (by omega)
    (by have := Nat.lt_two_pow_self (n := Zt); omega)
    hEnvT hMemT (by simp [m_t]; exact hWorkT) (by simp [m_t]; exact hWorkT) hInvT
  exact ⟨m_t, s_t, rfl, hEnvT, hMemT, hInvT, t2, t1, t3, t4⟩

private theorem mkRunC {C₀ n p r KC cC Zc : ℕ} {tape : Pipeline.SeedPrefix} {Tc : IBC.LP.LProg}
    (hc : ∀ (C₀ n p : ℕ) (tape : Pipeline.SeedPrefix) (Z aT aW : ℕ) (m : IBC.LP.Mem) (s : IBC.St),
      (∀ w ∈ tape, w.length = tapeR tape) →
      IBC.LP.HeapAt m aT (IBC.LP.encL tape.flatten) →
      IBC.LP.HeapAt m aW (SampleTwin.tbl (final C₀ n p).J (GateBank.wires (final C₀ n p)) (ScheduledBank.steps (scheduled C₀ n p) C₀)) →
      SampleTwin.codesB (final C₀ n p).J (ScheduledBank.seedBits C₀ n) (GateBank.wires (final C₀ n p))
        (ScheduledBank.steps (scheduled C₀ n p) C₀) ≤ Z →
      Tc.lmax ≤ Z → 3 + 7 + Tc.depth < 2 ^ Z →
      IBC.LP.EnvB Z (SampleTwin.args (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
        (tapeR tape) tape.length aT aW) → IBC.LP.MemB Z m →
      m.buf.length + SampleTwin.codesW (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂)
        (ScheduledBank.seedBits C₀ n) (tapeR tape) (ScheduledBank.steps (scheduled C₀ n p) C₀) < 2 ^ Z →
      m.heap.length + SampleTwin.codesW (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂)
        (ScheduledBank.seedBits C₀ n) (tapeR tape) (ScheduledBank.steps (scheduled C₀ n p) C₀) < 2 ^ Z →
      IBC.LP.Inv (SampleTwin.args (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
        (tapeR tape) tape.length aT aW) m s →
      let xs := SampleTwin.args (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
        (tapeR tape) tape.length aT aW
      IBC.LP.Inv xs (Tc.run xs m) ((IBC.LP.comp 7 Tc).run s).val ∧
        (Tc.run xs m).buf = m.buf ++ SampleTwin.encCodes (codesC C₀ n p tape Z).val ∧
        ((IBC.LP.comp 7 Tc).run s).val.out = s.out ∧ ((IBC.LP.comp 7 Tc).run s).cost ≤ (codesC C₀ n p tape Z).cost)
    (legal : LegalTape C₀ n p r tape)
    (hcw : SampleTwin.codesW (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂)
      (ScheduledBank.seedBits C₀ n) (tapeR tape) (ScheduledBank.steps (scheduled C₀ n p) C₀) ≤
      KC * (1 + n + p + r) ^ cC)
    (hZc : Zc = SampleTwin.codesB (final C₀ n p).J (ScheduledBank.seedBits C₀ n)
      (GateBank.wires (final C₀ n p)) (walk C₀ n p) +
      (KC * (1 + n + p + r) ^ cC + (final C₀ n p).J +
        ((final C₀ n p).K₁ + (final C₀ n p).K₂) + RecursiveTape.candidates C₀ n p r + 4).size +
      Tc.lmax + Tc.depth + 14) :
    ∃ (aT aW : ℕ) (m_c : IBC.LP.Mem) (s_c : IBC.St),
      let C := final C₀ n p
      let tape' := tape.drop (tape.length - C.J)
      let xs_c := SampleTwin.args C.J (C.K₁ + C.K₂) (ScheduledBank.seedBits C₀ n)
        (tapeR tape') tape'.length aT aW
      aT = 0 ∧ aW = tape'.flatten.length ∧
      IBC.LP.HeapAt m_c aT (IBC.LP.encL tape'.flatten) ∧
      IBC.LP.HeapAt m_c aW (SampleTwin.tbl C.J (GateBank.wires C) (walk C₀ n p)) ∧
      IBC.LP.EnvB Zc xs_c ∧ IBC.LP.MemB Zc m_c ∧ IBC.LP.Inv xs_c m_c s_c ∧
      (Tc.run xs_c m_c).buf = m_c.buf ++ SampleTwin.encCodes (codesC C₀ n p tape Zc).val ∧
      IBC.LP.Inv xs_c (Tc.run xs_c m_c) ((IBC.LP.comp 7 Tc).run s_c).val ∧
      ((IBC.LP.comp 7 Tc).run s_c).val.out = s_c.out ∧
      ((IBC.LP.comp 7 Tc).run s_c).cost ≤ (codesC C₀ n p tape Zc).cost := by
  let C := final C₀ n p
  let tape' := tape.drop (tape.length - C.J)
  obtain ⟨hR', hRle, hRcand⟩ := tapeR_active_le C₀ n p r tape legal
  let tblC := SampleTwin.tbl C.J (GateBank.wires C) (walk C₀ n p)
  let aW := tape'.flatten.length
  let m_c : IBC.LP.Mem := ⟨[], IBC.LP.encL tape'.flatten ++ tblC⟩
  let xs_c := SampleTwin.args C.J (C.K₁ + C.K₂) (ScheduledBank.seedBits C₀ n)
    (tapeR tape') tape'.length 0 aW
  let s_c : IBC.St := initSt xs_c m_c
  let M := KC * (1 + n + p + r) ^ cC + C.J + (C.K₁ + C.K₂) + RecursiveTape.candidates C₀ n p r + 4
  have hMdef : M = KC * (1 + n + p + r) ^ cC + C.J + (C.K₁ + C.K₂) + RecursiveTape.candidates C₀ n p r + 4 := rfl
  have hZc' : Zc = SampleTwin.codesB C.J (ScheduledBank.seedBits C₀ n) (GateBank.wires C) (walk C₀ n p) +
      M.size + Tc.lmax + Tc.depth + 14 := hZc
  have hcw_le : SampleTwin.codesW C.J (C.K₁ + C.K₂) (ScheduledBank.seedBits C₀ n) (tapeR tape)
      (ScheduledBank.steps (scheduled C₀ n p) C₀) ≤ KC * (1 + n + p + r) ^ cC := hcw
  have hzc1 : SampleTwin.codesB C.J (ScheduledBank.seedBits C₀ n) (GateBank.wires C) (walk C₀ n p) ≤ Zc := by omega
  have hlen' : tape'.length ≤ C.J := by simp [tape']; omega
  have hfl' : aW = tape'.length * tapeR tape' := flatten_length_of_const tape' hR'
  have hcw' : SampleTwin.codesW C.J (C.K₁ + C.K₂) (ScheduledBank.seedBits C₀ n) (tapeR tape')
      (ScheduledBank.steps (scheduled C₀ n p) C₀) ≤
      SampleTwin.codesW C.J (C.K₁ + C.K₂) (ScheduledBank.seedBits C₀ n) (tapeR tape)
      (ScheduledBank.steps (scheduled C₀ n p) C₀) := codesW_mono_R _ hRle
  have haW_le : aW ≤ SampleTwin.codesW C.J (C.K₁ + C.K₂) (ScheduledBank.seedBits C₀ n) (tapeR tape')
      (ScheduledBank.steps (scheduled C₀ n p) C₀) := by
    calc aW = tape'.length * tapeR tape' := hfl'
      _ ≤ C.J * tapeR tape' := Nat.mul_le_mul_right _ hlen'
      _ ≤ _ := mul_le_codesW _ _ _ _ _
  have hM_lt : 16 * M < 2 ^ Zc := by
    have h1 : M < 2 ^ M.size := Nat.lt_size_self M
    have h2 : 16 * M < 2 ^ (M.size + 4) := by rw [pow_add]; norm_num; omega
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsb_le : ScheduledBank.seedBits C₀ n ≤ Zc := by
    have : ScheduledBank.seedBits C₀ n ≤ SampleTwin.codesB C.J (ScheduledBank.seedBits C₀ n)
        (GateBank.wires C) (walk C₀ n p) := by unfold SampleTwin.codesB; omega
    omega
  have hsb_lt : ScheduledBank.seedBits C₀ n < 2 ^ Zc := lt_of_le_of_lt hsb_le Nat.lt_two_pow_self
  have hHeapT : IBC.LP.HeapAt m_c 0 (IBC.LP.encL tape'.flatten) :=
    heapAt_prefix (IBC.LP.encL tape'.flatten) tblC
  have hHeapW : IBC.LP.HeapAt m_c aW tblC := by
    have hlen : (IBC.LP.encL tape'.flatten).length = aW := List.length_map _
    rw [← hlen]
    exact heapAt_suffix (IBC.LP.encL tape'.flatten) tblC
  have hRcand' : tapeR tape' ≤ RecursiveTape.candidates C₀ n p r := hRcand
  have hEnvC : IBC.LP.EnvB Zc xs_c := by
    intro x hx
    unfold xs_c SampleTwin.args at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; exact hsb_lt
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
  have hHeapLen : m_c.heap.length = aW + 2 * C.J := by
    simp only [m_c, List.length_append, IBC.LP.encL, List.length_map, tblC, tbl_length, aW]
  have hMemC : IBC.LP.MemB Zc m_c := by
    refine ⟨(fun _ hx => nomatch hx), fun x hx => ?_, by simp [m_c], by omega⟩
    simp only [m_c, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · unfold IBC.LP.encL at hx1
      simp only [List.mem_map, List.mem_flatten] at hx1
      obtain ⟨a, ⟨w, hw, ha⟩, rfl⟩ := hx1
      rw [Int.natAbs_natCast]
      have ha_rng : a ∈ List.range (2 ^ ScheduledBank.seedBits C₀ n) :=
        (legal w (List.mem_of_mem_drop hw)).2 a ha
      rw [List.mem_range] at ha_rng
      exact lt_of_lt_of_le ha_rng (Nat.pow_le_pow_right (by norm_num) hsb_le)
    · exact lt_of_lt_of_le (tbl_mem_lt C.J (ScheduledBank.seedBits C₀ n) (GateBank.wires C) (walk C₀ n p) x hx2)
        (Nat.pow_le_pow_right (by norm_num) hzc1)
  have hBufC : m_c.buf.length + SampleTwin.codesW C.J (C.K₁ + C.K₂) (ScheduledBank.seedBits C₀ n)
      (tapeR tape') (ScheduledBank.steps (scheduled C₀ n p) C₀) < 2 ^ Zc := by
    simp [m_c]; omega
  have hWorkC : m_c.heap.length + SampleTwin.codesW C.J (C.K₁ + C.K₂) (ScheduledBank.seedBits C₀ n)
      (tapeR tape') (ScheduledBank.steps (scheduled C₀ n p) C₀) < 2 ^ Zc := by omega
  have hInvC : IBC.LP.Inv xs_c m_c s_c := initSt_inv xs_c m_c
  obtain ⟨c1, c2, c3, c4⟩ := hc C₀ n p tape' Zc 0 aW m_c s_c hR' hHeapT hHeapW hzc1
    (by omega) (by have := Nat.lt_two_pow_self (n := Zc); omega) hEnvC hMemC hBufC hWorkC hInvC
  have hValEq : (codesC C₀ n p tape' Zc).val = (codesC C₀ n p tape Zc).val :=
    sampled_active C.J (C.K₁ + C.K₂) (ScheduledBank.seedBits C₀ n) (GateBank.wires C) (walk C₀ n p) tape
  have hCostLe : (codesC C₀ n p tape' Zc).cost ≤ (codesC C₀ n p tape Zc).cost :=
    Nat.mul_le_mul_right _ hcw'
  rw [hValEq] at c2
  exact ⟨0, aW, m_c, s_c, rfl, rfl, hHeapT, hHeapW, hEnvC, hMemC, hInvC, c2, c1, c3, c4.trans hCostLe⟩

/-! ### Body-runner heap, argument, and `mkRunB` lemmas -/

theorem encGt_length_eq (g : Gt) : (TwinRC.encGt g).length = 3 := by
  cases g <;> rfl

theorem encGtL_length_eq (gs : List Gt) : (TwinRC.encGtL gs).length = 3 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [TwinRC.encGtL, List.flatMap_cons, List.length_append, encGt_length_eq,
      List.length_cons] at ih ⊢
    omega

theorem encGtL_mem_le_of_wf {base : ℕ} {gs : List Gt} (hwf : WF base gs) :
    ∀ x ∈ TwinRC.encGtL gs, x.natAbs ≤ max 3 (base + gs.length) := by
  intro x hx
  unfold TwinRC.encGtL at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨g, hg, hxg⟩ := hx
  rw [List.mem_iff_getElem] at hg
  obtain ⟨j, hj, rfl⟩ := hg
  have hr := hwf j hj
  cases hg' : gs[j] with
  | const b =>
    rw [hg'] at hxg
    simp only [TwinRC.encGt, List.mem_cons, List.not_mem_nil, or_false] at hxg
    have hb : b.val < 2 := b.val_lt
    rcases hxg with rfl | rfl | rfl <;> (simp only [Int.natAbs_natCast, Int.natAbs_zero]; omega)
  | not a =>
    rw [hg'] at hxg hr
    simp only [TwinRC.encGt, List.mem_cons, List.not_mem_nil, or_false] at hxg
    have ha : a < base + j := hr
    rcases hxg with rfl | rfl | rfl <;> (simp only [Int.natAbs_natCast, Int.natAbs_zero, Int.natAbs_one]; omega)
  | and a b =>
    rw [hg'] at hxg hr
    simp only [TwinRC.encGt, List.mem_cons, List.not_mem_nil, or_false] at hxg
    have ha : a < base + j := hr.1
    have hb : b < base + j := hr.2
    rcases hxg with rfl | rfl | rfl
    · change 2 ≤ _; omega
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
  | xor a b =>
    rw [hg'] at hxg hr
    simp only [TwinRC.encGt, List.mem_cons, List.not_mem_nil, or_false] at hxg
    have ha : a < base + j := hr.1
    have hb : b < base + j := hr.2
    rcases hxg with rfl | rfl | rfl
    · change 3 ≤ _; omega
    · rw [Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega

theorem encPort_length_eq {a b : ℕ} (W : ℕ) (P : Port a b) :
    (HornerTwin.encPort W P).length = a * b * W := by
  unfold HornerTwin.encPort IBC.LP.encL
  rw [List.length_map, List.length_flatMap]
  have hinner : ∀ i : Fin a, ((List.finRange b).flatMap fun j => (List.range W).map (P i j)).length = b * W := by
    intro i
    rw [List.length_flatMap]
    simp [List.map_const', List.sum_replicate, smul_eq_mul]
  simp [hinner, List.map_const', List.sum_replicate, smul_eq_mul, mul_assoc]

private theorem out_end_le (k r h base : ℕ) :
    BilinearEmit.outBase k r h base + BilinearEmit.cells k h ≤ base + BilinearEmit.count k r h := by
  cases h <;> simp [BilinearEmit.outBase, BilinearEmit.cells, BilinearEmit.count]
  omega

theorem kOut_lt_cost (K : Kernel) (I J : Fin (K.k ^ K.h)) (t : ℕ) :
    HornerTwin.kOut K I J t < K.cost := by
  let base := 2 * BilinearEmit.cells K.k K.h
  let a := IndexCost.contiguous K.k K.h 0
  let b := IndexCost.contiguous K.k K.h (BilinearEmit.cells K.k K.h)
  have ha : BilinearEmit.Smaller a base := fun i j => by
    have hxy := BilinearEmit.xy_lt K.k K.h i j
    unfold a IndexCost.contiguous; dsimp [base]; omega
  have hb : BilinearEmit.Smaller b base := fun i j => by
    have hxy := BilinearEmit.xy_lt K.k K.h i j
    unfold b IndexCost.contiguous; dsimp [base]; omega
  let ls := BilinearEmit.generate K.q K.h base a b
  let pre := BooleanLower.expressions ls
  let tail := ExactProduct.divs (ExactProduct.divideBits K.q K.C K.w K.s K.h)
    (ExactProduct.denominator K.q K.h) (BilinearEmit.outBase K.k K.r K.h base) (BilinearEmit.cells K.k K.h)
  let es := pre ++ tail
  have hcodes : ls.map BilinearEmit.Line.dst = List.range' base ls.length := by
    dsimp [ls]; rw [BilinearEmit.generate_length, BilinearEmit.generate_codes]
  have htop : ∀ l ∈ ls, BilinearEmit.Earlier l :=
    fun l hl => (BilinearEmit.generate_topological K.q K.h base a b ha hb l hl).1
  have hPre : LetsOK pre base := BooleanLower.expressions_ok ls base hcodes htop
  have hlen : pre.length = BilinearEmit.count K.k K.r K.h := by
    simp [pre, BooleanLower.expressions, ls, BilinearEmit.generate_length]
  have htail : tail.length = BilinearEmit.cells K.k K.h := by simp [tail, ExactProduct.divs]
  have inIdx (j : Fin (BilinearEmit.cells K.k K.h)) :
      BilinearEmit.outBase K.k K.r K.h base + j.val < base + pre.length := by
    have he' := out_end_le K.k K.r K.h base
    have hj := j.isLt
    omega
  have tailOK : BlkOK tail (base + pre.length) := by
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    exact WExp.varsLt_divE (e := .var _) (inIdx j) _ _ _
  have hOK : LetsOK es base := LetsOK_append hPre tailOK.letsOK
  have hWWF : WWF base (letsProg base es) :=
    (letsComp_spec es id base base (fun _ => 0) (fun _ => 0) hOK (fun _ hu => ⟨hu, rfl⟩)).1
  let u := base + BilinearEmit.count K.k K.r K.h +
    BilinearEmit.xy K.k K.h ((DyadicM10b.radix K.k K.h).symm I) ((DyadicM10b.radix K.k K.h).symm J)
  have hu : u < base + es.length := by
    have hxy := BilinearEmit.xy_lt K.k K.h ((DyadicM10b.radix K.k K.h).symm I) ((DyadicM10b.radix K.k K.h).symm J)
    have hlen_es : es.length = pre.length + tail.length := List.length_append
    omega
  have hreg : letsReg base es u < base + (letsProg base es).length :=
    ((letsComp_spec es id base base (fun _ => 0) (fun _ => 0) hOK (fun _ hu => ⟨hu, rfl⟩)).2.2.1 u hu).1
  have hW : 1 ≤ K.W := K.pos
  have hin : ∀ i < base, Below (base * K.W + 2) (inWords K.W i) := by
    intro i hi w hw
    simp only [inWords, List.mem_range'] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    have : i * K.W + K.W ≤ base * K.W := by
      have : (i + 1) * K.W ≤ base * K.W := Nat.mul_le_mul_right K.W hi
      linarith
    omega
  have hcw := (GateTwin.comp_WF (z0 := base * K.W) (z1 := base * K.W + 1) hW
    (letsProg base es) (base * K.W + 2) (inWords K.W) base
    hWWF (by omega) (by omega) hin (fun _ => by simp [inWords])).2 (letsReg base es u) hreg
  have hgs : K.gs = wcirc K.W base (letsProg base es) := by
    unfold Kernel.gs
    exact ProductSetup.compiler_value K.q K.hk K.hr K.C K.h K.w K.s
  have hout : ComplexWire.output K.q K.C K.h K.w K.s I J =
      (SLC.comp K.W (base * K.W) (base * K.W + 1) (base * K.W + 2) (inWords K.W) base
        (letsProg base es)).2 (letsReg base es u) := rfl
  have hbel : Below (K.p + K.gs.length) (ComplexWire.output K.q K.C K.h K.w K.s I J) := by
    have hlen_wc : (wcirc K.W base (letsProg base es)).length =
        2 + (SLC.comp K.W (base * K.W) (base * K.W + 1) (base * K.W + 2) (inWords K.W) base (letsProg base es)).1.length := by
      simp only [wcirc, List.length_cons]
      omega
    have hkp : K.p = base * K.W := rfl
    have heq : K.p + K.gs.length = base * K.W + 2 +
        (SLC.comp K.W (base * K.W) (base * K.W + 1) (base * K.W + 2) (inWords K.W) base (letsProg base es)).1.length := by
      rw [hkp, hgs, hlen_wc]; omega
    rw [heq, hout]
    exact hcw
  unfold HornerTwin.kOut
  by_cases ht : t < (ComplexWire.output K.q K.C K.h K.w K.s I J).length
  · rw [List.getD_eq_getElem _ _ ht]
    have hlt := hbel _ (List.getElem_mem ht)
    unfold Kernel.cost; omega
  · rw [List.getD_eq_default _ _ (by omega)]
    unfold Kernel.cost; omega

theorem encPort_kOut_mem_lt (K : Kernel) :
    ∀ x ∈ HornerTwin.encPort K.W (HornerTwin.kOut K), x.natAbs < K.cost := by
  intro x hx
  unfold HornerTwin.encPort IBC.LP.encL at hx
  simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hx
  obtain ⟨v, ⟨I, -, J, -, t, -, rfl⟩, rfl⟩ := hx
  rw [Int.natAbs_natCast]
  exact kOut_lt_cost K I J t

theorem encBits_length_eq {K : ℕ} (w : Fin K → ZMod 2) : (RowsTwin.encBits w).length = K := by
  simp [RowsTwin.encBits]

theorem flatMap_encBits_length {K : ℕ} (ds : List (Fin K → ZMod 2)) :
    (ds.flatMap RowsTwin.encBits).length = ds.length * K := by
  induction ds with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, encBits_length_eq, ih]
    ring

theorem flatMap_encBits_mem_lt {K : ℕ} (ds : List (Fin K → ZMod 2)) :
    ∀ x ∈ ds.flatMap RowsTwin.encBits, x.natAbs < 2 := by
  intro x hx
  rw [List.mem_flatMap] at hx
  obtain ⟨w, -, hxw⟩ := hx
  unfold RowsTwin.encBits at hxw
  rw [List.mem_ofFn] at hxw
  obtain ⟨t, rfl⟩ := hxw
  rw [Int.natAbs_natCast]
  exact (w t).val_lt

private theorem card_succ_ge_claim (C : Config) [NeZero C.Q] (i : ℕ) : card C i ≤ card C (i + 1) := by
  have h : card C (i + 1) = WiredPhaseAddressIndex.count C i * card C i := rfl
  have p := AssembledBit.card_pos C (i + 1)
  rw [h] at p ⊢
  have c : 0 < WiredPhaseAddressIndex.count C i :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at p; omega
  exact Nat.le_mul_of_pos_left _ c

private theorem card_mono_claim (C : Config) [NeZero C.Q] {i j : ℕ} (h : i ≤ j) : card C i ≤ card C j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hi | hi
    · exact (ih (by omega)).trans (card_succ_ge_claim C j)
    · rw [Nat.le_antisymm h hi]

private theorem card_le_twoD_claim (C : Config) [NeZero C.Q] {i : ℕ} (hi : i ≤ C.J) :
    card C i ≤ 2 ^ (AssembledBit.D C) :=
  (card_mono_claim C hi).trans (AssembledBit.caps C).2.2.2.1

private theorem list_mem_le_sum {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp only [List.sum_cons]; omega
    · have := ih hx; simp only [List.sum_cons]; omega

private theorem pubArgs_mem_lt {C₀ n p i Zb : ℕ}
    (hi : i < (final C₀ n p).J)
    (hTS_le : BodyTwin.tailSmall C₀ n p i + n + 10 ≤ Zb) :
    ∀ x ∈ BodyTwin.pubArgs C₀ n p i, x.natAbs < 2 ^ Zb := by
  have hTS_pow : BodyTwin.tailSmall C₀ n p i + 1 < 2 ^ Zb :=
    lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  dsimp only [BodyTwin.tailSmall] at hTS_le hTS_pow
  have hdim0 : dim (final C₀ n p) 0 ≤ 2 ^ n :=
    dim_le (C₀ := C₀) (n := n) (p := p) (j := 0) (Nat.zero_le _)
  have hdimi : dim (final C₀ n p) i ≤ 2 ^ n :=
    dim_le (C₀ := C₀) (n := n) (p := p) (j := i) hi.le
  have hdimi1 : dim (final C₀ n p) (i + 1) ≤ 2 ^ n :=
    dim_le (C₀ := C₀) (n := n) (p := p) (j := i + 1) hi
  have hdrop : (final C₀ n p).drop (i + 1) ≤ dim (final C₀ n p) (i + 1) := by
    change (final C₀ n p).drop (i + 1) ≤ dim (final C₀ n p) i + (final C₀ n p).drop (i + 1); omega
  have h2n_lt : 2 ^ n < 2 ^ Zb := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hd0_eq : (final C₀ n p).d₀ = dim (final C₀ n p) 0 := rfl
  have hcard_i : card (final C₀ n p) i < 2 ^ Zb :=
    lt_of_le_of_lt (card_le_twoD_claim (final C₀ n p) hi.le)
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hcard_i1 : card (final C₀ n p) (i + 1) < 2 ^ Zb :=
    lt_of_le_of_lt (card_le_twoD_claim (final C₀ n p) hi)
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hQ_lt : (final C₀ n p).Q < 2 ^ Zb :=
    lt_of_lt_of_le (Nat.lt_size_self (final C₀ n p).Q)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hPr_lt : (final C₀ n p).prime < 2 ^ Zb :=
    lt_of_lt_of_le (Nat.lt_size_self (final C₀ n p).prime)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hrowQ : SubcubicFile.rowQ n p < 2 ^ Zb := by
    have hrb : SubcubicFile.rowQ n p = 2 * (final C₀ n p).Bbits := rfl
    have h2x : 2 * (final C₀ n p).Bbits < 2 ^ ((final C₀ n p).Bbits + 2) := by
      have := Nat.lt_two_pow_self (n := (final C₀ n p).Bbits)
      rw [pow_add]; norm_num; omega
    rw [hrb]
    exact lt_of_lt_of_le h2x (Nat.pow_le_pow_right (by norm_num) (by omega))
  intro x hxP
  dsimp only [BodyTwin.pubArgs] at hxP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxP
  rcases hxP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; exact lt_of_le_of_lt (hd0_eq ▸ hdim0) h2n_lt
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; exact hQ_lt
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; exact hPr_lt
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; exact lt_of_le_of_lt (hdrop.trans hdimi1) h2n_lt
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; exact lt_of_le_of_lt hdimi h2n_lt
  · rw [Int.natAbs_natCast]; exact lt_of_le_of_lt hdimi1 h2n_lt
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; exact hcard_i
  · rw [Int.natAbs_natCast]; exact hcard_i1
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; exact hrowQ

private theorem mkRunB {C₀ n p r cb jb MF cF MFw KS cS Zb i : ℕ}
    {R : Recipe (final C₀ n p)} {Tb : IBC.LP.LProg}
    (hb : ∀ (C₀ n p : ℕ) (R : Recipe (final C₀ n p)) (i aK aU Z : ℕ) (m : IBC.LP.Mem) (s : IBC.St),
      FrontTwin.FrontOK (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) → i < (final C₀ n p).J →
      Bilinear.BaseIdentity R.formula →
      FrontTwin.FrontHeap (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU m →
      BodyTwin.bodyFit R i cb jb ≤ Z → Tb.lmax ≤ Z → 3 + 64 + Tb.depth < 2 ^ Z →
      IBC.LP.EnvB Z (FrontTwin.frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++ BodyTwin.pubArgs C₀ n p i) →
      IBC.LP.MemB Z m →
      m.buf.length + (cb * (FrontTwin.frontWork (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) + 1) +
        BodyTwin.tailWork C₀ n p i cb jb) < 2 ^ Z →
      m.heap.length + (cb * (FrontTwin.frontWork (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) + 1) +
        BodyTwin.tailWork C₀ n p i cb jb) < 2 ^ Z →
      IBC.LP.Inv (FrontTwin.frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++ BodyTwin.pubArgs C₀ n p i) m s →
      let xs := FrontTwin.frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++ BodyTwin.pubArgs C₀ n p i
      (bodyC R i cb jb Z).val = bodies R i ∧
        (Tb.run xs m).buf = m.buf ++ BodyTwin.encBody (bodyC R i cb jb Z).val ∧
        IBC.LP.Inv xs (Tb.run xs m) ((IBC.LP.comp 64 Tb).run s).val ∧ IBC.LP.MemB Z (Tb.run xs m) ∧
        ((IBC.LP.comp 64 Tb).run s).val.out = s.out ∧
        ((IBC.LP.comp 64 Tb).run s).cost ≤ (bodyC R i cb jb Z).cost)
    (hi : i < (final C₀ n p).J)
    (hOK : FrontTwin.FrontOK (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)))
    (hId : Bilinear.BaseIdentity R.formula)
    (hBF : BodyTwin.bodyFit R i cb jb ≤ MF * (1 + n + p + r) ^ cF)
    (hFW : 16 * (FrontTwin.frontWork (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) + 8) < 2 ^ zW MFw n p r)
    (hTS : BodyTwin.tailSmall C₀ n p i ≤ KS * (1 + n + p + r) ^ cS)
    (hTW : BodyTwin.tailWork C₀ n p i cb jb ≤ cb * (2 ^ (n + 1)) ^ 2 * (KS * (1 + n + p + r) ^ cS + 1) ^ jb)
    (hZb : Zb = zB Tb cb jb MF cF MFw KS cS n p r) :
    ∃ (aK aU : ℕ) (m_b : IBC.LP.Mem) (s_b : IBC.St),
      let H : ChildFrame C₀ n p i (final C₀ n p) := ⟨R, R.lists i⟩
      let xs_b := FrontTwin.frontArgs H aK aU ++ BodyTwin.pubArgs C₀ n p i
      aK = 0 ∧ aU = (TwinRC.encGtL H.F.K.gs ++ HornerTwin.encPort H.F.K.W (HornerTwin.kOut H.F.K)).length ∧
      FrontTwin.FrontHeap H aK aU m_b ∧
      IBC.LP.EnvB Zb xs_b ∧ IBC.LP.MemB Zb m_b ∧
      m_b.buf.length + (cb * (FrontTwin.frontWork H + 1) + BodyTwin.tailWork C₀ n p i cb jb) < 2 ^ Zb ∧
      m_b.heap.length + (cb * (FrontTwin.frontWork H + 1) + BodyTwin.tailWork C₀ n p i cb jb) < 2 ^ Zb ∧
      IBC.LP.Inv xs_b m_b s_b ∧
      (Tb.run xs_b m_b).buf = m_b.buf ++ BodyTwin.encBody (bodyC R i cb jb Zb).val ∧
      IBC.LP.Inv xs_b (Tb.run xs_b m_b) ((IBC.LP.comp 64 Tb).run s_b).val ∧
      IBC.LP.MemB Zb (Tb.run xs_b m_b) ∧
      ((IBC.LP.comp 64 Tb).run s_b).val.out = s_b.out ∧
      ((IBC.LP.comp 64 Tb).run s_b).cost ≤ (bodyC R i cb jb Zb).cost := by
  let C := final C₀ n p
  let H : ChildFrame C₀ n p i C := ⟨R, R.lists i⟩
  let K := H.F.K
  let lK : List ℤ := TwinRC.encGtL K.gs ++ HornerTwin.encPort K.W (HornerTwin.kOut K)
  let lU : List ℤ := H.ds.flatMap RowsTwin.encBits
  let aU := lK.length
  let m_b : IBC.LP.Mem := ⟨[], lK ++ lU⟩
  let xs_b := FrontTwin.frontArgs H 0 aU ++ BodyTwin.pubArgs C₀ n p i
  let s_b := initSt xs_b m_b
  have hZb_eq : Zb = MF * (1 + n + p + r) ^ cF + zW MFw n p r + KS * (1 + n + p + r) ^ cS +
      jb * (KS * (1 + n + p + r) ^ cS + 1).size + 2 * n + cb + Tb.lmax + Tb.depth + 80 := hZb
  have hBF_le : BodyTwin.bodyFit R i cb jb ≤ Zb := by omega
  have hFH : FrontTwin.FrontHeap H 0 aU m_b :=
    ⟨heapAt_prefix lK lU, heapAt_suffix lK lU⟩
  -- Front work & heap size bounds
  have hCnt4 : 4 ≤ FrontTwin.frontCnt H := by unfold FrontTwin.frontCnt; omega
  have hCntPow : 16 ≤ FrontTwin.frontCnt H ^ 4 := by
    have : 4 ^ 4 ≤ FrontTwin.frontCnt H ^ 4 := Nat.pow_le_pow_left hCnt4 4
    omega
  have hDim1 : 1 ≤ FrontTwin.frontDim H := by unfold FrontTwin.frontDim; omega
  have hWid1 : 1 ≤ FrontTwin.frontWid H := by unfold FrontTwin.frontWid; omega
  have hFW_ge_ker : 16 * FrontTwin.frontKer H ≤ FrontTwin.frontWork H := by
    unfold FrontTwin.frontWork
    calc 16 * FrontTwin.frontKer H ≤ FrontTwin.frontCnt H ^ 4 * FrontTwin.frontKer H :=
          Nat.mul_le_mul_right _ hCntPow
      _ ≤ FrontTwin.frontCnt H ^ 4 * (FrontTwin.frontKer H + FrontTwin.frontDim H ^ 2 * (FrontTwin.frontWid H + 1) ^ 4) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hFW_ge_cnt4 : FrontTwin.frontCnt H ^ 4 ≤ FrontTwin.frontWork H := by
    unfold FrontTwin.frontWork
    have hpos : 1 ≤ FrontTwin.frontKer H + FrontTwin.frontDim H ^ 2 * (FrontTwin.frontWid H + 1) ^ 4 := by
      have : 1 ≤ FrontTwin.frontDim H ^ 2 * (FrontTwin.frontWid H + 1) ^ 4 :=
        Nat.mul_pos (Nat.pow_pos hDim1) (Nat.pow_pos (by omega))
      omega
    exact Nat.le_mul_of_pos_right _ hpos
  have hlK_len : aU ≤ 3 * FrontTwin.frontKer H := by
    have h1 : (TwinRC.encGtL K.gs).length = 3 * K.gs.length := encGtL_length_eq K.gs
    have h2 : (HornerTwin.encPort K.W (HornerTwin.kOut K)).length = (K.k ^ K.h) * (K.k ^ K.h) * K.W :=
      encPort_length_eq K.W (HornerTwin.kOut K)
    have hgs : K.gs.length ≤ K.cost := by unfold Kernel.cost; omega
    have hport : (K.k ^ K.h) * (K.k ^ K.h) * K.W ≤ (K.k ^ K.h + 1) ^ 2 * (K.W + 1) := by
      have hsq : (K.k ^ K.h) * (K.k ^ K.h) ≤ (K.k ^ K.h + 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      exact Nat.mul_le_mul hsq (by omega)
    have hlen : aU = (TwinRC.encGtL K.gs).length + (HornerTwin.encPort K.W (HornerTwin.kOut K)).length :=
      List.length_append
    unfold FrontTwin.frontKer
    dsimp only [K] at hlen h1 h2 hgs hport
    omega
  have hlU_len : lU.length ≤ FrontTwin.frontCnt H ^ 4 := by
    have hlen : lU.length = H.ds.length * (H.C.K₁ + H.C.K₂) := flatMap_encBits_length H.ds
    have h1 : H.ds.length ≤ FrontTwin.frontCnt H := by unfold FrontTwin.frontCnt; omega
    have h2 : H.C.K₁ + H.C.K₂ ≤ FrontTwin.frontCnt H := by unfold FrontTwin.frontCnt; omega
    have hsq : H.ds.length * (H.C.K₁ + H.C.K₂) ≤ FrontTwin.frontCnt H ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul h1 h2
    have hpow : FrontTwin.frontCnt H ^ 2 ≤ FrontTwin.frontCnt H ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hHeap_le : m_b.heap.length ≤ 2 * FrontTwin.frontWork H := by
    have hlen : m_b.heap.length = aU + lU.length := List.length_append
    omega
  have hzW_le_Zb : zW MFw n p r ≤ Zb := by omega
  have hFW_lt_Zb : 16 * (FrontTwin.frontWork H + 8) < 2 ^ Zb :=
    lt_of_lt_of_le hFW (Nat.pow_le_pow_right (by norm_num) hzW_le_Zb)
  have hKer_lt_Zb : 3 + K.cost < 2 ^ Zb := by
    have hkc : K.cost ≤ FrontTwin.frontKer H := by unfold FrontTwin.frontKer; dsimp [K]; omega
    omega
  -- MemB Zb m_b
  have hHeap_lt : m_b.heap.length < 2 ^ Zb := by
    have h1 : 2 * FrontTwin.frontWork H ≤ 16 * (FrontTwin.frontWork H + 8) := by omega
    exact lt_of_le_of_lt (hHeap_le.trans h1) hFW_lt_Zb
  have hMemB : IBC.LP.MemB Zb m_b := by
    refine ⟨(fun _ hx => nomatch hx), fun x hx => ?_, by simp [m_b], hHeap_lt⟩
    simp only [m_b, lK, List.mem_append] at hx
    rcases hx with (hxg | hxp) | hxu
    · have hwf : WF K.p K.gs := ComplexWireChain.kernel_wf K hOK.cert
      have hle := encGtL_mem_le_of_wf hwf x hxg
      have hkc : K.p + K.gs.length ≤ K.cost := by unfold Kernel.cost; omega
      exact lt_of_le_of_lt (hle.trans (max_le (Nat.le_add_right 3 K.cost) (hkc.trans (Nat.le_add_left K.cost 3)))) hKer_lt_Zb
    · have hlt := encPort_kOut_mem_lt K x hxp
      exact lt_trans hlt (lt_of_le_of_lt (Nat.le_add_left K.cost 3) hKer_lt_Zb)
    · have hlt := flatMap_encBits_mem_lt H.ds x hxu
      exact lt_trans hlt (lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2)
        (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ Zb)))
  -- EnvB Zb xs_b
  have hEnvB : IBC.LP.EnvB Zb xs_b := by
    intro x hx
    simp only [xs_b, List.mem_append] at hx
    rcases hx with hxF | hxP
    · simp only [FrontTwin.frontArgs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxF
      rcases hxF with hxPub | rfl | rfl
      · unfold IBC.LP.encL at hxPub
        rw [List.mem_map] at hxPub
        obtain ⟨v, hv, rfl⟩ := hxPub
        rw [Int.natAbs_natCast]
        have hv_le : v ≤ FrontTwin.frontNum H := list_mem_le_sum hv
        have hnum_le : (FrontTwin.frontNum H).size ≤ BodyTwin.bodyFit R i cb jb := by
          have h1 : FrontTwin.frontNum H ≤ FrontTwin.frontNum H + width C (exponent C₀ n p) (i + 1) +
              (bodies R i).code.length + cb * (FrontTwin.frontWork H + 1) + BodyTwin.tailWork C₀ n p i cb jb := by omega
          have h2 := Nat.size_le_size h1
          dsimp only [BodyTwin.bodyFit, H, C] at h2 ⊢
          omega
        exact lt_of_le_of_lt hv_le (lt_of_lt_of_le (Nat.lt_size_self _)
          (Nat.pow_le_pow_right (by norm_num) (hnum_le.trans hBF_le)))
      · rw [Int.natAbs_natCast]; exact Nat.two_pow_pos Zb
      · rw [Int.natAbs_natCast]
        have haU : aU ≤ m_b.heap.length := by
          change aU ≤ (lK ++ lU).length; rw [List.length_append]; exact Nat.le_add_right _ _
        exact lt_of_le_of_lt haU hHeap_lt
    · exact pubArgs_mem_lt hi (by omega) x hxP
  -- Buffer & heap headroom < 2^Zb
  have hTW_lt : BodyTwin.tailWork C₀ n p i cb jb < 2 ^ (cb + 2 * (n + 1) + jb * (KS * (1 + n + p + r) ^ cS + 1).size) := by
    have hcb : cb < 2 ^ cb := Nat.lt_two_pow_self
    have hsq : (2 ^ (n + 1)) ^ 2 = 2 ^ (2 * (n + 1)) := by rw [← pow_mul, Nat.mul_comm]
    have hts : (KS * (1 + n + p + r) ^ cS + 1) ^ jb ≤ 2 ^ (jb * (KS * (1 + n + p + r) ^ cS + 1).size) := by
      calc (KS * (1 + n + p + r) ^ cS + 1) ^ jb
          ≤ (2 ^ (KS * (1 + n + p + r) ^ cS + 1).size) ^ jb := Nat.pow_le_pow_left (Nat.lt_size_self _).le jb
        _ = 2 ^ (jb * (KS * (1 + n + p + r) ^ cS + 1).size) := by rw [← pow_mul, Nat.mul_comm]
    have hprod : cb * (2 ^ (n + 1)) ^ 2 * (KS * (1 + n + p + r) ^ cS + 1) ^ jb <
        2 ^ cb * 2 ^ (2 * (n + 1)) * 2 ^ (jb * (KS * (1 + n + p + r) ^ cS + 1).size) := by
      have h1 : cb * (2 ^ (n + 1)) ^ 2 < 2 ^ cb * 2 ^ (2 * (n + 1)) := by
        rw [hsq]; exact Nat.mul_lt_mul_of_pos_right hcb (Nat.two_pow_pos _)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hts) (Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _))
    have hpow : 2 ^ cb * 2 ^ (2 * (n + 1)) * 2 ^ (jb * (KS * (1 + n + p + r) ^ cS + 1).size) =
        2 ^ (cb + 2 * (n + 1) + jb * (KS * (1 + n + p + r) ^ cS + 1).size) := by
      rw [← pow_add, ← pow_add]
    exact lt_of_le_of_lt hTW (hprod.trans_eq hpow)
  have hFW_part : m_b.heap.length + cb * (FrontTwin.frontWork H + 1) < 2 ^ (cb + 2 + zW MFw n p r) := by
    have h1 : m_b.heap.length + cb * (FrontTwin.frontWork H + 1) ≤ (cb + 2) * (FrontTwin.frontWork H + 1) := by
      rw [Nat.add_mul]; omega
    have h2 : cb + 2 < 2 ^ (cb + 2) := Nat.lt_two_pow_self
    have h3 : FrontTwin.frontWork H + 1 < 2 ^ zW MFw n p r :=
      lt_of_le_of_lt (by omega : FrontTwin.frontWork H + 1 ≤ 16 * (FrontTwin.frontWork H + 8)) hFW
    have h4 : (cb + 2) * (FrontTwin.frontWork H + 1) < 2 ^ (cb + 2) * 2 ^ zW MFw n p r :=
      Nat.mul_lt_mul_of_lt_of_lt h2 h3
    rw [← pow_add] at h4
    exact lt_of_le_of_lt h1 h4
  have hHeapRoom : m_b.heap.length + (cb * (FrontTwin.frontWork H + 1) + BodyTwin.tailWork C₀ n p i cb jb) < 2 ^ Zb := by
    have h1 : 2 ^ (cb + 2 + zW MFw n p r) ≤ 2 ^ (Zb - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (cb + 2 * (n + 1) + jb * (KS * (1 + n + p + r) ^ cS + 1).size) ≤ 2 ^ (Zb - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (Zb - 1) + 2 ^ (Zb - 1) = 2 ^ Zb := by
      have hzpos : 1 ≤ Zb := by omega
      conv_rhs => rw [show Zb = (Zb - 1) + 1 by omega, pow_succ]
      omega
    calc m_b.heap.length + (cb * (FrontTwin.frontWork H + 1) + BodyTwin.tailWork C₀ n p i cb jb)
        = (m_b.heap.length + cb * (FrontTwin.frontWork H + 1)) + BodyTwin.tailWork C₀ n p i cb jb := by
          rw [Nat.add_assoc]
      _ < 2 ^ (Zb - 1) + 2 ^ (Zb - 1) :=
          Nat.add_lt_add (lt_of_lt_of_le hFW_part h1) (lt_of_lt_of_le hTW_lt h2)
      _ = 2 ^ Zb := h3
  have hBufRoom : m_b.buf.length + (cb * (FrontTwin.frontWork H + 1) + BodyTwin.tailWork C₀ n p i cb jb) < 2 ^ Zb := by
    simp only [m_b, List.length_nil, zero_add]
    exact lt_of_le_of_lt (Nat.le_add_left _ _) hHeapRoom
  have hInvB : IBC.LP.Inv xs_b m_b s_b := initSt_inv xs_b m_b
  obtain ⟨-, b2, b3, b4, b5, b6⟩ := hb C₀ n p R i 0 aU Zb m_b s_b hOK hi hId hFH hBF_le
    (by omega) (by have := Nat.lt_two_pow_self (n := Zb); omega) hEnvB hMemB hBufRoom hHeapRoom hInvB
  exact ⟨0, aU, m_b, s_b, rfl, rfl, hFH, hEnvB, hMemB, hBufRoom, hHeapRoom, hInvB, b2, b3, b4, b5, b6⟩

/-! ### The total, in the natural numbers -/

/-- **Both totals are at most `(big + 1) Q`**, where `big` collects the enveloped sizes and `Q` the
polynomial ones (pure arithmetic over the bound of `core`). -/
theorem total_le (cw kc cr cap kz tc F kb pb wk J L W K Z cbz gc : ℕ) (hcap : cap ≤ L) :
    let Q := cw*kc+cr*kz+tc+kb+pb+wk+J*(28*W+16*K+46)*(3*cbz+3)+(W+6*K+20)*(3*cbz+3)+
      (3*Z+7)*(cbz+gc)
    cw*kc+(cr*(cap+1)*kz+tc+F*kb+pb+wk+J*((4*L+28*W+16*K+42)*(3*cbz+3))+
      (L+1)*(W+6*K+20)*(3*cbz+3)) ≤ (L+F+1)*Q ∧
    cw*kc+(cr*(cap+1)*kz+tc+F*kb+pb+wk+J*((4*L+28*W+16*K+42)*(3*cbz+3))+
      (L+1)*(W+6*K+20)*(3*cbz+3)+((L+3*Z+6)*cbz+L*gc)) ≤ (L+F+1)*Q := by
  intro Q
  set B := L+F+1 with hB
  have hL : L+1 ≤ B := by omega
  have hF : F ≤ B := by omega
  have h1 : 1 ≤ B := by omega
  have p1 : cw*kc ≤ B*(cw*kc) := Nat.le_mul_of_pos_left _ h1
  have p2 : cr*(cap+1)*kz ≤ B*(cr*kz) := by
    calc cr*(cap+1)*kz = (cap+1)*(cr*kz) := by ring
      _ ≤ B*(cr*kz) := Nat.mul_le_mul_right _ (by omega)
  have p3 : tc ≤ B*tc := Nat.le_mul_of_pos_left _ h1
  have p4 : F*kb ≤ B*kb := Nat.mul_le_mul_right _ hF
  have p5 : pb ≤ B*pb := Nat.le_mul_of_pos_left _ h1
  have p6 : wk ≤ B*wk := Nat.le_mul_of_pos_left _ h1
  have q7 : 4*L+28*W+16*K+42 ≤ B*(28*W+16*K+46) := by nlinarith
  have p7 : J*((4*L+28*W+16*K+42)*(3*cbz+3)) ≤ B*(J*(28*W+16*K+46)*(3*cbz+3)) := by
    calc J*((4*L+28*W+16*K+42)*(3*cbz+3)) ≤ J*((B*(28*W+16*K+46))*(3*cbz+3)) := by gcongr
      _ = B*(J*(28*W+16*K+46)*(3*cbz+3)) := by ring
  have p8 : (L+1)*(W+6*K+20)*(3*cbz+3) ≤ B*((W+6*K+20)*(3*cbz+3)) := by
    calc (L+1)*(W+6*K+20)*(3*cbz+3) = (L+1)*((W+6*K+20)*(3*cbz+3)) := by ring
      _ ≤ B*((W+6*K+20)*(3*cbz+3)) := Nat.mul_le_mul_right _ hL
  have p9 : (L+3*Z+6)*cbz+L*gc ≤ B*((3*Z+7)*(cbz+gc)) := by
    have a : L+3*Z+6 ≤ B*(3*Z+7) := by nlinarith
    have b : L ≤ B*(3*Z+7) := by nlinarith
    calc (L+3*Z+6)*cbz+L*gc ≤ (B*(3*Z+7))*cbz+(B*(3*Z+7))*gc :=
          Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_right _ b)
      _ = B*((3*Z+7)*(cbz+gc)) := by ring
  have sum : B*Q = B*(cw*kc)+B*(cr*kz)+B*tc+B*kb+B*pb+B*wk+B*(J*(28*W+16*K+46)*(3*cbz+3))+
      B*((W+6*K+20)*(3*cbz+3))+B*((3*Z+7)*(cbz+gc)) := by simp only [Q]; ring
  have e9 : 0 ≤ B*((3*Z+7)*(cbz+gc)) := Nat.zero_le _
  constructor <;> omega


theorem Kc_mono {Z Z' : ℕ} (h : Z ≤ Z') : IBC.LP.Kc Z ≤ IBC.LP.Kc Z' := by
  unfold IBC.LP.Kc
  have := cB_mono h
  omega

/-- The root input is no larger than the root state width. -/
theorem root_le_width (d W e : ℕ) (hd : 0<d) : 2*d*d+W+e ≤ RecordRoot.cap d W e := by
  rw [RecordRoot.length_formula]
  have : 1 ≤ d*d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  nlinarith

/-- **The classical claims for one formula, from the level-size bounds `FrontEnv` and the four
compiled leaf runners**: establishes the width, value, concrete compiled-run, total-cost, and
evaluation bounds at widths `zW`, `zR`, `zB`, `zT`, `zC`. -/
theorem claim_of_front {γ : ℝ} (hγ : 0<γ) {x : ℝ} (f : Fixed x) (cf S : ℕ) (hF : FrontBound γ f cf S)
    (Tb : IBC.LP.LProg) (cb jb : ℕ) (Tt : IBC.LP.LProg) (ct jt : ℕ) (Tr : IBC.LP.LProg) (cr : ℕ)
    (Tc : IBC.LP.LProg)
    (hb : ∀ (C₀ n p : ℕ) (R : Recipe (final C₀ n p)) (i aK aU Z : ℕ) (m : IBC.LP.Mem) (s : IBC.St),
      FrontTwin.FrontOK (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) → i < (final C₀ n p).J →
      Bilinear.BaseIdentity R.formula →
      FrontTwin.FrontHeap (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU m →
      BodyTwin.bodyFit R i cb jb ≤ Z → Tb.lmax ≤ Z → 3 + 64 + Tb.depth < 2 ^ Z →
      IBC.LP.EnvB Z (FrontTwin.frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++ BodyTwin.pubArgs C₀ n p i) →
      IBC.LP.MemB Z m →
      m.buf.length + (cb * (FrontTwin.frontWork (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) + 1) +
        BodyTwin.tailWork C₀ n p i cb jb) < 2 ^ Z →
      m.heap.length + (cb * (FrontTwin.frontWork (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) + 1) +
        BodyTwin.tailWork C₀ n p i cb jb) < 2 ^ Z →
      IBC.LP.Inv (FrontTwin.frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++ BodyTwin.pubArgs C₀ n p i) m s →
      let xs := FrontTwin.frontArgs (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) aK aU ++ BodyTwin.pubArgs C₀ n p i
      (bodyC R i cb jb Z).val = bodies R i ∧
        (Tb.run xs m).buf = m.buf ++ BodyTwin.encBody (bodyC R i cb jb Z).val ∧
        IBC.LP.Inv xs (Tb.run xs m) ((IBC.LP.comp 64 Tb).run s).val ∧ IBC.LP.MemB Z (Tb.run xs m) ∧
        ((IBC.LP.comp 64 Tb).run s).val.out = s.out ∧
        ((IBC.LP.comp 64 Tb).run s).cost ≤ (bodyC R i cb jb Z).cost)
    (ht : ∀ (C₀ n p : ℕ) (R : Recipe (final C₀ n p)) (Z : ℕ) (m : IBC.LP.Mem) (s : IBC.St),
      ct * (TermTwin.termSize (final C₀ n p) (exponent C₀ n p) + 1) ≤ Z → Tt.lmax ≤ Z →
      3 + 9 + Tt.depth < 2 ^ Z → IBC.LP.EnvB Z (TermTwin.termArgs (final C₀ n p) (exponent C₀ n p)) → IBC.LP.MemB Z m →
      m.buf.length + ct * (TermTwin.termSize (final C₀ n p) (exponent C₀ n p) + 1) ^ jt < 2 ^ Z →
      m.heap.length + ct * (TermTwin.termSize (final C₀ n p) (exponent C₀ n p) + 1) ^ jt < 2 ^ Z →
      IBC.LP.Inv (TermTwin.termArgs (final C₀ n p) (exponent C₀ n p)) m s →
      let xs := TermTwin.termArgs (final C₀ n p) (exponent C₀ n p)
      IBC.LP.Inv xs (Tt.run xs m) ((IBC.LP.comp 9 Tt).run s).val ∧
        (Tt.run xs m).buf = m.buf ++ TermTwin.encCirc (terminalC R ct jt Z).val ∧
        ((IBC.LP.comp 9 Tt).run s).val.out = s.out ∧ ((IBC.LP.comp 9 Tt).run s).cost ≤ (terminalC R ct jt Z).cost)
    (hr : ∀ (d W e : ℕ) (X : Exec.QArr d d) (aX Z : ℕ) (m : IBC.LP.Mem) (s : IBC.St),
      IBC.LP.HeapAt m aX (RootTwin.rootIn e X) → (2 * d * d + W + e).size + cr ≤ Z →
      IBC.LP.EnvB Z [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] → IBC.LP.MemB Z m →
      m.buf.length + cr * (RecordRoot.cap d W e + 1) < 2 ^ Z →
      m.heap.length + cr * (RecordRoot.cap d W e + 1) < 2 ^ Z →
      IBC.LP.Inv [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] m s →
      (RootTwin.rootC cr Z W e X).val = RecordRoot.rootPorts W e X ∧
        (Tr.run [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] m).buf = m.buf ++ RootTwin.encPins (RootTwin.rootC cr Z W e X).val ∧
        IBC.LP.Inv [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] (Tr.run [(W : ℤ), (e : ℤ), (d : ℤ), (aX : ℤ)] m)
          ((IBC.LP.comp 4 Tr).run s).val ∧
        ((IBC.LP.comp 4 Tr).run s).val.out = s.out ∧
        ((IBC.LP.comp 4 Tr).run s).cost ≤ (RootTwin.rootC cr Z W e X).cost)
    (hc : ∀ (C₀ n p : ℕ) (tape : Pipeline.SeedPrefix) (Z aT aW : ℕ) (m : IBC.LP.Mem) (s : IBC.St),
      (∀ w ∈ tape, w.length = tapeR tape) →
      IBC.LP.HeapAt m aT (IBC.LP.encL tape.flatten) →
      IBC.LP.HeapAt m aW (SampleTwin.tbl (final C₀ n p).J (GateBank.wires (final C₀ n p)) (ScheduledBank.steps (scheduled C₀ n p) C₀)) →
      SampleTwin.codesB (final C₀ n p).J (ScheduledBank.seedBits C₀ n) (GateBank.wires (final C₀ n p))
        (ScheduledBank.steps (scheduled C₀ n p) C₀) ≤ Z →
      Tc.lmax ≤ Z → 3 + 7 + Tc.depth < 2 ^ Z →
      IBC.LP.EnvB Z (SampleTwin.args (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
        (tapeR tape) tape.length aT aW) → IBC.LP.MemB Z m →
      m.buf.length + SampleTwin.codesW (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂)
        (ScheduledBank.seedBits C₀ n) (tapeR tape) (ScheduledBank.steps (scheduled C₀ n p) C₀) < 2 ^ Z →
      m.heap.length + SampleTwin.codesW (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂)
        (ScheduledBank.seedBits C₀ n) (tapeR tape) (ScheduledBank.steps (scheduled C₀ n p) C₀) < 2 ^ Z →
      IBC.LP.Inv (SampleTwin.args (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
        (tapeR tape) tape.length aT aW) m s →
      let xs := SampleTwin.args (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
        (tapeR tape) tape.length aT aW
      IBC.LP.Inv xs (Tc.run xs m) ((IBC.LP.comp 7 Tc).run s).val ∧
        (Tc.run xs m).buf = m.buf ++ SampleTwin.encCodes (codesC C₀ n p tape Z).val ∧
        ((IBC.LP.comp 7 Tc).run s).val.out = s.out ∧ ((IBC.LP.comp 7 Tc).run s).cost ≤ (codesC C₀ n p tape Z).cost)
    (hE : FrontEnv γ f cf S cb jb) (C₀ : ℕ) :
    ∃ (K : ℝ) (c : ℕ), ClaimAt γ f cf S Tb cb jb Tt ct jt Tr cr Tc C₀ K c := by
  have h94 : (0:ℝ) ≤ 9/4+γ := by linarith
  have h2 : (2:ℝ) ≤ 9/4+γ := by linarith
  obtain ⟨K1,c1,h1⟩ := count_eval_of (by linarith) f cf S hF C₀
  obtain ⟨KF0,cF0,hF0⟩ := hF C₀
  obtain ⟨KL,cL,KL0,hL⟩ := lvl_env (by linarith) f cf S hF C₀
  obtain ⟨KF,cF,MF,hFE⟩ := hE C₀
  obtain ⟨KT,cT,hT⟩ := termSize_poly_pf C₀
  obtain ⟨KC,cC,hC⟩ := codesC_poly C₀
  obtain ⟨KS,cS,hS⟩ := BodyTwin.tailSmall_poly C₀
  obtain ⟨M0, hM0⟩ : ∃ M : ℕ, M = ⌈KL⌉₊+⌈9/4+γ⌉₊+cL+8 := ⟨_, rfl⟩
  obtain ⟨Mz, hMz⟩ : ∃ M : ℕ, M = M0+cr := ⟨_, rfl⟩
  obtain ⟨MFw, hMFw⟩ : ∃ M : ℕ, M = ⌈KF⌉₊+⌈9/4+γ⌉₊+cF+8 := ⟨_, rfl⟩
  have PJ := levels_polyN C₀
  have PW := (words_polyN C₀).2.2.2.2.1
  have PK := (words_polyN C₀).1
  have PD := (words_polyN C₀).2.2.2.1
  have PK12 : PolyN (fun n p _ => (final C₀ n p).K₁ + (final C₀ n p).K₂) :=
    (fields_polyN C₀).2.2.1.add (words_polyN C₀).2.1
  have PCand := candidates_polyN C₀
  have PZ := zW_polyN Mz
  have PZw := zW_polyN MFw
  have PE : PolyN (fun n p _ => exponent C₀ n p (final C₀ n p).J) :=
    U_polyN.mono fun _ _ _ => RecordRoot.grid_le le_rfl
  have PR : PolyN (fun n p r => zR Mz cr C₀ n p r) :=
    (((PZ.add PE).add (PolyN.const 4)).add (PolyN.const cr)).mono fun _ _ _ => le_of_eq rfl
  have PT : PolyN (fun n p _ => TermTwin.termSize (final C₀ n p) (exponent C₀ n p)) := polyN_of_np ⟨KT,cT,hT⟩
  have PZt : PolyN (fun n p _ => zT Tt ct jt C₀ n p) :=
    ((((((PolyN.const (ct+jt+1)).mul (PT.add (PolyN.const 1))).add (PolyN.const ct)).add
      (PolyN.const Tt.lmax)).add (PolyN.const Tt.depth)).add (PolyN.const 12)).mono fun _ _ _ => le_of_eq rfl
  have PZb : PolyN (fun n p r => zB Tb cb jb MF cF MFw KS cS n p r) := by
    have hks : PolyN (fun n p r => KS * (1 + n + p + r) ^ cS) :=
      ((PolyN.const KS).mul (PolyN.size.pow cS)).mono fun _ _ _ => le_of_eq rfl
    have hsz : PolyN (fun n p r => (KS * (1 + n + p + r) ^ cS + 1).size) :=
      (hks.add (PolyN.const 1)).mono fun _ _ _ => size_le_self _
    exact (((((((((PolyN.const MF).mul (PolyN.size.pow cF)).add PZw).add hks).add
      ((PolyN.const jb).mul hsz)).add ((PolyN.const 2).mul PolyN.var_n)).add
      (PolyN.const cb)).add (PolyN.const Tb.lmax)).add (PolyN.const Tb.depth)).add (PolyN.const 80) |>.mono
      fun _ _ _ => le_of_eq rfl
  let zCM : ℕ → ℕ → ℕ → ℕ := fun n p r =>
    KC * (1 + n + p + r) ^ cC + (final C₀ n p).J +
      ((final C₀ n p).K₁ + (final C₀ n p).K₂) + RecursiveTape.candidates C₀ n p r + 4
  let zCtop : ℕ → ℕ → ℕ → ℕ := fun n p r =>
    KC * (1 + n) ^ cC + zCM n p r + Tc.lmax + Tc.depth + 14
  have PZcTop : PolyN zCtop := by
    have zm : PolyN zCM :=
      ((((((PolyN.const KC).mul (PolyN.size.pow cC)).add PJ).add PK12).add PCand).add (PolyN.const 4)).mono
        fun _ _ _ => le_of_eq rfl
    exact (((((PolyN.const KC).mul (((PolyN.const 1).add PolyN.var_n).pow cC)).add zm).add
      (PolyN.const Tc.lmax)).add (PolyN.const Tc.depth)).add (PolyN.const 14) |>.mono fun _ _ _ => le_of_eq rfl
  have hZc_le_top : ∀ n p r, zC Tc KC cC C₀ n p r ≤ zCtop n p r := fun n p r => by
    have hcb0 : SampleTwin.codesB (final C₀ n p).J (ScheduledBank.seedBits C₀ n)
        (GateBank.wires (final C₀ n p)) (walk C₀ n p) ≤ KC * (1 + n) ^ cC :=
      (hC n p r [] (fun _ h => nomatch h)).2
    have hsz := size_le_self (zCM n p r)
    unfold zC
    show SampleTwin.codesB (final C₀ n p).J (ScheduledBank.seedBits C₀ n)
        (GateBank.wires (final C₀ n p)) (walk C₀ n p) + (zCM n p r).size + Tc.lmax + Tc.depth + 14 ≤
      KC * (1 + n) ^ cC + zCM n p r + Tc.lmax + Tc.depth + 14
    omega
  have PZc : PolyN (fun n p r => zC Tc KC cC C₀ n p r) := PZcTop.mono hZc_le_top
  -- the polynomial factor
  let Qn : ℕ → ℕ → ℕ → ℕ := fun n p r =>
    (KC*(1+n+p+r)^cC)*IBC.LP.Kc (zCtop n p r)+cr*IBC.LP.Kc (zR Mz cr C₀ n p r)+
    ct*(TermTwin.termSize (final C₀ n p) (exponent C₀ n p)+1)^jt*IBC.LP.Kc (zT Tt ct jt C₀ n p)+
    IBC.LP.Kc (zB Tb cb jb MF cF MFw KS cS n p r)+pubB (final C₀ n p)+RecordCostPoly.work (zW Mz n p r) (AssembledBit.D (final C₀ n p))+
    (final C₀ n p).J*(28*AssembledBit.W (final C₀ n p)+16*AssembledBit.K (final C₀ n p)+46)*(3*cB (zW Mz n p r)+3)+
    (AssembledBit.W (final C₀ n p)+6*AssembledBit.K (final C₀ n p)+20)*(3*cB (zW Mz n p r)+3)+
    (3*zW Mz n p r+7)*(cB (zW Mz n p r)+ProductSerial.gateCharge (zW Mz n p r+3))
  have PQ : PolyN Qn := by
    have cz := polyN_cB PZ
    exact ((((((((((PolyN.const KC).mul (PolyN.size.pow cC)).mul (polyN_Kc PZcTop)).add
      ((PolyN.const cr).mul (polyN_Kc PR))).add
      (((PolyN.const ct).mul ((PT.add (PolyN.const 1)).pow jt)).mul (polyN_Kc PZt))).add (polyN_Kc PZb)).add
      (polyN_pubB C₀)).add (polyN_work PZ PD)).add
      ((PJ.mul ((((PolyN.const 28).mul PW).add ((PolyN.const 16).mul PK)).add (PolyN.const 46))).mul
        (((PolyN.const 3).mul cz).add (PolyN.const 3)))).add
      (((PW.add ((PolyN.const 6).mul PK)).add (PolyN.const 20)).mul (((PolyN.const 3).mul cz).add (PolyN.const 3)))).add
      ((((PolyN.const 3).mul PZ).add (PolyN.const 7)).mul (cz.add (polyN_gateCharge (PZ.add (PolyN.const 3))))) |>.mono
      fun _ _ _ => le_of_eq rfl
  -- the enveloped factor
  let EL : ℕ → ℕ → ℕ → ℝ := fun n p r => envelope KL cL γ n p r+((final C₀ n p).J:ℝ)*
    ((cb:ℝ)*(envelope KF cF γ n p r+1)+(cb:ℝ)*((2:ℝ)^(n+1))^2*(((KS*(1+n+p+r)^cS+1 : ℕ):ℝ))^jb)
  have EEL : Enveloped γ EL := by
    have eF : Enveloped γ (fun n p r => (cb:ℝ)*(envelope KF cF γ n p r+1)) :=
      Enveloped.poly_mul (Poly.const (cb:ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
        (Enveloped.add (⟨KF,cF,fun _ _ _ => le_rfl⟩ : Enveloped γ (fun n p r => envelope KF cF γ n p r))
          ((Poly.const 1).env h94))
    have eT : Enveloped γ (fun n p r => (cb:ℝ)*((2:ℝ)^(n+1))^2*(((KS*(1+n+p+r)^cS+1 : ℕ):ℝ))^jb) := by
      have g : Poly (fun n p r => (cb:ℝ)*(((KS*(1+n+p+r)^cS+1 : ℕ):ℝ))^jb) :=
        (Poly.const (cb:ℝ)).mul ((((PolyN.const KS).mul (PolyN.size.pow cS)).add (PolyN.const 1)).real.pow
          (fun _ _ _ => Nat.cast_nonneg _) jb) (fun _ _ _ => Nat.cast_nonneg _)
      exact ((Quad.two_pow 1 g).env h2).mono fun n p r => le_of_eq (by ring)
    exact Enveloped.add (⟨KL,cL,fun _ _ _ => le_rfl⟩ : Enveloped γ (fun n p r => envelope KL cL γ n p r))
      (Enveloped.poly_mul PJ.real (fun _ _ _ => Nat.cast_nonneg _) (eF.add eT))
  have PQZ : PolyN (fun n p r => (zW Mz n p r + 1) * Qn n p r) :=
    (PZ.add (PolyN.const 1)).mul PQ
  have Etot : Enveloped γ (fun n p r => (((zW Mz n p r + 1) * Qn n p r : ℕ) : ℝ)*(EL n p r+1)) :=
    Enveloped.poly_mul PQZ.real (fun _ _ _ => Nat.cast_nonneg _) (EEL.add ((Poly.const 1).env h94))
  obtain ⟨K2,c2,-,K20,-,hK2⟩ := Etot.raise 0 0
  obtain ⟨Kr, crw, hKr⟩ := PR
  obtain ⟨Kb, cbw, hKb⟩ := PZb
  obtain ⟨Ktw, ctw, hKtw⟩ := PZt
  obtain ⟨Kcw, ccw, hKcw⟩ := PZc
  obtain ⟨cTot, hc1, hc2, hMz_le, hKr_le, hcrw_le, hKb_le, hcbw_le, hKtw_le, hctw_le, hKcw_le, hccw_le⟩ :
      ∃ cTot : ℕ, c1 ≤ cTot ∧ c2 ≤ cTot ∧ Mz ≤ cTot ∧ Kr ≤ cTot ∧ crw ≤ cTot ∧ Kb ≤ cTot ∧
        cbw ≤ cTot ∧ Ktw ≤ cTot ∧ ctw ≤ cTot ∧ Kcw ≤ cTot ∧ ccw ≤ cTot :=
    ⟨c1 + c2 + Mz + Kr + crw + Kb + cbw + Ktw + ctw + Kcw + ccw,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨max K1 K2, cTot, zW Mz, zR Mz cr C₀, zB Tb cb jb MF cF MFw KS cS, fun n p _ => zT Tt ct jt C₀ n p,
    zC Tc KC cC C₀, ?_, fun n p r X tape fits legal => ?_⟩
  · intro n p r
    have hpoly_le : ∀ {v Kv cv : ℕ}, v ≤ Kv * (1 + n + p + r) ^ cv → Kv ≤ cTot → cv ≤ cTot →
        v ≤ cTot * (1 + n + p + r) ^ cTot := fun hv hKv hcv =>
      hv.trans (Nat.mul_le_mul hKv (Nat.pow_le_pow_right (by omega) hcv))
    refine ⟨Nat.mul_le_mul_right _ hMz_le,
      hpoly_le (hKr n p r) hKr_le hcrw_le,
      hpoly_le (hKb n p r) hKb_le hcbw_le,
      hpoly_le (hKtw n p r) hKtw_le hctw_le,
      hpoly_le (hKcw n p r) hKcw_le hccw_le⟩
  intro C es R gl G w Z Zr Zb Zt Zc
  have K0 : 0 ≤ max K1 K2 := K20.trans (le_max_right _ _)
  have mono1 : envelope K1 c1 γ n p r ≤ envelope (max K1 K2) cTot γ n p r :=
    envelope_mono γ n p r K0 (le_max_left _ _) hc1
  have mono2 : envelope K2 c2 γ n p r ≤ envelope (max K1 K2) cTot γ n p r :=
    envelope_mono γ n p r K0 (le_max_right _ _) hc2
  have ct' : ∀ i<C.J, Certified (frame f cf S C₀ n p X tape i).F.K := fun i hi => (hF0 n p r X tape legal i hi).1
  obtain ⟨wf,hG1,ev⟩ := h1 n p r X tape fits legal
  have hG1' : (G:ℝ) ≤ envelope K1 c1 γ n p r := hG1
  -- sizes
  set L := lvl f cf S C₀ n p X tape with hLdef
  have hLv : (L:ℝ) ≤ envelope KL cL γ n p r := hL n p r X tape legal
  have fit0 : 16*(L+8) < 2^(zW M0 n p r) := by rw [hM0]; exact fits_zW hLv
  have fitZ : 16*(L+8) < 2^Z :=
    lt_of_lt_of_le fit0 (Nat.pow_le_pow_right (by norm_num) (zW_mono (by omega) n p r))
  have hB : G ≤ L ∧
      count (width C es) (AssembledBit.K C) (stages C es (bodies R)) (terminal R) C.J ≤ L ∧
      (∀ i<C.J, (bodies R i).code.length ≤ L) ∧
      (∀ i<C.J, (stages C es (bodies R) i).code.length ≤
        (bodies R i).code.length+4*(AssembledBit.W C)+2+(9+6*(AssembledBit.K C))) ∧
      (∀ i≤C.J, width C es i ≤ L) ∧
      4+AssembledBit.W C+132*(AssembledBit.W C)^2+2*AssembledBit.K C ≤ L ∧
      12*C.J ≤ L := lvl_bounds f cf S C₀ n p X tape fits ct'
  obtain ⟨hG,-,hbody,-,hwid,hsmall,-⟩ := hB
  have hAW : AssembledBit.A C < AssembledBit.W C := by
    unfold AssembledBit.W AssembledBit.D SignedDivision.width; omega
  -- the widths
  have hZ : Z = zW Mz n p r := rfl
  have hZr : Zr = zR Mz cr C₀ n p r := rfl
  have hZb : Zb = zB Tb cb jb MF cF MFw KS cS n p r := rfl
  have hZt : Zt = zT Tt ct jt C₀ n p := rfl
  have hZc : Zc = zC Tc KC cC C₀ n p r := rfl
  have zr1 : Zr = Z + es C.J + 4 + cr := rfl
  have zb1 : Zb = MF * (1 + n + p + r) ^ cF + zW MFw n p r + KS * (1 + n + p + r) ^ cS +
      jb * (KS * (1 + n + p + r) ^ cS + 1).size + 2 * n + cb + Tb.lmax + Tb.depth + 80 := rfl
  have zt1' : Zt = (ct+jt+1)*(TermTwin.termSize C es+1)+ct+Tt.lmax+Tt.depth+12 := rfl
  have zc1' : Zc = SampleTwin.codesB C.J (ScheduledBank.seedBits C₀ n) (GateBank.wires C) (walk C₀ n p) +
      (zCM n p r).size + Tc.lmax + Tc.depth + 14 := rfl
  have zz : Z = Mz*(n+Nat.log2 (n+p+r+2)+1) := rfl
  have z0 : zW M0 n p r = M0*(n+Nat.log2 (n+p+r+2)+1) := rfl
  have hzs : 1 ≤ n+Nat.log2 (n+p+r+2)+1 := by omega
  have zsplit : zW M0 n p r+cr ≤ Z := by
    rw [z0, zz, hMz, Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hzs) _
  have hrootCap : 2*dim C C.J*dim C C.J+AssembledBit.W C+es C.J ≤ RecordRoot.cap (dim C C.J) (AssembledBit.W C) (es C.J) :=
    root_le_width (dim C C.J) (AssembledBit.W C) (es C.J) (dimR_pos C.drop C.positive C.J)
  have hcapL : RecordRoot.cap (dim C C.J) (AssembledBit.W C) (es C.J) ≤ L := hwid C.J le_rfl
  have rootFit : (2*dim C C.J*dim C C.J+AssembledBit.W C+es C.J).size+cr ≤ Zr := by
    have d : (2*dim C C.J*dim C C.J+AssembledBit.W C+es C.J).size ≤ zW M0 n p r :=
      Nat.size_le.mpr (by omega)
    omega
  have bodyFit : ∀ i<C.J, BodyTwin.bodyFit R i cb jb ≤ Zb := fun i hi => by
    have h : BodyTwin.bodyFit R i cb jb ≤ MF*(1+n+p+r)^cF := (hFE n p r X tape legal i hi).2
    omega
  have zt1 : ct*(TermTwin.termSize C es+1) ≤ Zt := by
    have : ct * (TermTwin.termSize C es + 1) ≤ (ct + jt + 1) * (TermTwin.termSize C es + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have zc1 : SampleTwin.codesB C.J (ScheduledBank.seedBits C₀ n) (GateBank.wires C) (walk C₀ n p) ≤ Zc := by
    omega
  have two (a : ℕ) : a < 2^a := Nat.lt_two_pow_self
  refine ⟨wf, hG1'.trans mono1, ?_, ?_, rootFit, bodyFit, ?_, ?_, zt1, ?_, ?_, zc1, ?_, ?_, ?_⟩
  · omega
  · intro i hi
    have a := hbody i hi
    have b := hwid (i+1) (by omega)
    omega
  · omega
  · have := two Zb; omega
  · omega
  · have := two Zt; omega
  · omega
  · have := two Zc; omega
  -- the generator
  intro gs fl
  have cr0 := core f cf S C₀ n p X tape fits ct' (fun i => bodyC R i cb jb Zb) (fun i => rfl)
    (terminalC R ct jt Zt) rfl (RootTwin.rootC cr Zr (AssembledBit.W C) (es C.J) X) rfl Z fitZ
  obtain ⟨v1,v2,c1',c2'⟩ := cr0
  -- the leaves' costs
  set F := ∑ i ∈ Finset.range C.J, (cb*(FrontTwin.frontWork (frame f cf S C₀ n p X tape i)+1)+
    BodyTwin.tailWork C₀ n p i cb jb) with hF
  have hsum : ∑ i ∈ Finset.range C.J, (bodyC R i cb jb Zb).cost = F*IBC.LP.Kc Zb := by
    rw [hF, Finset.sum_mul]; rfl
  have cw := (hC n p r tape legal).1
  have cbd := (hC n p r tape legal).2
  set cwv := SampleTwin.codesW C.J (C.K₁+C.K₂) (ScheduledBank.seedBits C₀ n) (tapeR tape)
    (ScheduledBank.steps (scheduled C₀ n p) C₀) with hcw
  have codesCost : (codesC C₀ n p tape Zc).cost = cwv*IBC.LP.Kc Zc := rfl
  have T := total_le cwv (IBC.LP.Kc Zc) cr (RecordRoot.cap (dim C C.J) (AssembledBit.W C) (es C.J))
    (IBC.LP.Kc Zr) (ct*(TermTwin.termSize C es+1)^jt*IBC.LP.Kc Zt) F (IBC.LP.Kc Zb) (pubB C)
    (RecordCostPoly.work Z (AssembledBit.D C)) C.J L (AssembledBit.W C) (AssembledBit.K C) Z (cB Z)
    (ProductSerial.gateCharge (Z+3)) hcapL
  dsimp only at T
  obtain ⟨T1,T2⟩ := T
  have g1 : (codesC C₀ n p tape Zc).cost+gs.cost ≤ cwv*IBC.LP.Kc Zc+
      (cr*(RecordRoot.cap (dim C C.J) (AssembledBit.W C) (es C.J)+1)*IBC.LP.Kc Zr+
        ct*(TermTwin.termSize C es+1)^jt*IBC.LP.Kc Zt+F*IBC.LP.Kc Zb+pubB C+
        RecordCostPoly.work Z (AssembledBit.D C)+
        C.J*((4*L+28*AssembledBit.W C+16*AssembledBit.K C+42)*(3*cB Z+3))+
        (L+1)*(AssembledBit.W C+6*AssembledBit.K C+20)*(3*cB Z+3)) := by
    rw [codesCost, ← hsum]
    exact Nat.add_le_add_left c1' _
  have g2 : (codesC C₀ n p tape Zc).cost+fl.cost ≤ cwv*IBC.LP.Kc Zc+
      (cr*(RecordRoot.cap (dim C C.J) (AssembledBit.W C) (es C.J)+1)*IBC.LP.Kc Zr+
        ct*(TermTwin.termSize C es+1)^jt*IBC.LP.Kc Zt+F*IBC.LP.Kc Zb+pubB C+
        RecordCostPoly.work Z (AssembledBit.D C)+
        C.J*((4*L+28*AssembledBit.W C+16*AssembledBit.K C+42)*(3*cB Z+3))+
        (L+1)*(AssembledBit.W C+6*AssembledBit.K C+20)*(3*cB Z+3)+
        ((L+3*Z+6)*cB Z+L*ProductSerial.gateCharge (Z+3))) := by
    rw [codesCost, ← hsum]
    exact Nat.add_le_add_left c2' _
  -- the polynomial factor at this instance
  have cbd' : SampleTwin.codesB C.J (ScheduledBank.seedBits C₀ n) (GateBank.wires C) (walk C₀ n p) ≤
      KC*(1+n)^cC := cbd
  have zcm : Zc ≤ zCtop n p r := by
    have hsz := size_le_self (zCM n p r)
    show Zc ≤ KC * (1 + n) ^ cC + zCM n p r + Tc.lmax + Tc.depth + 14
    omega
  have hQ : cwv*IBC.LP.Kc Zc+cr*IBC.LP.Kc Zr+ct*(TermTwin.termSize C es+1)^jt*IBC.LP.Kc Zt+IBC.LP.Kc Zb+
      pubB C+RecordCostPoly.work Z (AssembledBit.D C)+
      C.J*(28*AssembledBit.W C+16*AssembledBit.K C+46)*(3*cB Z+3)+
      (AssembledBit.W C+6*AssembledBit.K C+20)*(3*cB Z+3)+(3*Z+7)*(cB Z+ProductSerial.gateCharge (Z+3)) ≤
      Qn n p r := by
    have a : cwv*IBC.LP.Kc Zc ≤ (KC*(1+n+p+r)^cC)*IBC.LP.Kc (zCtop n p r) :=
      Nat.mul_le_mul cw (Kc_mono zcm)
    show _ ≤ (KC*(1+n+p+r)^cC)*IBC.LP.Kc (zCtop n p r)+cr*IBC.LP.Kc (zR Mz cr C₀ n p r)+
      ct*(TermTwin.termSize C es+1)^jt*IBC.LP.Kc (zT Tt ct jt C₀ n p)+IBC.LP.Kc (zB Tb cb jb MF cF MFw KS cS n p r)+pubB C+
      RecordCostPoly.work (zW Mz n p r) (AssembledBit.D C)+
      C.J*(28*AssembledBit.W C+16*AssembledBit.K C+46)*(3*cB (zW Mz n p r)+3)+
      (AssembledBit.W C+6*AssembledBit.K C+20)*(3*cB (zW Mz n p r)+3)+
      (3*zW Mz n p r+7)*(cB (zW Mz n p r)+ProductSerial.gateCharge (zW Mz n p r+3))
    rw [← hZ, ← hZr, ← hZb, ← hZt]
    omega
  -- the enveloped factor at this instance
  have hFr : (F:ℝ) ≤ (C.J:ℝ)*((cb:ℝ)*(envelope KF cF γ n p r+1)+
      (cb:ℝ)*((2:ℝ)^(n+1))^2*(((KS*(1+n+p+r)^cS+1 : ℕ):ℝ))^jb) := by
    have term : ∀ i ∈ Finset.range C.J,
        ((cb*(FrontTwin.frontWork (frame f cf S C₀ n p X tape i)+1)+BodyTwin.tailWork C₀ n p i cb jb : ℕ):ℝ) ≤
        (cb:ℝ)*(envelope KF cF γ n p r+1)+(cb:ℝ)*((2:ℝ)^(n+1))^2*(((KS*(1+n+p+r)^cS+1 : ℕ):ℝ))^jb := by
      intro i hi
      have hi' : i < (final C₀ n p).J := Finset.mem_range.mp hi
      have fw := (hFE n p r X tape legal i hi').1
      have d := dim_le (C₀:=C₀) (n:=n) (p:=p) (j:=i+1) (by omega)
      have s := hS n p i hi'
      have s' : BodyTwin.tailSmall C₀ n p i ≤ KS*(1+n+p+r)^cS :=
        s.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have e1 : dim (final C₀ n p) (i+1)+1 ≤ 2^(n+1) := by
        rw [pow_succ]; have := Nat.one_le_two_pow (n:=n); omega
      have tw : BodyTwin.tailWork C₀ n p i cb jb ≤ cb*(2^(n+1))^2*(KS*(1+n+p+r)^cS+1)^jb := by
        unfold BodyTwin.tailWork
        gcongr
      have twr : ((BodyTwin.tailWork C₀ n p i cb jb : ℕ):ℝ) ≤
          (cb:ℝ)*((2:ℝ)^(n+1))^2*(((KS*(1+n+p+r)^cS+1 : ℕ):ℝ))^jb := by exact_mod_cast tw
      have cb0 : (0:ℝ) ≤ cb := Nat.cast_nonneg _
      have a : (cb:ℝ)*(((FrontTwin.frontWork (frame f cf S C₀ n p X tape i) : ℕ):ℝ)+1) ≤
          (cb:ℝ)*(envelope KF cF γ n p r+1) := mul_le_mul_of_nonneg_left (by linarith) cb0
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      linarith
    have hs := Finset.sum_le_sum term
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    rw [hF]
    exact_mod_cast hs
  have hBig : ((L+F+1 : ℕ):ℝ) ≤ EL n p r+1 := by
    push_cast
    show (L:ℝ)+(F:ℝ)+1 ≤ envelope KL cL γ n p r+((final C₀ n p).J:ℝ)*
      ((cb:ℝ)*(envelope KF cF γ n p r+1)+(cb:ℝ)*((2:ℝ)^(n+1))^2*(((KS*(1+n+p+r)^cS+1 : ℕ):ℝ))^jb)+1
    linarith
  have finZ (tot Qi : ℕ) (h : tot ≤ (L+F+1)*Qi) (hq : Qi ≤ Qn n p r) :
      (((Z+1)*tot : ℕ):ℝ) ≤ envelope (max K1 K2) cTot γ n p r := by
    have hmul : (Z + 1) * tot ≤ (L + F + 1) * ((Z + 1) * Qi) := by
      calc (Z + 1) * tot ≤ (Z + 1) * ((L + F + 1) * Qi) := Nat.mul_le_mul_left _ h
        _ = (L + F + 1) * ((Z + 1) * Qi) := by ring
    have hqZ : (Z + 1) * Qi ≤ (zW Mz n p r + 1) * Qn n p r := by
      rw [hZ]; exact Nat.mul_le_mul_left _ hq
    have a : (((Z+1)*tot : ℕ):ℝ) ≤ ((L+F+1 : ℕ):ℝ)*(((Z+1)*Qi : ℕ):ℝ) := by exact_mod_cast hmul
    have b : ((L+F+1 : ℕ):ℝ)*(((Z+1)*Qi : ℕ):ℝ) ≤ (EL n p r+1)*(((zW Mz n p r + 1) * Qn n p r : ℕ) : ℝ) :=
      mul_le_mul hBig (by exact_mod_cast hqZ) (Nat.cast_nonneg _)
        (by linarith [hBig, (Nat.cast_nonneg (L+F+1) : (0:ℝ) ≤ _)])
    have c := hK2 n p r
    calc (((Z+1)*tot : ℕ):ℝ) ≤ (EL n p r+1)*(((zW Mz n p r + 1) * Qn n p r : ℕ) : ℝ) := a.trans b
      _ = (((zW Mz n p r + 1) * Qn n p r : ℕ) : ℝ)*(EL n p r+1) := mul_comm _ _
      _ ≤ _ := c.trans mono2
  have fin (tot Qi : ℕ) (h : tot ≤ (L+F+1)*Qi) (hq : Qi ≤ Qn n p r) :
      (tot:ℝ) ≤ envelope (max K1 K2) cTot γ n p r :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left tot (Nat.succ_pos Z)) (finZ tot Qi h hq)
  -- Concrete compiled machine executions for all four leaf runners
  have hcapZ : RecordRoot.cap (dim C C.J) (AssembledBit.W C) (es C.J) + 1 < 2 ^ Z := by omega
  have hRunR := mkRunR hr fits (dimR_pos C.drop C.positive C.J) hrootCap hcapZ zr1 rootFit
  have hRunT := mkRunT (R := R) ht zt1'
  have hRunC := mkRunC hc legal cw zc1'
  have hRunB : ∀ (i : ℕ), i < C.J → ∃ (aK aU : ℕ) (m_b : IBC.LP.Mem) (s_b : IBC.St),
      let H : ChildFrame C₀ n p i C := ⟨R, R.lists i⟩
      let xs_b := FrontTwin.frontArgs H aK aU ++ BodyTwin.pubArgs C₀ n p i
      aK = 0 ∧ aU = (TwinRC.encGtL H.F.K.gs ++ HornerTwin.encPort H.F.K.W (HornerTwin.kOut H.F.K)).length ∧
      FrontTwin.FrontHeap H aK aU m_b ∧
      IBC.LP.EnvB Zb xs_b ∧ IBC.LP.MemB Zb m_b ∧
      m_b.buf.length + (cb * (FrontTwin.frontWork H + 1) + BodyTwin.tailWork C₀ n p i cb jb) < 2 ^ Zb ∧
      m_b.heap.length + (cb * (FrontTwin.frontWork H + 1) + BodyTwin.tailWork C₀ n p i cb jb) < 2 ^ Zb ∧
      IBC.LP.Inv xs_b m_b s_b ∧
      (Tb.run xs_b m_b).buf = m_b.buf ++ BodyTwin.encBody (bodyC R i cb jb Zb).val ∧
      IBC.LP.Inv xs_b (Tb.run xs_b m_b) ((IBC.LP.comp 64 Tb).run s_b).val ∧
      IBC.LP.MemB Zb (Tb.run xs_b m_b) ∧
      ((IBC.LP.comp 64 Tb).run s_b).val.out = s_b.out ∧
      ((IBC.LP.comp 64 Tb).run s_b).cost ≤ (bodyC R i cb jb Zb).cost := by
    intro i hi
    have hOK : FrontTwin.FrontOK (⟨R, R.lists i⟩ : ChildFrame C₀ n p i C) := ⟨rfl, ct' i hi⟩
    have hId : Bilinear.BaseIdentity R.formula :=
      Bilinear.base_of_certificate _ (Rational.certificate_clear f.formula f.coeffs)
    have hFW : 16 * (FrontTwin.frontWork (⟨R, R.lists i⟩ : ChildFrame C₀ n p i C) + 8) < 2 ^ zW MFw n p r := by
      rw [hMFw]; exact fits_zW (hFE n p r X tape legal i hi).1
    have hTS : BodyTwin.tailSmall C₀ n p i ≤ KS * (1 + n + p + r) ^ cS :=
      (hS n p i hi).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hTW : BodyTwin.tailWork C₀ n p i cb jb ≤ cb * (2 ^ (n + 1)) ^ 2 * (KS * (1 + n + p + r) ^ cS + 1) ^ jb := by
      have d := dim_le (C₀ := C₀) (n := n) (p := p) (j := i + 1) hi
      have e1 : dim (final C₀ n p) (i + 1) + 1 ≤ 2 ^ (n + 1) := by
        rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
      unfold BodyTwin.tailWork
      gcongr
    exact mkRunB hb hi hOK hId (hFE n p r X tape legal i hi).2 hFW hTS hTW hZb
  refine ⟨fun i => rfl, rfl, codesC_val C₀ n p X tape Zc, v1, v2, hRunR, hRunT, hRunC, hRunB, ?_, ?_, ?_, ?_, ?_⟩
  · exact fin _ _ (g1.trans T1) hQ
  · exact fin _ _ (g2.trans T2) hQ
  · exact finZ _ _ (g1.trans T1) hQ
  · exact finZ _ _ (g2.trans T2) hQ
  · intro a
    obtain ⟨va,ca⟩ := ev a
    refine ⟨?_, ?_⟩
    · show (EvaluateBit.evaluate w G fl.val (PublishedBit.cells a)).val = _
      rw [v2]; exact va
    · show ((EvaluateBit.evaluate w G fl.val (PublishedBit.cells a)).cost : ℝ) ≤ _
      rw [v2]; exact ca.trans mono1


end G6
end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
