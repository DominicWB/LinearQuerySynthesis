import LinearQuerySynthesis.Consistency.SubcubicWriter.W5w.G6Runs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5w.G6FrontB
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.KOutT
import LinearQuerySynthesis.Consistency.EmissionBound
import LinearQuerySynthesis.RandomSubcubic.WiredProductOutput
import LinearQuerySynthesis.RandomSubcubic.RecordCostFront

/-! **Theorem J.1, classical claims in machine form.**

Combines the four counted leaf generators (`bodyC`, `terminalC`, `RootTwin.rootC`, `codesC`) and
their compiled indexed bit-cost machine specifications (`BodyRuns`, `TermRuns`, `RootRuns`,
`CodesRuns`) with the front-work and gate-list envelope bounds (`ClaimAt`).

* **Widths:** `ClaimAt` exports five input-independent width functions `Z, Zr, Zb, Zt, Zc : ℕ → ℕ → ℕ → ℕ`:
  the wire-identifier width `Z n p r ≤ c (n + log₂(n + p + r + 2) + 1)` bounding every wire identifier
  of `RecordDispatchProgram.list` and of every level body below `2^Z`, and four explicit polynomial data
  widths `Zr, Zb, Zt, Zc ≤ c (1 + n + p + r)^c` used for the four leaf runners' input bounds (initial `EnvB`/`MemB`, plus final `MemB` for `Tb`) and cost accounting (`ClaimAt` does not export intermediate `Fits`).
* **Pre-loaded heap and register-argument scope:** `ClaimAt` constructs explicit valid initial memory
  and machine states for all four compiled leaf runners:
  - `RootRuns` runs `Tr` (input bounds and cost at `Zr`) on the dyadic root input words `rootIn (es C.J) X` loaded at heap
    address `0` with 4 precomputed scalar register arguments;
  - `TermRuns` runs `Tt` (input bounds and cost at `Zt`) on empty memory with 9 precomputed scalar register arguments;
  - `CodesRuns` runs `Tc` (input bounds and cost at `Zc`) on the last `min(tape.length, C.J)` stored rows of `tape` in their
    existing storage order (`tape.drop (tape.length - C.J)`, flattened at canonical heap address `aT = 0`)
    together with the public walk table `tbl` at `aW = tape'.flatten.length` and 7 scalar register
    arguments (charging decoding of that supplied window rather than external random-bit sampling or heap
    pre-loading);
  - `BodyRuns` runs `Tb` (input and final memory bounds and cost at `Zb`) for every level `i < C.J` on an explicit `FrontHeap` memory holding
    the level's kernel gates/ports at canonical heap address `aK = 0` and code bits at
    `aU = (TwinRC.encGtL H.F.K.gs ++ HornerTwin.encPort H.F.K.W (HornerTwin.kOut H.F.K)).length` with
    64 precomputed scalar register arguments (per-level kernel production runs via
    `KernelTwin.kernel_twin_proved`, buffer-to-`FrontHeap` transfer from the kernel and code producers,
    and computation of the precomputed scalar register arguments, including `SetupPrime.scheduled` and
    the outer linker's pre-evaluated arguments, sit outside the charged `ClaimAt` totals).
* **Outer linking and serialization bounds in `Exec.Cnt`:** `ClaimAt` bounds both the unweighted
  `Exec.Cnt` totals `codesC.cost + gs.cost` / `codesC.cost + fl.cost` and the `(Z + 1)`-width-weighted
  totals `(Z + 1) * (codesC.cost + gs.cost)` / `(Z + 1) * (codesC.cost + fl.cost)` by
  `envelope K c γ n p r`, absorbing the wire-identifier width factor per unit-cost gate copy in
  `WiredChainEmit.prependC` into the polynomial factor `(1 + n + p + r)^c`. Note that `ClaimAt` feeds
  typed values directly to `RecordDispatchProgram.list` (the four compiled runs keep their output tapes
  unchanged): multiplying by `(Z + 1)` does not charge the unformalised output-side buffer bridge from
  the flat `encPins`/`encCirc`/`encBody` buffers to `RecordDispatchProgram.list`, nor the uncharged
  `WiredProductTables.{exprs,gates}` list appends `pure (r.1 ++ s.1, s.2)` in `Exec.Cnt`. -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent

namespace G6

/-- **Theorem J.1, classical claims in machine form.** One matrix-multiplication formula `f` serves
both the quantum construction (`SameFormula.Works f`) and the explicit circuit file; the four leaf
generators are backed by compiled indexed bit-cost machine runners (`BodyRuns`, `TermRuns`,
`RootRuns`, `CodesRuns`); for every walk constant `C₀`, one pair `K, c` and five input-independent
width functions (`Z` logarithmic-plus-`n`, `Zr, Zb, Zt, Zc` polynomial in `1 + n + p + r`) bound
the gate count, the `Exec.Cnt` leaf-runner and outer linking cost — both unweighted and multiplied by the
wire-identifier width factor `(Z + 1)` — and the `Exec.Cnt` outer serialization cost (unweighted and
`(Z + 1)`-weighted) for the compiled leaf runners given their pre-loaded heap inputs and supplied scalar
register arguments (excluding external random-bit sampling, per-level kernel production runs via
`KernelTwin.kernel_twin_proved` lowered by `GateTwin.twin_machine`, buffer-to-`FrontHeap` transfer, the
output-side buffer bridge from `encPins`/`encCirc`/`encBody` to `RecordDispatchProgram.list`, the
uncharged `WiredProductTables.{exprs,gates}` list appends `pure (r.1 ++ s.1, s.2)`, and scalar-argument
setup such as `SetupPrime.scheduled` and the outer linker's pre-evaluated arguments), together with the
explicit gate-list evaluation cost by
`envelope K c γ n p r = K N^{9/4+γ} (1 + n + p + r)^c` on every dyadic input satisfying
`StageWidths.Fits (exponent C₀ n p (final C₀ n p).J) 2 X.get` and every legal seed tape. -/
theorem classical_claim_machine (rank : RationalNineQuarters) (γ : ℝ) (hγ : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (cf S : ℕ), SameFormula.Works f ∧
    ∃ (Tb : IBC.LP.LProg) (cb jb : ℕ) (Tt : IBC.LP.LProg) (ct jt : ℕ) (Tr : IBC.LP.LProg) (cr : ℕ)
      (Tc : IBC.LP.LProg),
      BodyRuns Tb cb jb ∧ TermRuns Tt ct jt ∧ RootRuns Tr cr ∧ CodesRuns Tc ∧
      ∀ C₀ : ℕ, ∃ (K : ℝ) (c : ℕ), ClaimAt γ f cf S Tb cb jb Tt ct jt Tr cr Tc C₀ K c := by
  obtain ⟨f, cf, S, B, Bp, wk, hF, kc⟩ := linked_front rank γ hγ
  obtain ⟨Tb, cb, jb, hb⟩ := bodyRuns
  obtain ⟨Tt, ct, jt, ht⟩ := termRuns
  obtain ⟨Tr, cr, hr⟩ := rootRuns
  obtain ⟨Tc, hc⟩ := codesRuns
  have hE := frontEnv_of hγ f cf S B Bp.le hF kc cb jb
  exact ⟨f, cf, S, wk, Tb, cb, jb, Tt, ct, jt, Tr, cr, Tc, hb, ht, hr, hc,
    fun C₀ => claim_of_front hγ f cf S hF Tb cb jb Tt ct jt Tr cr Tc hb ht hr hc hE C₀⟩

/-! ### Compiler-produced lookup-table hit bounds and indexed-machine Eq. (J.2) corollary -/

private theorem exprs_size (Z : ℕ) (f : ℕ → ℕ) (es : List WExp) (a : Array ℕ) (t n : ℕ) :
    (WiredProductTables.exprs Z f es a t n).val.2.size = a.size + es.length := by
  induction es generalizing a t n with
  | nil => simp [WiredProductTables.exprs]
  | cons e es ih =>
      simp only [WiredProductTables.exprs, val_bind, val_pure, WiredProductTables.save]
      rw [ih]
      simp
      omega

private theorem gates_size (Z W z0 z1 pW : ℕ) (f : ℕ → List ℕ) (is : List WIns)
    (a : Array (List ℕ)) (k n : ℕ) :
    (WiredProductTables.gates Z W z0 z1 pW f is a k n).val.2.size = a.size + is.length := by
  induction is generalizing a k n with
  | nil => simp [WiredProductTables.gates]
  | cons ins is ih =>
      simp only [WiredProductTables.gates, val_bind, val_pure, WiredProductTables.save]
      rw [ih]
      simp
      omega

private theorem lower_sizes_and_ids (Z W base : ℕ) (es : List WExp) :
    let R := WiredProductTables.lower Z W base es
    R.val.ids.size = base + es.length ∧
    R.val.wires.size = base + letsSize es ∧
    WiredProductTables.view R.val.ids id = letsReg base es := by
  dsimp only
  have hbase : List.range' 0 base = List.range base := List.range_eq_range'.symm
  have ht : base = (List.range base).toArray.size := by simp
  obtain ⟨he1, he2, _⟩ := WiredProductTables.exprs_spec Z id es (List.range base).toArray base base ht
  rw [WiredProductTables.init_id] at he1 he2
  have hw := (letsCompC_val es id base base).1
  have hr := (letsCompC_val es id base base).2
  have hp : (WiredProductTables.exprs Z id es (List.range base).toArray base base).val.1 =
      letsProg base es := he1.trans hw
  unfold WiredProductTables.lower
  simp only [val_bind, val_pure, rangeC_val, pow2C_val, mulN_val, addN_val, hbase]
  refine ⟨?_, ?_, ?_⟩
  · rw [exprs_size]
    simp
  · rw [gates_size, (WiredProductTables.inputs_spec W base).1, hp]
    unfold letsProg
    rw [length_letsComp]
    simp
  · exact he2.trans hr

private theorem view_eq_some_of_lt {α : Type} (a : Array α) (f : ℕ → α) {i : ℕ} (hi : i < a.size) :
    a[i]? = some (WiredProductTables.view a f i) := by
  unfold WiredProductTables.view
  simp [Array.getElem?_eq_getElem hi]

private theorem lower_read_hits (Z W base : ℕ) (es : List WExp) (hok : LetsOK es base)
    (u : ℕ) (hu : u < base + es.length) :
    let R := WiredProductTables.lower Z W base es
    let z := letsReg base es u
    R.val.ids[u]? = some z ∧
    R.val.wires[z]? = some (wout W base (letsProg base es) z) ∧
    u < R.val.ids.size ∧ z < R.val.wires.size := by
  dsimp only
  obtain ⟨hids_sz, hwires_sz, hview_ids⟩ := lower_sizes_and_ids Z W base es
  obtain ⟨_, hlen, hreg, _⟩ := letsComp_spec es id base base (fun _ => 0) (fun _ => 0)
    hok (fun _ hi => ⟨hi, rfl⟩)
  have hu_sz : u < (WiredProductTables.lower Z W base es).val.ids.size := by omega
  have hz_lt : letsReg base es u < base + letsSize es := by
    rw [← hlen]
    exact (hreg u hu).1
  have hz_sz : letsReg base es u < (WiredProductTables.lower Z W base es).val.wires.size := by omega
  have h1 : (WiredProductTables.lower Z W base es).val.ids[u]? = some (letsReg base es u) := by
    rw [view_eq_some_of_lt _ id hu_sz, hview_ids]
  have h2 : (WiredProductTables.lower Z W base es).val.wires[letsReg base es u]? =
      some (wout W base (letsProg base es) (letsReg base es u)) := by
    rw [view_eq_some_of_lt _ (inWords W) hz_sz]
    have hspec := (WiredProductTables.lower_spec Z W base es).2.1 u
    rw [hview_ids] at hspec
    rw [hspec]
  exact ⟨h1, h2, hu_sz, hz_sz⟩

/-- **Compiler-produced lookup tables of `WiredProductOutput.compiler` always hit.**
For every matrix coordinate `(i, j)` of the compiled product table `R`, both indexed array
lookups `R.val.ids[m]?` and `R.val.wires[z]?` hit directly (`some`), so neither the `id`
fallback nor the `inWords W` fallback is ever reached; when `Z` accommodates the table sizes,
both indices lie below `2^Z` and `WiredProductOutput.readC` satisfies its `5 · cB Z` bound. -/
theorem wiredProductOutput_read_hits {k r : ℕ} (q : Bilinear.Scheme k r) (hk : 0 < k) (hr : 0 < r)
    (C h w s Z : ℕ) (i j : Bilinear.Digits k h) :
    let n := WiredProduct.regs k h
    let W := WiredProduct.localWidth q h C w s
    let es := ExactProduct.program q h n w C s (IndexCost.contiguous k h 0)
      (IndexCost.contiguous k h (BilinearEmit.cells k h))
    let m := n + BilinearEmit.count k r h + BilinearEmit.xy k h i j
    let R := WiredProductOutput.compiler q hk hr C h w s Z
    let z := letsReg n es m
    R.val.ids[m]? = some z ∧
    R.val.wires[z]? = some (WiredProduct.localOutputs q h C w s i j) ∧
    (n + letsSize es < 2 ^ Z → n + BilinearEmit.count k r h + BilinearEmit.cells k h < 2 ^ Z →
      m < 2 ^ Z ∧ z < 2 ^ Z ∧
      (WiredProductOutput.readC Z W (n + BilinearEmit.count k r h) (k ^ h)
        (BilinearEmit.idx k h i) (BilinearEmit.idx k h j) R.val).cost ≤ 5 * cB Z) := by
  dsimp only
  let n := WiredProduct.regs k h
  let W := WiredProduct.localWidth q h C w s
  let a := IndexCost.contiguous k h 0
  let b := IndexCost.contiguous k h (BilinearEmit.cells k h)
  let ls := BilinearEmit.generate q h n a b
  let pre := BooleanLower.expressions ls
  let tail := ExactProduct.divs (ExactProduct.divideBits q C w s h)
    (ExactProduct.denominator q h) (BilinearEmit.outBase k r h n) (BilinearEmit.cells k h)
  let es := ExactProduct.program q h n w C s a b
  have ha : BilinearEmit.Smaller a n := fun u v => by
    have hxy := BilinearEmit.xy_lt k h u v
    dsimp [a, IndexCost.contiguous, n, WiredProduct.regs]
    omega
  have hb : BilinearEmit.Smaller b n := fun u v => by
    have hxy := BilinearEmit.xy_lt k h u v
    dsimp [b, IndexCost.contiguous, n, WiredProduct.regs]
    omega
  have hcodes : ls.map BilinearEmit.Line.dst = List.range' n ls.length := by
    dsimp [ls]
    rw [BilinearEmit.generate_length, BilinearEmit.generate_codes]
  have htop : ∀ l ∈ ls, BilinearEmit.Earlier l := fun l hl =>
    (BilinearEmit.generate_topological q h n a b ha hb l hl).1
  have hPre : LetsOK pre n := BooleanLower.expressions_ok ls n hcodes htop
  have hpre_len : pre.length = BilinearEmit.count k r h := by
    simp [pre, BooleanLower.expressions, ls, BilinearEmit.generate_length]
  have hout_end : BilinearEmit.outBase k r h n + BilinearEmit.cells k h ≤
      n + BilinearEmit.count k r h := by
    cases h <;> simp [BilinearEmit.outBase, BilinearEmit.cells, BilinearEmit.count]
    omega
  have tailOK : BlkOK tail (n + pre.length) := by
    intro e he
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp he
    have ht : BilinearEmit.outBase k r h n + t.val < n + pre.length := by
      have := t.isLt
      omega
    exact WExp.varsLt_divE (e := .var _) ht _ _ _
  have hok : LetsOK es n := LetsOK_append hPre tailOK.letsOK
  have hes_len : es.length = BilinearEmit.count k r h + BilinearEmit.cells k h := by
    dsimp [es, ExactProduct.program]
    rw [List.length_append]
    simp [BooleanLower.expressions, BilinearEmit.generate_length, ExactProduct.divs]
  have hxy_lt : BilinearEmit.xy k h i j < BilinearEmit.cells k h := BilinearEmit.xy_lt k h i j
  have hm_lt : n + BilinearEmit.count k r h + BilinearEmit.xy k h i j < n + es.length := by omega
  have hR_eq : (WiredProductOutput.compiler q hk hr C h w s Z).val =
      (WiredProductTables.lower Z W n es).val := by
    have e : (IndexCost.prefixC hk hr (IndexCost.asCoefs q) (IndexCost.table k r h)
        n 0 (BilinearEmit.cells k h) (BilinearEmit.count k r h)).val ++
        (ProductEmitter.tailC (ExactProduct.divideBits q C w s h) (ExactProduct.denominator q h)
          (BilinearEmit.outBase k r h n) (BilinearEmit.cells k h)).val = es := by
      rw [ProductEmitter.tail_val,
        show (IndexCost.prefixC hk hr (IndexCost.asCoefs q) (IndexCost.table k r h)
          n 0 (BilinearEmit.cells k h) (BilinearEmit.count k r h)).val = _ from
          IndexCost.rootPrefix_val q hk hr h]
      rfl
    simp only [WiredProductOutput.compiler, val_bind, ProductSetup.build_value, ProductSetup.std,
      ProductSetup.parameters_val, ProductSetup.pstd]
    rw [e]
  obtain ⟨h1, h2, _, hz_sz⟩ := lower_read_hits Z W n es hok
    (n + BilinearEmit.count k r h + BilinearEmit.xy k h i j) hm_lt
  obtain ⟨_, hwires_sz, _⟩ := lower_sizes_and_ids Z W n es
  rw [hR_eq]
  refine ⟨h1, h2, fun hZ1 hZ2 => ?_⟩
  have hm_Z : n + BilinearEmit.count k r h + BilinearEmit.xy k h i j < 2 ^ Z := by omega
  have hz_Z : letsReg n es (n + BilinearEmit.count k r h + BilinearEmit.xy k h i j) < 2 ^ Z := by
    rw [hwires_sz] at hz_sz
    exact hz_sz.trans hZ1
  have hkh_pos : 1 ≤ k ^ h := Nat.one_le_pow h k hk
  have hkh_le : k ^ h ≤ BilinearEmit.cells k h := by
    unfold BilinearEmit.cells
    exact Nat.le_mul_of_pos_left _ hkh_pos
  have hi_lt : BilinearEmit.idx k h i < k ^ h := BilinearEmit.idx_lt k h i
  have hmul_eq : k ^ h * BilinearEmit.idx k h i + BilinearEmit.idx k h j =
      BilinearEmit.xy k h i j := by
    unfold BilinearEmit.xy
    rw [Nat.mul_comm]
  have hfit : max (max (k ^ h) (BilinearEmit.idx k h i))
      (max (n + BilinearEmit.count k r h)
        (k ^ h * BilinearEmit.idx k h i + BilinearEmit.idx k h j)) < 2 ^ Z := by
    rw [hmul_eq]
    omega
  exact ⟨hm_Z, hz_Z, WiredProductOutput.read_cost Z W (n + BilinearEmit.count k r h) (k ^ h)
    (BilinearEmit.idx k h i) (BilinearEmit.idx k h j) _ hfit⟩

/-- **Compiler-produced lookup tables of `RecordCostAddress.cache` always hit.**
For every register index `i < 5` (covering the three registers `1, 3, 4` read by
`RecordCostFront.generate`), both indexed array lookups `S.val.ids[i]?` and `S.val.wires[k]?`
hit directly (`some`), so the `inWords (W d)` fallback is never reached; under
`RecordCostFront.fit Z K A d`, both indices lie below `2^Z`. -/
theorem recordCostFront_read_hits (Z d span R tags i : ℕ) (hi : i < 5) :
    let S := RecordCostAddress.cache Z d span R tags
    let p := AddressKernel.program d span R tags
    let k := letsReg 1 p i
    S.val.ids[i]? = some k ∧
    S.val.wires[k]? = some (AddressKernel.output d span R tags i) ∧
    k < 23 ∧
    (∀ K A, RecordCostFront.fit Z K A d → i < 2 ^ Z ∧ k < 2 ^ Z) := by
  dsimp only
  let p := AddressKernel.program d span R tags
  have hok : LetsOK p 1 := by
    intro j hj
    have lim : j < 4 := hj
    interval_cases j
    · exact WExp.varsLt_divE (e := .var 0) (by decide : 0 < 1) _ _ _
    · exact WExp.varsLt_divE (e := .var 0) (by decide : 0 < 2) _ _ _
    · exact ⟨show 0 < 3 by decide, show 2 < 3 by decide, trivial⟩
    · exact WExp.varsLt_geZ ⟨trivial, show 1 < 4 by decide⟩
  have hlen : p.length = 4 := rfl
  have hsz : letsSize p = 22 := AddressKernel.source_size d span R tags
  have hS_eq : (RecordCostAddress.cache Z d span R tags).val =
      (WiredProductTables.lower Z (RecordCostAddress.W d) 1 p).val := by
    unfold RecordCostAddress.cache
    rw [val_bind]
    refine congrArg (fun x : ℕ × List WExp => (WiredProductTables.lower Z x.1 1 x.2).val)
      (a₁ := _) (a₂ := (RecordCostAddress.W d, p)) ?_
    change (11 * d + 1,
      [(ProductEmitter.kitC d span).val.expr 0,
       (ProductEmitter.kitC d R).val.expr 0,
       .sub (.var 0) (.mul (.var 2) (.cst R)),
       .add (.cst 1) (.sar (.sub (.cst ((tags - 1 : ℕ) : ℤ)) (.var 1)) (11 * d + 1 - 1))]) = _
    rw [ProductEmitter.kit_value, ProductEmitter.kit_value]
    rfl
  obtain ⟨h1, h2, _, hk_sz⟩ := lower_read_hits Z (RecordCostAddress.W d) 1 p hok i (by omega)
  obtain ⟨_, hwires_sz, _⟩ := lower_sizes_and_ids Z (RecordCostAddress.W d) 1 p
  have hk_lt : letsReg 1 p i < 23 := by omega
  rw [hS_eq]
  refine ⟨h1, h2, hk_lt, fun K A hfit => ?_⟩
  unfold RecordCostFront.fit RecordCostFront.maxG RecordCostAddress.W SignedDivision.width at hfit
  have h1sq : 1 ≤ (11 * d + 1) ^ 2 := by nlinarith
  have h23 : 23 < 2 ^ Z := by omega
  exact ⟨by omega, hk_lt.trans h23⟩

set_option maxHeartbeats 800000 in
/-- **Indexed-machine corollary for Eq. (J.2).** Combines `WiredExponent.kernel`,
`KernelTwin.kernel_twin_proved`, and `GateTwin.twin_machine` with an explicit fitting machine
word width `Z ≤ cZ · (w + h + 1)`. One fixed formula `f` and one fixed list program `T` emit
both the standalone kernel gate list `k.gs` and its output-wire table `kOut k` into `.buf`
from empty memory (with `.val.out = []`), certifying full execution width (`EnvB Z xs`,
`T.WS 4`, `T.Fits Z xs m₀`, `T.lmax ≤ Z`, `T.Lit Z`, `3 + 4 + T.depth < 2^Z`, and
`MemB Z (T.run xs m₀)`) in at most `B · d^{9/4+γ} · (w + h + 1)^6` indexed bit-cost machine
operations, avoiding any uncounted list-copying overhead. -/
theorem kernel_emitted_machine (rankInput : Exponent.RationalNineQuarters) (γ : ℝ) (hg : 0 < γ) :
    ∃ (f : Fixed (9/4+γ)) (C s : ℕ) (B : ℝ) (T : IBC.LP.LProg) (cZ : ℕ), 0 < B ∧
      ∀ (d h w : ℕ), 1 ≤ d → f.k ^ h ≤ d * f.k →
        let k := WiredExponent.impl (9/4+γ) f C s h w
        let xs : List ℤ := [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ)]
        let m₀ : IBC.LP.Mem := ⟨[], []⟩
        let s₀ := initSt xs m₀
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
            B * (d : ℝ) ^ (9/4+γ) * ((w : ℝ) + h + 1) ^ (6 : ℕ) := by
  obtain ⟨f, C, s, B, hB, hker⟩ := WiredExponent.kernel rankInput γ hg
  have hk0 : 0 < f.k := by have := f.side; omega
  have hr0 : 0 < f.r := (Nat.mul_pos hk0 hk0).trans_le f.dense
  let q := Rational.clear f.formula
  obtain ⟨T, Cst, htwin⟩ := KernelTwin.kernel_twin_proved q hk0 hr0
  obtain ⟨A, hA⟩ : ∃ A, A = WiredExponent.coeff q C s := ⟨_, rfl⟩
  obtain ⟨cW, hcW⟩ : ∃ cW, cW = Cst + 2 + (3 * f.r + 1) + 3 * (A + 1) := ⟨_, rfl⟩
  obtain ⟨cZ, hcZ⟩ : ∃ cZ, cZ = (cW + 1) + Cst + T.lmax + (7 + T.depth).size + (C + s + 2) + 2 :=
    ⟨_, rfl⟩
  obtain ⟨cKc, hcKc⟩ : ∃ cKc, cKc = cB cZ + 16 * cZ + 16 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ,
      b = ((3 * Cst * (A + 1) ^ 3 * cKc * (2 * f.r + 2) : ℕ) : ℝ) * (f.k : ℝ) ^ (9/4+γ) :=
    ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  refine ⟨f, C, s, B + b, T, cZ, by linarith, fun d h w hd pad => ?_⟩
  obtain ⟨hcert, hcost⟩ := hker d h w hd pad
  let k := WiredExponent.impl (9/4+γ) f C s h w
  let xs : List ℤ := [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ)]
  let m₀ : IBC.LP.Mem := ⟨[], []⟩
  let s₀ := initSt xs m₀
  obtain ⟨Wk, hWk⟩ : ∃ Wk, Wk = Cst * KernelTwin.kWork k := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = w + h + 1 := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := by omega
  have hc1 : 1 ≤ BilinearEmit.count f.k f.r h :=
    (EmissionBound.one_le_cells f.k h hk0).trans (EmissionBound.cells_le_count f.k f.r h)
  have hcl : BilinearEmit.cells f.k h ≤ BilinearEmit.count f.k f.r h :=
    EmissionBound.cells_le_count f.k f.r h
  have hcnt2 : BilinearEmit.count f.k f.r h ≤ 2 ^ ((3 * f.r + 1) * h) :=
    EmissionBound.count_le2 f.k f.r h hk0 f.dense
  have hWd : k.W ≤ A * H := by
    rw [hA, hH]
    change SignedDivision.width (ExactProduct.divideBits q C w s h) ≤
      WiredExponent.coeff q C s * (w + h + 1)
    dsimp [SignedDivision.width, ExactProduct.divideBits, BooleanLower.bitWidth,
      WiredExponent.coeff]
    ring_nf
    omega
  have hW1 : k.W + 1 ≤ (A + 1) * H := by
    have : (A + 1) * H = A * H + H := by ring
    omega
  have hWk_le : Wk ≤ 3 * Cst * (A + 1) ^ 3 * H ^ 3 * BilinearEmit.count f.k f.r h := by
    have hsum : BilinearEmit.count f.k f.r h + BilinearEmit.cells f.k h + 1 ≤
        3 * BilinearEmit.count f.k f.r h := by omega
    have hpow : (k.W + 1) ^ 3 ≤ ((A + 1) * H) ^ 3 := Nat.pow_le_pow_left hW1 3
    calc Wk = Cst * ((BilinearEmit.count f.k f.r h + BilinearEmit.cells f.k h + 1) *
            (k.W + 1) ^ 3) := hWk
      _ ≤ Cst * ((3 * BilinearEmit.count f.k f.r h) * ((A + 1) * H) ^ 3) := by gcongr
      _ = 3 * Cst * (A + 1) ^ 3 * H ^ 3 * BilinearEmit.count f.k f.r h := by ring
  have hWk_pow : Wk ≤ 2 ^ (cW * H) := by
    have hCst2 : Cst ≤ 2 ^ Cst := EmissionBound.le2 Cst
    have h3 : 3 ≤ 2 ^ 2 := by norm_num
    have hcntH : BilinearEmit.count f.k f.r h ≤ 2 ^ ((3 * f.r + 1) * H) :=
      EmissionBound.mono2 hcnt2 (Nat.mul_le_mul_left _ (by omega))
    have hAH3 : ((A + 1) * H) ^ 3 ≤ 2 ^ (3 * (A + 1) * H) := by
      calc ((A + 1) * H) ^ 3 ≤ (2 ^ ((A + 1) * H)) ^ 3 :=
            Nat.pow_le_pow_left (EmissionBound.le2 _) 3
        _ = 2 ^ (3 * (A + 1) * H) := by rw [← pow_mul]; ring_nf
    have hprod : Cst * (3 * BilinearEmit.count f.k f.r h * ((A + 1) * H) ^ 3) ≤
        2 ^ (Cst + 2 + (3 * f.r + 1) * H + 3 * (A + 1) * H) := by
      have p1 := EmissionBound.mul_le2 h3 hcntH
      have p2 := EmissionBound.mul_le2 p1 hAH3
      have p3 := EmissionBound.mul_le2 hCst2 p2
      have hre : Cst + (2 + (3 * f.r + 1) * H + 3 * (A + 1) * H) =
          Cst + 2 + (3 * f.r + 1) * H + 3 * (A + 1) * H := by ring
      rw [hre] at p3
      exact p3
    have hsum : BilinearEmit.count f.k f.r h + BilinearEmit.cells f.k h + 1 ≤
        3 * BilinearEmit.count f.k f.r h := by omega
    have hstep : Wk ≤ Cst * (3 * BilinearEmit.count f.k f.r h * ((A + 1) * H) ^ 3) := by
      calc Wk = Cst * ((BilinearEmit.count f.k f.r h + BilinearEmit.cells f.k h + 1) *
              (k.W + 1) ^ 3) := hWk
        _ ≤ Cst * (3 * BilinearEmit.count f.k f.r h * ((A + 1) * H) ^ 3) := by gcongr
    refine EmissionBound.mono2 (hstep.trans hprod) ?_
    have hexp : cW * H = (Cst + 2) * H + (3 * f.r + 1) * H + 3 * (A + 1) * H := by
      rw [hcW]; ring
    have hC2 : Cst + 2 ≤ (Cst + 2) * H := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hWk_sz : Wk.size ≤ (cW + 1) * H := by
    have h1 := EmissionBound.size_le2 hWk_pow
    have : (cW + 1) * H = cW * H + H := by ring
    omega
  have hargs_sz : (h + C + w + s).size ≤ (C + s + 2) * H := by
    have h1 : h + C + w + s ≤ (C + s + 1) * H := by
      have : (C + s + 1) * H = (C + s) * (w + h + 1) + (w + h + 1) := by rw [hH]; ring
      have : C + s ≤ (C + s) * (w + h + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h2 := EmissionBound.size_le2 (h1.trans (EmissionBound.le2 _))
    have : (C + s + 2) * H = (C + s + 1) * H + H := by ring
    omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Wk.size + Cst + T.lmax + (7 + T.depth).size + (h + C + w + s).size + 2 :=
    ⟨_, rfl⟩
  have hZ_le : Z ≤ cZ * H := by
    have hCstH : Cst ≤ Cst * H := Nat.le_mul_of_pos_right _ (by omega)
    have hLmaxH : T.lmax ≤ T.lmax * H := Nat.le_mul_of_pos_right _ (by omega)
    have hDepH : (7 + T.depth).size ≤ (7 + T.depth).size * H := Nat.le_mul_of_pos_right _ (by omega)
    have h2H : 2 ≤ 2 * H := by omega
    have hmul : cZ * H = (cW + 1) * H + Cst * H + T.lmax * H + (7 + T.depth).size * H +
        (C + s + 2) * H + 2 * H := by rw [hcZ]; ring
    omega
  have hE : IBC.LP.EnvB Z xs := by
    intro x hx
    have hpow : 2 ^ (h + C + w + s).size ≤ 2 ^ Z :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt : h + C + w + s < 2 ^ (h + C + w + s).size := Nat.lt_size_self _
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [Int.natAbs_natCast] <;> omega
  have hM : IBC.LP.MemB Z m₀ :=
    ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx), Nat.two_pow_pos Z, Nat.two_pow_pos Z⟩
  have hhd : 3 + 4 + T.depth < 2 ^ Z :=
    lt_of_lt_of_le (Nat.lt_size_self (7 + T.depth))
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hWk_eq : Cst * KernelTwin.kWork (KernelTwin.kern q hk0 hr0 h C w s) = Wk := hWk.symm
  have hWk_ltZ : 0 + Cst * KernelTwin.kWork (KernelTwin.kern q hk0 hr0 h C w s) < 2 ^ Z := by
    rw [zero_add, hWk_eq]
    exact lt_of_lt_of_le (Nat.lt_size_self Wk)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hB_le : (Cst * KernelTwin.kWork (KernelTwin.kern q hk0 hr0 h C w s)).size + Cst ≤ Z := by
    rw [hWk_eq]; omega
  have hlmax : T.lmax ≤ Z := by omega
  have hLit : T.Lit Z := IBC.LP.lit_of_lmax T (lt_of_le_of_lt hlmax Nat.lt_two_pow_self)
  have hWS : T.WS 4 := (htwin h C w s).ws
  have hFits : T.Fits Z xs m₀ :=
    ((htwin h C w s).fits Z xs m₀ rfl rfl hB_le hE hM hWk_ltZ hWk_ltZ).1
  have hmach := GateTwin.twin_machine (htwin h C w s) (Z := Z) (xs := xs) (m := m₀) (s := s₀)
    rfl rfl hB_le hlmax hhd hE hM hWk_ltZ hWk_ltZ (initSt_inv xs m₀)
  have hKc_le : IBC.LP.Kc Z ≤ cKc * H ^ 2 := by
    unfold IBC.LP.Kc
    have hcB1 : cB Z ≤ cB cZ * H ^ 2 := (cB_mono hZ_le).trans (EmissionBound.cB_scale cZ H hH1)
    have hH2 : H ≤ H ^ 2 := by nlinarith
    have h16Z : 16 * Z ≤ 16 * cZ * H ^ 2 := by
      calc 16 * Z ≤ 16 * (cZ * H) := Nat.mul_le_mul_left 16 hZ_le
        _ = 16 * cZ * H := by ring
        _ ≤ 16 * cZ * H ^ 2 := Nat.mul_le_mul_left _ hH2
    have h16 : 16 ≤ 16 * H ^ 2 := Nat.le_mul_of_pos_right 16 (by positivity)
    have heq : cKc * H ^ 2 = cB cZ * H ^ 2 + 16 * cZ * H ^ 2 + 16 * H ^ 2 := by
      rw [hcKc]; ring
    omega
  have hcostN : ((IBC.LP.comp 4 T).run s₀).cost ≤
      (3 * Cst * (A + 1) ^ 3 * cKc) * H ^ 5 * BilinearEmit.count f.k f.r h := by
    have hmcost : ((IBC.LP.comp 4 T).run s₀).cost ≤ Wk * IBC.LP.Kc Z := by
      rw [← hWk_eq]
      exact hmach.2.2.2.2
    calc ((IBC.LP.comp 4 T).run s₀).cost
        ≤ Wk * IBC.LP.Kc Z := hmcost
      _ ≤ (3 * Cst * (A + 1) ^ 3 * H ^ 3 * BilinearEmit.count f.k f.r h) * (cKc * H ^ 2) :=
            Nat.mul_le_mul hWk_le hKc_le
      _ = (3 * Cst * (A + 1) ^ 3 * cKc) * H ^ 5 * BilinearEmit.count f.k f.r h := by ring
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (d : ℝ) ^ (9/4+γ) := ⟨_, rfl⟩
  obtain ⟨HR, hHR⟩ : ∃ HR : ℝ, HR = (w : ℝ) + h + 1 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hHR0 : 0 ≤ HR := by rw [hHR]; positivity
  have hcntR : (BilinearEmit.count f.k f.r h : ℝ) ≤
      (2 * f.r + 2) * HR * ((f.k : ℝ) ^ (9/4+γ) * D) := by
    have h1N := EmissionBound.count_le f.k f.r h hk0 f.dense
    have h1 : (BilinearEmit.count f.k f.r h : ℝ) ≤
        (1 + (2 * (f.r : ℝ) + 1) * (h : ℝ)) * (f.r : ℝ) ^ h := by
      have hcast := (Nat.cast_le (α := ℝ)).2 h1N
      push_cast at hcast
      exact hcast
    have hp : ((f.k : ℝ) ^ h) ≤ (d : ℝ) * (f.k : ℝ) := by
      have hcast := (Nat.cast_le (α := ℝ)).2 pad
      push_cast at hcast
      exact hcast
    have h2 : (f.r : ℝ) ^ h ≤ (f.k : ℝ) ^ (9/4+γ) * D := by
      calc (f.r : ℝ) ^ h ≤ ((f.k : ℝ) ^ h) ^ (9/4+γ) := Exponent.rank_power h f.rank
        _ ≤ ((d : ℝ) * (f.k : ℝ)) ^ (9/4+γ) := Real.rpow_le_rpow (by positivity) hp (by positivity)
        _ = (f.k : ℝ) ^ (9/4+γ) * D := by
              rw [hD, Real.mul_rpow (by positivity) (by positivity)]; ring
    have h3 : (1 + (2 * (f.r : ℝ) + 1) * (h : ℝ)) ≤ (2 * (f.r : ℝ) + 2) * HR := by
      have hr0' : (0 : ℝ) ≤ f.r := Nat.cast_nonneg _
      have hw0' : (0 : ℝ) ≤ w := Nat.cast_nonneg _
      have hh0' : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      nlinarith only [hHR, hr0', hw0', hh0']
    calc (BilinearEmit.count f.k f.r h : ℝ)
        ≤ (1 + (2 * (f.r : ℝ) + 1) * (h : ℝ)) * (f.r : ℝ) ^ h := h1
      _ ≤ ((2 * (f.r : ℝ) + 2) * HR) * ((f.k : ℝ) ^ (9/4+γ) * D) :=
            mul_le_mul h3 h2 (by positivity) (by positivity)
  have hcostR : (((IBC.LP.comp 4 T).run s₀).cost : ℝ) ≤ (B + b) * D * HR ^ 6 := by
    have hcast : (((IBC.LP.comp 4 T).run s₀).cost : ℝ) ≤
        ((3 * Cst * (A + 1) ^ 3 * cKc : ℕ) : ℝ) * HR ^ 5 * (BilinearEmit.count f.k f.r h : ℝ) := by
      have hHR_eq : (H : ℝ) = HR := by rw [hH, hHR]; push_cast; ring
      have hc := (Nat.cast_le (α := ℝ)).2 hcostN
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hHR_eq] at hc
      exact hc
    have hb_eq : ((3 * Cst * (A + 1) ^ 3 * cKc : ℕ) : ℝ) * (2 * (f.r : ℝ) + 2) * (f.k : ℝ) ^ (9/4+γ) =
        b := by
      rw [hb]
      push_cast
      ring
    have h0b : 0 ≤ B * D * HR ^ 6 := by positivity
    calc (((IBC.LP.comp 4 T).run s₀).cost : ℝ)
        ≤ ((3 * Cst * (A + 1) ^ 3 * cKc : ℕ) : ℝ) * HR ^ 5 *
            ((2 * (f.r : ℝ) + 2) * HR * ((f.k : ℝ) ^ (9/4+γ) * D)) :=
          hcast.trans (mul_le_mul_of_nonneg_left hcntR (by positivity))
      _ = b * D * HR ^ 6 := by rw [← hb_eq]; ring
      _ ≤ (B + b) * D * HR ^ 6 := by nlinarith only [h0b]
  refine ⟨Z, by rw [← hH]; exact hZ_le, hcert, ?_, hE, hWS, hFits, hlmax, hLit, hhd,
    hmach.2.1, hmach.1, hmach.2.2.1, hmach.2.2.2.1, ?_⟩
  · rw [← hD, ← hHR] at hcost ⊢
    have h0b3 : 0 ≤ b * D * HR ^ 3 := by positivity
    nlinarith only [hcost, h0b3]
  · rw [← hD, ← hHR]
    exact hcostR

end G6
end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
