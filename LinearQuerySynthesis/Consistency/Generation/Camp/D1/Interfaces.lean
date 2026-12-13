import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Gen.ParamPrim
import LinearQuerySynthesis.Refined.GenTmpl
import LinearQuerySynthesis.Refined.GenX
import LinearQuerySynthesis.Refined.Compose

set_option autoImplicit false

/-!
# The public interfaces of every unit (statements only)

Shared layout (all machine units):
* registers `0, 1, 2, 3`: the field width `v`, the relocation bound `kr`, the relocation base `B`, the mode
  (`1` emit, `0` count); array `0`: the relocation table; array `1`: the word store (row `i` of the word
  table at `i * W`);
* a unit's program takes a frame `(b, a)`: it may overwrite registers `≥ b` and arrays `≥ a`, and keeps
  every register `< b` and every array `< a` except the declared window of array `1` (`Keeps`).
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ## Shared definitions -/

/-- The input matrices of the oracle. -/
abbrev UM (n p : ℕ) : Type := Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))

/-- **The emission context**: width `v`, relocation `relocS tab kr B`, mode `e`, all below `2^Z`. -/
def ECtx (Z : ℕ) (s : St) (v kr B : ℕ) (tab : ℕ → ℕ) (e : Bool) : Prop :=
  s.reg 0 = v ∧ s.reg 1 = kr ∧ s.reg 2 = B ∧ s.reg 3 = (if e then 1 else 0) ∧
    (∀ t < kr, s.arr 0 t = tab t ∧ tab t < 2 ^ Z) ∧ v < 2 ^ Z ∧ kr < 2 ^ Z ∧ B < 2 ^ Z

/-- **The tape written for the gates `gs`**: relocated and serialised in emit mode, nothing in count
mode. -/
def tapeOf (e : Bool) (v kr B : ℕ) (tab : ℕ → ℕ) (gs : List Gt) : List Bool :=
  if e then (gs.map (Gt.reloc (relocS tab kr B))).flatMap (Kill.gateBits v) else []

/-- The word `ws` stored in array `1` from offset `o`. -/
def Word (s : St) (o : ℕ) (ws : List ℕ) : Prop :=
  ∀ j < ws.length, s.arr 1 (o + j) = ((ws.getD j 0 : ℕ) : ℤ)

/-- The first `m` rows of the word table `R`, each of length `W`, row `i` at `i * W`. -/
def Rows (s : St) (W m : ℕ) (R : ℕ → List ℕ) : Prop :=
  ∀ i < m, (R i).length = W ∧ Word s (i * W) (R i)

/-- **The frame**: registers `< b` and arrays `< a` kept, array `1` changed only on `[o, o + l)`. -/
def Keeps (b a o l : ℕ) (s s' : St) : Prop :=
  (∀ j < b, s'.reg j = s.reg j) ∧ (∀ A < a, A ≠ 1 → s'.arr A = s.arr A) ∧
    ∀ t, (t < o ∨ o + l ≤ t) → s'.arr 1 t = s.arr 1 t

/-- **A machine twin of a counted gate generator**: in either mode, `P` simulates `c` with traffic at most
`X`, writes the tape of the gates `gs r`, stores the word `ws r` at `o`, advances the gate counter in
register `b` by the number of gates, and keeps the frame. -/
def Twin {α : Type} (Z b a v : ℕ) (pre : St → Prop) (P : Prog) (c : Cnt α) (gs : α → List Gt) (o : ℕ)
    (ws : α → List ℕ) (X : ℕ) : Prop :=
  ∀ (e : Bool) (kr B : ℕ) (tab : ℕ → ℕ),
    Sim (fun s => ECtx Z s v kr B tab e ∧ pre s) P c
      (fun r s s' => s'.out = s.out ++ tapeOf e v kr B tab (gs r) ∧ Word s' o (ws r) ∧
        s'.reg b = s.reg b + (gs r).length ∧ Keeps b a o (ws r).length s s')
      (fun _ => X)

/-- **A template environment in arrays `g, g+1, …`**: numbers, integers, then for `t < T` the integer and
the natural table `t`; the tables from `T` on are zero. -/
def EnvAt (s : St) (g T : ℕ) (E : Env) : Prop :=
  (∀ i, s.arr g i = E.en i) ∧ (∀ i, s.arr (g + 1) i = E.ez i) ∧
    (∀ t < T, ∀ i, s.arr (g + 2 + 2 * t) i = E.tz t i ∧ s.arr (g + 3 + 2 * t) i = E.tn t i) ∧
    ∀ t, T ≤ t → ∀ i, E.tz t i = 0 ∧ E.tn t i = 0

/-- A context `ctx` of loop variables in registers `c, c+1, …`. -/
def CtxAt (s : St) (c : ℕ) (ctx : List ℕ) : Prop := ∀ i < ctx.length, s.reg (c + i) = ctx.getD i 0

/-! ## Generic machine lowering (`SimD`, `Prog.den`, `Prog.OverLe`)

A counted program is lowered by writing it as a machine program and reading it through `Prog.den w`:
the same values, charged like the package (`cI` per operation, `cN k 1` per loop iteration, the field
width per emit) plus `w` per step, and no access charges. `run_le_den` turns it into the machine cost as
soon as every access of the run costs at most `w` (`OverLe`; `Ins.Small` gives `w = 16 Z + 16`). -/

/-- The package-style charge of one instruction. -/
def Ins.chg (s : St) : Ins → ℕ
  | .mov _ _ => 0
  | .op _ _ x y => cI (x.val s) (y.val s)
  | .emit w _ => (w.val s).toNat

/-- The access charges of one instruction (all of its charge except `Ins.chg`). -/
def Ins.over (s : St) : Ins → ℕ
  | .mov d x => x.cost s + d.cost s (x.val s)
  | .op o d x y => x.cost s + y.cost s + d.cost s (o.app (x.val s) (y.val s))
  | .emit w x => w.cost s + x.cost s + 1

/-- **The counted denotation**: the machine's values, the package's charges, `w` per step. -/
def Prog.den (w : ℕ) : Prog → St → Cnt St
  | .ins i => fun s => ⟨(i.run s).val, i.chg s + w⟩
  | .skip => fun s => pure s
  | .seq p q => fun s => ⟨(q.den w (p.den w s).val).val, (p.den w s).cost + (q.den w (p.den w s).val).cost⟩
  | .ite c p q => fun s =>
      ⟨(if c.val s ≠ 0 then p.den w s else q.den w s).val,
        w + (if c.val s ≠ 0 then p.den w s else q.den w s).cost⟩
  | .rep k p => fun s =>
      ⟨(iter (p.den w) (cN (k.val s).toNat 1 + w) (k.val s).toNat s).val,
        w + (iter (p.den w) (cN (k.val s).toNat 1 + w) (k.val s).toNat s).cost⟩

/-- A property of every state entering an iteration. -/
def iterAll (f : St → Cnt St) (Q : St → Prop) : ℕ → St → Prop
  | 0, _ => True
  | m + 1, s => Q s ∧ iterAll f Q m (f s).val

/-- **Every access of the run costs at most `w`** (instructions, tests, loop counts). -/
def Prog.OverLe (w : ℕ) : Prog → St → Prop
  | .ins i => fun s => i.over s ≤ w
  | .skip => fun _ => True
  | .seq p q => fun s => p.OverLe w s ∧ q.OverLe w (p.run s).val
  | .ite c p q => fun s => c.cost s + 1 ≤ w ∧ (if c.val s ≠ 0 then p.OverLe w s else q.OverLe w s)
  | .rep k p => fun s => k.cost s + 1 ≤ w ∧ iterAll p.run (p.OverLe w) (k.val s).toNat s

/-- An operand with name, index and value below `2^Z`. -/
def Arg.Small (Z : ℕ) (s : St) : Arg → Prop
  | .imm k => k.natAbs < 2 ^ Z
  | .reg r => r < 2 ^ Z ∧ (s.reg r).natAbs < 2 ^ Z
  | .idx A r => A < 2 ^ Z ∧ r < 2 ^ Z ∧ (s.reg r).natAbs < 2 ^ Z ∧
      (s.arr A (s.reg r).toNat).natAbs < 2 ^ Z

/-- A destination with name and index below `2^Z`, written a value below `2^Z`. -/
def Dst.Small (Z : ℕ) (s : St) (x : ℤ) : Dst → Prop
  | .reg r => r < 2 ^ Z ∧ x.natAbs < 2 ^ Z
  | .idx A r => A < 2 ^ Z ∧ r < 2 ^ Z ∧ (s.reg r).natAbs < 2 ^ Z ∧ x.natAbs < 2 ^ Z

/-- An instruction whose operands and result are below `2^Z`. -/
def Ins.Small (Z : ℕ) (s : St) : Ins → Prop
  | .mov d x => x.Small Z s ∧ d.Small Z s (x.val s)
  | .op o d x y => x.Small Z s ∧ y.Small Z s ∧ d.Small Z s (o.app (x.val s) (y.val s))
  | .emit w x => w.Small Z s ∧ x.Small Z s

/-- **Simulation against the counted denotation** (no access charges). -/
def SimD {α : Type} (w : ℕ) (pre : St → Prop) (P : Prog) (c : Cnt α) (post : α → St → St → Prop)
    (X : St → ℕ) : Prop :=
  ∀ s, pre s → post c.val s (P.den w s).val ∧ (P.den w s).cost ≤ c.cost + X s










/-! ## Simulation toolkit (`foldC`, `Ins.dst?`, `Prog.dsts`) -/

/-- **The ascending counted iteration**: step `i` applies `g i`, for `i = 0, …, k - 1`. -/
def foldC {σ : Type} (g : ℕ → σ → Cnt σ) (a₀ : σ) : ℕ → Cnt σ
  | 0 => pure a₀
  | k + 1 => foldC g a₀ k >>= g k









/-- The destination of an instruction. -/
def Ins.dst? : Ins → Option Dst
  | .mov d _ => some d
  | .op _ d _ _ => some d
  | .emit _ _ => none

/-- **The footprint**: every destination occurring in the program. -/
def Prog.dsts : Prog → List Dst
  | .ins i => i.dst?.toList
  | .skip => []
  | .seq p q => p.dsts ++ q.dsts
  | .ite _ p q => p.dsts ++ q.dsts
  | .rep _ p => p.dsts

















/-! ## Instruction-layer compilation (`XK.ins`) -/

/-- The instruction kinds; the template compiler dispatches on them statically. -/
inductive XK where
  | cst | add | sub | mul | sar | div | sqrt

/-- The instruction of kind `κ` on operands `i`, `j` (or the shift `j`) and the constant `c`. -/
def XK.ins : XK → ℕ → ℕ → ℤ → XIns
  | .cst, _, _, c => .w (.cst c)
  | .add, i, j, _ => .w (.add i j)
  | .sub, i, j, _ => .w (.sub i j)
  | .mul, i, j, _ => .w (.mul i j)
  | .sar, i, j, _ => .w (.sar i j)
  | .div, i, j, _ => .div i j
  | .sqrt, i, _, _ => .sqrt i





/-! ## Single-pass template evaluation and compilation (`stepC`)

The step is incremental (compile state in, compile state out), so a stage is a sequence of steps: one
template (`WireT`, `WireC`, `WireR`, `WireQ`), or the composition `decWX; adWX; LvT.chC` of the first stage,
whose chain is a machine loop over the levels with one environment per level. The variable map
`vm` is stored by differences (`vm i - i`, so a zero array is the identity). -/

/-- **One compile step**: evaluate `q`, let-compile its entries from variable `t` and register `nv`, and
compile the instructions from wire `k` on the word table `R`. -/
def stepC (E : Env) (sh : ℕ) (q : RT.XP) (W z0 z1 pW k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ) :
    Cnt ((List Gt × (ℕ → List ℕ)) × (List XIns × (ℕ → ℕ))) := do
  let xs ← q.evalC E sh []
  let r ← GenX.xletsCompC xs vm t nv
  let c ← GenX.xcompWC W z0 z1 pW k R nv r.1
  pure (c, r)







/- Row-stage template interface note (`WireS.oracleCircS` is superseded by `WireB.oracleCircB` / `WireD.oracleCircD`). -/

/-! ## Environment generation and bounds (`EnvGen`, `EnvOK`)

`EnvGen E g T`: a program, from the input layout of `inU` (registers `0`, `1` = `n`, `p`; array `0` the
matrix cells), writes the environment `E n p Uin` into arrays `g, g+1, …` within the budget. The
environment generation (`EnvGen`) and boundedness (`EnvOK`) obligations cover the stage environments
`envQ`, `envSrcQ`, `envDecW`, `envAdW`, the chain environments `Gen.PrmC.chEnvsOf (lvDs n p)` (with
`LvT.ChFit` at `WireP.oA n p r`), and the terminal, column, and row stage environments (`WTermT.envWT`,
`WCT.envC`, `WRowT.envWR`, and their amplitude/Boolean-block counterparts) at `r = rCh n p`. -/

/-- **An environment generator** (schema). -/
def EnvGen (E : (n p : ℕ) → UM n p → Env) (g T : ℕ) : Prop :=
  ∃ (P : ℕ → ℕ → Prog) (K k : ℕ), ∀ b a, 8 ≤ b → g + 2 + 2 * T ≤ a → 4 ≤ g →
    ∀ (n p : ℕ) (Uin : UM n p),
      Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ ∀ i, s.arr 0 i = (matCells Uin).getD i 0) (P b a)
        (fun s s' => EnvAt s' g T (E n p Uin) ∧ (∀ j < 4, s'.reg j = s.reg j) ∧ s'.arr 0 = s.arr 0)
        (K * (p + 1) ^ k * ((2 ^ n) ^ 3 * (n + 1) ^ 4))

/-- **The bounds of an environment** used by `F1a`, `F1b` and the package's `cost_le_of_cdA`: numbers at
most `M` with `M` of `O(n + p)` bits, tables bounded, at most `T` tables. -/
def EnvOK (E : (n p : ℕ) → UM n p → Env) (T : ℕ) : Prop :=
  ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), EnvB (E n p Uin) (2 ^ (c * (n + p + 1))) ∧ (E n p Uin).TabOK ∧
    ∀ t, T ≤ t → ∀ i, (E n p Uin).tz t i = 0 ∧ (E n p Uin).tn t i = 0

/-! ## Oracle circuit generator interface -/

/-- The per-stage size term: input words, entries and instructions, times the word length. -/
noncomputable def stH (W nIn : ℕ) (xs : List XE) : ℕ :=
  (nIn + (xletsProg nIn xs).length + xs.length + 1) * (W + 1)

/-- **The non-gate size of the generation**: the input, the address width and the five stages. -/
noncomputable def Hw (n p : ℕ) (Uin : UM n p) : ℕ :=
  (2 ^ n) ^ 2 + Aw n p +
    stH (Refined.Bin.PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) +
    stH (WireT.WT n p (RS.rCh n p)) (WireT.nT n p (RS.rCh n p)) (WireT.progT n p (RS.rCh n p)) +
    stH (WireC.WW n p (RS.rCh n p)) (WireC.nC n p (RS.rCh n p)) (WireC.progC n p (RS.rCh n p)) +
    stH (WireR.WWr n p (RS.rCh n p)) (WireR.nIn n p (RS.rCh n p)) (WireR.progR n p (RS.rCh n p)) +
    stH (WireQ.Wq n p) (WireQ.nInq n p) (WireQ.progQ n p)


/-! ## Compilation time: the auxiliary quartic bound and Theorem A.1 at fixed precision

`IBC.compileA1_time : GenTimeA1 Aw Gw` and `IBC.genA2_time_fixed : GenTimeA2Fixed Aw Gw` follow from
`A1_gen`, `RS.oracleCircW_gates_ch` (fixed `p`), `A1_gates_cube` (every `p`), and the polynomial bound on
`Hw`. -/


/- Arbitrary-accuracy Theorem A.1 generation time (`IBC.genA2_time_oracleCircB`) is proved in `Generation/AFExtra/Frozen.lean`. -/

end IBC

end LinearQuerySynthesis
