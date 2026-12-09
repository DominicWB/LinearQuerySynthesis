import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements

/-!
# The bit-level decoder `LevD` (Boolean blocks), the row stage and the circuit `oracleCircD`

Formalises the bit-level per-decoder Boolean gate count of `oracle_synthesis_10-12-26.tex:2659`:

> "Using a polynomial basis and schoolbook reduction, a field product costs $\mathcal{O}(m^2)$ Boolean
> gates and a field inverse costs $\mathcal{O}(m^3)$ by square-and-multiply. […] For the single decoder
> the cost is $\mathcal{O}(N^2 L m^2+L m^3)$, within the second term of
> Eq.~\eqref{eq:stream-booleansize}."

* `YC`: the builder monad `Bld` and the gadgets (parities, field product `fmulL` by schoolbook
 reduction, squaring `fsqL`, low-bit integer arithmetic on the package's `addW`); the instructions
 `YIns`, the compiler `ycomp` with the sharing cache, let-programs `YE` and their cost `ylcost`.
* `DecC.DPar.LevD`: the decoder with **the layout and the values of `DecC.DPar.Lev`** (same offsets
 `oPR`, `oIv`, …, `nLev`), every word a Boolean block.
* `WireRD`: the row stage `progRD` (`progRB` with `LevD` for `LevB`), at the same word length.
* `WireD`: the generic four-slot assembly `oracleCircG` (`oracleCircB` is an instance, `rfl`),
 `oracleCircD` with the new row slot, its value (`= oracleCircB`'s), its tables, Eq. (H.26) term by term.

Defines the Boolean-block compiler `YC` and bit-level decoder `DecC.DPar.LevD`; the row stage,
four-slot assembly `oracleCircD`, Eq. (H.26), and classical clauses are defined in `CampD11.StatementsW`
and proved by the Boolean-block decoder, row-stage, and indexed-writer modules.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

deriving instance DecidableEq for SLC.Gt

namespace YC

open SLC XC

/-! ## Builders and gadgets (virtual wires) -/

/-- **A circuit builder**: from the first free wire `k`, its gates (gate `j` writes wire `k + j`) and a
result (wires). -/
structure Bld (α : Type) where
  /-- The gates and the result, from the first free wire. -/
  run : ℕ → List Gt × α

instance : Monad Bld where
  pure a := ⟨fun _ => ([], a)⟩
  bind f g := ⟨fun k =>
    let p := f.run k
    let q := (g p.2).run (k + p.1.length)
    (p.1 ++ q.1, q.2)⟩

/-- One gate; its wire. -/
def gate (g : Gt) : Bld ℕ := ⟨fun k => ([g], k)⟩

/-- The constants. -/
def cst0 : Bld ℕ := gate (.const 0)
def cst1 : Bld ℕ := gate (.const 1)
def notG (a : ℕ) : Bld ℕ := gate (.not a)
def andG (a b : ℕ) : Bld ℕ := gate (.and a b)
def xorG (a b : ℕ) : Bld ℕ := gate (.xor a b)
/-- `a ∨ b = (a ∧ b) ⊕ (a ⊕ b)` (3 gates). -/
def orG (a b : ℕ) : Bld ℕ := do let c ← andG a b; let d ← xorG a b; xorG c d
/-- `f ? a : b = b ⊕ f (a ⊕ b)` (3 gates). -/
def muxG (f a b : ℕ) : Bld ℕ := do let d ← xorG a b; let e ← andG f d; xorG b e

def xorAcc (acc : ℕ) : List ℕ → Bld ℕ
  | [] => pure acc
  | b :: bs => do let c ← xorG acc b; xorAcc c bs

/-- **The parity of a list of wires** (`ℓ - 1` gates for `ℓ ≥ 1` wires, one constant for none). -/
def xorL : List ℕ → Bld ℕ
  | [] => cst0
  | a :: as => xorAcc a as

def andAcc (acc : ℕ) : List ℕ → Bld ℕ
  | [] => pure acc
  | b :: bs => do let c ← andG acc b; andAcc c bs

/-- The conjunction of a list of wires (`1` for none). -/
def andL : List ℕ → Bld ℕ
  | [] => cst1
  | a :: as => andAcc a as

def orAcc (acc : ℕ) : List ℕ → Bld ℕ
  | [] => pure acc
  | b :: bs => do let c ← orG acc b; orAcc c bs

/-- The disjunction of a list of wires (`0` for none). -/
def orL : List ℕ → Bld ℕ
  | [] => cst0
  | a :: as => orAcc a as

/-- `[no wire is set]`. -/
def norL (ws : List ℕ) : Bld ℕ := do let r ← orL ws; notG r

/-- `⊕_x (f_x ∧ y_x)`: the selection by a one-hot (or zero) vector `f`. -/
def selSum (fs ys : List ℕ) : Bld ℕ := do
  let ps ← (fs.zip ys).mapM fun q => andG q.1 q.2
  xorL ps

/-- An affine form over `𝔽₂`: the parity of `ws`, plus the constant `c₀` (a bit). -/
def linL (c₀ : ℤ) (ws : List ℕ) : Bld ℕ := do
  let r ← xorL ws
  if c₀ = 1 then notG r else pure r

/-! ### Low-bit integer arithmetic (little-endian wire lists, the package's ripple-carry `addW`) -/

/-- `xs + ys + c` modulo `2^|xs|` (`5 |xs|` gates). -/
def addC (xs ys : List ℕ) (c : ℕ) : Bld (List ℕ) := ⟨fun k => (addW k xs ys c, addSum k xs ys c)⟩
/-- The complement (`|xs|` gates). -/
def notL (xs : List ℕ) : Bld (List ℕ) := ⟨fun k => (notW k xs, List.range' k xs.length)⟩
/-- `xs - ys` modulo `2^|xs|`. -/
def subL (xs ys : List ℕ) : Bld (List ℕ) := do let o ← cst1; let ny ← notL ys; addC xs ny o
/-- `xs + ys` modulo `2^|xs|`. -/
def addL (xs ys : List ℕ) : Bld (List ℕ) := do let z ← cst0; addC xs ys z
/-- `x - ∑ ys` modulo `2^|x|`. -/
def subsL (x : List ℕ) (ys : List (List ℕ)) : Bld (List ℕ) := ys.foldlM subL x
/-- `x + ∑ ys` modulo `2^|x|`. -/
def addsL (x : List ℕ) (ys : List (List ℕ)) : Bld (List ℕ) := ys.foldlM addL x
/-- `B` zero wires (one constant). -/
def zerosL (B : ℕ) : Bld (List ℕ) := do let z ← cst0; pure (List.replicate B z)
/-- `-x` modulo `2^|x|`. -/
def negL (xs : List ℕ) : Bld (List ℕ) := do let zs ← zerosL xs.length; subL zs xs
/-- The bits of the constant `x` on `B` wires. -/
def constL (B x : ℕ) : Bld (List ℕ) :=
  (List.range B).mapM fun q => gate (.const (if x.testBit q then 1 else 0))
/-- `[xs = x]` (`x < 2^|xs|`). -/
def eqConstL (xs : List ℕ) (x : ℕ) : Bld ℕ := do
  let ls ← (List.range xs.length).mapM fun q =>
    if x.testBit q then pure (xs.getD q 0) else notG (xs.getD q 0)
  andL ls
/-- `xs + f` modulo `2^|xs|`, for a bit `f`. -/
def incL (xs : List ℕ) (f : ℕ) : Bld (List ℕ) := do let zs ← zerosL xs.length; addC xs zs f
/-- `∑ ops` on `B` wires (each operand zero-extended to `B` wires). -/
def sumExtL (B : ℕ) (ops : List (List ℕ)) : Bld (List ℕ) := do
  let z ← cst0
  ops.foldlM (fun acc op => addC acc (op ++ List.replicate (B - op.length) z) z) (List.replicate B z)
/-- `[xs ≤ x]` (`x < 2^|xs|`): the sign bit of `x - xs` on `|xs| + 1` wires, complemented. -/
def leConstL (xs : List ℕ) (x : ℕ) : Bld ℕ := do
  let cs ← constL (xs.length + 1) x
  let z ← cst0
  let r ← subL cs (xs ++ [z])
  notG (r.getD xs.length 0)

/-! ### Field arithmetic in the polynomial basis -/

/-- **Schoolbook product** of the elements on the wires `a u`, `b v` (`u, v < m`): the `m²` bit products,
the `2m - 1` coefficients `c_d = ⊕_{u+v=d} a_u b_v` of the unreduced product, then bit `h` of the
reduction as `⊕_{d : rd d h = 1} c_d`, where `rd d h` is bit `h` of `X^d mod f`. At most `4 m²` gates
(`fmulL_length`). -/
def fmulL (m : ℕ) (rd : ℕ → ℕ → ℤ) (a b : ℕ → ℕ) : Bld (List ℕ) := do
  let P ← (List.range (m * m)).mapM fun w => andG (a (w / m)) (b (w % m))
  let C ← (List.range (2 * m - 1)).mapM fun d =>
    xorL (((List.range m).filter fun u => decide (u ≤ d ∧ d - u < m)).map fun u =>
      P.getD (u * m + (d - u)) 0)
  (List.range m).mapM fun h =>
    xorL (((List.range (2 * m - 1)).filter fun d => decide (rd d h = 1)).map fun d => C.getD d 0)

/-- `c + a b` (the eliminated rows). -/
def faddMulL (m : ℕ) (rd : ℕ → ℕ → ℤ) (c a b : ℕ → ℕ) : Bld (List ℕ) := do
  let P ← fmulL m rd a b
  (List.range m).mapM fun h => xorG (c h) (P.getD h 0)

/-- **Bit `h` of a square**: squaring is `𝔽₂`-linear, `[a²]_h = ⊕_{u : [e_u²]_h = 1} a_u` (at most `m + 1`
gates unconditionally, `DeterministicQuantum/CampW11f/Cost.lean:411`; at most `m` gates for `m ≥ 1`, since at `m = 0` `xorL []` emits one constant gate). -/
def fsqL (m : ℕ) (rt : ℕ → ℕ → ℕ → ℤ) (a : ℕ → ℕ) (h : ℕ) : Bld ℕ :=
  xorL (((List.range m).filter fun u => decide (rt u u h = 1)).map a)

/-! ## Boolean blocks in the word compiler -/

/-- Bit `q` of `v` in two's complement. -/
def bitZ (v : ℤ) (q : ℕ) : ZMod 2 := ((v / 2 ^ q % 2 : ℤ) : ZMod 2)

/-- The virtual input wires of a block: argument `i = (x, q)` is bit `q` of `v x`. -/
def argW (v : ℕ → ℤ) (args : List (ℕ × ℕ)) (i : ℕ) : ZMod 2 :=
  match args[i]? with
  | some a => bitZ (v a.1) a.2
  | none => 0

/-- **The value of a Boolean block**: the number on its output wires (`0 ≤ · < 2^|os|`). -/
def bcVal (v : ℕ → ℤ) (args : List (ℕ × ℕ)) (gs : List Gt) (os : List ℕ) : ℤ :=
  (numW (run (argW v args) args.length gs) os : ℤ)

/-- An instruction: a word instruction of `XC`, or a Boolean block on register bits. -/
inductive YIns where
  | x : XIns → YIns
  | bc : List (ℕ × ℕ) → List Gt → List ℕ → YIns

namespace YIns

/-- The value of an instruction on the registers `r`. -/
def val (r : ℕ → ℤ) : YIns → ℤ
  | x ins => ins.val r
  | bc args gs os => bcVal r args gs os

/-- The registers read are below `n`; a block is well formed on its virtual wires. -/
def Reads (n : ℕ) : YIns → Prop
  | x ins => ins.Reads n
  | bc args gs os => (∀ a ∈ args, a.1 < n) ∧ WF args.length gs ∧ ∀ o ∈ os, o < args.length + gs.length

end YIns

/-- The cache of the compiler: the argument wires, the gates and the first wire of the last block. -/
abbrev Cache : Type := Option (List ℕ × List Gt × ℕ)

/-- A block compiled at the first free wire `k`: the relocated gates and its output word. -/
def bcAt (W z0 k : ℕ) (aw : List ℕ) (gs : List Gt) (os : List ℕ) : List Gt × List ℕ :=
  (gs.map (Gt.reloc (relocS (fun i => aw.getD i z0) aw.length k)),
    os.map (relocS (fun i => aw.getD i z0) aw.length k) ++ List.replicate (W - os.length) z0)

/-- **One instruction with the sharing cache**: a block whose argument wires and gates are those of the
cached block emits no gate and reads its outputs from the cached gates. -/
def ycompIns (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (c : Cache) : YIns → List Gt × List ℕ × Cache
  | .x ins => ((xcompIns W z0 z1 k R ins).1, (xcompIns W z0 z1 k R ins).2, none)
  | .bc args gs os =>
    let aw := args.map fun a => (R a.1).getD a.2 z0
    match c with
    | some (aw', gs', b) =>
      if aw' = aw ∧ gs' = gs then ([], (bcAt W z0 b aw gs os).2, c)
      else ((bcAt W z0 k aw gs os).1, (bcAt W z0 k aw gs os).2, some (aw, gs, k))
    | none => ((bcAt W z0 k aw gs os).1, (bcAt W z0 k aw gs os).2, some (aw, gs, k))

/-- **The compiler with Boolean blocks**: the gates and the final register words. -/
def ycomp (W z0 z1 : ℕ) : ℕ → (ℕ → List ℕ) → ℕ → Cache → List YIns → List Gt × (ℕ → List ℕ)
  | _, R, _, _, [] => ([], R)
  | k, R, n, c, ins :: is =>
    let p := ycompIns W z0 z1 k R c ins
    let q := ycomp W z0 z1 (k + p.1.length) (Function.update R n p.2.1) (n + 1) p.2.2 is
    (p.1 ++ q.1, q.2)

/-- The circuit: inputs, the constants `0`, `1`, the compiled instructions (as `XC.xwcirc`). -/
def ywcirc (W nIn : ℕ) (prog : List YIns) : List Gt :=
  Gt.const 0 :: Gt.const 1 :: (ycomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn none prog).1

/-- The words of the registers. -/
def ywout (W nIn : ℕ) (prog : List YIns) (m : ℕ) : List ℕ :=
  (ycomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn none prog).2 m

/-! ### Let-programs -/

/-- An entry: an extended word entry, or a Boolean block on bits of earlier variables. -/
inductive YE where
  | x : XE → YE
  | bc : List (ℕ × ℕ) → List Gt → List ℕ → YE

namespace YE

def eval (v : ℕ → ℤ) : YE → ℤ
  | x e => e.eval v
  | bc args gs os => bcVal v args gs os

def VarsLt (t : ℕ) : YE → Prop
  | x e => e.VarsLt t
  | bc args gs os => (∀ a ∈ args, a.1 < t) ∧ WF args.length gs ∧ ∀ o ∈ os, o < args.length + gs.length

/-- The word bounds: word entries in range; a block reads bits below `W` and has fewer than `W` outputs
(so its value is in range). -/
def AllIn (W : ℕ) (v : ℕ → ℤ) : YE → Prop
  | x e => e.AllIn W v
  | bc args _ os => (∀ a ∈ args, a.2 < W) ∧ os.length < W

def Pre (v : ℕ → ℤ) : YE → Prop
  | x e => e.Pre v
  | bc _ _ _ => True

def comp (env : ℕ → ℕ) : YE → ℕ → List YIns × ℕ
  | x e, n => ((e.comp env n).1.map YIns.x, (e.comp env n).2)
  | bc args gs os, n => ([.bc (args.map fun a => (env a.1, a.2)) gs os], n)

end YE


def yletsComp : List YE → (ℕ → ℕ) → ℕ → ℕ → List YIns × (ℕ → ℕ)
  | [], env, _, _ => ([], env)
  | y :: ys, env, t, n =>
    let p := y.comp env n
    let q := yletsComp ys (Function.update env t p.2) (t + 1) (n + p.1.length)
    (p.1 ++ q.1, q.2)

def yletsProg (nIn : ℕ) (ys : List YE) : List YIns := (yletsComp ys id nIn nIn).1
def yletsReg (nIn : ℕ) (ys : List YE) (u : ℕ) : ℕ := (yletsComp ys id nIn nIn).2 u

def YLetsOK (ys : List YE) (t : ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < ys.length), (ys[j]).VarsLt (t + j)


/-- **The cost of a let-program** (an upper bound on its compiled gates): `32 W²` per node of a word
entry (`XC.xcompIns_spec`), `|gs|` per block, `0` for a block equal to the one before it. -/
def ylcostAux (W : ℕ) : Option (List (ℕ × ℕ) × List Gt) → List YE → ℕ
  | _, [] => 0
  | _, .x e :: ys => (30 * W ^ 2 * e.mulCnt + 32 * W * e.size + 2 * e.mulCnt) + ylcostAux W none ys
  | c, .bc args gs _ :: ys =>
    (if c = some (args, gs) then 0 else gs.length) + ylcostAux W (some (args, gs)) ys

def ylcost (W : ℕ) (ys : List YE) : ℕ := ylcostAux W none ys

/-! ### Entries -/

/-- Bits `0, …, B - 1` of variable `x`. -/
def bitsA (x B : ℕ) : List (ℕ × ℕ) := (List.range B).map fun q => (x, q)
/-- Bit `0` of the variables `p 0, …, p (k - 1)`. -/
def varsA (k : ℕ) (p : ℕ → ℕ) : List (ℕ × ℕ) := (List.range k).map fun i => (p i, 0)

/-- A block run from the first free virtual wire, its output word the result wires. -/
def bcE (args : List (ℕ × ℕ)) (b : Bld (List ℕ)) : YE :=
  let r := b.run args.length
  .bc args r.1 r.2
/-- A block with one output bit. -/
def bc1 (args : List (ℕ × ℕ)) (b : Bld ℕ) : YE :=
  let r := b.run args.length
  .bc args r.1 [r.2]
/-- Output bit `h` of a shared block (consecutive entries with the same block share its gates). -/
def bcH (args : List (ℕ × ℕ)) (b : Bld (List ℕ)) (h : ℕ) : YE :=
  let r := b.run args.length
  .bc args r.1 [r.2.getD h 0]

end YC

/-! ## The bit-level decoder `LevD` (same layout and values as `DecC.DPar.Lev`) -/

namespace DecC

namespace DPar

open SLC YC

variable (D : DPar)

/-- **The reduction table** `rd d h = [X^d mod f]_h`, read off the multiplication table at
`(min d (m-1), d - min d (m-1))`; in the polynomial basis `[e_u e_v]_h = rd (u + v) h`
(`GFB.rt_shift`). -/
def rd (d h : ℕ) : ℤ := D.rt (min d (D.m - 1)) (d - min d (D.m - 1)) h

/-- The bits of the pivot count of a round with `t` rows (`≤ t + 1 < 2^{bR t}`). -/
abbrev bR (t : ℕ) : ℕ := Nat.size (t + 1)

/-- The bits of the size `∑ d_i < s 2^{L+1}` and of the bound `L` (`bS = L + 1 + size s` up to one for
`s ≥ 1`; `size L` for `s = 0`, so that every width is below `W` by `LIn.hW`). -/
abbrev bS : ℕ := Nat.size (D.s * 2 ^ (D.L + 1) + D.L)

section Col

variable (t : ℕ) (pM : ℕ → ℕ → ℕ → ℕ) (pr c o : ℕ)

/-- `[x = r]`: comparison of the bits of the pivot count with the constant `x`. -/
def isrBD : List YE := List.ofFn fun x : Fin t =>
  bc1 (bitsA pr (bR t)) (eqConstL (List.range (bR t)) x)

/-- `[r ≤ x] = ⊕_{x' ≤ x} [x' = r]`. -/
def geBD : List YE := List.ofFn fun x : Fin t =>
  bc1 (varsA ((x : ℕ) + 1) (o + ·)) (xorL (List.range ((x : ℕ) + 1)))

/-- The candidates `[r ≤ x] ∧ [M_{x,c} ≠ 0]`. -/
def candBD : List YE := List.ofFn fun x : Fin t =>
  bc1 (varsA D.m (pM x c) ++ [(oGe t o + x, 0)]) (do let r ← orL (List.range D.m); andG r D.m)

/-- `[no candidate below x]`. -/
def npBD : List YE := List.ofFn fun x : Fin (t + 1) =>
  if (x : ℕ) = 0 then bc1 [] cst1
  else bc1 [(oNp t o + x - 1, 0), (oCa t o + x - 1, 0)] (do let nc ← notG 1; andG 0 nc)

/-- The first candidate. -/
def fsBD : List YE := List.ofFn fun x : Fin t =>
  bc1 [(oCa t o + x, 0), (oNp t o + x, 0)] (andG 0 1)

/-- Some candidate. -/
def fdED : YE := bc1 [(oNp t o + t, 0)] (notG 0)

/-- The pivot row `⊕_x [fst x] M_x`. -/
def prBD : List YE := List.ofFn fun w : Fin (D.nM t) =>
  bc1 (varsA t (oFs t o + ·) ++ varsA t fun x => pM x ((w : ℕ) / D.m) ((w : ℕ) % D.m))
    (selSum (List.range t) (List.range' t t))

/-- The row `⊕_x [x = r] M_x`. -/
def rrBD : List YE := List.ofFn fun w : Fin (D.nM t) =>
  bc1 (varsA t (o + ·) ++ varsA t fun x => pM x ((w : ℕ) / D.m) ((w : ℕ) % D.m))
    (selSum (List.range t) (List.range' t t))

/-- **The inverse chain** `A_0 = 1`, `Q_k = A_k²` (linear, `fsqL`), `A_{k+1} = Q_k · pv` (one shared
schoolbook product per block of `m` words, `fmulL`): `O(m³)` gates for `x^{2^m - 2}`. -/
def ivBD : List YE := List.ofFn fun w : Fin (2 * (D.m * D.m)) =>
  if (w : ℕ) / D.m = 0 then bc1 [] (if (w : ℕ) % D.m = 0 then cst1 else cst0)
  else if (w : ℕ) / D.m % 2 = 1 then
    bc1 (varsA D.m fun v => D.oIv t o + ((w : ℕ) / D.m - 1) * D.m + v) (fsqL D.m D.rt id ((w : ℕ) % D.m))
  else
    bcH (varsA D.m (fun v => D.oIv t o + ((w : ℕ) / D.m - 1) * D.m + v) ++
        varsA D.m (fun v => oPR t o + c * D.m + v))
      (fmulL D.m D.rd id (D.m + ·)) ((w : ℕ) % D.m)

/-- The normalised pivot row (one shared product per element). -/
def nrBD : List YE := List.ofFn fun w : Fin (D.nM t) =>
  bcH (varsA D.m (fun v => oPR t o + (w : ℕ) / D.m * D.m + v) ++
      varsA D.m (fun v => D.oIv t o + (2 * D.m - 1) * D.m + v))
    (fmulL D.m D.rd id (D.m + ·)) ((w : ℕ) % D.m)

/-- The source rows `[fst x] ? RR : M_x`. -/
def srBD : List YE := List.ofFn fun w : Fin (D.nX t) =>
  bc1 [(oFs t o + (w : ℕ) / D.nM t, 0), (D.oRR t o + (w : ℕ) % D.nM t, 0),
      (pM ((w : ℕ) / D.nM t) ((w : ℕ) / D.m % (t + 1)) ((w : ℕ) % D.m), 0)] (muxG 0 1 2)

/-- **The eliminated rows** `SRC_x + SRC_{x,c} NR` (one shared schoolbook product per element). -/
def elBD : List YE := List.ofFn fun w : Fin (D.nX t) =>
  bcH (varsA D.m (fun v => D.oSr t o + (w : ℕ) / D.nM t * D.nM t + (w : ℕ) / D.m % (t + 1) * D.m + v) ++
      varsA D.m (fun u => D.oSr t o + (w : ℕ) / D.nM t * D.nM t + c * D.m + u) ++
      varsA D.m (fun v => D.oNR t o + (w : ℕ) / D.m % (t + 1) * D.m + v))
    (faddMulL D.m D.rd id (D.m + ·) (2 * D.m + ·)) ((w : ℕ) % D.m)

/-- The new matrix `fnd ? ([x = r] ? NR : E) : M`. -/
def nwBD : List YE := List.ofFn fun w : Fin (D.nX t) =>
  bc1 [(oFd t o, 0), (o + (w : ℕ) / D.nM t, 0), (D.oNR t o + (w : ℕ) % D.nM t, 0), (D.oEl t o + w, 0),
      (pM ((w : ℕ) / D.nM t) ((w : ℕ) / D.m % (t + 1)) ((w : ℕ) % D.m), 0)]
    (do let i ← muxG 1 2 3; muxG 0 i 4)

/-- The new pivot count `r + fnd` on `bR t` bits. -/
def pcED : YE := bcE (bitsA pr (bR t) ++ [(oFd t o, 0)]) (incL (List.range (bR t)) (bR t))

/-- **The block of column `c`** (the layout of `colB`). -/
def colBD : List YE :=
  isrBD t pr ++ geBD t o ++ D.candBD t pM c o ++ npBD t o ++ fsBD t o ++ [fdED t o] ++
    D.prBD t pM o ++ D.rrBD t pM o ++ D.ivBD t c o ++ D.nrBD t o ++ D.srBD t pM o ++ D.elBD t c o ++
    D.nwBD t pM o ++ [pcED t pr o]

end Col

section Round

variable (j : ℕ)

/-- The power-sum bits: for odd indices bit `j` of `w_{u,h} - ∑_{i : [α_i^{2u+1}]_h = 1} d_i` by
subtraction modulo `2^{j+1}` of the low bits; for even indices a square (`fsqL`). -/
def sBD (pw pd o : ℕ) : List YE := List.ofFn fun w : Fin (D.nS j) =>
  if (w : ℕ) / D.m % 2 = 0 then
    bc1 (bitsA (pw + (w : ℕ) / D.m / 2 * D.m + (w : ℕ) % D.m) (j + 1) ++
        ((List.range D.s).filter fun i => decide (D.bn ((w : ℕ) / D.m / 2) ((w : ℕ) % D.m) i = 1)).flatMap
          fun i => bitsA (pd + i) (j + 1))
      (do
        let r ← subsL (List.range (j + 1))
          ((List.range ((List.range D.s).filter fun i =>
              decide (D.bn ((w : ℕ) / D.m / 2) ((w : ℕ) % D.m) i = 1)).length).map
            fun l => List.range' ((j + 1) * (l + 1)) (j + 1))
        pure (r.getD j 0))
  else bc1 (varsA D.m fun v => o + (((w : ℕ) / D.m + 1) / 2 - 1) * D.m + v)
    (fsqL D.m D.rt id ((w : ℕ) % D.m))

/-- The column blocks `0, …, c - 1`. -/
def colsBD (o : ℕ) : ℕ → List YE
  | 0 => []
  | c + 1 => colsBD o c ++ D.colBD (D.tt j) (D.pMc j o c) (D.prc j o c) c (D.oCl j o c)

/-- `∏_{k' < k} [k' is a pivot column]`. -/
def apBD (o : ℕ) : List YE := List.ofFn fun k : Fin (D.tt j + 2) =>
  if (k : ℕ) = 0 then bc1 [] cst1
  else bc1 [(D.oT j o + k - 1, 0), (oFd (D.tt j) (D.oCl j o (k - 1)), 0)] (andG 0 1)

/-- The first column without a pivot. -/
def fnBD (o : ℕ) : List YE := List.ofFn fun k : Fin (D.tt j + 1) =>
  bc1 [(D.oT j o + k, 0), (oFd (D.tt j) (D.oCl j o k), 0)] (do let nf ← notG 1; andG 0 nf)

/-- The bits of the locator values `α_i^k + ∑_{b<k} R_{b,k} α_i^b`: affine in the bits of `R`. -/
def e2BD (o : ℕ) : List YE := List.ofFn fun w : Fin (D.s * D.nM (D.tt j)) =>
  bc1 ((List.range ((w : ℕ) / D.m % (D.tt j + 1))).flatMap fun b =>
      varsA D.m fun v => D.pMc j o (D.tt j + 1) b ((w : ℕ) / D.m % (D.tt j + 1)) v)
    (linL (D.ca ((w : ℕ) / D.nM (D.tt j)) ((w : ℕ) / D.m % (D.tt j + 1)) ((w : ℕ) % D.m))
      ((List.range ((w : ℕ) / D.m % (D.tt j + 1) * D.m)).filter fun q =>
        decide (D.cm ((w : ℕ) / D.nM (D.tt j)) (q / D.m) (q % D.m) ((w : ℕ) % D.m) = 1)))

/-- The zero tests of the locator values. -/
def zBD (o : ℕ) : List YE := List.ofFn fun w : Fin (D.s * (D.tt j + 1)) =>
  bc1 (varsA D.m fun h => D.oE2 j o + (w : ℕ) * D.m + h) (norL (List.range D.m))

/-- The labels hit: `⊕_k [k first column without a pivot] [locator at k vanishes]`. -/
def hBD (o : ℕ) : List YE := List.ofFn fun i : Fin D.s =>
  bc1 (varsA (D.tt j + 1) (D.oFn j o + ·) ++ varsA (D.tt j + 1) fun k => D.oZ j o + (i : ℕ) * (D.tt j + 1) + k)
    (selSum (List.range (D.tt j + 1)) (List.range' (D.tt j + 1) (D.tt j + 1)))

/-- The new multiplicities `d_i + 2^j h_i`: the wires of `d_i < 2^j` and of `h_i`, no gate. -/
def dBD (pd o : ℕ) : List YE := List.ofFn fun i : Fin D.s =>
  .bc (bitsA (pd + i) j ++ [(D.oH j o + i, 0)]) [] (List.range (j + 1))

/-- **Round `j`** (the layout of `rdB`). -/
def rdBD (pw pd o : ℕ) : List YE :=
  D.sBD j pw pd o ++ [bcE [] (pure [])] ++ D.colsBD j o (D.tt j + 1) ++ D.apBD j o ++ D.fnBD j o ++
    D.e2BD j o ++ D.zBD j o ++ D.hBD j o ++ D.dBD j pd o

end Round

section Lev

variable (pg o : ℕ)

/-- The registers `w_{u,h} = (-z_{u,h}) mod 2^{e_{u+1}}` (negation of the low bits). -/
def wvBD : List YE := List.ofFn fun w : Fin D.nW =>
  bcE (bitsA (pg + 1 + w) (D.eu ((w : ℕ) / D.m))) (negL (List.range (D.eu ((w : ℕ) / D.m))))

/-- The multiplicities `0`. -/
def d0BD : List YE := List.ofFn fun _ : Fin D.s => bcE [] (pure [])

/-- The rounds `0, …, j - 1`. -/
def rdsBD : ℕ → List YE
  | 0 => []
  | j + 1 => rdsBD j ++ D.rdBD j o (D.pdR o j) (D.oR0 o + D.oRd j)

/-- The register checks `[(z_{u,h} + ∑_{i : [α_i^{2u+1}]_h = 1} d_i) ≡ 0 (mod 2^{e_{u+1}})]`. -/
def cuBD : List YE := List.ofFn fun w : Fin D.nW =>
  bc1 (bitsA (pg + 1 + w) (D.eu ((w : ℕ) / D.m)) ++
      ((List.range D.s).filter fun i => decide (D.bn ((w : ℕ) / D.m) ((w : ℕ) % D.m) i = 1)).flatMap
        fun i => bitsA (D.pdR o (D.L + 1) + i) (D.eu ((w : ℕ) / D.m)))
    (do
      let r ← addsL (List.range (D.eu ((w : ℕ) / D.m)))
        ((List.range ((List.range D.s).filter fun i =>
            decide (D.bn ((w : ℕ) / D.m) ((w : ℕ) % D.m) i = 1)).length).map
          fun l => List.range' (D.eu ((w : ℕ) / D.m) * (l + 1)) (D.eu ((w : ℕ) / D.m)))
      norL r)

/-- **The final block**: the size (on `bS` bits), `[size ≤ L]`, `[(z₀ + size) ≡ 0 (mod 2^{e_*})]`, the
checks, the acceptance and the memberships (the layout of `finB`). -/
def finBD : List YE :=
  [bcE ((List.range D.s).flatMap fun i => bitsA (D.pdR o (D.L + 1) + i) (D.L + 1))
      (sumExtL D.bS ((List.range D.s).map fun i => List.range' ((D.L + 1) * i) (D.L + 1))),
    bc1 (bitsA (D.pSd o) D.bS) (leConstL (List.range D.bS) D.L),
    bc1 (bitsA pg D.es ++ bitsA (D.pSd o) D.es)
      (do let r ← addL (List.range D.es) (List.range' D.es D.es); norL r)] ++
  D.cuBD pg o ++
  [bc1 ([(D.pLe o, 0), (D.pC0 o, 0)] ++ varsA D.nW (D.oCu o + ·)) (andL (List.range (D.nW + 2)))] ++
  List.ofFn fun i : Fin D.s => bc1 (bitsA (D.pdR o (D.L + 1) + i) (D.L + 1)) (orL (List.range (D.L + 1)))

/-- **The bit-level decoder** of the grid point at `pg`, at `o`: the layout of `Lev`, every word a
Boolean block. -/
def LevD : List YE := D.wvBD pg ++ D.d0BD ++ D.rdsBD o (D.L + 1) ++ D.finBD pg o


end Lev



variable {D} {n : ℕ}


variable (D)

/-!  ### The counts: `oracle_synthesis_10-12-26.tex:2659` -/


/-- The constant of the term `s² L m²` of `LevD_cost`. -/
abbrev K1D : ℕ := 128
/-- The constant of the term `L m³` of `LevD_cost`. -/
abbrev K2D : ℕ := 16


namespace LIn

variable {D} {n pg o : ℕ} {G : ℕ → ℤ} {z : BGrid D.L (fieldDeg n)}


end LIn

end DPar

end DecC

end Refined

end LinearQuerySynthesis
