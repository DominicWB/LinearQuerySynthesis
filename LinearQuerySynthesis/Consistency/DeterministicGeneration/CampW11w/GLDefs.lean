import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

/-!
# The gate-loop language `GL` mirroring `YC.Bld`

Definitions only. A **GL program** describes the gate list of one gadget of
`YC` (the gadget calls `G1`, `GC`) so that ONE machine interpreter can generate every block's gates.

**Contexts.** A program is run against three contexts:

* `c₀: List ℕ`, the **template context** of the block (fixed): the gadget's parameters are imported from
 it (`Gl.imp e`: `e.eval E c₀`, exactly as `G1.eval` evaluates them) and its tables are read at
 `c₀ ++ args` (`GlB.tab z args`: `z.eval E (c₀ ++ args)`, as `G1.eval` reads `rd`, `rt`, `c`, `cond`);
* `ns: List ℕ`, the **numbers** of the program (imported parameters, loop variables, counts, bits and the
 wires returned by one-wire subprograms), read by `NE` templates (`NE.lv i = ns.getD i 0`, absolute index);
* `ls: List (List ℕ)`, the **wire lists** returned by list subprograms (absolute index `j`,
 `ls.getD j []`).

A gadget program starts from `ns = []`, `ls = []` (closed), so every context lookup in a concrete program
reduces by computation.

**Sorts.** `Gl.w` returns one wire (`Bld ℕ`), `Gl.l` a wire list (`Bld (List ℕ)`); `Gl.den` is the
denotation into `YC.Bld`. The constructors mirror `Bld`'s combinators: `gate`, `pure` (`pw`, `pl`),
`bind` (`bw` pushes the wire onto `ns`, `bl` the list onto `ls`), `mapM` over `List.range n`, `foldlM`
over `List.range n` (accumulator pushed onto `ls`), `if`, the reductions `xorL`, `andL`, `orL` (`red`) and
the two primitive builders `addC`, `notL`. Two loop forms are added for the machine: `cnt` (the number of
`u < n` passing a test, `cntF`) and `mapB` (a `mapM` over the bits of a number, the bit pushed with
the index, so that a machine can keep a running quotient: linear, not quadratic, cost).

**Measures.** `Gl.sz` (syntax size, `szNE`, `szZE` for the templates); `Gl.opc` (the **operation
count** of a run from the first free wire `k`: one per node, per loop iteration and per list element read or
produced; `addC` reads only the bits its adder uses, `GlW.opsP`; it bounds the gates and the result lengths).

**Mirrors.** `G1.gl`, `GC.gl`: the 20 + 6 gadgets of `G1`, `GC` as GL programs, written to mirror
`G1.eval`, `GC.eval` (denotational agreement: `Gl.den E c₀ [] [] (G1.gl g) = G1.eval E c₀ g`, `Gl.den E c₀ [] [] (GC.gl g) =
GC.eval E c₀ g`).

The inductive is named `Gl` (Mathlib's notation `GL` is the general linear group); "GL" in the prose is it.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

open SLC Gen IBC.F1bW1i

/-! ## Syntax -/

/-- The two result sorts: one wire, a wire list. -/
inductive GlTy where
  | w : GlTy
  | l : GlTy
  deriving DecidableEq

/-- The value type of a sort. -/
@[reducible] def GlTy.den : GlTy → Type
  | .w => ℕ
  | .l => List ℕ

/-- **Wire expressions**: a number (`NE` over `ns`) as a wire, or entry `i` of the wire list `j`
(default `0`). -/
inductive GlE where
  | num : NE → GlE
  | get : ℕ → NE → GlE

/-- **Tests** (Boolean): a comparison of two numbers, a table of the template read at `c₀ ++ args` equal to
`1`, a conjunction. -/
inductive GlB where
  | cmp : Cmp → NE → NE → GlB
  | tab : ZE → List NE → GlB
  | and : GlB → GlB → GlB

/-- **Gate templates**: a constant bit, the constant bit of a number (cast to `ZMod 2`), `not`, `and`,
`xor` on wire expressions. -/
inductive GlG where
  | cst : ZMod 2 → GlG
  | cstN : NE → GlG
  | not : GlE → GlG
  | and : GlE → GlE → GlG
  | xor : GlE → GlE → GlG

/-- **Wire-list expressions** (no gates): a bound list, `List.range n`, `List.range' s n`,
`List.replicate n e`, `++`, and the filtered map `((range n).filter c).map e` (loop variable pushed onto
`ns`). -/
inductive GlW where
  | var : ℕ → GlW
  | rng : NE → GlW
  | rng' : NE → NE → GlW
  | rep : NE → GlE → GlW
  | app : GlW → GlW → GlW
  | fmap : NE → GlB → GlE → GlW

/-- The three reductions of a wire list: parity, conjunction, disjunction. -/
inductive GlR where
  | xor : GlR
  | and : GlR
  | or : GlR

/-- **GL programs** of sort `τ`. -/
inductive Gl : GlTy → Type where
  /-- One gate; its wire. -/
  | gate : GlG → Gl .w
  /-- `pure` of a wire. -/
  | pw : GlE → Gl .w
  /-- `pure` of a wire list. -/
  | pl : GlW → Gl .l
  /-- `bind` of a wire (pushed onto `ns`). -/
  | bw {τ : GlTy} : Gl .w → Gl τ → Gl τ
  /-- `bind` of a wire list (pushed onto `ls`). -/
  | bl {τ : GlTy} : Gl .l → Gl τ → Gl τ
  /-- Import a parameter: `e.eval E c₀` pushed onto `ns`. -/
  | imp {τ : GlTy} : NE → Gl τ → Gl τ
  /-- The number of `u < n` passing the test (`u` pushed while testing), pushed onto `ns`. -/
  | cnt {τ : GlTy} : NE → GlB → Gl τ → Gl τ
  /-- `if`. -/
  | ite {τ : GlTy} : GlB → Gl τ → Gl τ → Gl τ
  /-- `(List.range n).mapM` of a one-wire body (loop variable pushed onto `ns`). -/
  | mapM : NE → Gl .w → Gl .l
  /-- `(List.range n).mapM` over the bits of `x`: the index `q` and the bit `[x.testBit q]` pushed. -/
  | mapB : NE → NE → Gl .w → Gl .l
  /-- `(List.range n).foldlM` from a wire list (loop variable onto `ns`, accumulator onto `ls`). -/
  | foldM : NE → GlW → Gl .l → Gl .l
  /-- `xorL`, `andL`, `orL` of a wire list. -/
  | red : GlR → GlW → Gl .w
  /-- `YC.addC xs ys c` (ripple-carry addition, the package's `addW`). -/
  | addC : GlW → GlW → GlE → Gl .l
  /-- `YC.notL xs`. -/
  | notL : GlW → Gl .l

/-! ## Semantics -/

/-- The wire of a wire expression. -/
def GlE.eval (E : Env) (ns : List ℕ) (ls : List (List ℕ)) : GlE → ℕ
  | .num e => e.eval E ns
  | .get j i => (ls.getD j []).getD (i.eval E ns) 0

/-- The outcome of a test. -/
def GlB.eval (E : Env) (c₀ ns : List ℕ) : GlB → Bool
  | .cmp c x y => c.test (x.eval E ns) (y.eval E ns)
  | .tab z as => decide (z.eval E (c₀ ++ as.map fun a => a.eval E ns) = 1)
  | .and a b => a.eval E c₀ ns && b.eval E c₀ ns

/-- The gate of a gate template. -/
def GlG.eval (E : Env) (ns : List ℕ) (ls : List (List ℕ)) : GlG → Gt
  | .cst b => .const b
  | .cstN e => .const (e.eval E ns : ZMod 2)
  | .not a => .not (a.eval E ns ls)
  | .and a b => .and (a.eval E ns ls) (b.eval E ns ls)
  | .xor a b => .xor (a.eval E ns ls) (b.eval E ns ls)

/-- The wire list of a wire-list expression. -/
def GlW.eval (E : Env) (c₀ ns : List ℕ) (ls : List (List ℕ)) : GlW → List ℕ
  | .var j => ls.getD j []
  | .rng n => List.range (n.eval E ns)
  | .rng' s n => List.range' (s.eval E ns) (n.eval E ns)
  | .rep n e => List.replicate (n.eval E ns) (e.eval E ns ls)
  | .app a b => a.eval E c₀ ns ls ++ b.eval E c₀ ns ls
  | .fmap n c e =>
    ((List.range (n.eval E ns)).filter fun u => c.eval E c₀ (ns ++ [u])).map fun u => e.eval E (ns ++ [u]) ls

/-- The reduction as a builder. -/
def GlR.den : GlR → List ℕ → YC.Bld ℕ
  | .xor => YC.xorL
  | .and => YC.andL
  | .or => YC.orL

/-- The count of `Gl.cnt`. -/
def GlB.cnt (E : Env) (c₀ ns : List ℕ) (n : ℕ) (c : GlB) : ℕ :=
  ((List.range n).filter fun u => c.eval E c₀ (ns ++ [u])).length

/-- The bit `[x.testBit q]` pushed by `Gl.mapB`. -/
def glBit (x q : ℕ) : ℕ := if x.testBit q then 1 else 0

/-- **The denotation**: the builder of a GL program in the template context `c₀`, the numbers `ns`, the
wire lists `ls`. -/
def Gl.den (E : Env) (c₀ : List ℕ) : {τ : GlTy} → List ℕ → List (List ℕ) → Gl τ → YC.Bld τ.den
  | _, ns, ls, .gate g => YC.gate (g.eval E ns ls)
  | _, ns, ls, .pw e => pure (e.eval E ns ls)
  | _, ns, ls, .pl w => pure (w.eval E c₀ ns ls)
  | _, ns, ls, .bw p q => do
    let r ← Gl.den E c₀ ns ls p
    Gl.den E c₀ (ns ++ [r]) ls q
  | _, ns, ls, .bl p q => do
    let r ← Gl.den E c₀ ns ls p
    Gl.den E c₀ ns (ls ++ [r]) q
  | _, ns, ls, .imp e q => Gl.den E c₀ (ns ++ [e.eval E c₀]) ls q
  | _, ns, ls, .cnt n c q => Gl.den E c₀ (ns ++ [c.cnt E c₀ ns (n.eval E ns)]) ls q
  | _, ns, ls, .ite c p q => if c.eval E c₀ ns then Gl.den E c₀ ns ls p else Gl.den E c₀ ns ls q
  | _, ns, ls, .mapM n b => (List.range (n.eval E ns)).mapM fun u => Gl.den E c₀ (ns ++ [u]) ls b
  | _, ns, ls, .mapB n x b =>
    (List.range (n.eval E ns)).mapM fun q => Gl.den E c₀ (ns ++ [q, glBit (x.eval E ns) q]) ls b
  | _, ns, ls, .foldM n i b =>
    (List.range (n.eval E ns)).foldlM (fun acc u => Gl.den E c₀ (ns ++ [u]) (ls ++ [acc]) b)
      (i.eval E c₀ ns ls)
  | _, ns, ls, .red o w => o.den (w.eval E c₀ ns ls)
  | _, ns, ls, .addC xs ys c => YC.addC (xs.eval E c₀ ns ls) (ys.eval E c₀ ns ls) (c.eval E ns ls)
  | _, ns, ls, .notL xs => YC.notL (xs.eval E c₀ ns ls)

/-! ## Measures -/

/--  Size of a wire expression (`szNE`; indices by their bit length). -/
def GlE.sz : GlE → ℕ
  | .num e => szNE e + 1
  | .get j i => j.size + szNE i + 1

/-- Size of a test. -/
def GlB.sz : GlB → ℕ
  | .cmp _ x y => szNE x + szNE y + 1
  | .tab z as => szZE z + (as.map szNE).sum + as.length + 1
  | .and a b => a.sz + b.sz + 1

/-- Size of a gate template. -/
def GlG.sz : GlG → ℕ
  | .cst _ => 1
  | .cstN e => szNE e + 1
  | .not a => a.sz + 1
  | .and a b => a.sz + b.sz + 1
  | .xor a b => a.sz + b.sz + 1

/-- Size of a wire-list expression. -/
def GlW.sz : GlW → ℕ
  | .var j => j.size + 1
  | .rng n => szNE n + 1
  | .rng' s n => szNE s + szNE n + 1
  | .rep n e => szNE n + e.sz + 1
  | .app a b => a.sz + b.sz + 1
  | .fmap n c e => szNE n + c.sz + e.sz + 1

/-- **Size of a GL program.** -/
def Gl.sz : {τ : GlTy} → Gl τ → ℕ
  | _, .gate g => g.sz + 1
  | _, .pw e => e.sz + 1
  | _, .pl w => w.sz + 1
  | _, .bw p q => p.sz + q.sz + 1
  | _, .bl p q => p.sz + q.sz + 1
  | _, .imp e q => szNE e + q.sz + 1
  | _, .cnt n c q => szNE n + c.sz + q.sz + 1
  | _, .ite c p q => c.sz + p.sz + q.sz + 1
  | _, .mapM n b => szNE n + b.sz + 1
  | _, .mapB n x b => szNE n + szNE x + b.sz + 1
  | _, .foldM n i b => szNE n + i.sz + b.sz + 1
  | _, .red _ w => w.sz + 1
  | _, .addC xs ys c => xs.sz + ys.sz + c.sz + 1
  | _, .notL xs => xs.sz + 1

/-- **The operations of the first `m` elements of a wire-list expression** (streamed): one per element
produced plus one; a filtered map scans its whole range. -/
def GlW.opsP (E : Env) (c₀ ns : List ℕ) (ls : List (List ℕ)) : GlW → ℕ → ℕ
  | .var j, m => min m (ls.getD j []).length + 1
  | .rng n, m => min m (n.eval E ns) + 1
  | .rng' _ n, m => min m (n.eval E ns) + 1
  | .rep n _, m => min m (n.eval E ns) + 1
  | .app a b, m => a.opsP E c₀ ns ls m + b.opsP E c₀ ns ls (m - (a.eval E c₀ ns ls).length) + 1
  | .fmap n _ _, _ => n.eval E ns + 1

/-- The operations of a whole wire-list expression (`opsP` at its length). -/
def GlW.ops (E : Env) (c₀ ns : List ℕ) (ls : List (List ℕ)) (w : GlW) : ℕ :=
  w.opsP E c₀ ns ls (w.eval E c₀ ns ls).length

/-- The operations of the iterations of a `mapM` from the wire `k` (each iteration: its own count plus one;
the next iteration starts after the gates of this one). -/
def glIterOps {α : Type} (b : ℕ → YC.Bld α) (o : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | u :: us, k => o u k + 1 + glIterOps b o us (k + ((b u).run k).1.length)

/-- The operations of the iterations of a `foldlM` from the accumulator `acc` and the wire `k`. -/
def glFoldOps (b : List ℕ → ℕ → YC.Bld (List ℕ)) (o : List ℕ → ℕ → ℕ → ℕ) :
    List ℕ → List ℕ → ℕ → ℕ
  | [], _, _ => 0
  | u :: us, acc, k => o acc u k + 1 + glFoldOps b o us ((b acc u).run k).2 (k + ((b acc u).run k).1.length)

/-- **The operation count of a run from the first free wire `k`**: one per node, per loop iteration
(`cnt`, `mapM`, `mapB`, `foldM`) and per list element read or produced (`GlW.ops`; `red`: `4` per element,
`notL`: `2`); `addC xs ys` reads only the `m = min |xs| |ys|` bits its adder uses (`GlW.opsP` at `m` of both
operands, `6` per bit), so a zero-extended operand longer than the accumulator (`sumExtL`) is not charged
beyond `m`. -/
def Gl.opc (E : Env) (c₀ : List ℕ) : {τ : GlTy} → List ℕ → List (List ℕ) → Gl τ → ℕ → ℕ
  | _, _, _, .gate _, _ => 1
  | _, _, _, .pw _, _ => 1
  | _, ns, ls, .pl w, _ => w.ops E c₀ ns ls + 1
  | _, ns, ls, .bw p q, k =>
    Gl.opc E c₀ ns ls p k +
      Gl.opc E c₀ (ns ++ [((Gl.den E c₀ ns ls p).run k).2]) ls q
        (k + ((Gl.den E c₀ ns ls p).run k).1.length) + 1
  | _, ns, ls, .bl p q, k =>
    Gl.opc E c₀ ns ls p k +
      Gl.opc E c₀ ns (ls ++ [((Gl.den E c₀ ns ls p).run k).2]) q
        (k + ((Gl.den E c₀ ns ls p).run k).1.length) + 1
  | _, ns, ls, .imp e q, k => Gl.opc E c₀ (ns ++ [e.eval E c₀]) ls q k + 1
  | _, ns, ls, .cnt n c q, k =>
    n.eval E ns + 1 + Gl.opc E c₀ (ns ++ [c.cnt E c₀ ns (n.eval E ns)]) ls q k
  | _, ns, ls, .ite c p q, k =>
    (if c.eval E c₀ ns then Gl.opc E c₀ ns ls p k else Gl.opc E c₀ ns ls q k) + 1
  | _, ns, ls, .mapM n b, k =>
    glIterOps (fun u => Gl.den E c₀ (ns ++ [u]) ls b) (fun u => Gl.opc E c₀ (ns ++ [u]) ls b)
      (List.range (n.eval E ns)) k + 1
  | _, ns, ls, .mapB n x b, k =>
    glIterOps (fun q => Gl.den E c₀ (ns ++ [q, glBit (x.eval E ns) q]) ls b)
      (fun q => Gl.opc E c₀ (ns ++ [q, glBit (x.eval E ns) q]) ls b) (List.range (n.eval E ns)) k + 1
  | _, ns, ls, .foldM n i b, k =>
    i.ops E c₀ ns ls + 1 +
      glFoldOps (fun acc u => Gl.den E c₀ (ns ++ [u]) (ls ++ [acc]) b)
        (fun acc u => Gl.opc E c₀ (ns ++ [u]) (ls ++ [acc]) b) (List.range (n.eval E ns))
        (i.eval E c₀ ns ls) k
  | _, ns, ls, .red _ w, _ => w.ops E c₀ ns ls + 4 * (w.eval E c₀ ns ls).length + 2
  | _, ns, ls, .addC xs ys _, _ =>
    xs.opsP E c₀ ns ls (min (xs.eval E c₀ ns ls).length (ys.eval E c₀ ns ls).length) +
      ys.opsP E c₀ ns ls (min (xs.eval E c₀ ns ls).length (ys.eval E c₀ ns ls).length) +
      6 * min (xs.eval E c₀ ns ls).length (ys.eval E c₀ ns ls).length + 1
  | _, ns, ls, .notL xs, _ => xs.ops E c₀ ns ls + 2 * (xs.eval E c₀ ns ls).length + 1

/-! ## The gadgets of `G1`, `GC` as GL programs (mirrors of `G1.eval`, `GC.eval`) -/

/-- `muxG f a b` with its two intermediate wires pushed at `ns` positions `n`, `n + 1`. -/
def glMux (n : ℕ) (f a b : GlE) : Gl .w :=
  .bw (.gate (.xor a b)) (.bw (.gate (.and f (.num (.lv n)))) (.gate (.xor b (.num (.lv (n + 1))))))

/-- `subL xs ys` (`o` at `ns` position `n`, `ny` at `ls` position `j`). -/
def glSubL (n j : ℕ) (xs ys : GlW) : Gl .l :=
  .bw (.gate (.cst 1)) (.bl (.notL ys) (.addC xs (.var j) (.num (.lv n))))

/-- `addL xs ys` (`z` at `ns` position `n`). -/
def glAddL (n : ℕ) (xs ys : GlW) : Gl .l :=
  .bw (.gate (.cst 0)) (.addC xs ys (.num (.lv n)))

/-- `norL ws` (`r` at `ns` position `n`). -/
def glNorL (n : ℕ) (ws : GlW) : Gl .w :=
  .bw (.red .or ws) (.gate (.not (.num (.lv n))))

/-- `zerosL B` (`z` at `ns` position `n`). -/
def glZeros (n : ℕ) (B : NE) : Gl .l :=
  .bw (.gate (.cst 0)) (.pl (.rep B (.num (.lv n))))

/-- `fmulL m rd a b` with `m` at `ns` position `0` (nothing else in `ns`, `ls`), `a (w / m) = oa (w / m)`,
`b (w % m) = ob (w % m)`: the products `P` (`ls` 0), the coefficients `C` (`ls` 1), the reduction. -/
def glFmul (oa ob : NE → NE) (rd : ZE) : Gl .l :=
  .bl (.mapM (.mul (.lv 0) (.lv 0))
      (.gate (.and (.num (oa (.div (.lv 1) (.lv 0)))) (.num (ob (.mod (.lv 1) (.lv 0)))))))
    (.bl (.mapM (.sub (.mul (.lit 2) (.lv 0)) (.lit 1))
        (.red .xor (.fmap (.lv 0) (.and (.cmp .le (.lv 2) (.lv 1)) (.cmp .lt (.sub (.lv 1) (.lv 2)) (.lv 0)))
          (.get 0 (.add (.mul (.lv 2) (.lv 0)) (.sub (.lv 1) (.lv 2)))))))
      (.mapM (.lv 0)
        (.red .xor (.fmap (.sub (.mul (.lit 2) (.lv 0)) (.lit 1)) (.tab rd [.lv 2, .lv 1]) (.get 1 (.lv 2))))))

/-- **The GL program of a gadget call with one output** (mirror of `G1.eval`). -/
def G1.gl : G1 → Gl .w
  | .k0 => .gate (.cst 0)
  | .k1 => .gate (.cst 1)
  | .nt0 => .gate (.not (.num (.lit 0)))
  | .an01 => .gate (.and (.num (.lit 0)) (.num (.lit 1)))
  | .anNt => .bw (.gate (.not (.num (.lit 1)))) (.gate (.and (.num (.lit 0)) (.num (.lv 0))))
  | .mx012 => glMux 0 (.num (.lit 0)) (.num (.lit 1)) (.num (.lit 2))
  | .mxNw => .bw (glMux 0 (.num (.lit 1)) (.num (.lit 2)) (.num (.lit 3)))
      (glMux 1 (.num (.lit 0)) (.num (.lv 0)) (.num (.lit 4)))
  | .eqC B x => .imp B (.imp x (.bl (.pl (.rng (.lv 0)))
      (.bl (.mapB (.lv 0) (.lv 1)
          (.ite (.cmp .eq (.lv 3) (.lit 1)) (.pw (.get 0 (.lv 2))) (.gate (.not (.get 0 (.lv 2))))))
        (.red .and (.var 1)))))
  | .xorR k => .imp k (.red .xor (.rng (.lv 0)))
  | .cand m => .imp m (.bw (.red .or (.rng (.lv 0))) (.gate (.and (.num (.lv 1)) (.num (.lv 0)))))
  | .selS t => .imp t (.bl (.mapM (.lv 0) (.gate (.and (.num (.lv 1)) (.num (.add (.lv 0) (.lv 1))))))
      (.red .xor (.var 0)))
  | .fsq m rt h => .imp m (.imp h (.red .xor (.fmap (.lv 0) (.tab rt [.lv 2, .lv 2, .lv 1]) (.num (.lv 2)))))
  | .subsF B idx k c => .imp B (.imp idx (.imp k (.cnt (.lv 2) (.tab c [.lv 3])
      (.bl (.foldM (.lv 3) (.rng (.lv 0))
          (glSubL 5 1 (.var 0) (.rng' (.mul (.lv 0) (.add (.lv 4) (.lit 1))) (.lv 0))))
        (.pw (.get 0 (.lv 1)))))))
  | .lin c K cond => .imp K (.bw (.red .xor (.fmap (.lv 0) (.tab cond [.lv 1]) (.num (.lv 1))))
      (.ite (.tab c []) (.gate (.not (.num (.lv 1)))) (.pw (.num (.lv 1)))))
  | .norR m => .imp m (glNorL 1 (.rng (.lv 0)))
  | .addsF e k c => .imp e (.imp k (.cnt (.lv 1) (.tab c [.lv 2])
      (.bl (.foldM (.lv 2) (.rng (.lv 0))
          (glAddL 4 (.var 0) (.rng' (.mul (.lv 0) (.add (.lv 3) (.lit 1))) (.lv 0))))
        (glNorL 3 (.var 0)))))
  | .leC B x => .imp B (.imp x (.bl (.pl (.rng (.lv 0)))
      (.bl (.mapB (.add (.lv 0) (.lit 1)) (.lv 1) (.gate (.cstN (.lv 3))))
        (.bw (.gate (.cst 0))
          (.bl (glSubL 3 2 (.var 1) (.app (.var 0) (.rep (.lit 1) (.num (.lv 2)))))
            (.gate (.not (.get 2 (.lv 0)))))))))
  | .addNor e => .imp e (.bl (glAddL 1 (.rng (.lv 0)) (.rng' (.lv 0) (.lv 0))) (glNorL 1 (.var 0)))
  | .andR k => .imp k (.red .and (.rng (.lv 0)))
  | .orR k => .imp k (.red .or (.rng (.lv 0)))

/-- **The GL program of a gadget call with an output word** (mirror of `GC.eval`). -/
def GC.gl : GC → Gl .l
  | .nil => .pl (.rep (.lit 0) (.num (.lit 0)))
  | .fmul m rd => .imp m (glFmul id (fun e => .add (.lv 0) e) rd)
  | .faddMul m rd => .imp m (.bl (glFmul (fun e => .add (.lv 0) e) (fun e => .add (.mul (.lit 2) (.lv 0)) e) rd)
      (.mapM (.lv 0) (.gate (.xor (.num (.lv 1)) (.get 0 (.lv 1))))))
  | .incR B => .imp B (.bl (glZeros 1 (.lv 0)) (.addC (.rng (.lv 0)) (.var 0) (.num (.lv 0))))
  | .negR e => .imp e (.bl (glZeros 1 (.lv 0)) (glSubL 1 1 (.var 0) (.rng (.lv 0))))
  | .sumExt B s l => .imp B (.imp s (.imp l (.bw (.gate (.cst 0))
      (.foldM (.lv 1) (.rep (.lv 0) (.num (.lv 3)))
        (.addC (.var 0) (.app (.rng' (.mul (.lv 2) (.lv 4)) (.lv 2)) (.rep (.sub (.lv 0) (.lv 2)) (.num (.lv 3))))
          (.num (.lv 3)))))))

end YGen

end Refined

end LinearQuerySynthesis
