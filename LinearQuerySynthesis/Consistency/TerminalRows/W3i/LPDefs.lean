import LinearQuerySynthesis.Consistency.TerminalRows.W3i.L0
set_option autoImplicit false

/-!
The counted generators of the package are shallow (`Exec.Cnt` pairs a Lean value with an annotated
charge), so they cannot be lowered to the machine generically: a machine program must be written for
the value. `LProg` is a small first-order language for writing such programs once, at the level of
lists of integers, with a fixed compilation `comp` to the machine `IBC.Prog`:

* variables are integers bound by `bind` (one arithmetic operation of the machine), `loop` (the
 counter), `hget` (a cell of the heap), `bget` (a cell of the output), `hlen`, `blen` (the heap and
 output lengths) and `count` (the length of a sub-output), addressed by their binding level
 (`Atom.var i`, the `i`-th binding);
* the output is a list of integers (`Mem.buf`), appended to by `out`; the heap (`Mem.heap`), appended to
 by `push`, holds tables read back by `hget`; `count p body` runs `p`, binds the length of what it
 wrote, discards that output and runs `body` (so a list can be written after its length);
* `LProg.run` is the meaning, `LProg.work` counts machine steps (each costs at most
 `cB Z + 16 Z + 16` when every name, index and value is below `2^Z`), `LProg.Fits Z` asks every value
 the run writes to be below `2^Z`.

Machine layout: register `0` the output length, `1` the heap length, `2` a scratch register, `3 + i`
the variable of level `i`; array `0` the output, array `1` the heap.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

/-- **An operand**: a literal or the variable of a binding level. -/
inductive Atom where
  | lit (k : ℤ)
  | var (i : ℕ)

/-- The value of an operand in the environment `env` (the value of level `i` at `env[i]`). -/
def Atom.ev (env : List ℤ) : Atom → ℤ
  | .lit k => k
  | .var i => env.getD i 0

/-- The machine operand of an atom: the literal, or register `3 + i`. -/
def Atom.arg : Atom → Arg
  | .lit k => .imm k
  | .var i => .reg (3 + i)

/-- A variable bound below level `d`. -/
def Atom.WS (d : ℕ) : Atom → Prop
  | .lit _ => True
  | .var i => i < d

/-- A literal below `2^Z`. -/
def Atom.Lit (Z : ℕ) : Atom → Prop
  | .lit k => k.natAbs < 2 ^ Z
  | .var _ => True

/-- **A list program.** -/
inductive LProg where
  | skip
  | seq (p q : LProg)
  /-- Append the value of `a` to the output. -/
  | out (a : Atom)
  /-- Append the value of `a` to the heap. -/
  | push (a : Atom)
  /-- Bind `o a b` (one machine operation) and run `body`. -/
  | bind (o : Op) (a b : Atom) (body : LProg)
  /-- Run `body` with the counter bound to `0, 1, …, c - 1` (`c` read once). -/
  | loop (c : Atom) (body : LProg)
  /-- `p` if `c ≠ 0`, else `q`. -/
  | ite (c : Atom) (p q : LProg)
  /-- Bind the heap cell at `a` and run `body`. -/
  | hget (a : Atom) (body : LProg)
  /-- Run `p` (with the current output length bound), bind the length of its output, discard that
  output (the heap it wrote is kept) and run `body`. -/
  | count (p body : LProg)
  /-- Bind the heap length and run `body`. -/
  | hlen (body : LProg)
  /-- Bind the output length and run `body`. -/
  | blen (body : LProg)
  /-- Bind the output cell at `a` and run `body`. -/
  | bget (a : Atom) (body : LProg)

/-- **The memory of a run**: the output and the heap. -/
structure Mem where
  buf : List ℤ
  heap : List ℤ

/-- `k` steps `f i, f (i + 1), …`. -/
def iterM (f : ℕ → Mem → Mem) : ℕ → ℕ → Mem → Mem
  | _, 0, m => m
  | i, k + 1, m => iterM f (i + 1) k (f i m)

/-- **The meaning of a list program.** -/
def LProg.run : LProg → List ℤ → Mem → Mem
  | .skip, _, m => m
  | .seq p q, env, m => q.run env (p.run env m)
  | .out a, env, m => ⟨m.buf ++ [a.ev env], m.heap⟩
  | .push a, env, m => ⟨m.buf, m.heap ++ [a.ev env]⟩
  | .bind o a b body, env, m => body.run (env ++ [o.app (a.ev env) (b.ev env)]) m
  | .loop c body, env, m => iterM (fun i m' => body.run (env ++ [(i : ℤ)]) m') 0 (c.ev env).toNat m
  | .ite c p q, env, m => if c.ev env ≠ 0 then p.run env m else q.run env m
  | .hget a body, env, m => body.run (env ++ [m.heap.getD (a.ev env).toNat 0]) m
  | .count p body, env, m =>
      body.run (env ++ [(((p.run (env ++ [(m.buf.length : ℤ)]) m).buf.length - m.buf.length : ℕ) : ℤ)])
        ⟨m.buf, (p.run (env ++ [(m.buf.length : ℤ)]) m).heap⟩
  | .hlen body, env, m => body.run (env ++ [(m.heap.length : ℤ)]) m
  | .blen body, env, m => body.run (env ++ [(m.buf.length : ℤ)]) m
  | .bget a body, env, m => body.run (env ++ [m.buf.getD (a.ev env).toNat 0]) m

/-- The work of `k` steps: each step's work plus two (the iteration and the counter). -/
def iterW (f : ℕ → Mem → Mem) (g : ℕ → Mem → ℕ) : ℕ → ℕ → Mem → ℕ
  | _, 0, _ => 0
  | i, k + 1, m => g i m + 2 + iterW f g (i + 1) k (f i m)

/-- **The work of a run**: the number of machine steps of its compilation, up to the loop
overheads counted as steps. -/
def LProg.work : LProg → List ℤ → Mem → ℕ
  | .skip, _, _ => 0
  | .seq p q, env, m => p.work env m + q.work env (p.run env m)
  | .out _, _, _ => 2
  | .push _, _, _ => 2
  | .bind o a b body, env, m => 1 + body.work (env ++ [o.app (a.ev env) (b.ev env)]) m
  | .loop c body, env, m =>
      2 + iterW (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.work (env ++ [(i : ℤ)]) m')
        0 (c.ev env).toNat m
  | .ite c p q, env, m => 1 + if c.ev env ≠ 0 then p.work env m else q.work env m
  | .hget a body, env, m => 2 + body.work (env ++ [m.heap.getD (a.ev env).toNat 0]) m
  | .count p body, env, m =>
      4 + p.work (env ++ [(m.buf.length : ℤ)]) m +
        body.work (env ++ [(((p.run (env ++ [(m.buf.length : ℤ)]) m).buf.length - m.buf.length : ℕ) : ℤ)])
          ⟨m.buf, (p.run (env ++ [(m.buf.length : ℤ)]) m).heap⟩
  | .hlen body, env, m => 1 + body.work (env ++ [(m.heap.length : ℤ)]) m
  | .blen body, env, m => 1 + body.work (env ++ [(m.buf.length : ℤ)]) m
  | .bget a body, env, m => 2 + body.work (env ++ [m.buf.getD (a.ev env).toNat 0]) m

/-- A property of every step of `k` steps. -/
def iterF (f : ℕ → Mem → Mem) (F : ℕ → Mem → Prop) : ℕ → ℕ → Mem → Prop
  | _, 0, _ => True
  | i, k + 1, m => F i m ∧ iterF f F (i + 1) k (f i m)

/-- **Every value the run writes is below `2^Z`** (results of operations, the output and heap
lengths), and every heap read is inside the heap. -/
def LProg.Fits (Z : ℕ) : LProg → List ℤ → Mem → Prop
  | .skip, _, _ => True
  | .seq p q, env, m => p.Fits Z env m ∧ q.Fits Z env (p.run env m)
  | .out _, _, m => m.buf.length + 1 < 2 ^ Z
  | .push _, _, m => m.heap.length + 1 < 2 ^ Z
  | .bind o a b body, env, m => (o.app (a.ev env) (b.ev env)).natAbs < 2 ^ Z ∧
      body.Fits Z (env ++ [o.app (a.ev env) (b.ev env)]) m
  | .loop c body, env, m =>
      iterF (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.Fits Z (env ++ [(i : ℤ)]) m')
        0 (c.ev env).toNat m
  | .ite c p q, env, m => if c.ev env ≠ 0 then p.Fits Z env m else q.Fits Z env m
  | .hget a body, env, m => (a.ev env).toNat < m.heap.length ∧
      body.Fits Z (env ++ [m.heap.getD (a.ev env).toNat 0]) m
  | .count p body, env, m => p.Fits Z (env ++ [(m.buf.length : ℤ)]) m ∧
      body.Fits Z (env ++ [(((p.run (env ++ [(m.buf.length : ℤ)]) m).buf.length - m.buf.length : ℕ) : ℤ)])
        ⟨m.buf, (p.run (env ++ [(m.buf.length : ℤ)]) m).heap⟩
  | .hlen body, env, m => body.Fits Z (env ++ [(m.heap.length : ℤ)]) m
  | .blen body, env, m => body.Fits Z (env ++ [(m.buf.length : ℤ)]) m
  | .bget a body, env, m => (a.ev env).toNat < m.buf.length ∧
      body.Fits Z (env ++ [m.buf.getD (a.ev env).toNat 0]) m

/-- **Well scoped at depth `d`**: every variable is bound. -/
def LProg.WS : ℕ → LProg → Prop
  | _, .skip => True
  | d, .seq p q => p.WS d ∧ q.WS d
  | d, .out a => a.WS d
  | d, .push a => a.WS d
  | d, .bind _ a b body => a.WS d ∧ b.WS d ∧ body.WS (d + 1)
  | d, .loop c body => c.WS d ∧ body.WS (d + 1)
  | d, .ite c p q => c.WS d ∧ p.WS d ∧ q.WS d
  | d, .hget a body => a.WS d ∧ body.WS (d + 1)
  | d, .count p body => p.WS (d + 1) ∧ body.WS (d + 1)
  | d, .hlen body => body.WS (d + 1)
  | d, .blen body => body.WS (d + 1)
  | d, .bget a body => a.WS d ∧ body.WS (d + 1)

/-- **Every literal below `2^Z`.** -/
def LProg.Lit (Z : ℕ) : LProg → Prop
  | .skip => True
  | .seq p q => p.Lit Z ∧ q.Lit Z
  | .out a => a.Lit Z
  | .push a => a.Lit Z
  | .bind _ a b body => a.Lit Z ∧ b.Lit Z ∧ body.Lit Z
  | .loop c body => c.Lit Z ∧ body.Lit Z
  | .ite c p q => c.Lit Z ∧ p.Lit Z ∧ q.Lit Z
  | .hget a body => a.Lit Z ∧ body.Lit Z
  | .count p body => p.Lit Z ∧ body.Lit Z
  | .hlen body => body.Lit Z
  | .blen body => body.Lit Z
  | .bget a body => a.Lit Z ∧ body.Lit Z

/-- The number of nested bindings (registers `3 + d, …, 3 + d + depth - 1` are used at depth `d`). -/
def LProg.depth : LProg → ℕ
  | .skip => 0
  | .seq p q => max p.depth q.depth
  | .out _ => 0
  | .push _ => 0
  | .bind _ _ _ body => body.depth + 1
  | .loop _ body => body.depth + 1
  | .ite _ p q => max p.depth q.depth
  | .hget _ body => body.depth + 1
  | .count p body => max p.depth body.depth + 1
  | .hlen body => body.depth + 1
  | .blen body => body.depth + 1
  | .bget _ body => body.depth + 1

/-- **The compilation** at depth `d` (the number of bound variables). -/
def comp : ℕ → LProg → Prog
  | _, .skip => .skip
  | d, .seq p q => .seq (comp d p) (comp d q)
  | _, .out a => .seq (.ins (.mov (.idx 0 0) a.arg)) (.ins (.op .add (.reg 0) (.reg 0) (.imm 1)))
  | _, .push a => .seq (.ins (.mov (.idx 1 1) a.arg)) (.ins (.op .add (.reg 1) (.reg 1) (.imm 1)))
  | d, .bind o a b body => .seq (.ins (.op o (.reg (3 + d)) a.arg b.arg)) (comp (d + 1) body)
  | d, .loop c body => .seq (.ins (.mov (.reg (3 + d)) (.imm 0)))
      (.rep c.arg (.seq (comp (d + 1) body) (.ins (.op .add (.reg (3 + d)) (.reg (3 + d)) (.imm 1)))))
  | d, .ite c p q => .ite c.arg (comp d p) (comp d q)
  | d, .hget a body => .seq (.ins (.mov (.reg 2) a.arg))
      (.seq (.ins (.mov (.reg (3 + d)) (.idx 1 2))) (comp (d + 1) body))
  | d, .count p body => .seq (.ins (.mov (.reg (3 + d)) (.reg 0)))
      (.seq (comp (d + 1) p)
        (.seq (.ins (.op .sub (.reg 2) (.reg 0) (.reg (3 + d))))
          (.seq (.ins (.mov (.reg 0) (.reg (3 + d))))
            (.seq (.ins (.mov (.reg (3 + d)) (.reg 2))) (comp (d + 1) body)))))
  | d, .hlen body => .seq (.ins (.mov (.reg (3 + d)) (.reg 1))) (comp (d + 1) body)
  | d, .blen body => .seq (.ins (.mov (.reg (3 + d)) (.reg 0))) (comp (d + 1) body)
  | d, .bget a body => .seq (.ins (.mov (.reg 2) a.arg))
      (.seq (.ins (.mov (.reg (3 + d)) (.idx 0 2))) (comp (d + 1) body))

/-- **The machine holds the environment and the memory.** -/
structure Inv (env : List ℤ) (m : Mem) (s : St) : Prop where
  env : ∀ i < env.length, s.reg (3 + i) = env.getD i 0
  rp : s.reg 0 = m.buf.length
  hp : s.reg 1 = m.heap.length
  ob : ∀ j < m.buf.length, s.arr 0 j = m.buf.getD j 0
  hb : ∀ j < m.heap.length, s.arr 1 j = m.heap.getD j 0

/-- Values of the environment below `2^Z`. -/
def EnvB (Z : ℕ) (env : List ℤ) : Prop := ∀ x ∈ env, x.natAbs < 2 ^ Z

/-- Values and lengths of the memory below `2^Z`. -/
def MemB (Z : ℕ) (m : Mem) : Prop :=
  (∀ x ∈ m.buf, x.natAbs < 2 ^ Z) ∧ (∀ x ∈ m.heap, x.natAbs < 2 ^ Z) ∧ m.buf.length < 2 ^ Z ∧
    m.heap.length < 2 ^ Z

/-- The machine charge of one step at width `Z`. -/
def Kc (Z : ℕ) : ℕ := cB Z + 16 * Z + 16

end LP

end IBC

end LinearQuerySynthesis
