/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.BitCostBound

/-!
# A classical cost model

The deterministic machine records arithmetic, memory and output events independently of the charge used to price them. The model distinguishes arithmetic-operation counts, bit costs, circuit size and the cost of generating a circuit description.
-/

namespace LinearQuerySynthesis

namespace Machine

open Exec (szQ)

/-! ## 1. Syntax -/

/-- The binary arithmetic operations of the machine. Values are rationals; `div` is the exact
quotient with `x / 0 = 0`, and `lt` returns `1` or `0`. -/
inductive BinOp where
  | add
  | sub
  | mul
  | div
  | lt
  deriving DecidableEq, Repr

/-- The unary arithmetic operations: the floor and the integer square root `⌊√⌊x⌋⌋` (`0` for
`x < 0`). -/
inductive UnOp where
  | floor
  | isqrt
  deriving DecidableEq, Repr

/-- The value of a binary operation. -/
def BinOp.ap : BinOp → ℚ → ℚ → ℚ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .lt, x, y => if x < y then 1 else 0

/-- The value of a unary operation. -/
def UnOp.ap : UnOp → ℚ → ℚ
  | .floor, x => (⌊x⌋ : ℚ)
  | .isqrt, x => (Nat.sqrt ⌊x⌋.toNat : ℚ)

/-- The cell, loop count or frame base named by a value: `⌊v⌋` if nonnegative, else `0`. When `v`
is not a natural number the semantics records the floor instruction that computes it (`cvt`). -/
def addr (v : ℚ) : ℕ := ⌊v⌋.toNat

@[simp] theorem addr_natCast (n : ℕ) : addr (n : ℚ) = n := by simp [addr]

@[simp] theorem addr_zero : addr 0 = 0 := by simp [addr]

@[simp] theorem addr_one : addr 1 = 1 := by simp [addr]

@[simp] theorem addr_ofNat (k : ℕ) [k.AtLeastTwo] :
    addr (no_index (OfNat.ofNat k : ℚ)) = OfNat.ofNat k := by
  rw [← Nat.cast_ofNat (R := ℚ), addr_natCast]

/-- Expressions over the memory. `rd a` reads the cell named by the value of `a` (indirect
read; `rd (lit k)` reads cell `k`). The syntax contains no Lean function, so a program cannot do
uncounted work. -/
inductive Ex where
  | lit (q : ℚ)
  | rd (a : Ex)
  | bin (o : BinOp) (a b : Ex)
  | un (o : UnOp) (a : Ex)
  deriving DecidableEq, Repr

/-- Commands. `loop n body` runs `body` as many times as the value of `n` names, read once on
entry, so every run terminates. `frame b c` runs `c` on the window of cells from the base `k`
named by `b`: cell `i` of the window is cell `i + k`, the cells below `k` are untouched. -/
inductive Cmd where
  | skip
  | seq (c d : Cmd)
  | store (a v : Ex)
  | out (v : Ex)
  | ite (b : Ex) (t e : Cmd)
  | loop (n : Ex) (body : Cmd)
  | frame (b : Ex) (c : Cmd)
  deriving DecidableEq, Repr

/-- A list of commands run in order. -/
def Cmd.seqs : List Cmd → Cmd
  | [] => .skip
  | c :: cs => .seq c (Cmd.seqs cs)

/-- The size of an expression: its nodes, and the bit lengths of its literals. -/
def Ex.size : Ex → ℕ
  | .lit q => szQ q + 1
  | .rd a => a.size + 1
  | .bin _ a b => a.size + b.size + 1
  | .un _ a => a.size + 1

/-- The size of a program: its nodes, and the bit lengths of its literals. A claim about a
family of programs that depend on `(n, p)` must bound this size, or the program can hold a
table. -/
def Cmd.size : Cmd → ℕ
  | .skip => 1
  | .seq c d => c.size + d.size + 1
  | .store a v => a.size + v.size + 1
  | .out v => v.size + 1
  | .ite b t e => b.size + t.size + e.size + 1
  | .loop n b => n.size + b.size + 1
  | .frame b c => b.size + c.size + 1

/-! ## 2. Events and semantics -/

/-- The events of a run, with their operands. -/
inductive Ev where
  /-- a literal of the program -/
  | lit (q : ℚ)
  /-- a read of the value `v` from the cell `a` -/
  | rd (a : ℕ) (v : ℚ)
  /-- a binary arithmetic operation on `x, y` -/
  | bin (o : BinOp) (x y : ℚ)
  /-- a unary arithmetic operation on `x` -/
  | un (o : UnOp) (x : ℚ)
  /-- a write of the value `v` to the cell `a` -/
  | wr (a : ℕ) (v : ℚ)
  /-- an output word -/
  | out (v : ℚ)
  /-- the test of a conditional on the value `v` -/
  | test (v : ℚ)
  /-- the entry of a loop whose count is named by `v` -/
  | enter (v : ℚ)
  /-- one iteration of a loop -/
  | iter
  /-- the entry of a frame at base `k` -/
  | frame (k : ℕ)
  deriving DecidableEq, Repr

/-- **An event of a frame body seen from the enclosing memory.** In a frame of base `k`, a read or
write of window cell `a` is a read or write of cell `a + k`, and a nested frame of window base `j`
has base `j + k`. The semantics records the body's events so shifted, so every address an event
carries is absolute, nested frames included. -/
def Ev.shift (k : ℕ) : Ev → Ev
  | .rd a v => .rd (a + k) v
  | .wr a v => .wr (a + k) v
  | .frame j => .frame (j + k)
  | e => e

/-- **The conversion of an operand that names a cell, a loop count or a frame base**: no event when
the operand `v` is a natural number; otherwise the floor instruction on `v`, which computes the named
natural `addr v` and is charged as the explicit `floor` (`Ev.un.floor v`). -/
def cvt (v : ℚ) : List Ev := if v = (addr v : ℚ) then [] else [.un .floor v]

@[simp] theorem cvt_natCast (k : ℕ) : cvt (k : ℚ) = [] := by simp [cvt]

@[simp] theorem cvt_zero : cvt 0 = [] := by simp [cvt]

@[simp] theorem cvt_one : cvt 1 = [] := by simp [cvt]

@[simp] theorem cvt_ofNat (k : ℕ) [k.AtLeastTwo] : cvt (no_index (OfNat.ofNat k : ℚ)) = [] := by
  rw [← Nat.cast_ofNat (R := ℚ), cvt_natCast]

/-- A memory: rational cells indexed by naturals. -/
abbrev Mem := ℕ → ℚ

/-- The value of an expression, with the events of its evaluation. -/
def Ex.eval (m : Mem) : Ex → ℚ × List Ev
  | .lit q => (q, [.lit q])
  | .rd a =>
    let x := a.eval m
    (m (addr x.1), x.2 ++ cvt x.1 ++ [.rd (addr x.1) (m (addr x.1))])
  | .bin o a b =>
    let x := a.eval m
    let y := b.eval m
    (o.ap x.1 y.1, x.2 ++ y.2 ++ [.bin o x.1 y.1])
  | .un o a =>
    let x := a.eval m
    (o.ap x.1, x.2 ++ [.un o x.1])

/-- The result of a run: the final memory, the words written to the output tape by this run, and
its events in order. -/
structure Res where
  mem : Mem
  out : List ℚ
  evs : List Ev

/-- `k` iterations of a body with semantics `f`; each iteration is preceded by an `iter` event. -/
def loopRes (f : Mem → Res) : ℕ → Mem → Res
  | 0, m => ⟨m, [], []⟩
  | k + 1, m =>
    let r := loopRes f k m
    let r' := f r.mem
    ⟨r'.mem, r.out ++ r'.out, r.evs ++ Ev.iter :: r'.evs⟩

/-- **The semantics of the machine.** It is total, by structural recursion, and independent of
any charge. An operand naming a cell, loop count or frame base contributes its conversion events
(`cvt`), and the events of a frame body are recorded at absolute addresses (`Ev.shift`). -/
def exec : Cmd → Mem → Res
  | .skip, m => ⟨m, [], []⟩
  | .seq c d, m =>
    let r := exec c m
    let r' := exec d r.mem
    ⟨r'.mem, r.out ++ r'.out, r.evs ++ r'.evs⟩
  | .store a v, m =>
    let x := a.eval m
    let y := v.eval m
    ⟨Function.update m (addr x.1) y.1, [], x.2 ++ y.2 ++ cvt x.1 ++ [.wr (addr x.1) y.1]⟩
  | .out v, m =>
    let y := v.eval m
    ⟨m, [y.1], y.2 ++ [.out y.1]⟩
  | .ite b t e, m =>
    let x := b.eval m
    let r := if x.1 ≠ 0 then exec t m else exec e m
    ⟨r.mem, r.out, x.2 ++ Ev.test x.1 :: r.evs⟩
  | .loop n body, m =>
    let x := n.eval m
    let r := loopRes (fun m' => exec body m') (addr x.1) m
    ⟨r.mem, r.out, x.2 ++ cvt x.1 ++ Ev.enter x.1 :: r.evs⟩
  | .frame b c, m =>
    let x := b.eval m
    let r := exec c (fun i => m (i + addr x.1))
    ⟨fun i => if i < addr x.1 then m i else r.mem (i - addr x.1), r.out,
      x.2 ++ cvt x.1 ++ Ev.frame (addr x.1) :: r.evs.map (Ev.shift (addr x.1))⟩

/-- The memory holding a list of inputs in cells `0, 1, …`, and `0` elsewhere. -/
def Mem.ofList (l : List ℚ) : Mem := fun i => l.getD i 0

/-- **An input laid out by an address map**: the input `x i` sits in cell `enc i`, every other
cell holds `0`. With an injective, explicit `enc` (for example `2 (i N + j) + [im]` for the
entries of an `N × N` complex matrix) this is the input memory of a program that indexes its
input by computing `enc`. -/
noncomputable def Mem.ofFun {ι : Type*} (enc : ι → ℕ) (x : ι → ℚ) : Mem := fun a =>
  open Classical in if h : ∃ i, enc i = a then x h.choose else 0

theorem Mem.ofFun_enc {ι : Type*} {enc : ι → ℕ} (henc : Function.Injective enc) (x : ι → ℚ)
    (i : ι) : Mem.ofFun enc x (enc i) = x i := by
  unfold Mem.ofFun
  split_ifs with h
  · rw [henc h.choose_spec]
  · exact absurd ⟨i, rfl⟩ h

theorem Mem.ofFun_of_not_mem {ι : Type*} (enc : ι → ℕ) (x : ι → ℚ) {a : ℕ}
    (ha : ∀ i, enc i ≠ a) : Mem.ofFun enc x a = 0 := by
  unfold Mem.ofFun
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact absurd hi (ha i)
  · rfl

/-- A run from the input list `l`. -/
def run (c : Cmd) (l : List ℚ) : Res := exec c (Mem.ofList l)

/-- The output bit of a run: `0` iff its first output word is `0` (or there is none). -/
def Res.bit (r : Res) : ZMod 2 := if r.out.headD 0 = 0 then 0 else 1

/-- The output bit of a run as a Boolean: whether the first output word is nonzero. -/
def Res.outBit (r : Res) : Bool := decide (r.out.headD 0 ≠ 0)

/-- **Canonical bit output**: the whole output tape of the run is the single word `1` if `b` holds
and `0` otherwise. A bit evaluator's root states this, so that it never rests on the permissive
readings `Res.bit` and `Res.outBit` (empty tape read as `0`, any nonzero first word as `1`,
trailing words ignored). -/
def Res.CanonBit (r : Res) (b : Bool) : Prop := r.out = [if b then (1 : ℚ) else 0]

theorem Res.outBit_of_canonBit {r : Res} {b : Bool} (h : r.CanonBit b) : r.outBit = b := by
  unfold Res.outBit; rw [h]; cases b <;> simp

theorem Res.bit_of_canonBit {r : Res} {b : Bool} (h : r.CanonBit b) :
    r.bit = if b then 1 else 0 := by
  unfold Res.bit; rw [h]; cases b <;> simp

/-! ## 3. Charges and costs -/

/-- A charge: a price for every event. -/
abbrev Charge := Ev → ℕ

/-- **Arithmetic charge.** An arithmetic operation costs the square of one plus the bit lengths of its
operands (the integer square root the cube, as `Exec.cSqrt`); reads, writes, indexing, tests,
loops and output cost nothing. -/
def bit591 : Charge
  | .bin _ x y => (szQ x + szQ y + 1) ^ 2
  | .un .floor x => (szQ x + 1) ^ 2
  | .un .isqrt x => (szQ x + 1) ^ 3
  | _ => 0

/-- **Output writing charge.** `bit591`, and each output word costs its bit length plus one ("time to
write the circuit (including gate identifiers)"). -/
def bitWrite : Charge
  | .out v => szQ v + 1
  | e => bit591 e

/-- **The logarithmic-cost RAM.** Arithmetic as `bit591`; a read (`.rd`) or write (`.wr`) costs the bit lengths of its address and value plus one
(`a.size + szQ v + 1`), while a literal (`.lit`), output word (`.out`), or loop entry (`.enter`)
costs `szQ v + 1`; a test (`.test`) and an iteration (`.iter`) cost one, while a
frame entry (`.frame k`) costs `k.size + 1`. Every event costs at least one
(`one_le_logTime`). Addresses are absolute: the events of a frame body are recorded shifted by the
base (`Ev.shift`), so a read or write inside a frame is charged at its absolute address. -/
def logTime : Charge
  | .lit q => szQ q + 1
  | .rd a v => a.size + szQ v + 1
  | .wr a v => a.size + szQ v + 1
  | .out v => szQ v + 1
  | .test _ => 1
  | .enter v => szQ v + 1
  | .iter => 1
  | .frame k => k.size + 1
  | e => bit591 e

/-- One per arithmetic operation: "arithmetic operations", "scalar operations". -/
def arithOps : Charge
  | .bin _ _ _ => 1
  | .un _ _ => 1
  | _ => 0

/-- One per addition or subtraction. -/
def addSubOps : Charge
  | .bin .add _ _ => 1
  | .bin .sub _ _ => 1
  | _ => 0

/-- One per event. -/
def steps : Charge := fun _ => 1

/-- The cost of the run of `c` from `m` under the charge `ch`. -/
def cost (ch : Charge) (c : Cmd) (m : Mem) : ℕ := ((exec c m).evs.map ch).sum

/-- The cost of evaluating `e` at `m` under the charge `ch`. -/
def Ex.cost (ch : Charge) (e : Ex) (m : Mem) : ℕ := ((e.eval m).2.map ch).sum

theorem bit591_le_bitWrite (e : Ev) : bit591 e ≤ bitWrite e := by
  cases e <;> simp [bit591, bitWrite]

theorem bitWrite_le_logTime (e : Ev) : bitWrite e ≤ logTime e := by
  cases e <;> simp [bit591, bitWrite, logTime]

theorem bit591_le_logTime (e : Ev) : bit591 e ≤ logTime e :=
  (bit591_le_bitWrite e).trans (bitWrite_le_logTime e)

theorem one_le_logTime (e : Ev) : 1 ≤ logTime e := by
  cases e with
  | bin o x y => simp only [logTime, bit591]; exact Nat.one_le_pow _ _ (by omega)
  | un o x => cases o <;> simp only [logTime, bit591] <;> exact Nat.one_le_pow _ _ (by omega)
  | _ => simp [logTime]

theorem steps_le_logTime (e : Ev) : steps e ≤ logTime e := one_le_logTime e

theorem arithOps_le_logTime (e : Ev) : arithOps e ≤ logTime e := by
  cases e with
  | bin => exact one_le_logTime _
  | un => exact one_le_logTime _
  | _ => simp [arithOps]

theorem addSubOps_le_arithOps (e : Ev) : addSubOps e ≤ arithOps e := by
  cases e with
  | bin o x y => cases o <;> simp [addSubOps, arithOps]
  | _ => simp [addSubOps, arithOps]

/-- **Monotonicity**: a pointwise larger charge gives a larger cost. -/
theorem cost_mono {ch ch' : Charge} (h : ∀ e, ch e ≤ ch' e) (c : Cmd) (m : Mem) :
    cost ch c m ≤ cost ch' c m :=
  List.sum_le_sum fun e _ => h e

/-- **Sequencing**: costs add. -/
theorem cost_seq (ch : Charge) (c d : Cmd) (m : Mem) :
    cost ch (.seq c d) m = cost ch c m + cost ch d (exec c m).mem := by
  simp [cost, exec]

@[simp] theorem exec_seq_mem (c d : Cmd) (m : Mem) :
    (exec (.seq c d) m).mem = (exec d (exec c m).mem).mem := rfl

@[simp] theorem exec_seq_out (c d : Cmd) (m : Mem) :
    (exec (.seq c d) m).out = (exec c m).out ++ (exec d (exec c m).mem).out := rfl

theorem cost_skip (ch : Charge) (m : Mem) : cost ch .skip m = 0 := rfl

/-- A cost is at least the number of events times the least charge. -/
theorem length_evs_le_cost (c : Cmd) (m : Mem) : (exec c m).evs.length ≤ cost logTime c m := by
  unfold cost
  induction (exec c m).evs with
  | nil => simp
  | cons e l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := one_le_logTime e; omega


/-- The output word of an event. -/
def Ev.outVal : Ev → Option ℚ
  | .out v => some v
  | _ => none

@[simp] theorem Ev.outVal_out (v : ℚ) : (Ev.out v).outVal = some v := rfl
@[simp] theorem Ev.outVal_lit (q : ℚ) : (Ev.lit q).outVal = none := rfl
@[simp] theorem Ev.outVal_rd (a : ℕ) (v : ℚ) : (Ev.rd a v).outVal = none := rfl
@[simp] theorem Ev.outVal_bin (o : BinOp) (x y : ℚ) : (Ev.bin o x y).outVal = none := rfl
@[simp] theorem Ev.outVal_un (o : UnOp) (x : ℚ) : (Ev.un o x).outVal = none := rfl
@[simp] theorem Ev.outVal_wr (a : ℕ) (v : ℚ) : (Ev.wr a v).outVal = none := rfl
@[simp] theorem Ev.outVal_test (v : ℚ) : (Ev.test v).outVal = none := rfl
@[simp] theorem Ev.outVal_enter (v : ℚ) : (Ev.enter v).outVal = none := rfl
@[simp] theorem Ev.outVal_iter : Ev.iter.outVal = none := rfl
@[simp] theorem Ev.outVal_frame (k : ℕ) : (Ev.frame k).outVal = none := rfl

@[simp] theorem Ev.outVal_shift (k : ℕ) (e : Ev) : (e.shift k).outVal = e.outVal := by
  cases e <;> rfl

@[simp] theorem filterMap_outVal_cvt (v : ℚ) : (cvt v).filterMap Ev.outVal = [] := by
  unfold cvt; split <;> rfl

@[simp] theorem filterMap_outVal_map_shift (k : ℕ) (l : List Ev) :
    (l.map (Ev.shift k)).filterMap Ev.outVal = l.filterMap Ev.outVal := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [List.filterMap_cons, ih]

theorem Ex.eval_outVal (m : Mem) : ∀ e : Ex, (e.eval m).2.filterMap Ev.outVal = []
  | .lit q => rfl
  | .rd a => by simp [Ex.eval, Ex.eval_outVal m a, Ev.outVal, List.filterMap_append]
  | .bin o a b => by simp [Ex.eval, Ex.eval_outVal m a, Ex.eval_outVal m b, Ev.outVal]
  | .un o a => by simp [Ex.eval, Ex.eval_outVal m a, Ev.outVal]

theorem loopRes_out (f : Mem → Res) (hf : ∀ m, (f m).out = (f m).evs.filterMap Ev.outVal) :
    ∀ k m, (loopRes f k m).out = (loopRes f k m).evs.filterMap Ev.outVal
  | 0, m => rfl
  | k + 1, m => by simp [loopRes, loopRes_out f hf k m, hf, List.filterMap_cons]

/-- **The output tape is the list of output events**: nothing is written that is not an event of
the run. -/
theorem exec_out (c : Cmd) : ∀ m, (exec c m).out = (exec c m).evs.filterMap Ev.outVal := by
  induction c with
  | skip => intro m; rfl
  | seq c d ihc ihd => intro m; simp [exec, ihc, ihd]
  | store a v => intro m; simp [exec, Ex.eval_outVal, Ev.outVal, List.filterMap_append]
  | out v => intro m; simp [exec, Ex.eval_outVal, Ev.outVal]
  | ite b t e iht ihe =>
    intro m
    simp only [exec]
    split_ifs <;> simp [iht, ihe, Ex.eval_outVal, List.filterMap_cons]
  | loop n body ih =>
    intro m; simp [exec, loopRes_out _ ih, Ex.eval_outVal, List.filterMap_cons, List.filterMap_append]
  | frame b c ih =>
    intro m; simp [exec, ih, Ex.eval_outVal, List.filterMap_cons, List.filterMap_append]

theorem sum_filterMap_out_le {ch : Charge} (hch : ∀ v, szQ v + 1 ≤ ch (.out v)) (l : List Ev) :
    ((l.filterMap Ev.outVal).map fun v => szQ v + 1).sum ≤ (l.map ch).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    cases e with
    | out v =>
      simp only [List.filterMap_cons, Ev.outVal, List.map_cons, List.sum_cons]
      have := hch v
      omega
    | _ => simp only [List.filterMap_cons, Ev.outVal, List.map_cons, List.sum_cons]; omega

/-- **Writing is counted** ("time to write the circuit (including gate identifiers)"):
the output words, each charged its bit length plus one, cost at most the run under any charge
that prices output words so, in particular `bitWrite` and `logTime`. -/
theorem written_le_cost {ch : Charge} (hch : ∀ v, szQ v + 1 ≤ ch (.out v)) (c : Cmd) (m : Mem) :
    ((exec c m).out.map fun v => szQ v + 1).sum ≤ cost ch c m := by
  rw [exec_out]; exact sum_filterMap_out_le hch _

theorem bitWrite_out (v : ℚ) : szQ v + 1 ≤ bitWrite (.out v) := le_rfl

theorem logTime_out (v : ℚ) : szQ v + 1 ≤ logTime (.out v) := le_rfl

/-- The bits an event moves (address and value), for the events that are not arithmetic. -/
def Ev.moveBits : Ev → ℕ
  | .lit q => szQ q
  | .rd a v => a.size + szQ v
  | .wr a v => a.size + szQ v
  | .out v => szQ v
  | .enter v => szQ v
  | .frame k => k.size
  | _ => 0

theorem logTime_le (e : Ev) : logTime e ≤ bit591 e + e.moveBits + 1 := by
  cases e <;> simp [logTime, bit591, Ev.moveBits]

/-- **Comparison with logarithmic-cost RAM time**: if every event moves at most `B` bits, the
`logTime` cost exceeds the `bit591` cost by at most `B + 1` per event. -/
theorem sum_logTime_le (l : List Ev) (B : ℕ) (hB : ∀ e ∈ l, e.moveBits ≤ B) :
    (l.map logTime).sum ≤ (l.map bit591).sum + (B + 1) * l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have h1 := logTime_le e
    have h2 := hB e List.mem_cons_self
    have h3 := ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
    omega

theorem cost_logTime_le (c : Cmd) (m : Mem) (B : ℕ)
    (hB : ∀ e ∈ (exec c m).evs, e.moveBits ≤ B) :
    cost logTime c m ≤ cost bit591 c m + (B + 1) * (exec c m).evs.length :=
  sum_logTime_le _ B hB

/-- The largest operand of an arithmetic event, in bits. -/
def Ev.argBits : Ev → ℕ
  | .bin _ x y => max (szQ x) (szQ y)
  | .un _ x => szQ x
  | _ => 0

theorem bit591_le_arithOps (e : Ev) (B : ℕ) (h : e.argBits ≤ B) :
    bit591 e ≤ (2 * B + 1) ^ 3 * arithOps e := by
  cases e with
  | bin o x y =>
    simp only [Ev.argBits, max_le_iff] at h
    simp only [bit591, arithOps, mul_one]
    calc (szQ x + szQ y + 1) ^ 2 ≤ (2 * B + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (2 * B + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  | un o x =>
    simp only [Ev.argBits] at h
    cases o
    · simp only [bit591, arithOps, mul_one]
      calc (szQ x + 1) ^ 2 ≤ (2 * B + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (2 * B + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    · simp only [bit591, arithOps, mul_one]
      exact Nat.pow_le_pow_left (by omega) 3
  | _ => simp [bit591]

/-- **Arithmetic operations at bounded precision** (`O(N³)` arithmetic
operations at precision polynomial in `n + p` give `N³ poly(n + p)` bit operations): if every
operand has at most `B` bits, the `bit591` cost is at most `(2B + 1)³` per arithmetic
operation. -/
theorem cost_bit591_le (c : Cmd) (m : Mem) (B : ℕ)
    (hB : ∀ e ∈ (exec c m).evs, e.argBits ≤ B) :
    cost bit591 c m ≤ (2 * B + 1) ^ 3 * cost arithOps c m := by
  unfold cost
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum fun e he => bit591_le_arithOps e B (hB e he)

/-- **A frame protects the cells below its base.** -/
theorem exec_frame_mem_lt (b : Ex) (c : Cmd) (m : Mem) {i : ℕ} (hi : i < addr (b.eval m).1) :
    (exec (.frame b c) m).mem i = m i := by
  simp [exec, hi]

/-- Above its base a frame holds the window of its body. -/
theorem exec_frame_mem_ge (b : Ex) (c : Cmd) (m : Mem) {i : ℕ} (hi : addr (b.eval m).1 ≤ i) :
    (exec (.frame b c) m).mem i =
      (exec c (fun j => m (j + addr (b.eval m).1))).mem (i - addr (b.eval m).1) := by
  simp [exec, not_lt.2 hi]

/-- The charge `ch` read from inside a frame of base `k`: an event of the body is charged as the
absolute event `e.shift k`. -/
def Charge.shift (ch : Charge) (k : ℕ) : Charge := fun e => ch (e.shift k)

/-- The charge of the conversion of an operand naming a cell, loop count or frame base. -/
def cvtCost (ch : Charge) (v : ℚ) : ℕ := ((cvt v).map ch).sum

@[simp] theorem cvtCost_natCast (ch : Charge) (k : ℕ) : cvtCost ch (k : ℚ) = 0 := by
  simp [cvtCost]

/-- **A frame at absolute addresses**: the base expression, its conversion, the entry, and the
body charged at absolute addresses (`Charge.shift`). -/
theorem cost_frame (ch : Charge) (b : Ex) (c : Cmd) (m : Mem) :
    cost ch (.frame b c) m = Ex.cost ch b m + cvtCost ch (b.eval m).1 +
      ch (.frame (addr (b.eval m).1)) +
      cost (ch.shift (addr (b.eval m).1)) c (fun j => m (j + addr (b.eval m).1)) := by
  simp only [cost, exec, Ex.cost, cvtCost, List.map_append, List.map_cons, List.map_map,
    List.sum_append, List.sum_cons, add_assoc]
  rfl

/-- The charges that do not see addresses are unchanged by the shift. -/
theorem bit591_shift (k : ℕ) (e : Ev) : bit591 (e.shift k) = bit591 e := by
  cases e <;> rfl

theorem bitWrite_shift (k : ℕ) (e : Ev) : bitWrite (e.shift k) = bitWrite e := by
  cases e <;> rfl

theorem arithOps_shift (k : ℕ) (e : Ev) : arithOps (e.shift k) = arithOps e := by
  cases e <;> rfl

theorem addSubOps_shift (k : ℕ) (e : Ev) : addSubOps (e.shift k) = addSubOps e := by
  cases e <;> rfl

theorem size_add_le (a k : ℕ) : (a + k).size ≤ a.size + k.size + 1 := by
  rw [Nat.size_le, pow_add, pow_add, pow_one]
  have ha := Nat.lt_size_self a
  have hk := Nat.lt_size_self k
  have h1 : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ k.size := Nat.one_le_two_pow
  nlinarith

/-- **An absolute address costs at most the bits of the base more.** -/
theorem logTime_shift_le (k : ℕ) (e : Ev) : logTime (e.shift k) ≤ logTime e + k.size + 1 := by
  cases e with
  | rd a v => simp only [Ev.shift, logTime]; have := size_add_le a k; omega
  | wr a v => simp only [Ev.shift, logTime]; have := size_add_le a k; omega
  | frame j => simp only [Ev.shift, logTime]; have := size_add_le j k; omega
  | _ => simp only [Ev.shift]; omega

/-- **The local charge of a subroutine bounds its charge at absolute addresses**: in a frame of
base `k`, every event costs at most `size k + 2` times its local `logTime`, so a gadget estimate
proved for the program run alone (`cost logTime c m`) transfers to any call site. -/
theorem cost_shift_logTime_le (k : ℕ) (c : Cmd) (m : Mem) :
    cost (logTime.shift k) c m ≤ (k.size + 2) * cost logTime c m := by
  unfold cost
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum fun e _ => ?_
  have h1 := logTime_shift_le k e
  have h2 := one_le_logTime e
  simp only [Charge.shift]
  nlinarith

theorem cost_frame_le (b : Ex) (c : Cmd) (m : Mem) :
    cost logTime (.frame b c) m ≤ Ex.cost logTime b m + cvtCost logTime (b.eval m).1 +
      logTime (.frame (addr (b.eval m).1)) +
      ((addr (b.eval m).1).size + 2) * cost logTime c (fun j => m (j + addr (b.eval m).1)) := by
  rw [cost_frame]
  have := cost_shift_logTime_le (addr (b.eval m).1) c (fun j => m (j + addr (b.eval m).1))
  omega

theorem cost_loop (ch : Charge) (n : Ex) (body : Cmd) (m : Mem) :
    cost ch (.loop n body) m = Ex.cost ch n m + cvtCost ch (n.eval m).1 +
      ch (.enter (n.eval m).1) +
      ((loopRes (fun m' => exec body m') (addr (n.eval m).1) m).evs.map ch).sum := by
  simp [cost, exec, Ex.cost, cvtCost]; ring

theorem loopRes_cost_succ (ch : Charge) (f : Mem → Res) (k : ℕ) (m : Mem) :
    ((loopRes f (k + 1) m).evs.map ch).sum =
      ((loopRes f k m).evs.map ch).sum + ch .iter + ((f (loopRes f k m).mem).evs.map ch).sum := by
  simp [loopRes]; ring

theorem cost_store (ch : Charge) (a v : Ex) (m : Mem) :
    cost ch (.store a v) m = Ex.cost ch a m + Ex.cost ch v m + cvtCost ch (a.eval m).1 +
      ch (.wr (addr (a.eval m).1) (v.eval m).1) := by
  simp [cost, exec, Ex.cost, cvtCost]; ring

theorem cost_out (ch : Charge) (v : Ex) (m : Mem) :
    cost ch (.out v) m = Ex.cost ch v m + ch (.out (v.eval m).1) := by
  simp [cost, exec, Ex.cost]

/-! ## 4. Boolean circuits -/

/-- A gate of a Boolean circuit; operands are wire numbers. -/
inductive Gate where
  /-- the constant `b` -/
  | const (b : Bool)
  /-- the negation of wire `i` -/
  | not (i : ℕ)
  /-- the conjunction of wires `i` and `j` -/
  | and (i j : ℕ)
  /-- the exclusive or of wires `i` and `j` -/
  | xor (i j : ℕ)
  deriving DecidableEq, Repr

namespace Gate

/-- The value of a gate on the wires computed so far (a wire out of range reads `false`). -/
def eval (w : List Bool) : Gate → Bool
  | const b => b
  | not i => !w.getD i false
  | and i j => w.getD i false && w.getD j false
  | xor i j => Bool.xor (w.getD i false) (w.getD j false)

/-- Every operand of the gate is a wire below `n`. -/
def Reads (n : ℕ) : Gate → Prop
  | const _ => True
  | not i => i < n
  | and i j => i < n ∧ j < n
  | xor i j => i < n ∧ j < n

/-- The three words of a gate on the output tape: its kind (`0` constant, `1` NOT, `2` AND,
`3` XOR) and its operands (the constant's value, `0` where absent). The operand words are the wire
identifiers, so writing them charges their bit lengths. -/
def enc : Gate → List ℚ
  | const b => [0, if b then 1 else 0, 0]
  | not i => [1, i, 0]
  | and i j => [2, i, j]
  | xor i j => [3, i, j]

/-- The gate of three words. -/
def dec (t a b : ℚ) : Gate :=
  if t = 0 then const (a ≠ 0)
  else if t = 1 then not (addr a)
  else if t = 2 then and (addr a) (addr b)
  else xor (addr a) (addr b)

/-- The gate with a constant's value forgotten. -/
def erase : Gate → Gate
  | const _ => const false
  | g => g

end Gate

/-- Run a gate list on the wires `w`: each gate appends one wire. -/
def runGates (G : List Gate) (w : List Bool) : List Bool :=
  G.foldl (fun w g => w ++ [g.eval w]) w

theorem runGates_cons (g : Gate) (G : List Gate) (w : List Bool) :
    runGates (g :: G) w = runGates G (w ++ [g.eval w]) := rfl

theorem runGates_append (G H : List Gate) (w : List Bool) :
    runGates (G ++ H) w = runGates H (runGates G w) := by
  simp [runGates, List.foldl_append]

theorem runGates_prefix (G : List Gate) (w : List Bool) : ∃ t, runGates G w = w ++ t := by
  induction G generalizing w with
  | nil => exact ⟨[], by simp [runGates]⟩
  | cons g G ih =>
    obtain ⟨t, ht⟩ := ih (w ++ [g.eval w])
    exact ⟨g.eval w :: t, by rw [runGates_cons, ht]; simp⟩

theorem length_runGates (G : List Gate) (w : List Bool) :
    (runGates G w).length = w.length + G.length := by
  induction G generalizing w with
  | nil => simp [runGates]
  | cons g G ih => rw [runGates_cons, ih]; simp; omega

/-- The wires already present keep their values. -/
theorem runGates_getD_of_lt (G : List Gate) (w : List Bool) {i : ℕ} (hi : i < w.length) :
    (runGates G w).getD i false = w.getD i false := by
  obtain ⟨t, ht⟩ := runGates_prefix G w
  rw [ht, List.getD_append _ _ _ _ hi]

/-- Well formed after `W` wires: gate `j` reads wires below `W + j` only. -/
def GatesWF (W : ℕ) (G : List Gate) : Prop :=
  ∀ j (h : j < G.length), (G[j]).Reads (W + j)

/-- The words of a gate list. -/
def encodeGates (G : List Gate) : List ℚ := G.flatMap Gate.enc

/-- Read a gate list, three words at a time. -/
def decodeGates : List ℚ → List Gate
  | t :: a :: b :: rest => Gate.dec t a b :: decodeGates rest
  | _ => []

theorem decodeGates_encodeGates : ∀ G : List Gate, decodeGates (encodeGates G) = G
  | [] => rfl
  | g :: G => by
    have ih := decodeGates_encodeGates G
    have e : encodeGates (g :: G) = g.enc ++ encodeGates G := by simp [encodeGates]
    rw [e]
    cases g with
    | const b => cases b <;> simp [Gate.enc, decodeGates, Gate.dec, ih]
    | not i => simp [Gate.enc, decodeGates, Gate.dec, ih]
    | and i j => norm_num [Gate.enc, decodeGates, Gate.dec, ih]
    | xor i j => norm_num [Gate.enc, decodeGates, Gate.dec, ih]

theorem length_encodeGates (G : List Gate) : (encodeGates G).length = 3 * G.length := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    have e : encodeGates (g :: G) = g.enc ++ encodeGates G := by simp [encodeGates]
    rw [e, List.length_append, ih]
    cases g <;> simp [Gate.enc] <;> ring

/-- A Boolean circuit on `k` inputs: a straight-line program over constants, NOT, AND and XOR.
Wire `i < k` is input `i`, wire `k + j` is the output of gate `j`, and `out` is the output
wire. -/
structure BCirc (k : ℕ) where
  /-- the gates, in order -/
  gates : List Gate
  /-- the output wire -/
  out : ℕ
  deriving DecidableEq

namespace BCirc

variable {k : ℕ}

/-- The Boolean function of the circuit: one pass over the gates. -/
def eval (C : BCirc k) (x : Fin k → Bool) : Bool :=
  (runGates C.gates (List.ofFn x)).getD C.out false

/-- The circuit as a function of bits in `ZMod 2`. -/
def evalZ (C : BCirc k) (a : Fin k → ZMod 2) : ZMod 2 :=
  if C.eval (fun i => decide (a i = 1)) then 1 else 0

/-- **Boolean circuit size**: the number of gates, constants and negations
included. In the indexed bit-cost model (`Combined/BitEvaluation.lean`), `BitEval.evalBits`
evaluates a nonempty serialised `SLC` gate list (`0 < G`) produced by `ProductSerial.emit`
(with wire-identifier width `v` satisfying `2 < 2^v`, `A + G < 2^v`, and `g.Reads (2^v)` for every gate `g`,
`Combined/BitEvaluation.lean:303-307`, returning `SLC.run` at wire `A + G - 1`; note that `Machine.BCirc`
uses a distinct gate encoding — `Gate.enc (.const true)` emits `[0, 1, 0]` at `:663` whereas `BitEval.opB`
reads tag `0` as constant `0` — so applying `evalBits_spec` to a `Machine.BCirc` requires translating to
`SLC` gates first, with output wire at `A + G - 1`) on `A` input bits and `G` gates at cost at most `A(2v+2) + G(6v+8)` (`O((A + G) · v)` bit
operations; `A` is absorbed into `G` whenever `A ≤ O(G)`), rather than unit cost per gate. -/
def size (C : BCirc k) : ℕ := C.gates.length

/-- Well formed: every gate reads earlier wires, and the output is a wire. -/
def WF (C : BCirc k) : Prop := GatesWF k C.gates ∧ C.out < k + C.gates.length

/-- **The written circuit**: its gates, three words each, then its output wire. -/
def encode (C : BCirc k) : List ℚ := encodeGates C.gates ++ [(C.out : ℚ)]

theorem length_encode (C : BCirc k) : C.encode.length = 3 * C.size + 1 := by
  simp [encode, length_encodeGates, size]

/-- A written circuit determines the circuit. -/
theorem encode_injective : Function.Injective (encode (k := k)) := by
  intro C D h
  have h1 : encodeGates C.gates = encodeGates D.gates := by
    have := congrArg List.dropLast h
    simpa [encode] using this
  have h2 : (C.out : ℚ) = D.out := by
    have := congrArg List.getLast? h
    simpa [encode] using this
  have hg : C.gates = D.gates := by
    rw [← decodeGates_encodeGates C.gates, h1, decodeGates_encodeGates]
  cases C; cases D
  simp only at hg h2
  simp only [mk.injEq]
  exact ⟨hg, by exact_mod_cast h2⟩

/-- The circuit read back from a written output: every word but the last is a gate word, and the
last is the output wire. -/
def ofOut (k : ℕ) (l : List ℚ) : BCirc k := ⟨decodeGates l.dropLast, addr (l.getLastD 0)⟩

theorem ofOut_encode (C : BCirc k) : ofOut k C.encode = C := by
  cases C
  simp [ofOut, encode, decodeGates_encodeGates]

/-- The layout of a circuit: its gates with constant values forgotten, and its output wire. Two
circuits with the same layout differ only in their constants ("put the certified matrix
entries into the circuit as constants"). -/
def skel (C : BCirc k) : List Gate × ℕ := (C.gates.map Gate.erase, C.out)

theorem length_le_sum_szQ (l : List ℚ) : l.length ≤ (l.map fun v => szQ v + 1).sum := by
  induction l with
  | nil => simp
  | cons v l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- **Size is at most the time to write the circuit**: a run that writes `C` costs at least its
size, under `logTime` (and under `bitWrite`). -/
theorem size_le_cost {C : BCirc k} {c : Cmd} {m : Mem} (h : (exec c m).out = C.encode) :
    C.size ≤ cost logTime c m := by
  have h1 := written_le_cost logTime_out c m
  rw [h] at h1
  have h2 := length_le_sum_szQ C.encode
  rw [length_encode] at h2
  omega

end BCirc


/-! ## 5. The arithmetic gadgets -/

theorem szQ_natCast (k : ℕ) : szQ (k : ℚ) = k.size + 1 := by simp [Exec.szQ]

/-- The number held by the `w` wires of `v` from `b`, least significant first. -/
def word (v : List Bool) (b w : ℕ) : ℕ :=
  ∑ i ∈ Finset.range w, (v.getD (b + i) false).toNat * 2 ^ i

/-- An operation on two `w`-bit words `x, y` (unsigned, least significant bit first): it returns
the `outW w`-bit word `f w x y` whenever `pre x y`. -/
structure WordOp where
  /-- the output width at operand width `w` -/
  outW : ℕ → ℕ
  /-- the result at operand width `w` -/
  f : ℕ → ℕ → ℕ → ℕ
  /-- the operands on which the result is specified -/
  pre : ℕ → ℕ → Prop

/-- Addition: the `w + 1`-bit sum. -/
def addOp : WordOp := ⟨fun w => w + 1, fun _ x y => x + y, fun _ _ => True⟩

/-- Subtraction with borrow: the `w + 1`-bit word `x + 2^w - y`, whose low `w` bits are
`x - y mod 2^w` and whose top bit is `1` iff `y ≤ x`. -/
def subOp : WordOp := ⟨fun w => w + 1, fun w x y => x + 2 ^ w - y, fun _ _ => True⟩

/-- Multiplication: the `2w`-bit product. -/
def mulOp : WordOp := ⟨fun w => 2 * w, fun _ x y => x * y, fun _ _ => True⟩

/-- Division with remainder, for a nonzero divisor: the quotient in the low `w` bits and the
remainder in the high `w` bits (on a zero divisor the output is unspecified). -/
def divModOp : WordOp := ⟨fun w => 2 * w, fun w x y => x / y + 2 ^ w * (x % y), fun _ y => 0 < y⟩

/-- Comparison: one bit, `1` iff `x < y`. -/
def ltOp : WordOp := ⟨fun _ => 1, fun _ x y => if x < y then 1 else 0, fun _ _ => True⟩

/-- The integer square root of `x` (the second operand is ignored): `w` bits. -/
def sqrtOp : WordOp := ⟨fun w => w, fun _ x _ => Nat.sqrt x, fun _ _ => True⟩

/-- **The calling convention of a gadget generator** `g` for the operation `op` at operand width
`w`, with scratch bound `S` and constants `c, e`.

*Call.* Cell `0` holds `w`, cell `1` the first wire `x₀` of the operand `x`, cell `2` the first
wire `y₀` of `y`, cell `3` the number `W` of wires present; the operands are the wires
`x₀, …, x₀ + w - 1` and `y₀, …, y₀ + w - 1`, below `W`. Every other cell is arbitrary (a caller
places the call with `Cmd.frame`).

*Return.* The run writes exactly the gates `G` (`encodeGates G`), well formed after `W` wires; cell
`3` holds `W + |G|`; every cell from `S` on is unchanged; the result is the last `op.outW w` wires
written: on every assignment `v` of the `W` present wires whose operands satisfy `op.pre`, they
hold `op.f w x y`.

*Bounds.* `op.outW w ≤ |G| ≤ c (w + 1)^e`, and the run costs at most `c (w + size W + 1)^e` under
`logTime` (where reads and writes cost `a.size + szQ v + 1` and outputs, literals, and loop entries
cost `szQ v + 1`, while arithmetic events use `bit591`: quadratic `(szQ x + szQ y + 1)²` for binary
operations and `(szQ x + 1)²` for `.floor`, and cubic `(szQ x + 1)³` for `.isqrt`; thus writing the
gates with wire identifiers of `size W` bits is charged). -/
def GadgetSpecW (op : WordOp) (g : Cmd) (S c e w : ℕ) : Prop :=
  ∀ (m : Mem) (x₀ y₀ W : ℕ), m 0 = (w : ℚ) → m 1 = (x₀ : ℚ) → m 2 = (y₀ : ℚ) → m 3 = (W : ℚ) →
    x₀ + w ≤ W → y₀ + w ≤ W →
    ∃ G : List Gate,
      (exec g m).out = encodeGates G ∧
      GatesWF W G ∧
      op.outW w ≤ G.length ∧
      G.length ≤ c * (w + 1) ^ e ∧
      (exec g m).mem 3 = ((W + G.length : ℕ) : ℚ) ∧
      (∀ i, S ≤ i → (exec g m).mem i = m i) ∧
      cost logTime g m ≤ c * (w + W.size + 1) ^ e ∧
      ∀ v : List Bool, v.length = W → op.pre (word v x₀ w) (word v y₀ w) →
        word (runGates G v) (W + G.length - op.outW w) (op.outW w) =
          op.f w (word v x₀ w) (word v y₀ w)

/-- A generator for `op` at every width. -/
def HasGadget (op : WordOp) : Prop := ∃ (g : Cmd) (S c e : ℕ), ∀ w, GadgetSpecW op g S c e w

/-- **The standard Boolean arithmetic circuits** ("unroll the fixed
scans and arithmetic as Boolean gates"), as named hypotheses: generators for word subtraction,
multiplication, division with remainder and comparison. Addition is not included in `ArithGadgets`
(`ArithGadgets` assumes only these four arithmetic operations as hypotheses here; the standard circuits
are cited from I. Wegener, *The Complexity of Boolean Functions*, Wiley–Teubner 1987, Ch. 3, and
J. E. Savage, *Models of Computation*, Addison-Wesley 1998, Ch. 2, while the precise generator bounds
are named hypotheses in this file).

The generation schedules meant (each a loop over bit positions `i < w`, reading wires at offsets
from `x₀`, `y₀` and from the wires it has written, with a constant number of scratch cells for the
counters and the next wire number, `W₀` the value of cell `3` at the call):

* `subOp` (two's-complement ripple subtraction, `7w + 2` gates): a constant-`1` carry wire at `W₀`;
  for each `i`, six gates at `W₀ + 6i + 1, …`: `¬yᵢ`, `tᵢ = xᵢ ⊕ ¬yᵢ`, `sᵢ = tᵢ ⊕ cᵢ`,
  `gᵢ = xᵢ ∧ ¬yᵢ`, `hᵢ = tᵢ ∧ cᵢ`, `cᵢ₊₁ = gᵢ ⊕ hᵢ`; then `w` copies of the `sᵢ` and one of `c_w`.
  This is ripple addition with `y` complemented and carry-in `1`, so it computes
  `x + (2ʷ - 1 - y) + 1 = x + 2ʷ - y`, with top bit `c_w = 1` iff `y ≤ x` (no borrow).
* `ltOp` (`7w + 3` gates): the subtraction schedule followed by one `¬` of the top bit
  (`x < y` iff `x + 2ʷ - y < 2ʷ`).
* `mulOp` (school method, `O(w²)` gates): for each `j < w`, the `w` partial-product gates
  `xᵢ ∧ yⱼ` and one ripple addition of width `w + j + 1` into the running sum; then copies of the
  `2w` result bits.
* `divModOp` (restoring division, `O(w²)` gates): for each `j` from `w - 1` down to `0`, shift the
  partial remainder in by `xⱼ`, perform one ripple subtraction of `y` at width `w + 1` (`subOp`),
  take the quotient bit as the no-borrow bit (the top bit `c_{w+1}` of `subOp`, which is `1` when
  the trial difference is nonnegative and `0` on borrow), and use a multiplexer (`O(w)` gates) to
  keep the trial difference when `c_{w+1} = 1` and restore the previous trial remainder on borrow;
  then copy the `w` quotient bits and the `w` remainder bits.

Why the convention holds: every gate's three words are emitted at cost `O((size W + size w + 1)²)`
and the schedules use `O(w)` or `O(w²)` gates, so the product bound against `w + W.size + 1` in
`GadgetSpecW` holds with exponent `4`; ending with copies makes the result the last `op.outW w`
wires. The cited sources give the Boolean circuits and their sizes; the corresponding machine-time
bounds are taken as hypotheses in `ArithGadgets`. -/
def ArithGadgets : Prop :=
  HasGadget subOp ∧ HasGadget mulOp ∧ HasGadget divModOp ∧ HasGadget ltOp

/-! ## 6. The algebraic count (Theorem F.1) -/

/-- One instruction of a straight-line program over `ℂ`: an operand is an input `Sum.inl i` or
the result `Sum.inr n` of instruction `n`. -/
inductive LinOp (ι : Type*) where
  /-- Addition. -/
  | add (u v : ι ⊕ ℕ)
  /-- Subtraction. -/
  | sub (u v : ι ⊕ ℕ)
  /-- Negation (a sign change; not counted). -/
  | neg (u : ι ⊕ ℕ)

/-- **Unit-cost complex addition/subtraction model (Appendix F / `PaperRoute/Section6.lean`)**:
a straight-line program of additions, subtractions and negations over exact complex numbers, with
inputs `ι` and outputs `ο`. It formalises the manuscript's count "`O(k(k+s) log(k+1))` additions
and subtractions, apart from common normalisation and numerical precision". By that exclusion it is
a unit-cost count on exact complex values, stated separately from the bit-cost machine `Cmd`
(note that `LinProg.addCount` counts only `.add` and `.sub` and ignores `.neg`, while `addSubOps`
counts scalar binary additions and subtractions on `Cmd` separately from this model). -/
structure LinProg (ι ο : Type*) where
  /-- The instructions, in order. -/
  ops : List (LinOp ι)
  /-- The operand returned for each output. -/
  out : ο → ι ⊕ ℕ

namespace LinOp

variable {ι : Type*}

/-- The operands of an instruction. -/
def operands : LinOp ι → List (ι ⊕ ℕ)
  | .add u v => [u, v]
  | .sub u v => [u, v]
  | .neg u => [u]

/-- Whether an instruction is an addition or a subtraction. -/
def isAddSub : LinOp ι → Bool
  | .neg _ => false
  | _ => true

end LinOp

namespace LinProg

variable {ι ο : Type*}

/-- An operand refers to an input or to a result of an earlier instruction (index `< n`). -/
def OperandLt (n : ℕ) : ι ⊕ ℕ → Prop
  | Sum.inl _ => True
  | Sum.inr r => r < n

/-- Well formed: instruction `n` reads only inputs and results of instructions before it, and
every output is an input or a result. -/
def WF (p : LinProg ι ο) : Prop :=
  (∀ (n : ℕ) (hn : n < p.ops.length), ∀ u ∈ LinOp.operands p.ops[n], OperandLt n u) ∧
    ∀ o, OperandLt p.ops.length (p.out o)

/-- The value of an operand, given the inputs and the results so far. In a well-formed program
every operand read is in range (`read_eq_getElem`, `results_getElem`), so the default `0` is never
read. -/
def read (x : ι → ℂ) (res : List ℂ) : ι ⊕ ℕ → ℂ
  | Sum.inl i => x i
  | Sum.inr r => res.getD r 0

end LinProg

/-- The result of one instruction. -/
def LinOp.run {ι : Type*} (x : ι → ℂ) (res : List ℂ) : LinOp ι → ℂ
  | .add u v => LinProg.read x res u + LinProg.read x res v
  | .sub u v => LinProg.read x res u - LinProg.read x res v
  | .neg u => -LinProg.read x res u

namespace LinProg

variable {ι ο : Type*}

/-- The results of all instructions, in order. -/
def results (p : LinProg ι ο) (x : ι → ℂ) : List ℂ :=
  p.ops.foldl (fun res op => res ++ [LinOp.run x res op]) []

/-- The outputs of the program on the inputs `x`. -/
def eval (p : LinProg ι ο) (x : ι → ℂ) : ο → ℂ := fun o => read x (p.results x) (p.out o)

/-- The number of additions and subtractions (negations are sign changes and are not counted). -/
def addCount (p : LinProg ι ο) : ℕ := (p.ops.filter LinOp.isAddSub).length

theorem read_eq_getElem (x : ι → ℂ) {res : List ℂ} {r : ℕ} (h : r < res.length) :
    read x res (Sum.inr r) = res[r] := by
  simp [read, List.getElem?_eq_getElem h]

theorem foldl_snoc_length {α β : Type*} (g : List β → α → β) :
    ∀ (l : List α) (acc : List β),
      (l.foldl (fun res a => res ++ [g res a]) acc).length = acc.length + l.length
  | [], acc => by simp
  | a :: l, acc => by simp [foldl_snoc_length g l]; omega

theorem foldl_snoc_prefix {α β : Type*} (g : List β → α → β) :
    ∀ (l : List α) (acc : List β), ∃ t, l.foldl (fun res a => res ++ [g res a]) acc = acc ++ t
  | [], acc => ⟨[], by simp⟩
  | a :: l, acc => by
    obtain ⟨t, ht⟩ := foldl_snoc_prefix g l (acc ++ [g acc a])
    exact ⟨g acc a :: t, by simp [ht]⟩

theorem foldl_snoc_getElem? {α β : Type*} (g : List β → α → β) :
    ∀ (l : List α) (acc : List β) (n : ℕ) (hn : n < l.length),
      (l.foldl (fun res a => res ++ [g res a]) acc)[acc.length + n]? =
        some (g ((l.foldl (fun res a => res ++ [g res a]) acc).take (acc.length + n)) l[n])
  | [], _, n, hn => absurd hn (Nat.not_lt_zero n)
  | a :: l, acc, 0, _ => by
    obtain ⟨t, ht⟩ := foldl_snoc_prefix g l (acc ++ [g acc a])
    simp only [List.foldl_cons, ht, add_zero, List.getElem_cons_zero]
    simp
  | a :: l, acc, n + 1, hn => by
    have h := foldl_snoc_getElem? g l (acc ++ [g acc a]) n (by simpa using hn)
    simp only [List.length_append, List.length_singleton] at h
    simp only [List.foldl_cons, List.getElem_cons_succ]
    rw [show acc.length + (n + 1) = acc.length + 1 + n by omega]
    exact h

theorem length_results (p : LinProg ι ο) (x : ι → ℂ) : (p.results x).length = p.ops.length := by
  simp [results, foldl_snoc_length]

/-- **Evaluation of a program**: result `n` is instruction `n` run on the results before it. -/
theorem results_getElem (p : LinProg ι ο) (x : ι → ℂ) (n : ℕ) (hn : n < (p.results x).length) :
    (p.results x)[n] = LinOp.run x ((p.results x).take n)
      (p.ops[n]'(by rwa [← length_results p x])) := by
  have h := foldl_snoc_getElem? (fun res op => LinOp.run x res op) p.ops [] n
    (by rwa [← length_results p x])
  simp only [List.length_nil, zero_add] at h
  exact (List.getElem?_eq_some_iff.1 h).2

/-- Every output of a well-formed program reads an input or an existing result. -/
theorem eval_inr (p : LinProg ι ο) (hp : p.WF) (x : ι → ℂ) (o : ο) {r : ℕ}
    (ho : p.out o = Sum.inr r) :
    ∃ h : r < (p.results x).length, p.eval x o = (p.results x)[r] := by
  have hr : r < (p.results x).length := by
    have := hp.2 o; rw [ho] at this; rw [length_results]; exact this
  exact ⟨hr, by rw [eval, ho, read_eq_getElem x hr]⟩

end LinProg

/-! ## 7. The shallow layer `Exec.Cnt` -/

theorem szQ_mul_le (x y : ℚ) : szQ (x * y) ≤ szQ x + szQ y := by
  have e : x * y = Rat.divInt (x.num * y.num) (x.den * y.den) := by
    rw [Rat.divInt_eq_div]
    push_cast
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    have : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
    have : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
    field_simp
  rw [e]
  refine (Exec.szQ_divInt_le _ _ (by positivity)).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have := Exec.size_mul_le x.num.natAbs y.num.natAbs
  have := Exec.size_mul_le x.den y.den
  unfold Exec.szQ
  omega

/-- **A machine program realizes a counted function.** From every memory `m` and argument `a`
with `P m a`, the final memory satisfies `Q` at the counted value `(f a).val`, and the run costs
at most `K` times the counted charge `(f a).cost`, plus `A`, under `ch`. With `ch = bit591` this
is the statement that the shallow charge of `Exec.Cnt` bounds a real execution. The additive
slack `A` pays for work that the counted charge leaves out on every argument (the
parameters that depend only on `(n, p)`, the conversion of the dyadic input, the scaling of the
frame), which no factor `K` can absorb when the counted charge of some argument is small. -/
def Realizes {α β : Type*} (ch : Charge) (c : Cmd) (P : Mem → α → Prop) (Q : Mem → β → Prop)
    (f : α → Exec.Cnt β) (K A : ℕ) : Prop :=
  ∀ m a, P m a → Q (exec c m).mem (f a).val ∧ cost ch c m ≤ K * (f a).cost + A

/-- The composite of two counted functions: values compose and charges add. -/
def cntComp {α β γ : Type*} (f : α → Exec.Cnt β) (g : β → Exec.Cnt γ) (a : α) : Exec.Cnt γ :=
  ⟨(g (f a).val).val, (f a).cost + (g (f a).val).cost⟩

/-- **Sequencing realizes composition**: the factors agree and the slacks add. -/
theorem Realizes.seq {α β γ : Type*} {ch : Charge} {c₁ c₂ : Cmd} {P : Mem → α → Prop}
    {Q : Mem → β → Prop} {R : Mem → γ → Prop} {f : α → Exec.Cnt β} {g : β → Exec.Cnt γ}
    {K A₁ A₂ : ℕ} (h₁ : Realizes ch c₁ P Q f K A₁) (h₂ : Realizes ch c₂ Q R g K A₂) :
    Realizes ch (.seq c₁ c₂) P R (cntComp f g) K (A₁ + A₂) := by
  intro m a hm
  obtain ⟨q₁, k₁⟩ := h₁ m a hm
  obtain ⟨q₂, k₂⟩ := h₂ _ _ q₁
  refine ⟨q₂, ?_⟩
  rw [cost_seq]
  simp only [cntComp, Nat.mul_add]
  omega

/-- A realization at a larger charge is one at a smaller charge. -/
theorem Realizes.of_le {α β : Type*} {ch ch' : Charge} (hch : ∀ e, ch e ≤ ch' e) {c : Cmd}
    {P : Mem → α → Prop} {Q : Mem → β → Prop} {f : α → Exec.Cnt β} {K A : ℕ}
    (h : Realizes ch' c P Q f K A) : Realizes ch c P Q f K A := fun m a hm =>
  ⟨(h m a hm).1, (cost_mono hch c m).trans (h m a hm).2⟩

/-- **Transfer of `Prm.oracleBitC_cost_le`**: a machine program that realizes the counted oracle
bit computes the oracle bit, at `bit591` cost at most `K c N⁴ (n+p+1)⁹ + A`. -/
theorem oracleBitC_realized {n p : ℕ} (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ Prm.inExp n p)
    {ev : Cmd} {P : Mem → (Fin (Prm.width n p) → ZMod 2) → Prop} {Q : Mem → ZMod 2 → Prop}
    {K A : ℕ} (h : Realizes bit591 ev P Q (Prm.oracleBitC n p Uin) K A)
    {m : Mem} {a : Fin (Prm.width n p) → ZMod 2} (hm : P m a) :
    Q (exec ev m).mem (Prm.oracleBit n p Uin a) ∧
      cost bit591 ev m ≤ K * (Prm.cBit * (2 ^ n) ^ 4 * (n + p + 1) ^ 9) + A := by
  obtain ⟨h1, h2⟩ := h m a hm
  -- The exponent-eight estimate implies the exponent-nine bound.
  have h8 := Prm.oracleBitC_cost_le n p U Uin hU a
  have h89 : Prm.cBit * (2 ^ n) ^ 4 * (n + p + 1) ^ 8 ≤ Prm.cBit * (2 ^ n) ^ 4 * (n + p + 1) ^ 9 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨by rwa [Prm.oracleBitC_val] at h1,
    h2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left K (h8.trans h89)) A)⟩

/-- Read cell `k`. -/
def rdc (k : ℕ) : Ex := .rd (.lit k)

@[simp] theorem eval_rdc (m : Mem) (k : ℕ) : (rdc k).eval m = (m k, [.lit k, .rd k (m k)]) := by
  simp [rdc, Ex.eval]

theorem cost_bin_rdc (o : BinOp) (m : Mem) (a b : ℕ) :
    Ex.cost bit591 (.bin o (rdc a) (rdc b)) m = (szQ (m a) + szQ (m b) + 1) ^ 2 := by
  simp [Ex.cost, Ex.eval, bit591]

/-- **A rational operation** (`Exec.cQ`): the machine's `bit591` charge is at most the counted
one. -/
theorem ratOp_cost_le (o : BinOp) (m : Mem) (a b : ℕ) :
    Ex.cost bit591 (.bin o (rdc a) (rdc b)) m ≤ Exec.cQ (m a) (m b) := by
  rw [cost_bin_rdc]
  unfold Exec.cQ
  omega

/-- **An operation on naturals** (`Exec.cN`): at most three times the counted charge. -/
theorem natOp_cost_le (o : BinOp) (m : Mem) (a b x y : ℕ) (hx : m a = x) (hy : m b = y) :
    Ex.cost bit591 (.bin o (rdc a) (rdc b)) m ≤ 3 * Exec.cN x y := by
  rw [cost_bin_rdc, hx, hy, szQ_natCast, szQ_natCast]
  unfold Exec.cN
  have h : x.size + 1 + (y.size + 1) + 1 ≤ 3 * (x.size + y.size + 1) := by omega
  calc (x.size + 1 + (y.size + 1) + 1) ^ 2 ≤ (3 * (x.size + y.size + 1)) ^ 2 :=
        Nat.pow_le_pow_left h 2
    _ = 9 * (x.size + y.size + 1) ^ 2 := by ring
    _ ≤ 3 * (4 * (x.size + y.size + 1) ^ 2) := by omega

/-- **A comparison of row indices** (`Exec.cIdx`, linear in the bit length): a factor
`O(log d)` over the counted charge, since the machine charges comparisons quadratically. -/
theorem idxLt_cost_le (m : Mem) (a b d i j : ℕ) (hi : i < d) (hj : j < d) (ha : m a = i)
    (hb : m b = j) :
    Ex.cost bit591 (.bin .lt (rdc a) (rdc b)) m ≤ 5 * (d.size + 1) * Exec.cIdx d := by
  rw [cost_bin_rdc, ha, hb, szQ_natCast, szQ_natCast]
  have h1 : i.size ≤ d.size := Nat.size_le_size hi.le
  have h2 : j.size ≤ d.size := Nat.size_le_size hj.le
  unfold Exec.cIdx
  nlinarith

/-- The Gaussian rational held in cells `r, r + 1`. -/
def qcAt (m : Mem) (r : ℕ) : Exec.QC := ⟨m r, m (r + 1)⟩

/-- The real part of a Gaussian rational sum, from cells `ra, ra + 1` and `rb, rb + 1`. -/
def qcAddRe (ra rb : ℕ) : Ex := .bin .add (rdc ra) (rdc rb)

/-- The imaginary part of a Gaussian rational sum. -/
def qcAddIm (ra rb : ℕ) : Ex := .bin .add (rdc (ra + 1)) (rdc (rb + 1))

/-- The real part of a Gaussian rational product. -/
def qcMulRe (ra rb : ℕ) : Ex :=
  .bin .sub (.bin .mul (rdc ra) (rdc rb)) (.bin .mul (rdc (ra + 1)) (rdc (rb + 1)))

/-- The imaginary part of a Gaussian rational product. -/
def qcMulIm (ra rb : ℕ) : Ex :=
  .bin .add (.bin .mul (rdc ra) (rdc (rb + 1))) (.bin .mul (rdc (ra + 1)) (rdc rb))

theorem qcAdd_val (m : Mem) (ra rb : ℕ) :
    ((qcAddRe ra rb).eval m).1 = (qcAt m ra + qcAt m rb).re ∧
      ((qcAddIm ra rb).eval m).1 = (qcAt m ra + qcAt m rb).im := by
  simp [qcAddRe, qcAddIm, Ex.eval, BinOp.ap, qcAt]

theorem qcMul_val (m : Mem) (ra rb : ℕ) :
    ((qcMulRe ra rb).eval m).1 = (qcAt m ra * qcAt m rb).re ∧
      ((qcMulIm ra rb).eval m).1 = (qcAt m ra * qcAt m rb).im := by
  simp [qcMulRe, qcMulIm, Ex.eval, BinOp.ap, qcAt]

/-- **A Gaussian rational sum** (`Exec.cAdd`): the two parts cost at most the counted charge. -/
theorem qcAdd_cost_le (m : Mem) (ra rb : ℕ) :
    Ex.cost bit591 (qcAddRe ra rb) m + Ex.cost bit591 (qcAddIm ra rb) m ≤
      Exec.cAdd (qcAt m ra) (qcAt m rb) := by
  rw [qcAddRe, qcAddIm, cost_bin_rdc, cost_bin_rdc]
  unfold Exec.cAdd Exec.szC qcAt
  simp only
  have k1 : (szQ (m ra) + szQ (m rb) + 1) ^ 2 ≤
      (szQ (m ra) + szQ (m (ra + 1)) + (szQ (m rb) + szQ (m (rb + 1))) + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have k2 : (szQ (m (ra + 1)) + szQ (m (rb + 1)) + 1) ^ 2 ≤
      (szQ (m ra) + szQ (m (ra + 1)) + (szQ (m rb) + szQ (m (rb + 1))) + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

/-- **A Gaussian rational product** (`Exec.cMul`): the two parts cost at most the counted
charge. -/
theorem qcMul_cost_le (m : Mem) (ra rb : ℕ) :
    Ex.cost bit591 (qcMulRe ra rb) m + Ex.cost bit591 (qcMulIm ra rb) m ≤
      Exec.cMul (qcAt m ra) (qcAt m rb) := by
  unfold Exec.cMul Exec.szC qcAt
  simp only [qcMulRe, qcMulIm, Ex.cost, Ex.eval, eval_rdc, BinOp.ap, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, bit591]
  set A := szQ (m ra)
  set A' := szQ (m (ra + 1))
  set B := szQ (m rb)
  set B' := szQ (m (rb + 1))
  have p1 := szQ_mul_le (m ra) (m rb)
  have p2 := szQ_mul_le (m (ra + 1)) (m (rb + 1))
  have p3 := szQ_mul_le (m ra) (m (rb + 1))
  have p4 := szQ_mul_le (m (ra + 1)) (m rb)
  set X := A + A' + (B + B') + 1
  have t1 : (A + B + 1) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t2 : (A' + B' + 1) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t3 : (A + B' + 1) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t4 : (A' + B + 1) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have t5 : (szQ (m ra * m rb) + szQ (m (ra + 1) * m (rb + 1)) + 1) ^ 2 ≤ X ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have t6 : (szQ (m ra * m (rb + 1)) + szQ (m (ra + 1) * m rb) + 1) ^ 2 ≤ X ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

end Machine

end LinearQuerySynthesis
