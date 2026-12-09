import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements

set_option autoImplicit false

/-!
# The constant twin, the program

Registers from `b`: `b` the first wire `k`, `b + 1` the word length `W`, `b + 5` the row `m`, `b + 8` the
constant `c` (inputs, read only; `b` is set to `k + W` at the end). Scratch registers `b + 9 … b + 28`:

* `b+9` the sign flag `[c < 0]`, `b+10` `|c|`, `b+11` the ladder value `P = 2^(2^t)`, `b+12` `E = 2^t`,
  `b+13` the level `t`, `b+14` the active flag, `b+15` a test flag, `b+16` `W + 1`;
* split: `b+17` a chunk, `b+18`/`b+19` its high/low halves, `b+20` a write index, `b+21` the level `i`,
  `b+22` `P_i`, `b+23` the chunk index `u`, `b+24` the chunk count `N`;
* emission: `b+25` the bit index `j`, `b+26` the word position `m W + j`, `b+27` the wire `k + j`,
  `b+28` the bit.

Scratch arrays: `a` the ladder `P_0, P_1, …`, `a + 1` the chunks (finally the bits).

Phases: (0) sign and `|c|`; (1) the ladder `P_{t+1} = P_t²` while `|c| ≥ P_t` and `2^t < W` (a loop of
`W + 1` rounds, idle once stopped); (2) `x = c mod P_T` into chunk `0`; (3) the in-place split
`A[2u+1]:= A[u] div P_i`, `A[2u]:= A[u] mod P_i` for `u` descending, `i = T-1, …, 0`; (4) per bit
`j < W`: the bit `A[j]` if `j < 2^T`, else the sign; emit the gate, store the wire `k + j` at `m W + j`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace CstW12a

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ## Instruction shorthands -/

/-- `d := x`. -/
def mvR (d x : ℕ) : Prog := .ins (.mov (.reg d) (.reg x))
/-- `d := k`. -/
def mvI (d : ℕ) (k : ℤ) : Prog := .ins (.mov (.reg d) (.imm k))
/-- `d := x o y`. -/
def opR (o : Op) (d x y : ℕ) : Prog := .ins (.op o (.reg d) (.reg x) (.reg y))
/-- `d := x o k`. -/
def opI (o : Op) (d x : ℕ) (k : ℤ) : Prog := .ins (.op o (.reg d) (.reg x) (.imm k))
/-- `d := k o y`. -/
def opIR (o : Op) (d : ℕ) (k : ℤ) (y : ℕ) : Prog := .ins (.op o (.reg d) (.imm k) (.reg y))
/-- `d := A[r]`. -/
def rdA (d A r : ℕ) : Prog := .ins (.mov (.reg d) (.idx A r))
/-- `A[r] := x`. -/
def wrA (A r x : ℕ) : Prog := .ins (.mov (.idx A r) (.reg x))

/-! ## The phases -/

/-- (0) The sign `g = [c < 0]`, `|c| = c (1 - 2 g)`, the ladder start `P = 2`, `E = 1`, `t = 0`, active,
`W + 1`, `Lad[0] = 2`. -/
def setup (b a : ℕ) : Prog := Prog.seqs [
  opI .lt (b + 9) (b + 8) 0, opR .add (b + 15) (b + 9) (b + 9), opIR .sub (b + 15) 1 (b + 15),
  opR .mul (b + 10) (b + 8) (b + 15),
  mvI (b + 11) 2, mvI (b + 12) 1, mvI (b + 13) 0, mvI (b + 14) 1, opI .add (b + 16) (b + 1) 1,
  wrA a (b + 13) (b + 11)]

/-- One squaring of the ladder. -/
def ladSq (b a : ℕ) : Prog := Prog.seqs [
  opR .mul (b + 11) (b + 11) (b + 11), opR .add (b + 12) (b + 12) (b + 12), opI .add (b + 13) (b + 13) 1,
  wrA a (b + 13) (b + 11)]

/-- One active round: stop if `|c| < P` or `W ≤ E`, else square. -/
def ladAct (b a : ℕ) : Prog := Prog.seqs [
  opR .lt (b + 15) (b + 10) (b + 11),
  .ite (.reg (b + 15)) (mvI (b + 14) 0) (Prog.seqs [
    opR .le (b + 15) (b + 1) (b + 12),
    .ite (.reg (b + 15)) (mvI (b + 14) 0) (ladSq b a)])]

/-- One round of the ladder loop. -/
def ladBody (b a : ℕ) : Prog := .ite (.reg (b + 14)) (ladAct b a) .skip

/-- (1) The ladder: `W + 1` rounds. -/
def ladder (b a : ℕ) : Prog := .rep (.reg (b + 16)) (ladBody b a)

/-- (2) `x = c mod P_T` into chunk `0`; `i = T`, `N = 1`. -/
def modPh (b a : ℕ) : Prog := Prog.seqs [
  opR .mod (b + 17) (b + 8) (b + 11), mvI (b + 23) 0, wrA (a + 1) (b + 23) (b + 17), mvR (b + 21) (b + 13),
  mvI (b + 24) 1]

/-- One chunk split: `u := u - 1`, `A[2u] := A[u] mod P_i`, `A[2u+1] := A[u] div P_i`. -/
def inner (b a : ℕ) : Prog := Prog.seqs [
  opI .sub (b + 23) (b + 23) 1, rdA (b + 17) (a + 1) (b + 23), opR .div (b + 18) (b + 17) (b + 22),
  opR .mod (b + 19) (b + 17) (b + 22), opR .add (b + 20) (b + 23) (b + 23), wrA (a + 1) (b + 20) (b + 19),
  opI .add (b + 20) (b + 20) 1, wrA (a + 1) (b + 20) (b + 18)]

/-- One level of the split. -/
def outer (b a : ℕ) : Prog := Prog.seqs [
  opI .sub (b + 21) (b + 21) 1, rdA (b + 22) a (b + 21), mvR (b + 23) (b + 24), .rep (.reg (b + 24)) (inner b a),
  opR .add (b + 24) (b + 24) (b + 24)]

/-- (3) The split: `T` levels. -/
def split (b a : ℕ) : Prog := .rep (.reg (b + 13)) (outer b a)

/-- The tape of one constant gate with the bit in `b + 28`: the tag, two empty fields. -/
def emitG (b : ℕ) : Prog := Prog.seqs [
  .ins (.emit (.imm 3) (.reg (b + 28))), .ins (.emit (.reg 0) (.imm 0)), .ins (.emit (.reg 0) (.imm 0))]

/-- One bit: select it, emit the gate (emit mode), store the wire, advance. -/
def emBody (b a : ℕ) : Prog := Prog.seqs [
  opR .lt (b + 15) (b + 25) (b + 12),
  .ite (.reg (b + 15)) (rdA (b + 28) (a + 1) (b + 25)) (mvR (b + 28) (b + 9)),
  .ite (.reg 3) (emitG b) .skip,
  wrA 1 (b + 26) (b + 27), opI .add (b + 25) (b + 25) 1, opI .add (b + 26) (b + 26) 1,
  opI .add (b + 27) (b + 27) 1]

/-- (4) The emission loop and the new gate counter. -/
def emPh (b a : ℕ) : Prog := Prog.seqs [
  mvI (b + 25) 0, opR .mul (b + 26) (b + 5) (b + 1), mvR (b + 27) b, .rep (.reg (b + 1)) (emBody b a),
  mvR b (b + 27)]

/-- **The constant program.** -/
def cstProg (b a : ℕ) : Prog := Prog.seqs [setup b a, ladder b a, modPh b a, split b a, emPh b a]

end CstW12a

end IBC

end LinearQuerySynthesis
