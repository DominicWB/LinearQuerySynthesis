import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinDefs
import LinearQuerySynthesis.EvalMain

set_option autoImplicit false

/-!
`abT` computes `encAB (abE (rCh n p) (estar (Prm.L n p)))` from `[n, p]` in integers:

* a table of the powers `2^0, …, 2^{K₀}` on the heap (`K₀ = 3(n + p) + 200`);
* `J = Prm.J n` as the number of `k < 180 n` with `scheduleNext^[k] (2^n) ≥ 256` (a table of the
  schedule, then a count);
* `Nat.clog 2 x` as the number of `k < K` with `2^k < x` (`K = n + p + 20`), for `J + 1`, `2L + 1`,
  `16384 (n + p + 1)`;
* the half-angle chain at `b = r + 6` bits as integers `C = 2^b c̃`, `S = 2^b s̃`, packed as
  `C · 2^{b+1} + S` in one heap cell, with `Nat.sqrt` bit by bit;
* the rounding `round (2^r · C / 2^{r+6}) = (C + 32) / 64`.

Iteration state lives in the last heap cell (`withLast`, `iterP`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW6

/-- Read the last heap cell: binds the heap length (level `d`), that minus one (`d + 1`) and the cell
(`d + 2`), then runs `body` (at depth `d + 3`). -/
def withLast (d : ℕ) (body : LProg) : LProg :=
  .hlen (.bind .sub (.var d) (.lit 1) (.hget (.var (d + 1)) body))

/-- **Iteration with the state in the last heap cell**, at depth `d`: the counter at level `d`, the
state at level `d + 3`; `body` (at depth `d + 4`) pushes the new state. -/
def iterP (d : ℕ) (c : Atom) (body : LProg) : LProg := .loop c (withLast (d + 1) body)

/-- The table of powers: pushes `1, 2, 4, …, 2^K` (at depth `d`). -/
def powTabP (d : ℕ) (aK : Atom) : LProg :=
  .seq (.push (.lit 1)) <| iterP d aK <| .bind .mul (.var (d + 3)) (.lit 2) <| .push (.var (d + 4))

/-- **`Nat.clog 2 x`** as `#{i < K : 2^i < x}` (the powers read from the table at `aT`); pushes the
count. -/
def clogP (d : ℕ) (ax aK aT : Atom) : LProg :=
  .seq (.push (.lit 0)) <| iterP d aK <|
    .bind .add aT (.var d) <| .hget (.var (d + 4)) <|
    .bind .lt (.var (d + 5)) ax <| .bind .add (.var (d + 3)) (.var (d + 6)) <| .push (.var (d + 7))

/-- **`Nat.sqrt N`** bit by bit (bits `B, …, 0`; `N < 4^{B+1}`); pushes the root. -/
def sqrtP (d : ℕ) (aN aB aT : Atom) : LProg :=
  .seq (.push (.lit 0)) <| .bind .add aB (.lit 1) <| iterP (d + 1) (.var d) <|
    .bind .sub aB (.var (d + 1)) <| .bind .add aT (.var (d + 5)) <| .hget (.var (d + 6)) <|
    .bind .add (.var (d + 4)) (.var (d + 7)) <| .bind .mul (.var (d + 8)) (.var (d + 8)) <|
    .bind .le (.var (d + 9)) aN <| .bind .mul (.var (d + 10)) (.var (d + 7)) <|
    .bind .add (.var (d + 4)) (.var (d + 11)) <| .push (.var (d + 12))

/-- One schedule step `x ↦ x - [256 ≤ x] (x / 128)` (`x` at level `e`, body at depth `e + 1`). -/
def schStepP (e : ℕ) : LProg :=
  .bind .le (.lit 256) (.var e) <| .bind .div (.var e) (.lit 128) <|
    .bind .mul (.var (e + 1)) (.var (e + 2)) <| .bind .sub (.var e) (.var (e + 3)) <| .push (.var (e + 4))

/-- The count of the schedule entries `≥ 256` (table at level `d + 3`, body at depth `d + 8`). -/
def schCntP (d : ℕ) : LProg :=
  .bind .add (.var (d + 3)) (.var (d + 4)) <| .hget (.var (d + 8)) <|
    .bind .le (.lit 256) (.var (d + 9)) <| .bind .add (.var (d + 7)) (.var (d + 10)) <| .push (.var (d + 11))

/-- **`Prm.J n`** as `#{k < 180 n : scheduleNext^[k] (2^n) ≥ 256}`: the table of the schedule from
`2^n` (at the heap address bound at level `d + 3`), then the count; pushes the count. -/
def schedP (d : ℕ) (an aT : Atom) : LProg :=
  .bind .add aT an <| .hget (.var d) <| .bind .mul an (.lit 180) <| .hlen <|
    .seq (.push (.var (d + 1))) <| .seq (iterP (d + 4) (.var (d + 2)) (schStepP (d + 7))) <|
    .seq (.push (.lit 0)) <| iterP (d + 4) (.var (d + 2)) (schCntP d)

/-- One half-angle step on the packed state `σ = C · M + S` (at level `d + 11`, body at depth
`d + 12`; `M` at `d + 2`, `P = 2^b` at `d + 4`, `H = 2^{b-1}` at `d + 7`):
`C' = Nat.sqrt ((P + C) H)`, `S' = S P / (2 C')`, pushes `C' M + S'`. -/
def haStepP (d : ℕ) (ab aT : Atom) : LProg :=
  .bind .div (.var (d + 11)) (.var (d + 2)) <| .bind .mod (.var (d + 11)) (.var (d + 2)) <|
    .bind .add (.var (d + 4)) (.var (d + 12)) <| .bind .mul (.var (d + 14)) (.var (d + 7)) <|
    .seq (sqrtP (d + 16) (.var (d + 15)) ab aT) <| withLast (d + 16) <|
    .bind .mul (.var (d + 13)) (.var (d + 4)) <| .bind .mul (.var (d + 18)) (.lit 2) <|
    .bind .div (.var (d + 19)) (.var (d + 20)) <| .bind .mul (.var (d + 18)) (.var (d + 2)) <|
    .bind .add (.var (d + 22)) (.var (d + 21)) <| .push (.var (d + 23))

/-- Unpack `σ` (at level `d + 10`, depth `d + 11`) and write `(C + 32) / 64`, `-((S + 32) / 64)`. -/
def haFinP (d : ℕ) : LProg :=
  .bind .div (.var (d + 10)) (.var (d + 2)) <| .bind .mod (.var (d + 10)) (.var (d + 2)) <|
    .bind .add (.var (d + 11)) (.lit 32) <| .bind .div (.var (d + 13)) (.lit 64) <|
    .seq (.out (.var (d + 14))) <|
    .bind .add (.var (d + 12)) (.lit 32) <| .bind .div (.var (d + 15)) (.lit 64) <|
    .bind .sub (.lit 0) (.var (d + 16)) <| .out (.var (d + 17))

/-- **One coefficient pair**: the half-angle chain of length `k` at `b` bits, rounded to `b - 6`
bits, written as `[a, b]`. -/
def haOutP (d : ℕ) (ak ab aT : Atom) : LProg :=
  .bind .add ab (.lit 1) <| .bind .add aT (.var d) <| .hget (.var (d + 1)) <|
    .bind .add aT ab <| .hget (.var (d + 3)) <|
    .bind .sub ab (.lit 1) <| .bind .add aT (.var (d + 5)) <| .hget (.var (d + 6)) <|
    .seq (.push (.var (d + 4))) <|
    .seq (iterP (d + 8) ak (haStepP d ab aT)) <| withLast (d + 8) (haFinP d)

/-- The output loop body (depth `32`; `j` at `31`, `E` at `21`, `b` at `30`, the table at `2`). -/
def abOutB : LProg :=
  .bind .sub (.var 21) (.lit 1) <| .bind .sub (.var 32) (.var 31) <| haOutP 34 (.var 33) (.var 30) (.var 2)

/-- The tail after the parameters `L`, `E`, `r` (depth `27`, `lg` at `26`). -/
def abTail3 : LProg :=
  .bind .mul (.var 26) (.lit 2) <| .bind .add (.var 1) (.lit 97) <| .bind .add (.var 28) (.var 27) <|
    .bind .add (.var 29) (.lit 6) <| .loop (.var 21) abOutB

/-- The tail after `J` and `cJ` (depth `14`, `cJ` at `13`). -/
def abTail2 : LProg :=
  .bind .add (.var 1) (.lit 10) <| .bind .add (.var 14) (.var 13) <| .bind .div (.var 15) (.lit 2) <|
    .bind .mul (.var 16) (.lit 2) <| .bind .add (.var 17) (.lit 1) <|
    .seq (clogP 19 (.var 18) (.var 10) (.var 2)) <| withLast 19 <|
    .bind .add (.var 3) (.lit 1) <| .bind .mul (.var 22) (.lit 16384) <|
    .seq (clogP 24 (.var 23) (.var 10) (.var 2)) <| withLast 24 abTail3

/-- The tail after the table (depth `6`; `n, p` at `0, 1`, the table at `2`, `n + p` at `3`). -/
def abTail : LProg :=
  .seq (schedP 6 (.var 0) (.var 2)) <| withLast 6 <|
    .bind .add (.var 8) (.lit 1) <| .bind .add (.var 3) (.lit 20) <|
    .seq (clogP 11 (.var 9) (.var 10) (.var 2)) <| withLast 11 abTail2

/-- **The twin of `abE (rCh n p) (estar (Prm.L n p))`** (parameters `n, p`). -/
def abT : LProg :=
  .hlen <| .bind .add (.var 0) (.var 1) <| .bind .mul (.var 3) (.lit 3) <| .bind .add (.var 4) (.lit 200) <|
    .seq (powTabP 6 (.var 5)) abTail

end TW6

end LP

end IBC

end LinearQuerySynthesis
