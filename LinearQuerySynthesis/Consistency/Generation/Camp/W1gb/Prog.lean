import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.SchedB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.GenStmts

set_option autoImplicit false

/-!
The program `adwP g b` writes `FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)` into the arrays
`g, g + 1, …` from `n, p` in registers `0, 1` and the input cells in array `0`. Scratch registers are
`b, …, b + 43` (`b` the register base of `EnvGenZAB`); no scratch array.

* the numbers: `J n` (`schedP`), `2^n` (`dblS`), and from them by straight-line arithmetic and
 six calls of the ceiling-logarithm loop `clogS`: `cJ`, `L`, `m = max 1 n`, `e* = clog (2L+1)`, `K₁`, `D`,
 `q_Q`, `K_h`, `r = rCh`, `p_H`, `n_Z`, `J n_Z`, `n_Ch`;
* the tables: `e_{u+1} = clog (L/(u+1) + 1)` (`wrLoop`), the offsets `regOff u 0` built incrementally
 (running sum), the powers `2^i` built incrementally (doubling), the `2N²` matrix words copied from
 array `0` (matCells layout, cell `2q` or `2(q - N²) + 1`) in `mwW` order (`wrLoop`);
* the eight numbers of `prmAdW` written into array `g`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gb

open Exec Gen W1jB

/-! ### The ceiling logarithm -/

/-- One round: `c := [y < x]; k := k + c; t := y c; y := y + t`. -/
def clogBody (xr kr yr cr tr : ℕ) : Prog :=
  Prog.block [.op .lt (.reg cr) (.reg yr) (.reg xr), .op .add (.reg kr) (.reg kr) (.reg cr),
    .op .mul (.reg tr) (.reg yr) (.reg cr), .op .add (.reg yr) (.reg yr) (.reg tr)]

/-- **`⌈log₂ x⌉` into register `kr`**: `y := 1; k := 0`, then as many rounds as register `Wr` says. -/
def clogS (xr kr yr cr tr Wr : ℕ) : Prog :=
  .seq (.ins (.mov (.reg yr) (.imm 1))) (.seq (.ins (.mov (.reg kr) (.imm 0)))
    (.rep (.reg Wr) (clogBody xr kr yr cr tr)))

/-! ### The numbers -/

/-- `r := x op y` on registers / literals. -/
abbrev opR (o : Op) (d : ℕ) (x y : Arg) : Ins := .op o (.reg d) x y

/-- Block C: `NN := P2²`, `W := 4 (n + p + 1) + 64`, the input `J + 1`. -/
def blkC (b : ℕ) : Prog := Prog.block
  [opR .mul (b + 6) (.reg (b + 5)) (.reg (b + 5)),
   opR .add (b + 7) (.reg 0) (.reg 1), opR .add (b + 7) (.reg (b + 7)) (.imm 1),
   opR .mul (b + 7) (.reg (b + 7)) (.imm 4), opR .add (b + 7) (.reg (b + 7)) (.imm 64),
   opR .add (b + 23) (.reg (b + 1)) (.imm 1)]

/-- Block D: `L := (p + 10 + cJ) / 2`, `m := (n ∸ 1) + 1`, the input `2L + 1`. -/
def blkD (b : ℕ) : Prog := Prog.block
  [opR .add (b + 9) (.reg 1) (.imm 10), opR .add (b + 9) (.reg (b + 9)) (.reg (b + 8)),
   opR .div (b + 9) (.reg (b + 9)) (.imm 2),
   opR .monus (b + 10) (.reg 0) (.imm 1), opR .add (b + 10) (.reg (b + 10)) (.imm 1),
   opR .add (b + 23) (.reg (b + 9)) (.reg (b + 9)), opR .add (b + 23) (.reg (b + 23)) (.imm 1)]

/-- Block E: the input `2 (L + 1) 2^n + L`. -/
def blkE (b : ℕ) : Prog := Prog.block
  [opR .add (b + 23) (.reg (b + 9)) (.imm 1), opR .mul (b + 23) (.reg (b + 23)) (.reg (b + 5)),
   opR .add (b + 23) (.reg (b + 23)) (.reg (b + 23)), opR .add (b + 23) (.reg (b + 23)) (.reg (b + 9))]

/-- Block F: `D := (p + 9 + cJ) + 85`, `q_Q := 2D + K₁ + 3`, the input `q_Q + 1`. -/
def blkF (b : ℕ) : Prog := Prog.block
  [opR .add (b + 13) (.reg 1) (.imm 9), opR .add (b + 13) (.reg (b + 13)) (.reg (b + 8)),
   opR .add (b + 13) (.reg (b + 13)) (.imm 85),
   opR .add (b + 14) (.reg (b + 13)) (.reg (b + 13)), opR .add (b + 14) (.reg (b + 14)) (.reg (b + 12)),
   opR .add (b + 14) (.reg (b + 14)) (.imm 3), opR .add (b + 23) (.reg (b + 14)) (.imm 1)]

/-- Block G: the input `16384 (n + p + 1)`. -/
def blkG (b : ℕ) : Prog := Prog.block
  [opR .add (b + 23) (.reg 0) (.reg 1), opR .add (b + 23) (.reg (b + 23)) (.imm 1),
   opR .mul (b + 23) (.reg (b + 23)) (.imm 16384)]

/-- Block H: `r := 2 rc + p + 97`, `p_H := 5K₁ + 3q_Q + cJ + D + K_h + 4r + 16`, `n_Z := L m + 1`,
`J n_Z`, `n_Ch := 2 NN + J n_Z`, the loop registers `2 NN` and `2 NN - 1`. -/
def blkH (b : ℕ) : Prog := Prog.block
  [opR .add (b + 16) (.reg (b + 16)) (.reg (b + 16)), opR .add (b + 16) (.reg (b + 16)) (.reg 1),
   opR .add (b + 16) (.reg (b + 16)) (.imm 97),
   opR .mul (b + 17) (.reg (b + 12)) (.imm 5), opR .mul (b + 27) (.reg (b + 14)) (.imm 3),
   opR .add (b + 17) (.reg (b + 17)) (.reg (b + 27)), opR .add (b + 17) (.reg (b + 17)) (.reg (b + 8)),
   opR .add (b + 17) (.reg (b + 17)) (.reg (b + 13)), opR .add (b + 17) (.reg (b + 17)) (.reg (b + 15)),
   opR .mul (b + 27) (.reg (b + 16)) (.imm 4), opR .add (b + 17) (.reg (b + 17)) (.reg (b + 27)),
   opR .add (b + 17) (.reg (b + 17)) (.imm 16),
   opR .mul (b + 19) (.reg (b + 9)) (.reg (b + 10)), opR .add (b + 19) (.reg (b + 19)) (.imm 1),
   opR .mul (b + 20) (.reg (b + 1)) (.reg (b + 19)),
   opR .add (b + 36) (.reg (b + 6)) (.reg (b + 6)), opR .add (b + 21) (.reg (b + 36)) (.reg (b + 20)),
   opR .sub (b + 35) (.reg (b + 36)) (.imm 1)]

/-- The clog call on the input register `b + 23` into register `k`. -/
abbrev clogN (b k : ℕ) : Prog := clogS (b + 23) k (b + 24) (b + 25) (b + 26) (b + 7)

/-- **The numbers.** -/
def numsP (b : ℕ) : Prog := Prog.seqs
  [schedP b (b + 1) (b + 2) (b + 3) (b + 4), .ins (.mov (.reg (b + 5)) (.imm 1)), dblS (b + 5), blkC b,
   clogN b (b + 8), blkD b, clogN b (b + 11), blkE b, clogN b (b + 12), blkF b, clogN b (b + 15), blkG b,
   clogN b (b + 16), blkH b]

/-! ### The tables -/

/-- `e_{k+1}` into register `o`: `q := (L / (jr + 1)) + 1`, then `clog q` (`W` rounds). -/
def euP (b o : ℕ) : Prog :=
  .seq (Prog.block [opR .add (b + 37) (.reg (b + 30)) (.imm 1), opR .div (b + 37) (.reg (b + 9)) (.reg (b + 37)),
    opR .add (b + 37) (.reg (b + 37)) (.imm 1)])
    (clogS (b + 37) o (b + 24) (b + 25) (b + 26) (b + 7))

/-- **The widths `e_{u+1}`** into array `g + 5` (`L` entries). -/
def euLoop (g b : ℕ) : Prog := wrLoop (g + 5) (b + 30) (b + 31) (b + 9) (euP b (b + 31))

/-- The offset body: `v := m S + e*`, then `S := S + e_{k+1}`. -/
def roBody (b : ℕ) : Prog :=
  .seq (Prog.block [opR .mul (b + 31) (.reg (b + 10)) (.reg (b + 33)),
    opR .add (b + 31) (.reg (b + 31)) (.reg (b + 11))])
    (.seq (euP b (b + 38)) (.ins (opR .add (b + 33) (.reg (b + 33)) (.reg (b + 38)))))

/-- **The offsets `regOff u 0`** into array `g + 3`, incrementally; then `g_W := m S + e*` into `b + 22`. -/
def roLoop (g b : ℕ) : Prog :=
  Prog.seqs [.ins (.mov (.reg (b + 33)) (.imm 0)), wrLoop (g + 3) (b + 30) (b + 31) (b + 9) (roBody b),
    .ins (opR .mul (b + 22) (.reg (b + 10)) (.reg (b + 33))),
    .ins (opR .add (b + 22) (.reg (b + 22)) (.reg (b + 11)))]

/-- The power body: `v := X; X := X + X`. -/
def pwBody (b : ℕ) : Prog :=
  Prog.block [.mov (.reg (b + 31)) (.reg (b + 34)), opR .add (b + 34) (.reg (b + 34)) (.reg (b + 34))]

/-- **The powers `2^i`, `i < q_Q`** into array `g + 2`, incrementally. -/
def pwLoop (g b : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (b + 34)) (.imm 1))) (wrLoop (g + 2) (b + 30) (b + 31) (b + 14) (pwBody b))

/-- The matrix body: `r := 2k - [NN ≤ k] (2NN - 1)`, `v := A₀[r]`. -/
def matBody (b : ℕ) : Prog :=
  Prog.block [opR .add (b + 40) (.reg (b + 30)) (.reg (b + 30)), opR .le (b + 41) (.reg (b + 6)) (.reg (b + 30)),
    opR .mul (b + 42) (.reg (b + 41)) (.reg (b + 35)), opR .sub (b + 40) (.reg (b + 40)) (.reg (b + 42)),
    .mov (.reg (b + 31)) (.idx 0 (b + 40))]

/-- **The `2N²` matrix words** into array `g + 4`. -/
def matLoop (g b : ℕ) : Prog := wrLoop (g + 4) (b + 30) (b + 31) (b + 36) (matBody b)

/-- **The eight numbers** into array `g`. -/
def numW (g b : ℕ) : Prog := Prog.block
  [.mov (.reg (b + 43)) (.imm 0), .mov (.idx g (b + 43)) (.reg (b + 21)),
   opR .add (b + 43) (.reg (b + 43)) (.imm 1), .mov (.idx g (b + 43)) (.reg (b + 19)),
   opR .add (b + 43) (.reg (b + 43)) (.imm 1), .mov (.idx g (b + 43)) (.reg (b + 20)),
   opR .add (b + 43) (.reg (b + 43)) (.imm 1), .mov (.idx g (b + 43)) (.reg (b + 17)),
   opR .add (b + 43) (.reg (b + 43)) (.imm 1), .mov (.idx g (b + 43)) (.reg (b + 1)),
   opR .add (b + 43) (.reg (b + 43)) (.imm 1), .mov (.idx g (b + 43)) (.reg (b + 22)),
   opR .add (b + 43) (.reg (b + 43)) (.imm 1), .mov (.idx g (b + 43)) (.reg (b + 11)),
   opR .add (b + 43) (.reg (b + 43)) (.imm 1), .mov (.idx g (b + 43)) (.reg (b + 10))]

/-- **The generator of `envAdW`.** -/
def adwP (g b : ℕ) : Prog :=
  Prog.seqs [numsP b, euLoop g b, roLoop g b, pwLoop g b, matLoop g b, numW g b]

end W1gb

end IBC

end LinearQuerySynthesis
