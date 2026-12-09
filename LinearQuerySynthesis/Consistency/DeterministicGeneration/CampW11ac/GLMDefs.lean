import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# The machine interpreter of the gate-loop language `Gl`

* **Layout** `GLay` (registers from `b`, arrays from `a`, a static bound `D` on the numbers `|ns|`, the lists
  `|ls|`, the depth `d` and the table arguments): `ns` at `ns i`, list `j` in array `LA j` with its length in
  `LL j`, the result of depth `d` in `WR d` (a wire) or in array `OA d` with its length in `OL d`, two operand
  arrays `XA d`, `YA d`, sixteen scratch registers `S d i`, the template context `c₀` at `tb i` (`i < L0`) with
  the arguments of a table test after it, and the call base `BB` (the parameter programs `PN`, `PT` may
  overwrite every register from `BB` on; they keep the arrays and the tape).
* **Parameters** `GPar`: the environment, the index width `Z`, and the abstract parameter evaluation:
  `okN e ctx` / `okT z ctx` (when a call is valid) and `cN e` / `cT z` (its cost). `CallN`, `CallT`: what the
  parameter programs must do (value in `BB`, below `2^Z` for numbers; frame; cost); `GHyp` bundles them with the
  width conditions.
* **Code**: `codeE` (wire expressions), `codeB` (tests, `and` short-circuit), `codeG` (gates), `lenW` (adds the
  length of a wire-list expression to a register), `matP` (appends the first `reg Q` elements of a wire-list
  expression to an array, `Q` decremented: the prefix that `GlW.opsP` charges), `fullP`, `copyP`, and `code`.
* **Measures** along the run (as `Gl.opc`): `Gl.Ok` (every call valid, the lists materialised below `2^Z`) and
  `Gl.mc` (the machine charge: every call at its cost, every other machine step at `cB Z`).
* **Relations**: `GInv` (environment, `c₀`, `ns`, `ls`, gate store), `GRes` (the result), `RB` (result values
  below `2^Z`), `GFr` (the frame), and the node specification `GSpec`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen RandomSubcubic

/-! ## Layout and parameters -/

/-- **The static layout of the interpreter.** -/
structure GLay where
  /-- First environment array (`EnvAt s g T E`). -/
  g : ℕ
  /-- Number of environment tables. -/
  T : ℕ
  /-- First register of the interpreter (registers below `b` are the caller's). -/
  b : ℕ
  /-- First array of the interpreter (arrays below `a` are the caller's). -/
  a : ℕ
  /-- Static bound on `|ns|`, `|ls|`, the depth and the table arguments. -/
  D : ℕ
  /-- Length of the template context `c₀`. -/
  L0 : ℕ
  /-- `PN L e c`: evaluates `e` over the `L` registers from `c` into `BB`. -/
  PN : ℕ → NE → ℕ → Prog
  /-- `PT L z c`: `[z = 1]` over the `L` registers from `c` into `BB`. -/
  PT : ℕ → ZE → ℕ → Prog

namespace GLay

variable (Y : GLay)

/-- The next free wire. -/
def RK : ℕ := Y.b
/-- `ns i`. -/
def ns (i : ℕ) : ℕ := Y.b + 1 + i
/-- The length of list `j`. -/
def LL (j : ℕ) : ℕ := Y.b + 2 + Y.D + j
/-- The length of the list result of depth `d`. -/
def OL (d : ℕ) : ℕ := Y.b + 3 + 2 * Y.D + d
/-- The wire result of depth `d`. -/
def WR (d : ℕ) : ℕ := Y.b + 4 + 3 * Y.D + d
/-- The template context (`i < L0`) and the table arguments (`L0 ≤ i ≤ L0 + D`). -/
def tb (i : ℕ) : ℕ := Y.b + 5 + 4 * Y.D + i
/-- Scratch register `i < 16` of depth `d ≤ D`. -/
def S (d i : ℕ) : ℕ := Y.b + 6 + 5 * Y.D + Y.L0 + 16 * d + i
/-- The call base. -/
def BB : ℕ := Y.b + 22 + 21 * Y.D + Y.L0

/-- The gate store (`GA`, `GA + 1`, `GA + 2`). -/
def GA : ℕ := Y.a
/-- The array of list `j`. -/
def LA (j : ℕ) : ℕ := Y.a + 3 + j
/-- The list result of depth `d`. -/
def OA (d : ℕ) : ℕ := Y.a + 4 + Y.D + d
/-- The first operand array of depth `d`. -/
def XA (d : ℕ) : ℕ := Y.a + 5 + 2 * Y.D + d
/-- The second operand array of depth `d`. -/
def YA (d : ℕ) : ℕ := Y.a + 6 + 3 * Y.D + d
/-- The first array past the interpreter's. -/
def AA : ℕ := Y.a + 7 + 4 * Y.D

end GLay

/-- **The run-time parameters**: the environment, the index width, the parameter calls (valid when `okN`,
`okT`; cost at most `cN`, `cT`). -/
structure GPar where
  E : Env
  Z : ℕ
  okN : NE → List ℕ → Prop
  okT : ZE → List ℕ → Prop
  cN : NE → ℕ
  cT : ZE → ℕ

/-- **An `NE` parameter call (`CallN`)**: from a state holding the environment and the context `ctx` in the `L` registers
from `c`, `PN L e c` leaves `e.eval E ctx` (below `2^Z`) in `BB`, keeps every register below `BB`, the arrays
and the tape, at cost at most `cN e`. -/
def CallN (Y : GLay) (G : GPar) : Prop :=
  ∀ (L c : ℕ) (e : NE) (ctx : List ℕ) (s : St), ctx.length = L → c + L ≤ Y.BB → G.okN e ctx →
    EnvAt s Y.g Y.T G.E → CtxAt s c ctx →
    ((Y.PN L e c).run s).val.reg Y.BB = (e.eval G.E ctx : ℤ) ∧ e.eval G.E ctx < 2 ^ G.Z ∧
      (∀ r < Y.BB, ((Y.PN L e c).run s).val.reg r = s.reg r) ∧ ((Y.PN L e c).run s).val.arr = s.arr ∧
      ((Y.PN L e c).run s).val.out = s.out ∧ ((Y.PN L e c).run s).cost ≤ G.cN e

/--  **A table test**: `PT L z c` leaves `[z.eval E ctx = 1]` in `BB`, same frame, cost `≤ cT z`. -/
def CallT (Y : GLay) (G : GPar) : Prop :=
  ∀ (L c : ℕ) (z : ZE) (ctx : List ℕ) (s : St), ctx.length = L → c + L ≤ Y.BB → G.okT z ctx →
    EnvAt s Y.g Y.T G.E → CtxAt s c ctx →
    ((Y.PT L z c).run s).val.reg Y.BB = (if z.eval G.E ctx = 1 then 1 else 0) ∧
      (∀ r < Y.BB, ((Y.PT L z c).run s).val.reg r = s.reg r) ∧ ((Y.PT L z c).run s).val.arr = s.arr ∧
      ((Y.PT L z c).run s).val.out = s.out ∧ ((Y.PT L z c).run s).cost ≤ G.cT z

/-- **The hypotheses of the interpreter**: the parameter calls and the widths (every register and array name
below `2^Z`). -/
structure GHyp (Y : GLay) (G : GPar) : Prop where
  callN : CallN Y G
  callT : CallT Y G
  Z3 : 3 ≤ G.Z
  fit : Y.BB + Y.AA < 2 ^ G.Z
  ga : Y.g + 2 + 2 * Y.T ≤ Y.a

/-! ## The code -/

/-- The machine comparison of a template comparison. -/
def cmpOp : Cmp → Op
  | .lt => .lt
  | .le => .le
  | .eq => .eq

/-- `A[reg Lr] := reg x; Lr := Lr + 1`. -/
def pushA (A Lr x : ℕ) : Prog := .seq (wrA A Lr x) (opi .add Lr Lr 1)

namespace GLay

variable (Y : GLay)

/-- An NE call into the register `r`. -/
def callN (L : ℕ) (e : NE) (c r : ℕ) : Prog := .seq (Y.PN L e c) (mv r Y.BB)

/-- A table test into the register `r`. -/
def callT (L : ℕ) (z : ZE) (c r : ℕ) : Prog := .seq (Y.PT L z c) (mv r Y.BB)

/-- The gate macro on the store, the wire into `rd`. -/
def gm (rd : ℕ) (t x y : Arg) : Prog := gateM Y.GA Y.RK rd t x y

/-- **A wire expression** into the register `r` (scratch `S d 0`, `S d 1`). -/
def codeE (n j d : ℕ) : GlE → ℕ → Prog
  | .num e, r => Y.callN n e (Y.ns 0) r
  | .get jj i, r =>
    if jj < j then
      .seq (Y.callN n i (Y.ns 0) (Y.S d 0)) (.seq (opr .lt (Y.S d 1) (Y.S d 0) (Y.LL jj))
        (.ite (.reg (Y.S d 1)) (rdA r (Y.LA jj) (Y.S d 0)) (mvi r 0)))
    else mvi r 0

/-- The arguments of a table test into `tb (L0 + i)`, `tb (L0 + i + 1)`, …. -/
def argsP (n : ℕ) : List NE → ℕ → Prog
  | [], _ => .skip
  | e :: es, i => .seq (Y.callN n e (Y.ns 0) (Y.tb (Y.L0 + i))) (argsP n es (i + 1))

/-- **A test** into the register `r` (`1` or `0`; scratch `S d 2`, `S d 3`, the table arguments). -/
def codeB (n d : ℕ) : GlB → ℕ → Prog
  | .cmp o x y, r => .seq (Y.callN n x (Y.ns 0) (Y.S d 2))
      (.seq (Y.callN n y (Y.ns 0) (Y.S d 3)) (opr (cmpOp o) r (Y.S d 2) (Y.S d 3)))
  | .tab z es, r => .seq (Y.argsP n es 0) (Y.callT (Y.L0 + es.length) z (Y.tb 0) r)
  | .and a c, r => .seq (codeB n d a r) (.ite (.reg r) (codeB n d c r) .skip)

/-- **A gate** (its wire into `WR d`; scratch `S d 6`, `S d 7`). -/
def codeG (n j d : ℕ) : GlG → Prog
  | .cst c => Y.gm (Y.WR d) (.imm (c.val : ℤ)) (.imm 0) (.imm 0)
  | .cstN e => .seq (Y.callN n e (Y.ns 0) (Y.S d 6))
      (.seq (opi .mod (Y.S d 6) (Y.S d 6) 2) (Y.gm (Y.WR d) (.reg (Y.S d 6)) (.imm 0) (.imm 0)))
  | .not a => .seq (Y.codeE n j d a (Y.S d 6)) (Y.gm (Y.WR d) (.imm 2) (.reg (Y.S d 6)) (.imm 0))
  | .and a c => .seq (Y.codeE n j d a (Y.S d 6)) (.seq (Y.codeE n j d c (Y.S d 7))
      (Y.gm (Y.WR d) (.imm 3) (.reg (Y.S d 6)) (.reg (Y.S d 7))))
  | .xor a c => .seq (Y.codeE n j d a (Y.S d 6)) (.seq (Y.codeE n j d c (Y.S d 7))
      (Y.gm (Y.WR d) (.imm 4) (.reg (Y.S d 6)) (.reg (Y.S d 7))))

/-- **`r := r + |w|`** (scratch `S d 4`, `S d 8`, `S d 10`; the loop variable of a filter in `ns n`). -/
def lenW (n j d : ℕ) : GlW → ℕ → Prog
  | .var jj, r => if jj < j then opr .add r r (Y.LL jj) else .skip
  | .rng m, r => .seq (Y.callN n m (Y.ns 0) (Y.S d 10)) (opr .add r r (Y.S d 10))
  | .rng' _ m, r => .seq (Y.callN n m (Y.ns 0) (Y.S d 10)) (opr .add r r (Y.S d 10))
  | .rep m _, r => .seq (Y.callN n m (Y.ns 0) (Y.S d 10)) (opr .add r r (Y.S d 10))
  | .app a c, r => .seq (lenW n j d a r) (lenW n j d c r)
  | .fmap m c _, r => .seq (Y.callN n m (Y.ns 0) (Y.S d 8))
      (forM (Y.S d 8) (Y.ns n) (.seq (Y.codeB (n + 1) d c (Y.S d 4)) (opr .add r r (Y.S d 4))))

/-- `S d 8 := min (reg Q) (reg L)`, `Q := Q - S d 8`. -/
def takeP (d Q L : ℕ) : Prog :=
  .seq (opr .monus (Y.S d 8) Q L) (.seq (opr .monus (Y.S d 8) Q (Y.S d 8)) (opr .sub Q Q (Y.S d 8)))

/-- **Appends the first `reg Q` elements of `w` to array `A` at `reg Lr`**, `Lr` and `Q` updated (scratch
`S d 4`, `S d 8`, `S d 9`, `S d 10`, the loop variable in `ns n`). -/
def matP (n j d A Lr Q : ℕ) : GlW → Prog
  | .var jj =>
    if jj < j then
      .seq (Y.takeP d Q (Y.LL jj)) (forM (Y.S d 8) (Y.ns n) (.seq (rdA (Y.S d 9) (Y.LA jj) (Y.ns n)) (pushA A Lr (Y.S d 9))))
    else .skip
  | .rng m => .seq (Y.callN n m (Y.ns 0) (Y.S d 9)) (.seq (Y.takeP d Q (Y.S d 9))
      (forM (Y.S d 8) (Y.ns n) (.seq (mv (Y.S d 9) (Y.ns n)) (pushA A Lr (Y.S d 9)))))
  | .rng' s m => .seq (Y.callN n s (Y.ns 0) (Y.S d 10)) (.seq (Y.callN n m (Y.ns 0) (Y.S d 9))
      (.seq (Y.takeP d Q (Y.S d 9)) (forM (Y.S d 8) (Y.ns n)
        (.seq (opr .add (Y.S d 9) (Y.S d 10) (Y.ns n)) (pushA A Lr (Y.S d 9))))))
  | .rep m e => .seq (Y.callN n m (Y.ns 0) (Y.S d 9)) (.seq (Y.takeP d Q (Y.S d 9))
      (.seq (Y.codeE n j d e (Y.S d 9)) (forM (Y.S d 8) (Y.ns n) (.seq (mv (Y.S d 10) (Y.S d 9)) (pushA A Lr (Y.S d 10))))))
  | .app a c => .seq (matP n j d A Lr Q a) (matP n j d A Lr Q c)
  | .fmap m c e => .seq (Y.callN n m (Y.ns 0) (Y.S d 8)) (forM (Y.S d 8) (Y.ns n)
      (.seq (Y.codeB (n + 1) d c (Y.S d 4)) (.ite (.reg (Y.S d 4))
        (.ite (.reg Q) (.seq (Y.codeE (n + 1) j d e (Y.S d 9)) (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))) .skip)
        .skip)))

/-- **The whole of `w` into array `A`**, its length into `Lr` (the quota `S d 13` set to `|w|` by `lenW`). -/
def fullP (n j d : ℕ) (w : GlW) (A Lr : ℕ) : Prog :=
  .seq (mvi (Y.S d 13) 0) (.seq (Y.lenW n j d w (Y.S d 13)) (.seq (mvi Lr 0) (Y.matP n j d A Lr (Y.S d 13) w)))

/-- **Copies the list in array `A` (length in `Ar`) to array `B`** (length into `Br`; loop variable `r`,
temporary `t`). -/
def copyP (r t A Ar B Br : ℕ) : Prog := .seq (mvi Br 0) (forM Ar r (.seq (rdA t A r) (pushA B Br t)))

/-- Appends the wire result of depth `d + 1` to the list result of depth `d`. -/
def appendP (d : ℕ) : Prog := pushA (Y.OA d) (Y.OL d) (Y.WR (d + 1))

/-- The count of `Gl.cnt` into `ns n`. -/
def cntP (n d : ℕ) (m : NE) (c : GlB) : Prog :=
  .seq (Y.callN n m (Y.ns 0) (Y.S d 8)) (.seq (mvi (Y.S d 10) 0)
    (.seq (forM (Y.S d 8) (Y.ns n) (.seq (Y.codeB (n + 1) d c (Y.S d 4)) (opr .add (Y.S d 10) (Y.S d 10) (Y.S d 4))))
      (mv (Y.ns n) (Y.S d 10))))

/-- The gate of one step of a reduction (accumulator `WR d`, element `S d 9`). -/
def redStep (d : ℕ) : GlR → Prog
  | .xor => Y.gm (Y.WR d) (.imm 4) (.reg (Y.WR d)) (.reg (Y.S d 9))
  | .and => Y.gm (Y.WR d) (.imm 3) (.reg (Y.WR d)) (.reg (Y.S d 9))
  | .or => .seq (Y.gm (Y.S d 0) (.imm 3) (.reg (Y.WR d)) (.reg (Y.S d 9)))
      (.seq (Y.gm (Y.S d 1) (.imm 4) (.reg (Y.WR d)) (.reg (Y.S d 9)))
        (Y.gm (Y.WR d) (.imm 4) (.reg (Y.S d 0)) (.reg (Y.S d 1))))

/-- The constant of the empty reduction (`cst0` for `xorL`, `orL`, `cst1` for `andL`). -/
def redE : GlR → ℤ
  | .xor => 0
  | .and => 1
  | .or => 0

/-- **The reduction of the list in `XA d` (length `S d 11`)** into `WR d`. -/
def redP (d : ℕ) (o : GlR) : Prog :=
  .ite (.reg (Y.S d 11))
    (.seq (mvi (Y.S d 12) 0) (.seq (rdA (Y.WR d) (Y.XA d) (Y.S d 12)) (.seq (opi .monus (Y.S d 14) (Y.S d 11) 1)
      (forM (Y.S d 14) (Y.S d 15) (.seq (opi .add (Y.S d 12) (Y.S d 15) 1)
        (.seq (rdA (Y.S d 9) (Y.XA d) (Y.S d 12)) (Y.redStep d o)))))))
    (Y.gm (Y.WR d) (.imm (redE o)) (.imm 0) (.imm 0))

/-- **The ripple-carry adder** on `XA d`, `YA d` (`m` bits in `S d 11`, the carry wire in `S d 13`): per bit the
five gates of `fullAdd` (wires into `S d 0 … S d 4`), the sum wire appended to `OA d`, the new carry. -/
def addP (d : ℕ) : Prog :=
  .seq (mvi (Y.OL d) 0) (forM (Y.S d 11) (Y.S d 15)
    (.seq (rdA (Y.S d 9) (Y.XA d) (Y.S d 15)) (.seq (rdA (Y.S d 10) (Y.YA d) (Y.S d 15))
    (.seq (Y.gm (Y.S d 0) (.imm 4) (.reg (Y.S d 9)) (.reg (Y.S d 10)))
    (.seq (Y.gm (Y.S d 1) (.imm 4) (.reg (Y.S d 0)) (.reg (Y.S d 13)))
    (.seq (Y.gm (Y.S d 2) (.imm 3) (.reg (Y.S d 9)) (.reg (Y.S d 10)))
    (.seq (Y.gm (Y.S d 3) (.imm 3) (.reg (Y.S d 0)) (.reg (Y.S d 13)))
    (.seq (Y.gm (Y.S d 4) (.imm 4) (.reg (Y.S d 2)) (.reg (Y.S d 3)))
    (.seq (pushA (Y.OA d) (Y.OL d) (Y.S d 1)) (mv (Y.S d 13) (Y.S d 4)))))))))))

/-- **`addC xs ys c`**: the lengths, `m = min`, the first `m` elements of each operand, the carry, the adder. -/
def addCP (n j d : ℕ) (xs ys : GlW) (c : GlE) : Prog :=
  .seq (mvi (Y.S d 11) 0) (.seq (Y.lenW n j d xs (Y.S d 11)) (.seq (mvi (Y.S d 12) 0) (.seq (Y.lenW n j d ys (Y.S d 12))
  (.seq (opr .monus (Y.S d 13) (Y.S d 11) (Y.S d 12)) (.seq (opr .monus (Y.S d 13) (Y.S d 11) (Y.S d 13))
  (.seq (mv (Y.S d 14) (Y.S d 13)) (.seq (mvi (Y.S d 11) 0) (.seq (Y.matP n j d (Y.XA d) (Y.S d 11) (Y.S d 13) xs)
  (.seq (mvi (Y.S d 12) 0) (.seq (Y.matP n j d (Y.YA d) (Y.S d 12) (Y.S d 14) ys)
  (.seq (Y.codeE n j d c (Y.S d 13)) (Y.addP d))))))))))))

/-- **`notL xs`**: the list into `XA d`, one `not` gate per element appended to `OA d`. -/
def notP (n j d : ℕ) (xs : GlW) : Prog :=
  .seq (Y.fullP n j d xs (Y.XA d) (Y.S d 11)) (.seq (mvi (Y.OL d) 0) (forM (Y.S d 11) (Y.S d 15)
    (.seq (rdA (Y.S d 9) (Y.XA d) (Y.S d 15)) (.seq (Y.gm (Y.S d 0) (.imm 2) (.reg (Y.S d 9)) (.imm 0))
      (pushA (Y.OA d) (Y.OL d) (Y.S d 0))))))

end GLay

/-- **The code of a GL program** at `|ns| = n`, `|ls| = j`, depth `d`: the gates of its denotation into the
store, its result into `WR d` (a wire) or `OA d`, `OL d` (a list). -/
def code (Y : GLay) : {τ : GlTy} → Gl τ → ℕ → ℕ → ℕ → Prog
  | _, .gate g, n, j, d => Y.codeG n j d g
  | _, .pw e, n, j, d => Y.codeE n j d e (Y.WR d)
  | _, .pl w, n, j, d => Y.fullP n j d w (Y.OA d) (Y.OL d)
  | _, .bw p q, n, j, d => .seq (code Y p n j d) (.seq (mv (Y.ns n) (Y.WR d)) (code Y q (n + 1) j d))
  | _, .bl p q, n, j, d => .seq (code Y p n j d)
      (.seq (GLay.copyP (Y.ns n) (Y.S d 9) (Y.OA d) (Y.OL d) (Y.LA j) (Y.LL j)) (code Y q n (j + 1) d))
  | _, .imp e q, n, j, d => .seq (Y.callN Y.L0 e (Y.tb 0) (Y.ns n)) (code Y q (n + 1) j d)
  | _, .cnt m c q, n, j, d => .seq (Y.cntP n d m c) (code Y q (n + 1) j d)
  | _, .ite c p q, n, j, d => .seq (Y.codeB n d c (Y.S d 4))
      (.ite (.reg (Y.S d 4)) (code Y p n j d) (code Y q n j d))
  | _, .mapM m b, n, j, d => .seq (Y.callN n m (Y.ns 0) (Y.S d 8)) (.seq (mvi (Y.OL d) 0)
      (forM (Y.S d 8) (Y.ns n) (.seq (code Y b (n + 1) j (d + 1)) (Y.appendP d))))
  | _, .mapB m x b, n, j, d => .seq (Y.callN n m (Y.ns 0) (Y.S d 8)) (.seq (Y.callN n x (Y.ns 0) (Y.S d 9))
      (.seq (mvi (Y.OL d) 0) (forM (Y.S d 8) (Y.ns n)
        (.seq (opi .mod (Y.ns (n + 1)) (Y.S d 9) 2) (.seq (opi .div (Y.S d 9) (Y.S d 9) 2)
          (.seq (code Y b (n + 2) j (d + 1)) (Y.appendP d)))))))
  | _, .foldM m i b, n, j, d => .seq (Y.fullP n j d i (Y.LA j) (Y.LL j)) (.seq (Y.callN n m (Y.ns 0) (Y.S d 8))
      (.seq (forM (Y.S d 8) (Y.ns n) (.seq (code Y b (n + 1) (j + 1) d)
          (GLay.copyP (Y.ns (n + 1)) (Y.S d 9) (Y.OA d) (Y.OL d) (Y.LA j) (Y.LL j))))
        (GLay.copyP (Y.ns n) (Y.S d 9) (Y.LA j) (Y.LL j) (Y.OA d) (Y.OL d))))
  | _, .red o w, n, j, d => .seq (Y.fullP n j d w (Y.XA d) (Y.S d 11)) (Y.redP d o)
  | _, .addC xs ys c, n, j, d => Y.addCP n j d xs ys c
  | _, .notL xs, n, j, d => Y.notP n j d xs

/-! ## Validity along the run -/

/-- Every step of a `mapM` from the wire `k` (as `glIterOps`). -/
def glIterOk {α : Type} (b : ℕ → YC.Bld α) (o : ℕ → ℕ → Prop) : List ℕ → ℕ → Prop
  | [], _ => True
  | u :: us, k => o u k ∧ glIterOk b o us (k + ((b u).run k).1.length)

/-- Every step of a `foldlM` from the accumulator `acc` and the wire `k` (as `glFoldOps`). -/
def glFoldOk (b : List ℕ → ℕ → YC.Bld (List ℕ)) (o : List ℕ → ℕ → ℕ → Prop) :
    List ℕ → List ℕ → ℕ → Prop
  | [], _, _ => True
  | u :: us, acc, k => o acc u k ∧ glFoldOk b o us ((b acc u).run k).2 (k + ((b acc u).run k).1.length)

/-- The calls of a wire expression are valid. -/
def eOk (G : GPar) (ns : List ℕ) : GlE → Prop
  | .num e => G.okN e ns
  | .get _ i => G.okN i ns

/-- The calls of a test are valid. -/
def bOk (G : GPar) (c₀ ns : List ℕ) : GlB → Prop
  | .cmp _ x y => G.okN x ns ∧ G.okN y ns
  | .tab z es => (∀ e ∈ es, G.okN e ns) ∧ G.okT z (c₀ ++ es.map fun e => e.eval G.E ns)
  | .and a c => bOk G c₀ ns a ∧ bOk G c₀ ns c

/-- The calls of a gate template are valid. -/
def gOk (G : GPar) (ns : List ℕ) : GlG → Prop
  | .cst _ => True
  | .cstN e => G.okN e ns
  | .not a => eOk G ns a
  | .and a c => eOk G ns a ∧ eOk G ns c
  | .xor a c => eOk G ns a ∧ eOk G ns c

/-- The calls of a wire-list expression are valid and its shifted ranges stay below `2^Z`. -/
def wOk (G : GPar) (c₀ ns : List ℕ) : GlW → Prop
  | .var _ => True
  | .rng m => G.okN m ns
  | .rng' s m => G.okN s ns ∧ G.okN m ns ∧ s.eval G.E ns + m.eval G.E ns < 2 ^ G.Z
  | .rep m e => G.okN m ns ∧ eOk G ns e
  | .app a c => wOk G c₀ ns a ∧ wOk G c₀ ns c
  | .fmap m c e => G.okN m ns ∧ ∀ u < m.eval G.E ns, bOk G c₀ (ns ++ [u]) c ∧ eOk G (ns ++ [u]) e

/-- **Validity of a run** (as `Gl.opc`): every call valid, every materialised list below `2^Z`. -/
def glOk (G : GPar) (c₀ : List ℕ) : {τ : GlTy} → List ℕ → List (List ℕ) → Gl τ → ℕ → Prop
  | _, ns, _, .gate g, _ => gOk G ns g
  | _, ns, _, .pw e, _ => eOk G ns e
  | _, ns, ls, .pl w, _ => wOk G c₀ ns w ∧ (w.eval G.E c₀ ns ls).length < 2 ^ G.Z
  | _, ns, ls, .bw p q, k =>
    glOk G c₀ ns ls p k ∧
      glOk G c₀ (ns ++ [((Gl.den G.E c₀ ns ls p).run k).2]) ls q (k + ((Gl.den G.E c₀ ns ls p).run k).1.length)
  | _, ns, ls, .bl p q, k =>
    glOk G c₀ ns ls p k ∧
      glOk G c₀ ns (ls ++ [((Gl.den G.E c₀ ns ls p).run k).2]) q (k + ((Gl.den G.E c₀ ns ls p).run k).1.length)
  | _, ns, ls, .imp e q, k => G.okN e c₀ ∧ glOk G c₀ (ns ++ [e.eval G.E c₀]) ls q k
  | _, ns, ls, .cnt m c q, k =>
    G.okN m ns ∧ (∀ u < m.eval G.E ns, bOk G c₀ (ns ++ [u]) c) ∧
      glOk G c₀ (ns ++ [c.cnt G.E c₀ ns (m.eval G.E ns)]) ls q k
  | _, ns, ls, .ite c p q, k =>
    bOk G c₀ ns c ∧ (if c.eval G.E c₀ ns then glOk G c₀ ns ls p k else glOk G c₀ ns ls q k)
  | _, ns, ls, .mapM m b, k =>
    G.okN m ns ∧ glIterOk (fun u => Gl.den G.E c₀ (ns ++ [u]) ls b) (fun u => glOk G c₀ (ns ++ [u]) ls b)
      (List.range (m.eval G.E ns)) k
  | _, ns, ls, .mapB m x b, k =>
    G.okN m ns ∧ G.okN x ns ∧
      glIterOk (fun q => Gl.den G.E c₀ (ns ++ [q, glBit (x.eval G.E ns) q]) ls b)
        (fun q => glOk G c₀ (ns ++ [q, glBit (x.eval G.E ns) q]) ls b) (List.range (m.eval G.E ns)) k
  | _, ns, ls, .foldM m i b, k =>
    G.okN m ns ∧ wOk G c₀ ns i ∧ (i.eval G.E c₀ ns ls).length < 2 ^ G.Z ∧
      glFoldOk (fun acc u => Gl.den G.E c₀ (ns ++ [u]) (ls ++ [acc]) b)
        (fun acc u => glOk G c₀ (ns ++ [u]) (ls ++ [acc]) b) (List.range (m.eval G.E ns)) (i.eval G.E c₀ ns ls) k
  | _, ns, ls, .red _ w, _ => wOk G c₀ ns w ∧ (w.eval G.E c₀ ns ls).length < 2 ^ G.Z
  | _, ns, ls, .addC xs ys c, _ =>
    wOk G c₀ ns xs ∧ wOk G c₀ ns ys ∧ eOk G ns c ∧ (xs.eval G.E c₀ ns ls).length < 2 ^ G.Z ∧
      (ys.eval G.E c₀ ns ls).length < 2 ^ G.Z
  | _, ns, ls, .notL xs, _ => wOk G c₀ ns xs ∧ (xs.eval G.E c₀ ns ls).length < 2 ^ G.Z

/-! ## The machine charge along the run (`u = cB Z` per machine step) -/

/-- Charge of a wire expression. -/
def emc (G : GPar) : GlE → ℕ
  | .num e => G.cN e + 4 * cB G.Z
  | .get _ i => G.cN i + 16 * cB G.Z

/-- Charge of a test (both operands of `and`). -/
def bmc (G : GPar) : GlB → ℕ
  | .cmp _ x y => G.cN x + G.cN y + 12 * cB G.Z
  | .tab z es => (es.map fun e => G.cN e + 4 * cB G.Z).sum + G.cT z + 4 * cB G.Z
  | .and a c => bmc G a + bmc G c + 2 * cB G.Z

/-- Charge of a gate. -/
def gmc (G : GPar) : GlG → ℕ
  | .cst _ => 20 * cB G.Z
  | .cstN e => G.cN e + 28 * cB G.Z
  | .not a => emc G a + 20 * cB G.Z
  | .and a c => emc G a + emc G c + 20 * cB G.Z
  | .xor a c => emc G a + emc G c + 20 * cB G.Z

/-- Charge of `lenW`. -/
def wmcL (G : GPar) (ns : List ℕ) : GlW → ℕ
  | .var _ => 4 * cB G.Z
  | .rng m => G.cN m + 8 * cB G.Z
  | .rng' _ m => G.cN m + 8 * cB G.Z
  | .rep m _ => G.cN m + 8 * cB G.Z
  | .app a c => wmcL G ns a + wmcL G ns c
  | .fmap m c _ => G.cN m + 16 * cB G.Z + m.eval G.E ns * (bmc G c + 16 * cB G.Z)

/-- Charge of `matP` at the quota `q`. -/
def wmcP (G : GPar) (c₀ ns : List ℕ) (ls : List (List ℕ)) : GlW → ℕ → ℕ
  | .var j, q => 24 * cB G.Z * (min q (ls.getD j []).length + 1)
  | .rng m, q => G.cN m + 24 * cB G.Z * (min q (m.eval G.E ns) + 1)
  | .rng' s m, q => G.cN s + G.cN m + 32 * cB G.Z * (min q (m.eval G.E ns) + 1)
  | .rep m e, q => G.cN m + emc G e + 32 * cB G.Z * (min q (m.eval G.E ns) + 1)
  | .app a c, q => wmcP G c₀ ns ls a q + wmcP G c₀ ns ls c (q - (a.eval G.E c₀ ns ls).length)
  | .fmap m c e, _ => G.cN m + 16 * cB G.Z + m.eval G.E ns * (bmc G c + emc G e + 32 * cB G.Z)

/-- Charge of `fullP`. -/
def wmcF (G : GPar) (c₀ ns : List ℕ) (ls : List (List ℕ)) (w : GlW) : ℕ :=
  wmcL G ns w + wmcP G c₀ ns ls w (w.eval G.E c₀ ns ls).length + 8 * cB G.Z

/-- **The machine charge of a run** (as `Gl.opc`). -/
def glmc (G : GPar) (c₀ : List ℕ) : {τ : GlTy} → List ℕ → List (List ℕ) → Gl τ → ℕ → ℕ
  | _, _, _, .gate g, _ => gmc G g
  | _, _, _, .pw e, _ => emc G e
  | _, ns, ls, .pl w, _ => wmcF G c₀ ns ls w
  | _, ns, ls, .bw p q, k =>
    glmc G c₀ ns ls p k +
      glmc G c₀ (ns ++ [((Gl.den G.E c₀ ns ls p).run k).2]) ls q (k + ((Gl.den G.E c₀ ns ls p).run k).1.length) +
      4 * cB G.Z
  | _, ns, ls, .bl p q, k =>
    glmc G c₀ ns ls p k +
      glmc G c₀ ns (ls ++ [((Gl.den G.E c₀ ns ls p).run k).2]) q (k + ((Gl.den G.E c₀ ns ls p).run k).1.length) +
      24 * cB G.Z * (((Gl.den G.E c₀ ns ls p).run k).2.length + 1)
  | _, ns, ls, .imp e q, k => G.cN e + 4 * cB G.Z + glmc G c₀ (ns ++ [e.eval G.E c₀]) ls q k
  | _, ns, ls, .cnt m c q, k =>
    G.cN m + 24 * cB G.Z + m.eval G.E ns * (bmc G c + 16 * cB G.Z) +
      glmc G c₀ (ns ++ [c.cnt G.E c₀ ns (m.eval G.E ns)]) ls q k
  | _, ns, ls, .ite c p q, k =>
    bmc G c + 2 * cB G.Z + (if c.eval G.E c₀ ns then glmc G c₀ ns ls p k else glmc G c₀ ns ls q k)
  | _, ns, ls, .mapM m b, k =>
    G.cN m + 16 * cB G.Z +
      glIterOps (fun u => Gl.den G.E c₀ (ns ++ [u]) ls b) (fun u k' => glmc G c₀ (ns ++ [u]) ls b k' + 16 * cB G.Z)
        (List.range (m.eval G.E ns)) k
  | _, ns, ls, .mapB m x b, k =>
    G.cN m + G.cN x + 24 * cB G.Z +
      glIterOps (fun q => Gl.den G.E c₀ (ns ++ [q, glBit (x.eval G.E ns) q]) ls b)
        (fun q k' => glmc G c₀ (ns ++ [q, glBit (x.eval G.E ns) q]) ls b k' + 24 * cB G.Z)
        (List.range (m.eval G.E ns)) k
  | _, ns, ls, .foldM m i b, k =>
    wmcF G c₀ ns ls i + G.cN m + 16 * cB G.Z +
      glFoldOps (fun acc u => Gl.den G.E c₀ (ns ++ [u]) (ls ++ [acc]) b)
        (fun acc u k' => glmc G c₀ (ns ++ [u]) (ls ++ [acc]) b k' +
          24 * cB G.Z * (((Gl.den G.E c₀ (ns ++ [u]) (ls ++ [acc]) b).run k').2.length + 1) + 8 * cB G.Z)
        (List.range (m.eval G.E ns)) (i.eval G.E c₀ ns ls) k +
      24 * cB G.Z * (((Gl.den G.E c₀ ns ls (.foldM m i b)).run k).2.length + 1)
  | _, ns, ls, .red _ w, _ => wmcF G c₀ ns ls w + 80 * cB G.Z * ((w.eval G.E c₀ ns ls).length + 1)
  | _, ns, ls, .addC xs ys c, _ =>
    wmcL G ns xs + wmcL G ns ys +
      wmcP G c₀ ns ls xs (min (xs.eval G.E c₀ ns ls).length (ys.eval G.E c₀ ns ls).length) +
      wmcP G c₀ ns ls ys (min (xs.eval G.E c₀ ns ls).length (ys.eval G.E c₀ ns ls).length) + emc G c +
      160 * cB G.Z * (min (xs.eval G.E c₀ ns ls).length (ys.eval G.E c₀ ns ls).length + 1)
  | _, ns, ls, .notL xs, _ => wmcF G c₀ ns ls xs + 48 * cB G.Z * ((xs.eval G.E c₀ ns ls).length + 1)

/-! ## Relations and the node specification -/

/-- The numbers and the wire lists below `2^Z` (list lengths too). -/
def VB (Z : ℕ) (ns : List ℕ) (ls : List (List ℕ)) : Prop :=
  (∀ x ∈ ns, x < 2 ^ Z) ∧ ∀ l ∈ ls, l.length < 2 ^ Z ∧ ∀ x ∈ l, x < 2 ^ Z

/-- **The machine holds the run's context**: the environment, `c₀`, `ns`, `ls`, the gate store. -/
structure GInv (Y : GLay) (G : GPar) (c₀ ns : List ℕ) (ls : List (List ℕ)) (k0 : ℕ) (gs : List Gt) (s : St) :
    Prop where
  env : EnvAt s Y.g Y.T G.E
  c0 : CtxAt s (Y.tb 0) c₀
  nsC : CtxAt s (Y.ns 0) ns
  lsC : ∀ jj < ls.length, s.reg (Y.LL jj) = ((ls.getD jj []).length : ℤ) ∧ LStore s (Y.LA jj) 0 (ls.getD jj [])
  store : GStore s Y.GA k0 gs
  rk : s.reg Y.RK = (k0 + gs.length : ℕ)

/-- **The result** of a node of depth `d`: a wire in `WR d`, a list in `OA d` (length in `OL d`). -/
def GRes (Y : GLay) (d : ℕ) : (τ : GlTy) → τ.den → St → Prop
  | .w, v, s => s.reg (Y.WR d) = (v : ℤ)
  | .l, v, s => s.reg (Y.OL d) = (v.length : ℤ) ∧ LStore s (Y.OA d) 0 v

/-- The result's values below `2^Z`. -/
def RB (Z : ℕ) : (τ : GlTy) → τ.den → Prop
  | .w, v => v < 2 ^ Z
  | .l, v => v.length < 2 ^ Z ∧ ∀ x ∈ v, x < 2 ^ Z

/-- **The registers a node at `(n, j, d)` keeps**: the caller's, `ns` below `n`, the list lengths below `j`,
the results of the lower depths, `c₀`, the scratch of the lower depths. -/
def KeptR (Y : GLay) (n j d r : ℕ) : Prop :=
  r < Y.b ∨ (Y.ns 0 ≤ r ∧ r < Y.ns n) ∨ (Y.LL 0 ≤ r ∧ r < Y.LL j) ∨ (Y.OL 0 ≤ r ∧ r < Y.OL d) ∨
    (Y.WR 0 ≤ r ∧ r < Y.WR d) ∨ (Y.tb 0 ≤ r ∧ r < Y.tb Y.L0) ∨ (Y.S 0 0 ≤ r ∧ r < Y.S d 0)

/-- **The arrays a node at `(j, d)` keeps**: the caller's, the lists below `j`, the result and operand arrays
of the lower depths. -/
def KeptA (Y : GLay) (j d A : ℕ) : Prop :=
  A < Y.a ∨ (Y.LA 0 ≤ A ∧ A < Y.LA j) ∨ (Y.OA 0 ≤ A ∧ A < Y.OA d) ∨ (Y.XA 0 ≤ A ∧ A < Y.XA d) ∨
    (Y.YA 0 ≤ A ∧ A < Y.YA d)

/-- **The frame of a node** at `(n, j, d)`: the kept registers and arrays, and the tape. -/
def GFr (Y : GLay) (n j d : ℕ) (s s' : St) : Prop :=
  (∀ r, KeptR Y n j d r → s'.reg r = s.reg r) ∧ (∀ A, KeptA Y j d A → s'.arr A = s.arr A) ∧ s'.out = s.out

/-- **The specification of a node** `p` at `(n, j, d)`: from a state holding the run's context, the code
appends the gates of `p.den` to the store, leaves its result (values below `2^Z`), keeps the frame, at a cost
of at most the machine charge. -/
def GSpec (Y : GLay) (G : GPar) {τ : GlTy} (p : Gl τ) (n j d : ℕ) : Prop :=
  n + p.sz ≤ Y.D → j + p.sz ≤ Y.D → d + p.sz ≤ Y.D →
  ∀ (c₀ ns : List ℕ) (ls : List (List ℕ)) (k0 : ℕ) (gs : List Gt) (s : St),
    c₀.length = Y.L0 → ns.length = n → ls.length = j →
    glOk G c₀ ns ls p (k0 + gs.length) → VB G.Z ns ls →
    k0 + gs.length + ((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).1.length < 2 ^ G.Z →
    GInv Y G c₀ ns ls k0 gs s →
    GInv Y G c₀ ns ls k0 (gs ++ ((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).1) ((code Y p n j d).run s).val ∧
      GRes Y d τ ((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).2 ((code Y p n j d).run s).val ∧
      RB G.Z τ ((Gl.den G.E c₀ ns ls p).run (k0 + gs.length)).2 ∧
      GFr Y n j d s ((code Y p n j d).run s).val ∧
      ((code Y p n j d).run s).cost ≤ glmc G c₀ ns ls p (k0 + gs.length)

end GLM

end D11G

end IBC

end LinearQuerySynthesis
