import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.ToolB
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.DefsV
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false

/-!
# The argument lists of a Boolean block, read from the word rows through `vm`

The argument lists are the templates `YGen.AT` (six constructors: `nil`, `one`, `app`, `ofFn`, `loop`,
`loopIf`). This file gives, in the layout (`F1bW1l.Lay`, `Fx`, `CS`: the context in `CB + ·`, four scratch
registers per depth from `SB`, the calls from `BB`), shared by the shared (two-width) compilers:

* `codeAT Y A rp a L d`: the machine code that evaluates the argument template `a` (number templates through the
 F1a program `Y.PN`, the `loopIf` condition through `Y.PZ`), reads each argument's wire from the word rows in
 array `1` through the variable map in array `2` (stored by differences, `vm i - i`), and appends the wires to
 array `A` at the position held in register `rp`;
* `ATSpec`: its specification (`NodeA`): array `A` holds `awOf F cs (a.eval F.E ctx)` from the position `p` on and
 is unchanged elsewhere, `rp` advances to `p + |args|`, the registers of the caller and of the lower depths, every
 other array and the tape are kept, within `KA KN KZ · szAT a · (AT.ob a + 1) · cB F.Z` (the size and
 operation count of the argument template, the traffic share of `F1bVYw`).

The hypotheses are the minimal ones (`HypA`: the F1a programs and the layout numbers; `AtIn`: the environment,
`W`, `z0`, the rows and the variable map; `CsOK`: `z0`, the row wires and `(nv + 1)(W + 1)` below `2^Z`), with
bridges from `Rel`/`Hyp` and `RelV`/`HypV` (`ATBridge.lean`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace F1bW1l

namespace ATY

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i Refined.YGen

/-! ## The value: argument wires -/

/-- **The argument wires** of an argument list in the compile state `cs`: argument `(x, q)` is wire `q` of the
word of the register `cs.vm x`, the constant-`0` wire `F.z0` past the word. -/
def awOf (F : Fx) (cs : CS) (args : List (ℕ × ℕ)) : List ℕ :=
  args.map fun pr => (cs.R (cs.vm pr.1)).getD pr.2 F.z0

/-! ## Machine relations -/

/-- **The list `ws` is written into array `A` from `o`**; the rest of array `A` is unchanged. -/
def WrA (A o : ℕ) (ws : List ℕ) (s s' : St) : Prop :=
  (∀ i < ws.length, s'.arr A (o + i) = ((ws.getD i 0 : ℕ) : ℤ)) ∧
    ∀ x, (x < o ∨ o + ws.length ≤ x) → s'.arr A x = s.arr A x

/-- **The frame of an argument node at context length `L` and depth `d`**: the registers below `CB + L` and the
scratch registers of the depths below `d` are kept except the position register `rp`; every array other than `A`
and the tape are unchanged. -/
def KeepA (Y : Lay) (A rp L d : ℕ) (s s' : St) : Prop :=
  (∀ j < Y.BB, j ≠ rp → (j < Y.CB + L ∨ (Y.SB ≤ j ∧ j < Y.SB + 4 * d)) → s'.reg j = s.reg j) ∧
    (∀ B, B ≠ A → s'.arr B = s.arr B) ∧ s'.out = s.out

/--
 **What an argument node reads**: the environment, the word width `W` in `b + 1`, the wire `z0` in `b + 2`,
the word rows in array `1` and the variable map in array `2` (`Rel`, the parts read).
-/
structure AtIn (Y : Lay) (F : Fx) (cs : CS) (s : St) : Prop where
  env : EnvAt s Y.g Y.T F.E
  rW : s.reg (Y.b + 1) = F.W
  rz0 : s.reg (Y.b + 2) = F.z0
  rows : Rows s F.W cs.nv cs.R
  vm : ∀ i, s.arr 2 i = (cs.vm i : ℤ) - i

/-- **The numbers of the compile state below `2^Z`**: `z0`, the wires of the rows, and the word positions. -/
structure CsOK (F : Fx) (cs : CS) : Prop where
  z0 : F.z0 < 2 ^ F.Z
  wires : ∀ l < cs.nv, ∀ w ∈ cs.R l, w < 2 ^ F.Z
  room : (cs.nv + 1) * (F.W + 1) < 2 ^ F.Z

/--
 **The hypotheses of the argument code**: the F1a programs (`F1aNE`, `F1aZE`: the copies of the proved
`F1a_NE_sz`, `F1a_ZE_sz`) and the numbers of the layout (`Hyp` without the instruction layer).
-/
structure HypA (Y : Lay) (F : Fx) (KN KZ : ℕ) : Prop where
  pn : F1aNE Y.PN KN
  pz : F1aZE Y.PZ KZ
  fr : Y.BB + Y.AA < 2 ^ F.Z
  tabOK : F.E.TabOK
  ga : Y.g + 2 + 2 * Y.T ≤ Y.a
  g3 : 3 ≤ Y.g
  b8 : 8 ≤ Y.b

/-- **The output array**: not the word rows (`1`), not the variable map (`2`), not an environment array. -/
def ArrOK (Y : Lay) (F : Fx) (A : ℕ) : Prop :=
  A ≠ 1 ∧ A ≠ 2 ∧ (A < Y.g ∨ Y.g + 2 + 2 * Y.T ≤ A) ∧ A < 2 ^ F.Z

/-- **The position register** of a node at depth `d`: below the context (not `W`, `z0`), or a scratch register
of a lower depth. -/
def RpOK (Y : Lay) (rp d : ℕ) : Prop :=
  (rp < Y.CB ∧ rp ≠ Y.b + 1 ∧ rp ≠ Y.b + 2) ∨ (Y.SB ≤ rp ∧ rp < Y.SB + 4 * d)

/-- **A node appends `ws`**: from a state reading the compile state `cs` with the context `ctx` and the position
`p` in `rp`, the program writes `ws` into array `A` from `p`, advances `rp` to `p + |ws|`, keeps the frame, at a
cost of at most `C`. -/
def NodeA (Y : Lay) (F : Fx) (cs : CS) (A rp L d : ℕ) (P : Prog) (ctx ws : List ℕ) (C : ℕ) : Prop :=
  ∀ (s : St) (p : ℕ), AtIn Y F cs s → CtxAt s Y.CB ctx → s.reg rp = (p : ℤ) → p + ws.length < 2 ^ F.Z →
    WrA A p ws s (P.run s).val ∧ (P.run s).val.reg rp = ((p + ws.length : ℕ) : ℤ) ∧
      KeepA Y A rp L d s (P.run s).val ∧ (P.run s).cost ≤ C

/-- The traffic constant of the argument code. -/
def KA (KN KZ : ℕ) : ℕ := 2 * KN + 2 * KZ + 128

/-- **The specification of an argument template node** at context length `L` and depth `d`: for every context
`ctx` (bounded by `bctx`) and compile state `cs` whose variable map sends every argument variable to a compiled
register, the code appends the argument wires `awOf F cs (a.eval F.E ctx)` within
`Kx · szAT a · (AT.ob a + 1) · cB F.Z`. -/
def ATSpec (Y : Lay) (F : Fx) (Kx A rp : ℕ) (a : AT) (L d : ℕ) (P : Prog) : Prop :=
  L + d + szAT a ≤ Y.D → RpOK Y rp d →
    ∀ (ctx bctx : List ℕ) (cs : CS), ctx.length = L → Bnd ctx bctx → atLtV F.E F.Z ctx a → CsOK F cs →
      (∀ pr ∈ a.eval F.E ctx, cs.vm pr.1 < cs.nv) →
      NodeA Y F cs A rp L d P ctx (awOf F cs (a.eval F.E ctx)) (Kx * szAT a * (a.ob F.E bctx + 1) * cB F.Z)

/-! ## The code -/

/-- **One argument `(x, q)`** at context length `L` and depth `d`: `x` and `q` by F1a; `vm x` from array `2`;
the wire `R (vm x)[q]` from array `1` at `vm x · W + q` if `q < W`, else `z0`; stored at `A[rp]`, `rp += 1`.
Scratch: `SL d` (variable, register, wire), `SC d` (difference, test), `ST d` (bit). -/
def pairP (Y : Lay) (A rp L d : ℕ) (x q : NE) : Prog :=
  .seq (Y.callN L x (Y.SL d)) (.seq (rdA (Y.SC d) 2 (Y.SL d)) (.seq (opr .add (Y.SL d) (Y.SC d) (Y.SL d))
    (.seq (Y.callN L q (Y.ST d)) (.seq (opr .lt (Y.SC d) (Y.ST d) (Y.b + 1))
      (.seq (.ite (.reg (Y.SC d))
          (.seq (opr .mul (Y.SL d) (Y.SL d) (Y.b + 1)) (.seq (opr .add (Y.SL d) (Y.SL d) (Y.ST d))
            (rdA (Y.SL d) 1 (Y.SL d))))
          (mv (Y.SL d) (Y.b + 2)))
        (.seq (wrA A rp (Y.SL d)) (opi .add rp rp 1)))))))

/-- **A conditional body** at context length `L` and depth `d`: the integer template `c` by F1a into `SL d`,
`ST d := [c = 1]`, the body if it holds. -/
def ifP (Y : Lay) (L d : ℕ) (c : ZE) (body : Prog) : Prog :=
  .seq (Y.callZ L c (Y.SL d)) (.seq (opi .eq (Y.ST d) (Y.SL d) 1) (.ite (.reg (Y.ST d)) body .skip))

/--
 **The code of an argument template** at context length `L` and depth `d`: the arguments in order, the loops
by `loopP` (count in `SC d`, loop variable in `CB + L`, body at `(L + 1, d + 1)`).
-/
def codeAT (Y : Lay) (A rp : ℕ) : AT → ℕ → ℕ → Prog
  | .nil, _, _ => .skip
  | .one x q, L, d => pairP Y A rp L d x q
  | .app a c, L, d => .seq (codeAT Y A rp a L d) (codeAT Y A rp c L d)
  | .ofFn k x q, L, d => Y.loopP L d k (pairP Y A rp (L + 1) (d + 1) x q)
  | .loop k a, L, d => Y.loopP L d k (codeAT Y A rp a (L + 1) (d + 1))
  | .loopIf k c a, L, d => Y.loopP L d k (ifP Y (L + 1) (d + 1) c (codeAT Y A rp a (L + 1) (d + 1)))

end ATY

end F1bW1l

end IBC

end LinearQuerySynthesis
