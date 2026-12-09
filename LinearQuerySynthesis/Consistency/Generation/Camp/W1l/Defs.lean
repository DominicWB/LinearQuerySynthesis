import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Inv
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Stmt

set_option autoImplicit false

/-! # Definitions of the template compiler -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

/-! ## Dependency statements (verbatim copies) -/

/--  the size of a natural-number template (verbatim copy of `IBC.neSz`). -/
def neSz : NE → ℕ
  | .lit _ => 1
  | .prm i => i.size + 1
  | .lv _ => 1
  | .tab _ i => neSz i + 1
  | .add x y => neSz x + neSz y + 1
  | .sub x y => neSz x + neSz y + 1
  | .mul x y => neSz x + neSz y + 1
  | .div x y => neSz x + neSz y + 1
  | .mod x y => neSz x + neSz y + 1
  | .min x y => neSz x + neSz y + 1
  | .ite _ x y a b => neSz x + neSz y + neSz a + neSz b + 1

/--  the size of an integer template (verbatim copy of `IBC.zeSz`). -/
def zeSz : ZE → ℕ
  | .ofN a => neSz a
  | .prm i => i.size + 1
  | .tab _ i => neSz i + 1
  | .add x y => zeSz x + zeSz y + 1
  | .sub x y => zeSz x + zeSz y + 1
  | .mul x y => zeSz x + zeSz y + 1
  | .ite _ x y a b => neSz x + neSz y + zeSz a + zeSz b + 1

/--
 The body of `F1a_NE_sz` (proved there with `K = 12`) with the frame its proof gives (`TmplM.Ev`:
registers below `b` kept, every array and the tape unchanged) in place of `Keeps b a 0 0`.
-/
def F1aNE (P : ℕ → ℕ → ℕ → NE → ℕ → ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ (g T L : ℕ) (t : NE) (c b a : ℕ), c + L ≤ b → g + 2 + 2 * T ≤ a → 2 ≤ g →
    ∀ (Z : ℕ) (E : Env) (ctx : List ℕ), ctx.length = L → b + a < 2 ^ Z → t.Lt E ctx Z →
      Sim (fun s => EnvAt s g T E ∧ CtxAt s c ctx) (P g T L t c b a) (t.evalC E ctx)
        (fun x s s' => s'.reg b = x ∧ (∀ j < b, s'.reg j = s.reg j) ∧ s'.arr = s.arr ∧ s'.out = s.out)
        (fun _ => K * neSz t * (cB Z + (neSz t).size))

/--  The body of `F1a_ZE_sz`, with the same frame as `F1aNE`. -/
def F1aZE (P : ℕ → ℕ → ℕ → ZE → ℕ → ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ (g T L : ℕ) (t : ZE) (c b a : ℕ), c + L ≤ b → g + 2 + 2 * T ≤ a → 2 ≤ g →
    ∀ (Z : ℕ) (E : Env) (ctx : List ℕ), ctx.length = L → b + a < 2 ^ Z → t.Lt E ctx Z →
      Sim (fun s => EnvAt s g T E ∧ CtxAt s c ctx) (P g T L t c b a) (t.evalC E ctx)
        (fun x s s' => s'.reg b = x ∧ (∀ j < b, s'.reg j = s.reg j) ∧ s'.arr = s.arr ∧ s'.out = s.out)
        (fun _ => K * zeSz t * (cB Z + (zeSz t).size))

/--  the per-kind read condition (verbatim copy of `IBC.B2.Reads`). -/
def Reads (Z : ℕ) : XK → ℕ → ℕ → ℕ → Prop
  | .cst, _, _, _ => True
  | .add, i, j, m => i < m ∧ j < m
  | .sub, i, j, m => i < m ∧ j < m
  | .mul, i, j, m => i < m ∧ j < m
  | .sar, i, j, m => i < m ∧ j < 2 ^ Z
  | .div, i, j, m => i < m ∧ j < m
  | .sqrt, i, _, m => i < m

/--  the rows-read-have-width-`W` condition (verbatim copy of `IBC.B2.RowsW`). -/
def RowsW (W : ℕ) (R : ℕ → List ℕ) : XK → ℕ → ℕ → Prop
  | .cst, _, _ => True
  | .add, i, j => (R i).length = W ∧ (R j).length = W
  | .sub, i, j => (R i).length = W ∧ (R j).length = W
  | .mul, i, j => (R i).length = W ∧ (R j).length = W
  | .sar, i, _ => (R i).length = W
  | .div, i, j => (R i).length = W ∧ (R j).length = W
  | .sqrt, i, _ => (R i).length = W

/--  the instruction layer (verbatim copy of `IBC.B2.B2R`). -/
def B2R (P : XK → ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ κ b a, 2 ≤ a →
    ∀ (Z v W z0 z1 k m i j : ℕ) (c : ℤ) (R : ℕ → List ℕ), Reads Z κ i j m →
      b + a < 2 ^ Z → (m + 2) * (W + 1) < 2 ^ Z → c.natAbs < 2 ^ Z → W < Z →
      z0 < 2 ^ Z → z1 < 2 ^ Z → (∀ l < m, ∀ x ∈ R l, x < 2 ^ Z) →
      k + (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.1.length < 2 ^ Z →
      (RowsW W R κ i j → (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.2.length = W) ∧
      Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = W ∧ s.reg (b + 2) = z0 ∧
          s.reg (b + 3) = z1 ∧ s.reg (b + 4) = 2 ^ W ∧ s.reg (b + 5) = m ∧ s.reg (b + 6) = i ∧
          s.reg (b + 7) = j ∧ s.reg (b + 8) = c ∧ Rows s W m R)
        (P κ b a) (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)) Prod.fst (m * W) Prod.snd
        (K * ((GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.1.length + W + 1) * (v + cB Z))

/-! ## Layout, parameters, compile state -/

/-- **The static layout**: environment arrays `g, …`, frame `(b, a)`, the scratch depth `D`, and the
programs of the dependencies (F1a for `NE`, `ZE`; B2). -/
structure Lay where
  g : ℕ
  T : ℕ
  b : ℕ
  a : ℕ
  D : ℕ
  PN : ℕ → ℕ → ℕ → NE → ℕ → ℕ → ℕ → Prog
  PZ : ℕ → ℕ → ℕ → ZE → ℕ → ℕ → ℕ → Prog
  PB : XK → ℕ → ℕ → Prog

namespace Lay

variable (Y : Lay)

/-- Loop variables (the template context) in registers `CB, CB + 1, …`. -/
def CB : ℕ := Y.b + 8
/-- Scratch registers, four per depth, from `SB`. -/
def SB : ℕ := Y.b + 8 + Y.D
/-- The result register of depth `d`. -/
def SR (d : ℕ) : ℕ := Y.SB + 4 * d
/-- The second scratch register of depth `d` (left operand, accumulator). -/
def SL (d : ℕ) : ℕ := Y.SB + 4 * d + 1
/-- The third scratch register of depth `d` (loop count). -/
def SC (d : ℕ) : ℕ := Y.SB + 4 * d + 2
/-- The fourth scratch register of depth `d` (temporary, backward counter). -/
def ST (d : ℕ) : ℕ := Y.SB + 4 * d + 3
/-- The base register of the dependency calls (F1a, B2). -/
def BB : ℕ := Y.b + 8 + 5 * Y.D
/-- The array frame of the dependency calls; arrays `a + d` (`d < D`) are the stacks of `sumE`. -/
def AA : ℕ := Y.a + Y.D

end Lay

/-- **The run-time parameters**: width `Z`, the emission context, the environment, the word width, the
constant wires and the variable shift. -/
structure Fx where
  Z : ℕ
  v : ℕ
  kr : ℕ
  B : ℕ
  tab : ℕ → ℕ
  e : Bool
  E : Env
  W : ℕ
  z0 : ℕ
  z1 : ℕ
  sh : ℕ

/-- **The compile state**: next wire, word table, variable map, next variable, next register. -/
structure CS where
  k : ℕ
  R : ℕ → List ℕ
  vm : ℕ → ℕ
  t : ℕ
  nv : ℕ

/-- The gate compile of an instruction list from a compile state. -/
def CS.wc (F : Fx) (cs : CS) (is : List XIns) : Cnt (List Gt × (ℕ → List ℕ)) :=
  GenX.xcompWC F.W F.z0 F.z1 (2 ^ F.W) cs.k cs.R cs.nv is

/-- The compile state after the instructions `is` (variables unchanged). -/
def CS.adv (F : Fx) (cs : CS) (is : List XIns) : CS :=
  ⟨cs.k + (cs.wc F is).val.1.length, (cs.wc F is).val.2, cs.vm, cs.t, cs.nv + is.length⟩

/-- The instructions of a word expression compiled from a compile state (no let-binding). -/
def CS.ins (cs : CS) (w : WExp) : List XIns := (compEC cs.vm w cs.nv).val.1.map XIns.w

/-- The register of the value of a word expression compiled from a compile state. -/
def CS.res (cs : CS) (w : WExp) : ℕ := (compEC cs.vm w cs.nv).val.2.1

/-- The compile state after a word expression (no let-binding). -/
def CS.nextE (F : Fx) (cs : CS) (w : WExp) : CS := cs.adv F (cs.ins w)

/--  The counted compile of an entry list from a compile state (`compC`). -/
def CS.cc (F : Fx) (cs : CS) (xs : List XE) :
    Cnt ((List Gt × (ℕ → List ℕ)) × (List XIns × (ℕ → ℕ))) :=
  compC xs F.W F.z0 F.z1 (2 ^ F.W) cs.k cs.R cs.vm cs.t cs.nv

/-- The compile state after compiling the entries `xs`. -/
def CS.next (F : Fx) (cs : CS) (xs : List XE) : CS :=
  ⟨cs.k + (cs.cc F xs).val.1.1.length, (cs.cc F xs).val.1.2, (cs.cc F xs).val.2.2, cs.t + xs.length,
    cs.nv + (cs.cc F xs).val.2.1.length⟩

/-- The entries of a program template (shifted). -/
def ent (F : Fx) (q : RT.XP) (ctx : List ℕ) : List XE := (q.eval F.E ctx).map (XE.shift F.sh)

/-- The entry of an entry template (shifted). -/
def xent (F : Fx) (x : RT.XT) (ctx : List ℕ) : XE := (x.eval F.E ctx).shift F.sh

/-- The word expression of an expression template (shifted). -/
def wex (F : Fx) (x : RT.RE) (ctx : List ℕ) : WExp := (x.eval F.E ctx).shift F.sh

/-! ## Relations -/

/-- **The machine holds the compile state.** -/
structure Rel (Y : Lay) (F : Fx) (cs : CS) (s : St) : Prop where
  ectx : ECtx F.Z s F.v F.kr F.B F.tab F.e
  env : EnvAt s Y.g Y.T F.E
  rk : s.reg Y.b = cs.k
  rW : s.reg (Y.b + 1) = F.W
  rz0 : s.reg (Y.b + 2) = F.z0
  rz1 : s.reg (Y.b + 3) = F.z1
  rpW : s.reg (Y.b + 4) = 2 ^ F.W
  rt : s.reg (Y.b + 5) = cs.t
  rnv : s.reg (Y.b + 6) = cs.nv
  rsh : s.reg (Y.b + 7) = F.sh
  rows : Rows s F.W cs.nv cs.R
  vm : ∀ i, s.arr 2 i = (cs.vm i : ℤ) - i

/-- **The pure invariant of a compile state**: compiled variables in compiled registers, the wires of the
rows and the constant wires below `k`. -/
structure Good (F : Fx) (cs : CS) : Prop where
  vm : ∀ u < cs.t, cs.vm u < cs.nv
  below : ∀ l < cs.nv, ∀ x ∈ cs.R l, x < cs.k
  z0 : F.z0 < cs.k
  z1 : F.z1 < cs.k

/-- **Room**: the compile state's numbers stay below `2^Z`. -/
def Fit (F : Fx) (cs : CS) : Prop := cs.k + (cs.nv + 2) * (F.W + 1) < 2 ^ F.Z ∧ cs.t < 2 ^ F.Z

/-- **The frame of a node** at context length `L` and depth `d`: registers below `b`, the context, the
scratch registers of the lower depths and the arrays below `a + d` other than `1`, `2` are kept. -/
def Fr (Y : Lay) (L d : ℕ) (s s' : St) : Prop :=
  (∀ j < Y.b, s'.reg j = s.reg j) ∧ (∀ j < L, s'.reg (Y.CB + j) = s.reg (Y.CB + j)) ∧
    (∀ j < 4 * d, s'.reg (Y.SB + j) = s.reg (Y.SB + j)) ∧
    ∀ A < Y.a + d, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A

/-- The word store changes only on the rows `[n, n')`. -/
def Win (W n n' : ℕ) (s s' : St) : Prop := ∀ x, (x < n * W ∨ n' * W ≤ x) → s'.arr 1 x = s.arr 1 x

/-- The tape of a gate list under the parameters. -/
def tp (F : Fx) (gs : List Gt) : List Bool := tapeOf F.e F.v F.kr F.B F.tab gs

/-! ## The machine instructions used -/

/-- `d := x` (registers). -/
def mv (d x : ℕ) : Prog := .ins (.mov (.reg d) (.reg x))
/-- `d := k`. -/
def mvi (d : ℕ) (k : ℤ) : Prog := .ins (.mov (.reg d) (.imm k))
/-- `d := o x y` (registers). -/
def opr (o : Op) (d x y : ℕ) : Prog := .ins (.op o (.reg d) (.reg x) (.reg y))
/-- `d := o x k`. -/
def opi (o : Op) (d x : ℕ) (k : ℤ) : Prog := .ins (.op o (.reg d) (.reg x) (.imm k))
/-- `d := A[r]`. -/
def rdA (d A r : ℕ) : Prog := .ins (.mov (.reg d) (.idx A r))
/-- `A[r] := x`. -/
def wrA (A r x : ℕ) : Prog := .ins (.mov (.idx A r) (.reg x))

/-- Load the registers `xs` into `B + o, B + o + 1, …`. -/
def ldN (B : ℕ) : List ℕ → ℕ → Prog
  | [], _ => .skip
  | x :: xs, o => .seq (mv (B + o) x) (ldN B xs (o + 1))

/-- The machine comparison of a template comparison. -/
def cmpOp : Cmp → Op
  | .lt => .lt
  | .le => .le
  | .eq => .eq

namespace Lay

variable (Y : Lay)

/-- Evaluate the number template `e` (context length `L`) into register `r`. -/
def callN (L : ℕ) (e : NE) (r : ℕ) : Prog := .seq (Y.PN Y.g Y.T L e Y.CB Y.BB Y.AA) (mv r Y.BB)

/-- Evaluate the integer template `e` (context length `L`) into register `r`. -/
def callZ (L : ℕ) (e : ZE) (r : ℕ) : Prog := .seq (Y.PZ Y.g Y.T L e Y.CB Y.BB Y.AA) (mv r Y.BB)

/-- **One instruction of kind `κ`** with operands from registers `ri`, `rj`, `rc`: its gates and its row
(B2 at base `BB`), the next wire, the register index of the result into `rd`, and the next register. -/
def callB (κ : XK) (ri rj rc rd : ℕ) : Prog :=
  .seq (ldN Y.BB [Y.b, Y.b + 1, Y.b + 2, Y.b + 3, Y.b + 4, Y.b + 6, ri, rj, rc] 0)
    (.seq (Y.PB κ Y.BB Y.AA) (.seq (mv Y.b Y.BB) (.seq (mv rd (Y.b + 6)) (opi .add (Y.b + 6) (Y.b + 6) 1))))

/-- `rd := vm (reg ri)`: the stored difference plus the index. -/
def rdVM (rd ri tmp : ℕ) : Prog := .seq (rdA tmp 2 ri) (opr .add rd tmp ri)

/-- Bind the next variable to the register index held in `r`: `vm t := r`, `t := t + 1`. -/
def setVM (r tmp : ℕ) : Prog :=
  .seq (opr .sub tmp r (Y.b + 5)) (.seq (wrA 2 (Y.b + 5) tmp) (opi .add (Y.b + 5) (Y.b + 5) 1))

/-- A two-way branch on a comparison of two number templates. -/
def iteP (L d : ℕ) (c : Cmp) (x y : NE) (P Q : Prog) : Prog :=
  .seq (Y.callN L x (Y.SL d)) (.seq (Y.callN L y (Y.SC d))
    (.seq (opr (cmpOp c) (Y.ST d) (Y.SL d) (Y.SC d)) (.ite (.reg (Y.ST d)) P Q)))

/-- A loop over `u < m` with the loop variable in the context register `CB + L`. -/
def loopP (L d : ℕ) (m : NE) (body : Prog) : Prog :=
  .seq (Y.callN L m (Y.SC d)) (.seq (mvi (Y.CB + L) 0)
    (.rep (.reg (Y.SC d)) (.seq body (opi .add (Y.CB + L) (Y.CB + L) 1))))

/-- A binary node: left operand, saved; right operand; the instruction. -/
def binP (κ : XK) (d : ℕ) (P Q : Prog) : Prog :=
  .seq P (.seq (mv (Y.SL d) (Y.SR (d + 1))) (.seq Q (Y.callB κ (Y.SL d) (Y.SR (d + 1)) (Y.SL d) (Y.SR d))))

/-- The left-nested sum: the constant `0`, then for each term its code and one addition into the
accumulator. -/
def sumFP (L d : ℕ) (m : NE) (body : Prog) : Prog :=
  .seq (Y.callN L m (Y.SC d)) (.seq (mvi (Y.ST d) 0) (.seq (Y.callB .cst (Y.ST d) (Y.ST d) (Y.ST d) (Y.SL d))
    (.seq (mvi (Y.CB + L) 0) (.seq (.rep (.reg (Y.SC d)) (.seq body
      (.seq (Y.callB .add (Y.SL d) (Y.SR (d + 1)) (Y.SL d) (Y.SL d)) (opi .add (Y.CB + L) (Y.CB + L) 1))))
      (mv (Y.SR d) (Y.SL d))))))

/-- The right-nested sum: the terms (result registers pushed on the stack array `a + d`), the constant `0`,
then the additions from the last term back to the first. -/
def sumEP (L d : ℕ) (m : NE) (body : Prog) : Prog :=
  .seq (Y.callN L m (Y.SC d)) (.seq (mvi (Y.CB + L) 0)
    (.seq (.rep (.reg (Y.SC d)) (.seq body (.seq (wrA (Y.a + d) (Y.CB + L) (Y.SR (d + 1)))
      (opi .add (Y.CB + L) (Y.CB + L) 1))))
    (.seq (mvi (Y.ST d) 0) (.seq (Y.callB .cst (Y.ST d) (Y.ST d) (Y.ST d) (Y.SL d))
      (.seq (.rep (.reg (Y.SC d)) (.seq (opr .monus (Y.SR d) (Y.SC d) (Y.ST d))
        (.seq (opi .monus (Y.SR d) (Y.SR d) 1) (.seq (rdA (Y.SR d) (Y.a + d) (Y.SR d))
          (.seq (Y.callB .add (Y.SR d) (Y.SL d) (Y.SL d) (Y.SL d)) (opi .add (Y.ST d) (Y.ST d) 1))))))
      (mv (Y.SR d) (Y.SL d)))))))

end Lay

/-! ## The compiler -/

/-- **The code of an expression template** at context length `L` and depth `d`: compiles the word
expression post-order, one B2 call per instruction, the result register index into `SR d`. -/
def codeRE (Y : Lay) : RT.RE → ℕ → ℕ → Prog
  | .var a, L, d => .seq (Y.callN L a (Y.ST d)) (.seq (opr .add (Y.ST d) (Y.ST d) (Y.b + 7))
      (Lay.rdVM (Y.SR d) (Y.ST d) (Y.SC d)))
  | .cst z, L, d => .seq (Y.callZ L z (Y.SC d)) (.seq (mvi (Y.ST d) 0)
      (Y.callB .cst (Y.ST d) (Y.ST d) (Y.SC d) (Y.SR d)))
  | .add x y, L, d => Y.binP .add d (codeRE Y x L (d + 1)) (codeRE Y y L (d + 1))
  | .sub x y, L, d => Y.binP .sub d (codeRE Y x L (d + 1)) (codeRE Y y L (d + 1))
  | .mul x y, L, d => Y.binP .mul d (codeRE Y x L (d + 1)) (codeRE Y y L (d + 1))
  | .sar x c, L, d => .seq (codeRE Y x L (d + 1)) (.seq (mv (Y.SL d) (Y.SR (d + 1)))
      (.seq (Y.callN L c (Y.SC d)) (Y.callB .sar (Y.SL d) (Y.SC d) (Y.SL d) (Y.SR d))))
  | .sumE m t, L, d => Y.sumEP L d m (codeRE Y t (L + 1) (d + 1))
  | .sumF m t, L, d => Y.sumFP L d m (codeRE Y t (L + 1) (d + 1))
  | .ite c x y a b, L, d => Y.iteP L d c x y (codeRE Y a L d) (codeRE Y b L d)
  | .letN a t, L, d => .seq (Y.callN L a (Y.CB + L)) (codeRE Y t (L + 1) d)

/-- **The code of an entry template**: compile the entry, then bind the next variable. -/
def codeXT (Y : Lay) : RT.XT → ℕ → ℕ → Prog
  | .e x, L, d => .seq (codeRE Y x L d) (Y.setVM (Y.SR d) (Y.ST d))
  | .div a c, L, d => .seq (Y.callN L a (Y.SL d)) (.seq (opr .add (Y.SL d) (Y.SL d) (Y.b + 7))
      (.seq (Lay.rdVM (Y.SL d) (Y.SL d) (Y.ST d)) (.seq (Y.callN L c (Y.SC d))
        (.seq (opr .add (Y.SC d) (Y.SC d) (Y.b + 7)) (.seq (Lay.rdVM (Y.SC d) (Y.SC d) (Y.ST d))
          (.seq (Y.callB .div (Y.SL d) (Y.SC d) (Y.SL d) (Y.SR d)) (Y.setVM (Y.SR d) (Y.ST d))))))))
  | .sqrt a, L, d => .seq (Y.callN L a (Y.SL d)) (.seq (opr .add (Y.SL d) (Y.SL d) (Y.b + 7))
      (.seq (Lay.rdVM (Y.SL d) (Y.SL d) (Y.ST d))
        (.seq (Y.callB .sqrt (Y.SL d) (Y.SL d) (Y.SL d) (Y.SR d)) (Y.setVM (Y.SR d) (Y.ST d)))))
  | .ite c x y a b, L, d => Y.iteP L d c x y (codeXT Y a L d) (codeXT Y b L d)

/-- **The code of a program template.** -/
def codeXP (Y : Lay) : RT.XP → ℕ → ℕ → Prog
  | .nil, _, _ => .skip
  | .one t, L, d => codeXT Y t L d
  | .app p q, L, d => .seq (codeXP Y p L d) (codeXP Y q L d)
  | .ofFn m t, L, d => Y.loopP L d m (codeXT Y t (L + 1) (d + 1))
  | .loop m q, L, d => Y.loopP L d m (codeXP Y q (L + 1) (d + 1))
  | .letN a q, L, d => .seq (Y.callN L a (Y.CB + L)) (codeXP Y q (L + 1) d)

/-! ## The global hypotheses and the node specifications -/

/-- **The hypotheses shared by every node**: the dependencies, and the numbers of the layout. -/
structure Hyp (Y : Lay) (F : Fx) (KN KZ KB : ℕ) : Prop where
  pn : F1aNE Y.PN KN
  pz : F1aZE Y.PZ KZ
  pb : B2R Y.PB KB
  W1 : 1 ≤ F.W
  WZ : F.W < F.Z
  fr : Y.BB + Y.AA < 2 ^ F.Z
  sh : F.sh < 2 ^ F.Z
  tabOK : F.E.TabOK
  ga : Y.g + 2 + 2 * Y.T ≤ Y.a
  g3 : 3 ≤ Y.g
  b8 : 8 ≤ Y.b

/-- The traffic constant of every node. -/
def KX (KN KZ KB : ℕ) : ℕ := 4 * KN + 4 * KZ + 2 * KB + 4096

/-- **The specification of an expression node**: from a state holding `cs`, the code compiles the word
expression `wex F x ctx` (no let-binding), leaves the register of its value in `SR d`, appends the tape of
its gates, keeps the frame, at the counted cost of the template evaluation and of the gate compile plus the
traffic. -/
def RESpec (Y : Lay) (F : Fx) (Kx : ℕ) (x : RT.RE) (L d : ℕ) (P : Prog) : Prop :=
  L + d + szRE x ≤ Y.D →
  ∀ (ctx bctx : List ℕ) (cs : CS) (s : St), ctx.length = L → Bnd ctx bctx → x.Lt F.E F.Z ctx →
    (wex F x ctx).VarsLt cs.t → Good F cs → Fit F (cs.nextE F (wex F x ctx)) → Rel Y F cs s →
    CtxAt s Y.CB ctx →
    Rel Y F (cs.nextE F (wex F x ctx)) (P.run s).val ∧ Good F (cs.nextE F (wex F x ctx)) ∧
    (P.run s).val.reg (Y.SR d) = cs.res (wex F x ctx) ∧
    (P.run s).val.out = s.out ++ tp F (cs.wc F (cs.ins (wex F x ctx))).val.1 ∧ Fr Y L d s (P.run s).val ∧
    Win F.W cs.nv (cs.nextE F (wex F x ctx)).nv s (P.run s).val ∧
    (P.run s).cost ≤ (x.evalC F.E F.sh ctx).cost + (cs.wc F (cs.ins (wex F x ctx))).cost +
      Kx * (szRE x * (x.ob F.E bctx + 1) + (cs.wc F (cs.ins (wex F x ctx))).val.1.length +
        (cs.ins (wex F x ctx)).length * (F.W + 1)) * (F.v + cB F.Z)

/-- **The specification of an entry node**: as `XPSpec` for the one entry `xent F x ctx`. -/
def XTSpec (Y : Lay) (F : Fx) (Kx : ℕ) (x : RT.XT) (L d : ℕ) (P : Prog) : Prop :=
  L + d + szXT x ≤ Y.D →
  ∀ (ctx bctx : List ℕ) (cs : CS) (s : St), ctx.length = L → Bnd ctx bctx → x.Lt F.E F.Z ctx →
    XLetsOK [xent F x ctx] cs.t → Good F cs → Fit F (cs.next F [xent F x ctx]) → Rel Y F cs s →
    CtxAt s Y.CB ctx →
    Rel Y F (cs.next F [xent F x ctx]) (P.run s).val ∧ Good F (cs.next F [xent F x ctx]) ∧
    (P.run s).val.out = s.out ++ tp F (cs.cc F [xent F x ctx]).val.1.1 ∧ Fr Y L d s (P.run s).val ∧
    Win F.W cs.nv (cs.next F [xent F x ctx]).nv s (P.run s).val ∧
    (P.run s).cost ≤ (x.evalC F.E F.sh ctx).cost + (cs.cc F [xent F x ctx]).cost +
      Kx * (szXT x * (x.ob F.E bctx + 1) + (cs.cc F [xent F x ctx]).val.1.1.length +
        (cs.cc F [xent F x ctx]).val.2.1.length * (F.W + 1)) * (F.v + cB F.Z)

/-- **The specification of a program node**: from a state holding `cs`, the code compiles the entries
`ent F q ctx`, appends the tape of their gates, keeps the frame, at the counted cost of the template
evaluation and of the compile plus the traffic. -/
def XPSpec (Y : Lay) (F : Fx) (Kx : ℕ) (q : RT.XP) (L d : ℕ) (P : Prog) : Prop :=
  L + d + szXP q ≤ Y.D →
  ∀ (ctx bctx : List ℕ) (cs : CS) (s : St), ctx.length = L → Bnd ctx bctx → q.Lt F.E F.Z ctx →
    XLetsOK (ent F q ctx) cs.t → Good F cs → Fit F (cs.next F (ent F q ctx)) → Rel Y F cs s →
    CtxAt s Y.CB ctx →
    Rel Y F (cs.next F (ent F q ctx)) (P.run s).val ∧ Good F (cs.next F (ent F q ctx)) ∧
    (P.run s).val.out = s.out ++ tp F (cs.cc F (ent F q ctx)).val.1.1 ∧ Fr Y L d s (P.run s).val ∧
    Win F.W cs.nv (cs.next F (ent F q ctx)).nv s (P.run s).val ∧
    (P.run s).cost ≤ (q.evalC F.E F.sh ctx).cost + (cs.cc F (ent F q ctx)).cost +
      Kx * (szXP q * (q.ob F.E bctx + 1) + (cs.cc F (ent F q ctx)).val.1.1.length +
        (cs.cc F (ent F q ctx)).val.2.1.length * (F.W + 1)) * (F.v + cB F.Z)

end F1bW1l

end IBC

end LinearQuerySynthesis
