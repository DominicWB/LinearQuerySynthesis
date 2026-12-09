import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.Rel
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

set_option autoImplicit false

/-!
# Templates of let-programs with Boolean blocks

The templates of `Refined.GenTmpl` (`RT.XP`) produce lists of extended word entries `XE`. The
decoder `DecC.DPar.LevD` and row stage `WireRD.progRD` are lists of `YC.YE`: word entries and **Boolean
blocks** `YE.bc args gs os`, whose gate list `gs` is a gadget of `YC` run from the first free virtual
wire `|args|`. This module adds the template language of such lists, for the generator C2:

* `AT`: templates of the argument lists (pairs `(variable, bit)`: one pair, `List.ofFn` over a range,
 concatenation, `flatMap` over a range and over the part of a range where an integer template is `1`);
* `G1`, `GC`: **gadget calls**, the gadgets of `YC` used by `LevD` with their numeric parameters as number
 templates and their tables (the multiplication table, the label bits, the locator constants) as integer
 templates read at the loop variables of the gadget; `G1.eval`, `GC.eval` are the gadgets themselves;
* `YT`: entry templates (a word entry `XT`, a block with one output bit, all outputs, output `h`, a block
 without gates, conditionals); `YP`: program templates (as `RT.XP`);
* `YP.ofXP`: a word template as a template of `YE` entries (`YP.ofXP_eval`);
* `*.rel`, **`YP.rel_eval`**: relocation (`RelT.Rel`), so a decoder template can be placed inside the
 loop over the levels of the row stage.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

open SLC Gen RT XC YC RelT

/-! ### Argument templates -/

/-- **Templates of argument lists** (pairs `(variable, bit)` of a Boolean block). -/
inductive AT where
  | nil : AT
  | one : NE → NE → AT
  | app : AT → AT → AT
  | ofFn : NE → NE → NE → AT
  | loop : NE → AT → AT
  | loopIf : NE → ZE → AT → AT

namespace AT

/-- The argument list. `ofFn k x q` is `(x u, q u)` over `u < k`; `loopIf k c a` concatenates `a u` over
the `u < k` with `c u = 1` (the loop variable `u` is appended to the context). -/
def eval (E : Env) : List ℕ → AT → List (ℕ × ℕ)
  | _, nil => []
  | ctx, one x q => [(x.eval E ctx, q.eval E ctx)]
  | ctx, app a b => a.eval E ctx ++ b.eval E ctx
  | ctx, ofFn k x q => (List.range (k.eval E ctx)).map fun u => (x.eval E (ctx ++ [u]), q.eval E (ctx ++ [u]))
  | ctx, loop k a => (List.range (k.eval E ctx)).flatMap fun u => a.eval E (ctx ++ [u])
  | ctx, loopIf k c a =>
    ((List.range (k.eval E ctx)).filter fun u => decide (c.eval E (ctx ++ [u]) = 1)).flatMap
      fun u => a.eval E (ctx ++ [u])

end AT

/-! ### Gadget calls -/

/-- Auxiliary specification `G1`. -/
inductive G1 where
  /-- `cst0`. -/
  | k0 : G1
  /-- `cst1`. -/
  | k1 : G1
  /-- `notG 0`. -/
  | nt0 : G1
  /-- `andG 0 1`. -/
  | an01 : G1
  /-- `do let c ← notG 1; andG 0 c`. -/
  | anNt : G1
  /-- `muxG 0 1 2`. -/
  | mx012 : G1
  /-- `do let i ← muxG 1 2 3; muxG 0 i 4`. -/
  | mxNw : G1
  /-- `eqConstL (range B) x`. -/
  | eqC : NE → NE → G1
  /-- `xorL (range k)`. -/
  | xorR : NE → G1
  /-- `do let r ← orL (range m); andG r m`. -/
  | cand : NE → G1
  /-- `selSum (range t) (range' t t)`. -/
  | selS : NE → G1
  /-- `fsqL m rt id h`, `rt u v h'` the integer template at the loop variables `u, v, h'`. -/
  | fsq : NE → ZE → NE → G1
  /-- `do let r ← subsL (range B) (operands); pure (r.getD idx 0)`, one operand of `B` bits per `u < k`
  with `c u = 1`. -/
  | subsF : NE → NE → NE → ZE → G1
  /-- `linL c₀ ((range K).filter (c · = 1))`. -/
  | lin : ZE → NE → ZE → G1
  /-- `norL (range m)`. -/
  | norR : NE → G1
  /-- `do let r ← addsL (range e) (operands); norL r`, one operand of `e` bits per `u < k` with `c u = 1`. -/
  | addsF : NE → NE → ZE → G1
  /-- `leConstL (range B) x`. -/
  | leC : NE → NE → G1
  /-- `do let r ← addL (range e) (range' e e); norL r`. -/
  | addNor : NE → G1
  /-- `andL (range k)`. -/
  | andR : NE → G1
  /-- `orL (range k)`. -/
  | orR : NE → G1

/-- The number of `u < k` with `c u = 1`, `c` read at the loop variable `u`. -/
def cntF (E : Env) (ctx : List ℕ) (k : NE) (c : ZE) : ℕ :=
  ((List.range (k.eval E ctx)).filter fun u => decide (c.eval E (ctx ++ [u]) = 1)).length

namespace G1

/-- **The gadget.** -/
def eval (E : Env) (ctx : List ℕ) : G1 → Bld ℕ
  | k0 => YC.cst0
  | k1 => YC.cst1
  | nt0 => notG 0
  | an01 => andG 0 1
  | anNt => do let nc ← notG 1; andG 0 nc
  | mx012 => muxG 0 1 2
  | mxNw => do let i ← muxG 1 2 3; muxG 0 i 4
  | eqC B x => eqConstL (List.range (B.eval E ctx)) (x.eval E ctx)
  | xorR k => xorL (List.range (k.eval E ctx))
  | cand m => do let r ← orL (List.range (m.eval E ctx)); andG r (m.eval E ctx)
  | selS t => selSum (List.range (t.eval E ctx)) (List.range' (t.eval E ctx) (t.eval E ctx))
  | fsq m rt h => fsqL (m.eval E ctx) (fun u v h' => rt.eval E (ctx ++ [u, v, h'])) id (h.eval E ctx)
  | subsF B idx k c => do
    let r ← subsL (List.range (B.eval E ctx))
      ((List.range (cntF E ctx k c)).map fun l => List.range' (B.eval E ctx * (l + 1)) (B.eval E ctx))
    pure (r.getD (idx.eval E ctx) 0)
  | lin c K cond =>
    linL (c.eval E ctx) ((List.range (K.eval E ctx)).filter fun q => decide (cond.eval E (ctx ++ [q]) = 1))
  | norR m => norL (List.range (m.eval E ctx))
  | addsF e k c => do
    let r ← addsL (List.range (e.eval E ctx))
      ((List.range (cntF E ctx k c)).map fun l => List.range' (e.eval E ctx * (l + 1)) (e.eval E ctx))
    norL r
  | leC B x => leConstL (List.range (B.eval E ctx)) (x.eval E ctx)
  | addNor e => do
    let r ← addL (List.range (e.eval E ctx)) (List.range' (e.eval E ctx) (e.eval E ctx))
    norL r
  | andR k => andL (List.range (k.eval E ctx))
  | orR k => orL (List.range (k.eval E ctx))

end G1

/-- **Gadget calls with an output word.** -/
inductive GC where
  /-- `pure []`. -/
  | nil : GC
  /-- `fmulL m rd id (m + ·)`, `rd d h` the integer template at the loop variables `d, h`. -/
  | fmul : NE → ZE → GC
  /-- `faddMulL m rd id (m + ·) (2 m + ·)`. -/
  | faddMul : NE → ZE → GC
  /-- `incL (range B) B`. -/
  | incR : NE → GC
  /-- `negL (range e)`. -/
  | negR : NE → GC
  /-- `sumExtL B ((range s).map fun i => range' (l i) l)`. -/
  | sumExt : NE → NE → NE → GC

namespace GC

/-- **The gadget.** -/
def eval (E : Env) (ctx : List ℕ) : GC → Bld (List ℕ)
  | nil => pure []
  | fmul m rd => fmulL (m.eval E ctx) (fun d h => rd.eval E (ctx ++ [d, h])) id (m.eval E ctx + ·)
  | faddMul m rd =>
    faddMulL (m.eval E ctx) (fun d h => rd.eval E (ctx ++ [d, h])) id (m.eval E ctx + ·)
      (2 * m.eval E ctx + ·)
  | incR B => incL (List.range (B.eval E ctx)) (B.eval E ctx)
  | negR e => negL (List.range (e.eval E ctx))
  | sumExt B s l =>
    sumExtL (B.eval E ctx) ((List.range (s.eval E ctx)).map fun i => List.range' (l.eval E ctx * i) (l.eval E ctx))

end GC

/-! ### Entry and program templates -/

/-- **Entry templates** of let-programs with Boolean blocks. -/
inductive YT where
  | wd : XT → YT
  | bc1 : AT → G1 → YT
  | bcE : AT → GC → YT
  | bcH : AT → GC → NE → YT
  | raw : AT → NE → YT
  | ite : Cmp → NE → NE → YT → YT → YT

namespace YT

/--
 The entry: `bc1`, `bcE`, `bcH` are `YC.bc1`, `YC.bcE`, `YC.bcH`; `raw a k` is the block without
gates whose outputs are its first `k` arguments.
-/
def eval (E : Env) (ctx : List ℕ) : YT → YE
  | wd t => .x (t.eval E ctx)
  | bc1 a g => YC.bc1 (a.eval E ctx) (g.eval E ctx)
  | bcE a g => YC.bcE (a.eval E ctx) (g.eval E ctx)
  | bcH a g h => YC.bcH (a.eval E ctx) (g.eval E ctx) (h.eval E ctx)
  | raw a k => .bc (a.eval E ctx) [] (List.range (k.eval E ctx))
  | ite c x y a b => c.sel (x.eval E ctx) (y.eval E ctx) (a.eval E ctx) (b.eval E ctx)

end YT

/-- **Program templates** of let-programs with Boolean blocks (as `RT.XP`). -/
inductive YP where
  | nil : YP
  | one : YT → YP
  | app : YP → YP → YP
  | ofFn : NE → YT → YP
  | loop : NE → YP → YP
  | letN : NE → YP → YP

namespace YP

/-- The program. -/
def eval (E : Env) : List ℕ → YP → List YE
  | _, nil => []
  | ctx, one t => [t.eval E ctx]
  | ctx, app p q => p.eval E ctx ++ q.eval E ctx
  | ctx, ofFn m t => (List.range (m.eval E ctx)).map fun u => t.eval E (ctx ++ [u])
  | ctx, loop m q => ((List.range (m.eval E ctx)).map fun u => q.eval E (ctx ++ [u])).flatten
  | ctx, letN a q => q.eval E (ctx ++ [a.eval E ctx])

/-- A word template as a template of entries `YE.x`. -/
def ofXP : XP → YP
  | .nil => .nil
  | .one t => .one (.wd t)
  | .app p q => .app (ofXP p) (ofXP q)
  | .ofFn m t => .ofFn m (.wd t)
  | .loop m q => .loop m (ofXP q)
  | .letN a q => .letN a (ofXP q)

/-- **A word template emits the same entries as entries `YE.x`.** -/
theorem ofXP_eval (E : Env) : ∀ (q : XP) (ctx : List ℕ), (ofXP q).eval E ctx = (q.eval E ctx).map YE.x
  | .nil, _ => rfl
  | .one t, ctx => by simp only [ofXP, eval, YT.eval, XP.eval, List.map_cons, List.map_nil]
  | .app p q, ctx => by simp only [ofXP, eval, XP.eval, ofXP_eval E p, ofXP_eval E q, List.map_append]
  | .ofFn m t, ctx => by simp only [ofXP, eval, YT.eval, XP.eval, List.map_map, Function.comp_def]
  | .loop m q, ctx => by
    simp only [ofXP, eval, XP.eval, List.map_flatten, List.map_map, Function.comp_def, ofXP_eval E q]
  | .letN a q, ctx => by simp only [ofXP, eval, XP.eval, ofXP_eval E q]

end YP

/-! ### Relocation -/

namespace AT

/-- The relocated argument template. -/
def rel (R : Rel) : AT → AT
  | nil => nil
  | one x q => one (NE.rel R x) (NE.rel R q)
  | app a b => app (rel R a) (rel R b)
  | ofFn k x q => ofFn (NE.rel R k) (NE.rel R x) (NE.rel R q)
  | loop k a => loop (NE.rel R k) (rel R a)
  | loopIf k c a => loopIf (NE.rel R k) (ZE.rel R c) (rel R a)

end AT

namespace G1

/-- The relocated gadget call. -/
def rel (R : Rel) : G1 → G1
  | k0 => k0
  | k1 => k1
  | nt0 => nt0
  | an01 => an01
  | anNt => anNt
  | mx012 => mx012
  | mxNw => mxNw
  | eqC B x => eqC (NE.rel R B) (NE.rel R x)
  | xorR k => xorR (NE.rel R k)
  | cand m => cand (NE.rel R m)
  | selS t => selS (NE.rel R t)
  | fsq m rt h => fsq (NE.rel R m) (ZE.rel R rt) (NE.rel R h)
  | subsF B idx k c => subsF (NE.rel R B) (NE.rel R idx) (NE.rel R k) (ZE.rel R c)
  | lin c K cond => lin (ZE.rel R c) (NE.rel R K) (ZE.rel R cond)
  | norR m => norR (NE.rel R m)
  | addsF e k c => addsF (NE.rel R e) (NE.rel R k) (ZE.rel R c)
  | leC B x => leC (NE.rel R B) (NE.rel R x)
  | addNor e => addNor (NE.rel R e)
  | andR k => andR (NE.rel R k)
  | orR k => orR (NE.rel R k)

end G1

namespace GC

/-- The relocated gadget call. -/
def rel (R : Rel) : GC → GC
  | nil => nil
  | fmul m rd => fmul (NE.rel R m) (ZE.rel R rd)
  | faddMul m rd => faddMul (NE.rel R m) (ZE.rel R rd)
  | incR B => incR (NE.rel R B)
  | negR e => negR (NE.rel R e)
  | sumExt B s l => sumExt (NE.rel R B) (NE.rel R s) (NE.rel R l)

end GC

namespace YT

/-- The relocated entry template. -/
def rel (R : Rel) : YT → YT
  | wd t => wd (XT.rel R t)
  | bc1 a g => bc1 (AT.rel R a) (G1.rel R g)
  | bcE a g => bcE (AT.rel R a) (GC.rel R g)
  | bcH a g h => bcH (AT.rel R a) (GC.rel R g) (NE.rel R h)
  | raw a k => raw (AT.rel R a) (NE.rel R k)
  | ite c x y a b => ite c (NE.rel R x) (NE.rel R y) (rel R a) (rel R b)

end YT

namespace YP

/-- The relocated program template. -/
def rel (R : Rel) : YP → YP
  | nil => nil
  | one t => one (YT.rel R t)
  | app p q => app (rel R p) (rel R q)
  | ofFn m t => ofFn (NE.rel R m) (YT.rel R t)
  | loop m q => loop (NE.rel R m) (rel R q)
  | letN a q => letN (NE.rel R a) (rel R q)

end YP

section RelEval

variable {R : Rel} {E E' : Env} {ctx₀ : List ℕ} (hV : R.View E ctx₀ E')
include hV

theorem AT.rel_eval : ∀ (a : AT) (c : List ℕ), (AT.rel R a).eval E (ctx₀ ++ c) = a.eval E' c
  | .nil, _ => rfl
  | .one x q, c => by simp only [AT.rel, AT.eval, NE.rel_eval hV x c, NE.rel_eval hV q c]
  | .app a b, c => by simp only [AT.rel, AT.eval, AT.rel_eval a c, AT.rel_eval b c]
  | .ofFn k x q, c => by
    simp only [AT.rel, AT.eval, NE.rel_eval hV k c, List.append_assoc]
    exact List.map_congr_left fun u _ => by rw [NE.rel_eval hV x, NE.rel_eval hV q]
  | .loop k a, c => by
    simp only [AT.rel, AT.eval, NE.rel_eval hV k c, List.append_assoc]
    congr 1
    funext u
    exact AT.rel_eval a (c ++ [u])
  | .loopIf k z a, c => by
    simp only [AT.rel, AT.eval, NE.rel_eval hV k c, List.append_assoc, ZE.rel_eval hV z]
    congr 1
    funext u
    exact AT.rel_eval a (c ++ [u])

theorem G1.rel_eval : ∀ (g : G1) (c : List ℕ), (G1.rel R g).eval E (ctx₀ ++ c) = g.eval E' c
  | .k0, _ => rfl
  | .k1, _ => rfl
  | .nt0, _ => rfl
  | .an01, _ => rfl
  | .anNt, _ => rfl
  | .mx012, _ => rfl
  | .mxNw, _ => rfl
  | .eqC B x, c => by simp only [G1.rel, G1.eval, NE.rel_eval hV B c, NE.rel_eval hV x c]
  | .xorR k, c => by simp only [G1.rel, G1.eval, NE.rel_eval hV k c]
  | .cand m, c => by simp only [G1.rel, G1.eval, NE.rel_eval hV m c]
  | .selS t, c => by simp only [G1.rel, G1.eval, NE.rel_eval hV t c]
  | .fsq m rt h, c => by
    simp only [G1.rel, G1.eval, NE.rel_eval hV m c, NE.rel_eval hV h c, List.append_assoc,
      ZE.rel_eval hV rt]
  | .subsF B idx k z, c => by
    simp only [G1.rel, G1.eval, cntF, NE.rel_eval hV B c, NE.rel_eval hV idx c, NE.rel_eval hV k c,
      List.append_assoc, ZE.rel_eval hV z]
  | .lin z K cond, c => by
    simp only [G1.rel, G1.eval, ZE.rel_eval hV z c, NE.rel_eval hV K c, List.append_assoc,
      ZE.rel_eval hV cond]
  | .norR m, c => by simp only [G1.rel, G1.eval, NE.rel_eval hV m c]
  | .addsF e k z, c => by
    simp only [G1.rel, G1.eval, cntF, NE.rel_eval hV e c, NE.rel_eval hV k c, List.append_assoc,
      ZE.rel_eval hV z]
  | .leC B x, c => by simp only [G1.rel, G1.eval, NE.rel_eval hV B c, NE.rel_eval hV x c]
  | .addNor e, c => by simp only [G1.rel, G1.eval, NE.rel_eval hV e c]
  | .andR k, c => by simp only [G1.rel, G1.eval, NE.rel_eval hV k c]
  | .orR k, c => by simp only [G1.rel, G1.eval, NE.rel_eval hV k c]

theorem GC.rel_eval : ∀ (g : GC) (c : List ℕ), (GC.rel R g).eval E (ctx₀ ++ c) = g.eval E' c
  | .nil, _ => rfl
  | .fmul m rd, c => by
    simp only [GC.rel, GC.eval, NE.rel_eval hV m c, List.append_assoc, ZE.rel_eval hV rd]
  | .faddMul m rd, c => by
    simp only [GC.rel, GC.eval, NE.rel_eval hV m c, List.append_assoc, ZE.rel_eval hV rd]
  | .incR B, c => by simp only [GC.rel, GC.eval, NE.rel_eval hV B c]
  | .negR e, c => by simp only [GC.rel, GC.eval, NE.rel_eval hV e c]
  | .sumExt B s l, c => by
    simp only [GC.rel, GC.eval, NE.rel_eval hV B c, NE.rel_eval hV s c, NE.rel_eval hV l c]

theorem YT.rel_eval : ∀ (t : YT) (c : List ℕ), (YT.rel R t).eval E (ctx₀ ++ c) = t.eval E' c
  | .wd t, c => by simp only [YT.rel, YT.eval, XT.rel_eval hV t c]
  | .bc1 a g, c => by simp only [YT.rel, YT.eval, AT.rel_eval hV a c, G1.rel_eval hV g c]
  | .bcE a g, c => by simp only [YT.rel, YT.eval, AT.rel_eval hV a c, GC.rel_eval hV g c]
  | .bcH a g h, c => by
    simp only [YT.rel, YT.eval, AT.rel_eval hV a c, GC.rel_eval hV g c, NE.rel_eval hV h c]
  | .raw a k, c => by simp only [YT.rel, YT.eval, AT.rel_eval hV a c, NE.rel_eval hV k c]
  | .ite _ x y a b, c => by
    simp only [YT.rel, YT.eval, NE.rel_eval hV x c, NE.rel_eval hV y c, YT.rel_eval a c,
      YT.rel_eval b c]

/-- **The relocated program template is the template in the environment it views.** -/
theorem YP.rel_eval : ∀ (q : YP) (c : List ℕ), (YP.rel R q).eval E (ctx₀ ++ c) = q.eval E' c
  | .nil, _ => rfl
  | .one t, c => by simp only [YP.rel, YP.eval, YT.rel_eval hV t c]
  | .app p q, c => by simp only [YP.rel, YP.eval, YP.rel_eval p c, YP.rel_eval q c]
  | .ofFn m t, c => by
    simp only [YP.rel, YP.eval, NE.rel_eval hV m c, List.append_assoc]
    exact List.map_congr_left fun r _ => YT.rel_eval hV t (c ++ [r])
  | .loop m q, c => by
    simp only [YP.rel, YP.eval, NE.rel_eval hV m c, List.append_assoc]
    congr 1
    exact List.map_congr_left fun r _ => YP.rel_eval q (c ++ [r])
  | .letN a q, c => by
    simp only [YP.rel, YP.eval, NE.rel_eval hV a c, List.append_assoc]
    exact YP.rel_eval q _

/-- The relocated program at the top of the outer context. -/
theorem YP.rel_eval_nil (q : YP) : (YP.rel R q).eval E ctx₀ = q.eval E' [] := by
  have := YP.rel_eval hV q []
  rwa [List.append_nil] at this

end RelEval

end YGen

end Refined

end LinearQuerySynthesis
