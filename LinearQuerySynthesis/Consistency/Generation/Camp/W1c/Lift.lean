import LinearQuerySynthesis.Refined.GenTmpl

set_option autoImplicit false

/-!
Two generic tools for building one constant refined template (`RT.XP`) for a whole stage program:

* `TL.toRE`, `TL.toXP`: the expression and program templates of `Gen.Tmpl` (`TE`, `PE`, whose sums
  are the right-nested `sumE`) as refined templates; `toRE_eval`, `toXP_eval`.
* `TL.Inj` and the lifts `liftN`, `liftZ`, `liftR`, `liftT`, `liftP`: a template written against a
  per-level environment `F` becomes a template of the outer environment `E`, to be run inside an
  outer loop over the levels (outer loop variable `0`). A natural parameter `j` of `F` becomes entry
  `i` of the outer natural table `pn j`, an integer parameter becomes entry `i` of the outer integer
  table `pz j` (`i` is the value of the outer loop variable), the tables of `F` become the outer
  tables `tn t`, `tz t`, and every loop variable moves one place inwards.
  **`liftP_eval`**: under `Inj.Holds`, the lifted template interprets in `E` at `i:: ctx` as the
  template in `F` at `ctx`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace TL

open Gen RT XC SLC SLC.WExp

/-! ### Templates of `Gen.Tmpl` as refined templates -/

/-- An expression template of `Gen.Tmpl` as a refined expression template. -/
def toRE : TE → RE
  | .var a => .var a
  | .cst z => .cst z
  | .add x y => .add (toRE x) (toRE y)
  | .sub x y => .sub (toRE x) (toRE y)
  | .mul x y => .mul (toRE x) (toRE y)
  | .sar x c => .sar (toRE x) c
  | .sum m t => .sumE m (toRE t)
  | .ite c x y a b => .ite c x y (toRE a) (toRE b)
  | .letN a t => .letN a (toRE t)

theorem toRE_eval (E : Env) : ∀ (t : TE) (ctx : List ℕ), (toRE t).eval E ctx = t.eval E ctx
  | .var _, _ => rfl
  | .cst _, _ => rfl
  | .add x y, ctx => by simp only [toRE, RE.eval, TE.eval, toRE_eval E x, toRE_eval E y]
  | .sub x y, ctx => by simp only [toRE, RE.eval, TE.eval, toRE_eval E x, toRE_eval E y]
  | .mul x y, ctx => by simp only [toRE, RE.eval, TE.eval, toRE_eval E x, toRE_eval E y]
  | .sar x _, ctx => by simp only [toRE, RE.eval, TE.eval, toRE_eval E x]
  | .sum _ t, ctx => by simp only [toRE, RE.eval, TE.eval, toRE_eval E t]
  | .ite _ _ _ a b, ctx => by simp only [toRE, RE.eval, TE.eval, toRE_eval E a, toRE_eval E b]
  | .letN _ t, ctx => by simp only [toRE, RE.eval, TE.eval, toRE_eval E t]

/-- A program template of `Gen.Tmpl` as a refined program template. -/
def toXP : PE → XP
  | .nil => .nil
  | .one t => .one (.e (toRE t))
  | .app p q => .app (toXP p) (toXP q)
  | .ofFn m t => .ofFn m (.e (toRE t))
  | .letN a q => .letN a (toXP q)

theorem toXP_eval (E : Env) : ∀ (q : PE) (ctx : List ℕ),
    (toXP q).eval E ctx = (q.eval E ctx).map XE.e
  | .nil, _ => rfl
  | .one t, ctx => by
    simp only [toXP, XP.eval, PE.eval, XT.eval, toRE_eval, List.map_cons, List.map_nil]
  | .app p q, ctx => by
    simp only [toXP, XP.eval, PE.eval, toXP_eval E p, toXP_eval E q, List.map_append]
  | .ofFn _ t, ctx => by
    simp only [toXP, XP.eval, PE.eval, XT.eval, toRE_eval, List.map_map]
    rfl
  | .letN _ q, ctx => by simp only [toXP, XP.eval, PE.eval, toXP_eval E q]

/-! ### Lifting a per-level template into an outer loop -/

/-- **Where the parameters and tables of a per-level environment live in the outer environment**:
natural parameter `j` in the natural table `pn j`, integer parameter `j` in the integer table `pz j`
(both at the index of the outer loop variable), natural table `t` as `tn t`, integer table `t` as
`tz t`. -/
structure Inj where
  pn : ℕ → ℕ
  pz : ℕ → ℕ
  tn : ℕ → ℕ
  tz : ℕ → ℕ

namespace Inj

variable (ι : Inj)

/-- The lifted natural-number expression. -/
def liftN : NE → NE
  | .lit k => .lit k
  | .prm j => .tab (ι.pn j) (.lv 0)
  | .lv k => .lv (k + 1)
  | .tab t x => .tab (ι.tn t) (liftN x)
  | .add a b => .add (liftN a) (liftN b)
  | .sub a b => .sub (liftN a) (liftN b)
  | .mul a b => .mul (liftN a) (liftN b)
  | .div a b => .div (liftN a) (liftN b)
  | .mod a b => .mod (liftN a) (liftN b)
  | .min a b => .min (liftN a) (liftN b)
  | .ite c x y a b => .ite c (liftN x) (liftN y) (liftN a) (liftN b)

/-- The lifted integer expression. -/
def liftZ : ZE → ZE
  | .ofN a => .ofN (ι.liftN a)
  | .prm j => .tab (ι.pz j) (.lv 0)
  | .tab t x => .tab (ι.tz t) (ι.liftN x)
  | .add a b => .add (liftZ a) (liftZ b)
  | .sub a b => .sub (liftZ a) (liftZ b)
  | .mul a b => .mul (liftZ a) (liftZ b)
  | .ite c x y a b => .ite c (ι.liftN x) (ι.liftN y) (liftZ a) (liftZ b)

/-- The lifted expression template. -/
def liftR : RE → RE
  | .var a => .var (ι.liftN a)
  | .cst z => .cst (ι.liftZ z)
  | .add x y => .add (liftR x) (liftR y)
  | .sub x y => .sub (liftR x) (liftR y)
  | .mul x y => .mul (liftR x) (liftR y)
  | .sar x c => .sar (liftR x) (ι.liftN c)
  | .sumE m t => .sumE (ι.liftN m) (liftR t)
  | .sumF m t => .sumF (ι.liftN m) (liftR t)
  | .ite c x y a b => .ite c (ι.liftN x) (ι.liftN y) (liftR a) (liftR b)
  | .letN a t => .letN (ι.liftN a) (liftR t)

/-- The lifted entry template. -/
def liftT : XT → XT
  | .e t => .e (ι.liftR t)
  | .div a c => .div (ι.liftN a) (ι.liftN c)
  | .sqrt a => .sqrt (ι.liftN a)
  | .ite c x y a b => .ite c (ι.liftN x) (ι.liftN y) (liftT a) (liftT b)

/-- **The lifted program template.** -/
def liftP : XP → XP
  | .nil => .nil
  | .one t => .one (ι.liftT t)
  | .app p q => .app (liftP p) (liftP q)
  | .ofFn m t => .ofFn (ι.liftN m) (ι.liftT t)
  | .loop m q => .loop (ι.liftN m) (liftP q)
  | .letN a q => .letN (ι.liftN a) (liftP q)

/-- **The outer environment `E` carries the per-level environment `F` at level `i`.** -/
structure Holds (E F : Env) (i : ℕ) : Prop where
  pn : ∀ j, E.tn (ι.pn j) i = F.en j
  pz : ∀ j, E.tz (ι.pz j) i = F.ez j
  tn : ∀ t x, E.tn (ι.tn t) x = F.tn t x
  tz : ∀ t x, E.tz (ι.tz t) x = F.tz t x

variable {ι} {E F : Env} {i : ℕ} (h : ι.Holds E F i)
include h

theorem liftN_eval : ∀ (e : NE) (ctx : List ℕ), (ι.liftN e).eval E (i :: ctx) = e.eval F ctx
  | .lit _, _ => rfl
  | .prm j, _ => by simp only [liftN, NE.eval, List.getD_cons_zero]; exact h.pn j
  | .lv _, _ => by simp only [liftN, NE.eval, List.getD_cons_succ]
  | .tab t x, ctx => by simp only [liftN, NE.eval, liftN_eval x]; exact h.tn t _
  | .add a b, ctx => by simp only [liftN, NE.eval, liftN_eval a, liftN_eval b]
  | .sub a b, ctx => by simp only [liftN, NE.eval, liftN_eval a, liftN_eval b]
  | .mul a b, ctx => by simp only [liftN, NE.eval, liftN_eval a, liftN_eval b]
  | .div a b, ctx => by simp only [liftN, NE.eval, liftN_eval a, liftN_eval b]
  | .mod a b, ctx => by simp only [liftN, NE.eval, liftN_eval a, liftN_eval b]
  | .min a b, ctx => by simp only [liftN, NE.eval, liftN_eval a, liftN_eval b]
  | .ite _ x y a b, ctx => by
    simp only [liftN, NE.eval, liftN_eval x, liftN_eval y, liftN_eval a, liftN_eval b]

theorem liftZ_eval : ∀ (z : ZE) (ctx : List ℕ), (ι.liftZ z).eval E (i :: ctx) = z.eval F ctx
  | .ofN a, ctx => by simp only [liftZ, ZE.eval, liftN_eval h a]
  | .prm j, _ => by simp only [liftZ, ZE.eval, NE.eval, List.getD_cons_zero]; exact h.pz j
  | .tab t x, ctx => by simp only [liftZ, ZE.eval, liftN_eval h x]; exact h.tz t _
  | .add a b, ctx => by simp only [liftZ, ZE.eval, liftZ_eval a, liftZ_eval b]
  | .sub a b, ctx => by simp only [liftZ, ZE.eval, liftZ_eval a, liftZ_eval b]
  | .mul a b, ctx => by simp only [liftZ, ZE.eval, liftZ_eval a, liftZ_eval b]
  | .ite _ x y a b, ctx => by
    simp only [liftZ, ZE.eval, liftN_eval h x, liftN_eval h y, liftZ_eval a, liftZ_eval b]

theorem liftR_eval : ∀ (t : RE) (ctx : List ℕ), (ι.liftR t).eval E (i :: ctx) = t.eval F ctx
  | .var a, ctx => by simp only [liftR, RE.eval, liftN_eval h a]
  | .cst z, ctx => by simp only [liftR, RE.eval, liftZ_eval h z]
  | .add x y, ctx => by simp only [liftR, RE.eval, liftR_eval x, liftR_eval y]
  | .sub x y, ctx => by simp only [liftR, RE.eval, liftR_eval x, liftR_eval y]
  | .mul x y, ctx => by simp only [liftR, RE.eval, liftR_eval x, liftR_eval y]
  | .sar x c, ctx => by simp only [liftR, RE.eval, liftR_eval x, liftN_eval h c]
  | .sumE m t, ctx => by
    simp only [liftR, RE.eval, liftN_eval h m, List.cons_append, liftR_eval t]
  | .sumF m t, ctx => by
    simp only [liftR, RE.eval, liftN_eval h m, List.cons_append, liftR_eval t]
  | .ite _ x y a b, ctx => by
    simp only [liftR, RE.eval, liftN_eval h x, liftN_eval h y, liftR_eval a, liftR_eval b]
  | .letN a t, ctx => by
    simp only [liftR, RE.eval, liftN_eval h a, List.cons_append, liftR_eval t]

theorem liftT_eval : ∀ (t : XT) (ctx : List ℕ), (ι.liftT t).eval E (i :: ctx) = t.eval F ctx
  | .e t, ctx => by simp only [liftT, XT.eval, liftR_eval h t]
  | .div a c, ctx => by simp only [liftT, XT.eval, liftN_eval h a, liftN_eval h c]
  | .sqrt a, ctx => by simp only [liftT, XT.eval, liftN_eval h a]
  | .ite _ x y a b, ctx => by
    simp only [liftT, XT.eval, liftN_eval h x, liftN_eval h y, liftT_eval a, liftT_eval b]

/-- **The lifted program template interprets as the per-level template.** -/
theorem liftP_eval : ∀ (q : XP) (ctx : List ℕ), (ι.liftP q).eval E (i :: ctx) = q.eval F ctx
  | .nil, _ => rfl
  | .one t, ctx => by simp only [liftP, XP.eval, liftT_eval h t]
  | .app p q, ctx => by simp only [liftP, XP.eval, liftP_eval p, liftP_eval q]
  | .ofFn m t, ctx => by
    simp only [liftP, XP.eval, liftN_eval h m, List.cons_append, liftT_eval h t]
  | .loop m q, ctx => by
    simp only [liftP, XP.eval, liftN_eval h m, List.cons_append, liftP_eval q]
  | .letN a q, ctx => by
    simp only [liftP, XP.eval, liftN_eval h a, List.cons_append, liftP_eval q]

end Inj

end TL

end Refined

end LinearQuerySynthesis

