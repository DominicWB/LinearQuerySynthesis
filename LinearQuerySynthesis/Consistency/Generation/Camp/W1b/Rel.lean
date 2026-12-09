import LinearQuerySynthesis.Refined.GenTmpl

set_option autoImplicit false

/-!
A template reads its parameters by index (`prm i`, `ZE.prm i`, `tab t a`) and its loop variables by
depth (`lv i`). To place a template inside a larger one, whose environment holds the parameters of
several blocks, its parameters are **relocated**: `Rel` gives, for every parameter index, the number
or integer template of the larger template that holds it, for every table the template of the entry,
and the depth `d` of the context the template is placed in.

* `NE.rel`, `ZE.rel`, `RE.rel`, `XT.rel`, `XP.rel`: the relocated templates;
* `Rel.View R E ctx₀ E'`: in the environment `E` and the outer context `ctx₀` (of length `d`), the
  relocated parameters read the parameters of `E'`;
* **`XP.rel_eval`**: the relocated template, evaluated in `E` after `ctx₀`, is the template
  evaluated in `E'`;
* `TE.toRE`, `PE.toXP`, **`PE.toXP_eval`**: the templates of `Gen.Tmpl` as templates of
  `Refined.GenTmpl` (the sums `sum` are `sumE`), with the entries `XE.e`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RelT

open SLC SLC.WExp Gen RT XC

/-- **A relocation**: the depth of the outer context, and the templates of the parameters and of
the table entries. -/
structure Rel where
  d : ℕ
  pn : ℕ → NE
  pz : ℕ → ZE
  tn : ℕ → NE → NE
  tz : ℕ → NE → ZE

/-! ### The relocated templates -/

/-- The relocated number template. -/
def NE.rel (R : Rel) : NE → NE
  | .lit k => .lit k
  | .prm i => R.pn i
  | .lv i => .lv (R.d + i)
  | .tab t a => R.tn t (NE.rel R a)
  | .add a b => .add (NE.rel R a) (NE.rel R b)
  | .sub a b => .sub (NE.rel R a) (NE.rel R b)
  | .mul a b => .mul (NE.rel R a) (NE.rel R b)
  | .div a b => .div (NE.rel R a) (NE.rel R b)
  | .mod a b => .mod (NE.rel R a) (NE.rel R b)
  | .min a b => .min (NE.rel R a) (NE.rel R b)
  | .ite c x y a b => .ite c (NE.rel R x) (NE.rel R y) (NE.rel R a) (NE.rel R b)

/-- The relocated integer template. -/
def ZE.rel (R : Rel) : ZE → ZE
  | .ofN a => .ofN (NE.rel R a)
  | .prm i => R.pz i
  | .tab t a => R.tz t (NE.rel R a)
  | .add a b => .add (ZE.rel R a) (ZE.rel R b)
  | .sub a b => .sub (ZE.rel R a) (ZE.rel R b)
  | .mul a b => .mul (ZE.rel R a) (ZE.rel R b)
  | .ite c x y a b => .ite c (NE.rel R x) (NE.rel R y) (ZE.rel R a) (ZE.rel R b)

/-- The relocated expression template. -/
def RE.rel (R : Rel) : RE → RE
  | .var a => .var (NE.rel R a)
  | .cst z => .cst (ZE.rel R z)
  | .add x y => .add (RE.rel R x) (RE.rel R y)
  | .sub x y => .sub (RE.rel R x) (RE.rel R y)
  | .mul x y => .mul (RE.rel R x) (RE.rel R y)
  | .sar x c => .sar (RE.rel R x) (NE.rel R c)
  | .sumE m t => .sumE (NE.rel R m) (RE.rel R t)
  | .sumF m t => .sumF (NE.rel R m) (RE.rel R t)
  | .ite c x y a b => .ite c (NE.rel R x) (NE.rel R y) (RE.rel R a) (RE.rel R b)
  | .letN a t => .letN (NE.rel R a) (RE.rel R t)

/-- The relocated entry template. -/
def XT.rel (R : Rel) : XT → XT
  | .e t => .e (RE.rel R t)
  | .div a c => .div (NE.rel R a) (NE.rel R c)
  | .sqrt a => .sqrt (NE.rel R a)
  | .ite c x y a b => .ite c (NE.rel R x) (NE.rel R y) (XT.rel R a) (XT.rel R b)

/-- The relocated program template. -/
def XP.rel (R : Rel) : XP → XP
  | .nil => .nil
  | .one t => .one (XT.rel R t)
  | .app p q => .app (XP.rel R p) (XP.rel R q)
  | .ofFn m t => .ofFn (NE.rel R m) (XT.rel R t)
  | .loop m q => .loop (NE.rel R m) (XP.rel R q)
  | .letN a q => .letN (NE.rel R a) (XP.rel R q)

/-! ### The values -/

/-- **The relocated parameters read those of `E'`**, in `E` after the outer context `ctx₀`. -/
structure Rel.View (R : Rel) (E : Env) (ctx₀ : List ℕ) (E' : Env) : Prop where
  len : ctx₀.length = R.d
  pn : ∀ i c, (R.pn i).eval E (ctx₀ ++ c) = E'.en i
  pz : ∀ i c, (R.pz i).eval E (ctx₀ ++ c) = E'.ez i
  tn : ∀ t a c, (R.tn t a).eval E (ctx₀ ++ c) = E'.tn t (a.eval E (ctx₀ ++ c))
  tz : ∀ t a c, (R.tz t a).eval E (ctx₀ ++ c) = E'.tz t (a.eval E (ctx₀ ++ c))

theorem getD_append_len (l c : List ℕ) (i : ℕ) : (l ++ c).getD (l.length + i) 0 = c.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

section Eval

variable {R : Rel} {E E' : Env} {ctx₀ : List ℕ} (hV : R.View E ctx₀ E')
include hV

theorem NE.rel_eval : ∀ (e : NE) (c : List ℕ), (NE.rel R e).eval E (ctx₀ ++ c) = e.eval E' c
  | .lit _, _ => rfl
  | .prm i, c => hV.pn i c
  | .lv i, c => by
    simp only [NE.rel, NE.eval, ← hV.len]
    exact getD_append_len ctx₀ c i
  | .tab t a, c => by simp only [NE.rel, NE.eval, hV.tn, NE.rel_eval a c]
  | .add a b, c => by simp only [NE.rel, NE.eval, NE.rel_eval a c, NE.rel_eval b c]
  | .sub a b, c => by simp only [NE.rel, NE.eval, NE.rel_eval a c, NE.rel_eval b c]
  | .mul a b, c => by simp only [NE.rel, NE.eval, NE.rel_eval a c, NE.rel_eval b c]
  | .div a b, c => by simp only [NE.rel, NE.eval, NE.rel_eval a c, NE.rel_eval b c]
  | .mod a b, c => by simp only [NE.rel, NE.eval, NE.rel_eval a c, NE.rel_eval b c]
  | .min a b, c => by simp only [NE.rel, NE.eval, NE.rel_eval a c, NE.rel_eval b c]
  | .ite _ x y a b, c => by
    simp only [NE.rel, NE.eval, NE.rel_eval x c, NE.rel_eval y c, NE.rel_eval a c, NE.rel_eval b c]

theorem ZE.rel_eval : ∀ (e : ZE) (c : List ℕ), (ZE.rel R e).eval E (ctx₀ ++ c) = e.eval E' c
  | .ofN a, c => by simp only [ZE.rel, ZE.eval, NE.rel_eval hV a c]
  | .prm i, c => hV.pz i c
  | .tab t a, c => by simp only [ZE.rel, ZE.eval, hV.tz, NE.rel_eval hV a c]
  | .add a b, c => by simp only [ZE.rel, ZE.eval, ZE.rel_eval a c, ZE.rel_eval b c]
  | .sub a b, c => by simp only [ZE.rel, ZE.eval, ZE.rel_eval a c, ZE.rel_eval b c]
  | .mul a b, c => by simp only [ZE.rel, ZE.eval, ZE.rel_eval a c, ZE.rel_eval b c]
  | .ite _ x y a b, c => by
    simp only [ZE.rel, ZE.eval, NE.rel_eval hV x c, NE.rel_eval hV y c, ZE.rel_eval a c,
      ZE.rel_eval b c]

theorem RE.rel_eval : ∀ (e : RE) (c : List ℕ), (RE.rel R e).eval E (ctx₀ ++ c) = e.eval E' c
  | .var a, c => by simp only [RE.rel, RE.eval, NE.rel_eval hV a c]
  | .cst z, c => by simp only [RE.rel, RE.eval, ZE.rel_eval hV z c]
  | .add x y, c => by simp only [RE.rel, RE.eval, RE.rel_eval x c, RE.rel_eval y c]
  | .sub x y, c => by simp only [RE.rel, RE.eval, RE.rel_eval x c, RE.rel_eval y c]
  | .mul x y, c => by simp only [RE.rel, RE.eval, RE.rel_eval x c, RE.rel_eval y c]
  | .sar x k, c => by simp only [RE.rel, RE.eval, RE.rel_eval x c, NE.rel_eval hV k c]
  | .sumE m t, c => by
    simp only [RE.rel, RE.eval, NE.rel_eval hV m c, List.append_assoc]
    congr 1
    exact List.map_congr_left fun r _ => RE.rel_eval t (c ++ [r])
  | .sumF m t, c => by
    simp only [RE.rel, RE.eval, NE.rel_eval hV m c, List.append_assoc]
    congr 1
    funext r
    exact RE.rel_eval t (c ++ [r])
  | .ite _ x y a b, c => by
    simp only [RE.rel, RE.eval, NE.rel_eval hV x c, NE.rel_eval hV y c, RE.rel_eval a c,
      RE.rel_eval b c]
  | .letN a t, c => by
    simp only [RE.rel, RE.eval, NE.rel_eval hV a c, List.append_assoc]
    exact RE.rel_eval t _

theorem XT.rel_eval : ∀ (e : XT) (c : List ℕ), (XT.rel R e).eval E (ctx₀ ++ c) = e.eval E' c
  | .e t, c => by simp only [XT.rel, XT.eval, RE.rel_eval hV t c]
  | .div a k, c => by simp only [XT.rel, XT.eval, NE.rel_eval hV a c, NE.rel_eval hV k c]
  | .sqrt a, c => by simp only [XT.rel, XT.eval, NE.rel_eval hV a c]
  | .ite _ x y a b, c => by
    simp only [XT.rel, XT.eval, NE.rel_eval hV x c, NE.rel_eval hV y c, XT.rel_eval a c,
      XT.rel_eval b c]

/-- **The relocated program template is the template in the environment it views.** -/
theorem XP.rel_eval : ∀ (q : XP) (c : List ℕ), (XP.rel R q).eval E (ctx₀ ++ c) = q.eval E' c
  | .nil, _ => rfl
  | .one t, c => by simp only [XP.rel, XP.eval, XT.rel_eval hV t c]
  | .app p q, c => by simp only [XP.rel, XP.eval, XP.rel_eval p c, XP.rel_eval q c]
  | .ofFn m t, c => by
    simp only [XP.rel, XP.eval, NE.rel_eval hV m c, List.append_assoc]
    exact List.map_congr_left fun r _ => XT.rel_eval hV t (c ++ [r])
  | .loop m q, c => by
    simp only [XP.rel, XP.eval, NE.rel_eval hV m c, List.append_assoc]
    congr 1
    exact List.map_congr_left fun r _ => XP.rel_eval q (c ++ [r])
  | .letN a q, c => by
    simp only [XP.rel, XP.eval, NE.rel_eval hV a c, List.append_assoc]
    exact XP.rel_eval q _

/-- The relocated program at the top of the outer context. -/
theorem XP.rel_eval_nil (q : XP) : (XP.rel R q).eval E ctx₀ = q.eval E' [] := by
  have := XP.rel_eval hV q []
  rwa [List.append_nil] at this

end Eval

/-! ### The templates of `Gen.Tmpl` as extended templates -/

/-- An expression template as an extended one (`sum` is `sumE`). -/
def TE.toRE : TE → RE
  | .var a => .var a
  | .cst z => .cst z
  | .add x y => .add (TE.toRE x) (TE.toRE y)
  | .sub x y => .sub (TE.toRE x) (TE.toRE y)
  | .mul x y => .mul (TE.toRE x) (TE.toRE y)
  | .sar x c => .sar (TE.toRE x) c
  | .sum m t => .sumE m (TE.toRE t)
  | .ite c x y a b => .ite c x y (TE.toRE a) (TE.toRE b)
  | .letN a t => .letN a (TE.toRE t)

/-- A program template as an extended one, every word an entry `XE.e`. -/
def PE.toXP : PE → XP
  | .nil => .nil
  | .one t => .one (.e (TE.toRE t))
  | .app p q => .app (PE.toXP p) (PE.toXP q)
  | .ofFn m t => .ofFn m (.e (TE.toRE t))
  | .letN a q => .letN a (PE.toXP q)

theorem TE.toRE_eval (E : Env) : ∀ (t : TE) (ctx : List ℕ), (TE.toRE t).eval E ctx = t.eval E ctx
  | .var _, _ => rfl
  | .cst _, _ => rfl
  | .add x y, ctx => by simp only [TE.toRE, RE.eval, TE.eval, TE.toRE_eval E x, TE.toRE_eval E y]
  | .sub x y, ctx => by simp only [TE.toRE, RE.eval, TE.eval, TE.toRE_eval E x, TE.toRE_eval E y]
  | .mul x y, ctx => by simp only [TE.toRE, RE.eval, TE.eval, TE.toRE_eval E x, TE.toRE_eval E y]
  | .sar x _, ctx => by simp only [TE.toRE, RE.eval, TE.eval, TE.toRE_eval E x]
  | .sum _ t, ctx => by simp only [TE.toRE, RE.eval, TE.eval, TE.toRE_eval E t]
  | .ite _ _ _ a b, ctx => by simp only [TE.toRE, RE.eval, TE.eval, TE.toRE_eval E a, TE.toRE_eval E b]
  | .letN _ t, ctx => by simp only [TE.toRE, RE.eval, TE.eval, TE.toRE_eval E t]

/-- **A program template as an extended one** emits the same words, as entries `XE.e`. -/
theorem PE.toXP_eval (E : Env) : ∀ (q : PE) (ctx : List ℕ),
    (PE.toXP q).eval E ctx = (q.eval E ctx).map XE.e
  | .nil, _ => rfl
  | .one t, ctx => by simp only [PE.toXP, XP.eval, XT.eval, TE.toRE_eval, PE.eval, List.map_cons,
      List.map_nil]
  | .app p q, ctx => by
    simp only [PE.toXP, XP.eval, PE.eval, PE.toXP_eval E p, PE.toXP_eval E q, List.map_append]
  | .ofFn _ t, ctx => by simp only [PE.toXP, XP.eval, XT.eval, TE.toRE_eval, PE.eval, List.map_map,
      Function.comp_def]
  | .letN _ q, ctx => by simp only [PE.toXP, XP.eval, PE.eval, PE.toXP_eval E q]

/-! ### Relocations from lists -/

/-- The number template `i` of a list (`0` past its end). -/
def lN (ps : List NE) (i : ℕ) : NE := ps.getD i (.lit 0)

/-- The integer template `i` of a list (`0` past its end). -/
def lZ (zs : List ZE) (i : ℕ) : ZE := zs.getD i (.ofN (.lit 0))

theorem lN_eval {E : Env} {ctx : List ℕ} {ps : List NE} {vs : List ℕ}
    (h : ps.map (fun a => a.eval E ctx) = vs) (i : ℕ) : (lN ps i).eval E ctx = vs.getD i 0 := by
  subst h
  unfold lN
  rcases Nat.lt_or_ge i ps.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  · rw [List.getD_eq_default _ _ hi, List.getD_eq_default _ _ (by simpa using hi)]
    rfl

theorem lZ_eval {E : Env} {ctx : List ℕ} {zs : List ZE} {vs : List ℤ}
    (h : zs.map (fun a => a.eval E ctx) = vs) (i : ℕ) : (lZ zs i).eval E ctx = vs.getD i 0 := by
  subst h
  unfold lZ
  rcases Nat.lt_or_ge i zs.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  · rw [List.getD_eq_default _ _ hi, List.getD_eq_default _ _ (by simpa using hi)]
    rfl

end RelT

end Refined

end LinearQuerySynthesis

