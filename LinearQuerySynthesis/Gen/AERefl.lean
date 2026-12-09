/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.AExpr

/-!
# Counted generation: reflecting the parameters into expressions

`ae% atoms t` elaborates `t : ℕ` and the list `atoms : List ℕ` and returns an `AE` expression `e` with
`e.eval atoms = t` by definition (the elaborator checks this). The term is read from the top: an atom (up to
reducible unfolding), a numeral, a sum, difference, product, quotient, remainder, minimum, maximum, power of two
(or of four, or with a numeral exponent), `Nat.clog 2`, `Nat.size` or a conditional on a comparison; anything else is
unfolded one definition at a time (projections of structures included), so the derived numbers of the blocks are
read down to the atoms. `aeL% atoms l` does the same for every element of a list literal `l`.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace AE

open Lean Meta Elab Term

/-- The elements of a list literal. -/
partial def listElems (e : Expr) : MetaM (Array Expr) := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``List.cons, #[_, hd, tl]) => return #[hd] ++ (← listElems tl)
  | (``List.nil, #[_]) => return #[]
  | _ =>
    let e' ← whnfD e
    if e' != e then listElems e' else throwError "aeL%: not a list literal: {e}"

private def mkLit (k : ℕ) : Expr := mkApp (mkConst ``AE.lit) (toExpr k)

private def litVal? (e : Expr) : Option ℕ :=
  if e.isAppOfArity ``AE.lit 1 then (e.getArg! 0).nat? <|> (e.getArg! 0).rawNatLit? else none

/-- Reflect a natural-number term over the atoms. -/
partial def reflect (atoms : Array Expr) (fuel : ℕ) (t : Expr) : MetaM Expr := do
  if fuel = 0 then throwError "ae%: out of fuel at {t}"
  let r := reflect atoms (fuel - 1)
  let t ← instantiateMVars t
  for i in [:atoms.size] do
    if ← withReducible (isDefEq t atoms[i]!) then
      return mkApp (mkConst ``AE.atom) (toExpr i)
  if let some k := t.nat? then return mkLit k
  if let some k := t.rawNatLit? then return mkLit k
  match t.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, x, y]) => return mkApp2 (mkConst ``AE.add) (← r x) (← r y)
  | (``HSub.hSub, #[_, _, _, _, x, y]) => return mkApp2 (mkConst ``AE.sub) (← r x) (← r y)
  | (``HMul.hMul, #[_, _, _, _, x, y]) => return mkApp2 (mkConst ``AE.mul) (← r x) (← r y)
  | (``HDiv.hDiv, #[_, _, _, _, x, y]) => return mkApp2 (mkConst ``AE.div) (← r x) (← r y)
  | (``HMod.hMod, #[_, _, _, _, x, y]) => return mkApp2 (mkConst ``AE.mod) (← r x) (← r y)
  | (``Min.min, #[_, _, x, y]) => return mkApp2 (mkConst ``AE.min) (← r x) (← r y)
  | (``Max.max, #[_, _, x, y]) => return mkApp2 (mkConst ``AE.max) (← r x) (← r y)
  | (``Nat.succ, #[x]) => return mkApp2 (mkConst ``AE.add) (← r x) (mkLit 1)
  | (``HPow.hPow, #[_, _, _, _, b, e]) =>
    let rb ← r b
    match litVal? rb with
    | some 2 => return mkApp (mkConst ``AE.pw2) (← r e)
    | some 4 => return mkApp (mkConst ``AE.pw4) (← r e)
    | _ =>
      let e' ← whnfD e
      match e'.nat? <|> e'.rawNatLit? with
      | some k =>
        let mut acc := mkLit 1
        for _ in [:k] do acc := mkApp2 (mkConst ``AE.mul) acc rb
        return acc
      | none => return mkApp2 (mkConst ``AE.pow) rb (← r e)
  | (``Nat.clog, #[b, x]) =>
    let b' ← whnfD b
    if (b'.nat? <|> b'.rawNatLit?) == some 2 then return mkApp (mkConst ``AE.clog) (← r x)
    throwError "ae%: cannot reflect {t}"
  | (``Nat.size, #[x]) => return mkApp (mkConst ``AE.size) (← r x)
  | (`ite, #[_, c, _, a, b]) =>
    let mkIte (cmp : Name) (x y : Expr) : MetaM Expr := do
      return mkAppN (mkConst ``AE.ite) #[mkConst cmp, ← r x, ← r y, ← r a, ← r b]
    match c.getAppFnArgs with
    | (``LT.lt, #[_, _, x, y]) => mkIte ``Cmp.lt x y
    | (``LE.le, #[_, _, x, y]) => mkIte ``Cmp.le x y
    | (``Eq, #[_, x, y]) => mkIte ``Cmp.eq x y
    | _ => throwError "ae%: cannot reflect the condition {c}"
  | _ =>
    if let some t' ← unfoldDefinition? t then
      return ← r t'
    let t' ← whnfCore t
    if t' != t then return ← r t'
    if let .proj _ _ s := t then
      let s' ← whnfD s
      if s' != s then return ← r (← whnfCore (t.updateProj! s'))
    throwError "ae%: cannot reflect {t}"

private def listNat : Expr := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)

/-- `ae% atoms t`: the expression of `t` over the atoms. -/
syntax (name := aeElab) "ae% " term:max term:max : term

/-- `aeL% atoms l`: the expressions of the elements of the list literal `l` over the atoms. -/
syntax (name := aeLElab) "aeL% " term:max term:max : term

@[term_elab aeElab] def elabAE : TermElab := fun stx _ => do
  match stx with
  | `(ae% $atoms $t) =>
    let atomsE ← elabTerm atoms (some listNat)
    let tE ← elabTerm t (some (mkConst ``Nat))
    synthesizeSyntheticMVarsNoPostponing
    let atomsE ← instantiateMVars atomsE
    let tE ← instantiateMVars tE
    let res ← reflect (← listElems atomsE) 100000 tE
    unless ← isDefEq (mkApp2 (mkConst ``AE.eval) atomsE res) tE do
      throwError "ae%: the reflected expression does not evaluate to the term"
    return res
  | _ => throwUnsupportedSyntax

@[term_elab aeLElab] def elabAEL : TermElab := fun stx _ => do
  match stx with
  | `(aeL% $atoms $l) =>
    let atomsE ← elabTerm atoms (some listNat)
    let lE ← elabTerm l (some listNat)
    synthesizeSyntheticMVarsNoPostponing
    let atomsE ← instantiateMVars atomsE
    let lE ← instantiateMVars lE
    let as ← listElems atomsE
    let mut out : Array Expr := #[]
    for t in ← listElems lE do
      let res ← reflect as 100000 t
      unless ← isDefEq (mkApp2 (mkConst ``AE.eval) atomsE res) t do
        throwError "aeL%: the reflected expression of {t} does not evaluate to it"
      out := out.push res
    mkListLit (mkConst ``AE) out.toList
  | _ => throwUnsupportedSyntax

/-! ### Definitions with their values

`ae_def name binders : atoms ↦ t` defines `name : AE` as the reflection of `t` over `atoms` and adds
`name_val binders : AE.eval atoms name = t`, proved by `rfl` and checked by the kernel only. `aeL_def` does the same
for the elements of a list: `name : List AE` and `name_val : name.map (AE.eval atoms) = l`. -/

open Command in
/-- Reflect a term, define the expression and add its value. -/
syntax (name := aeDefCmd) (docComment)? "ae_def " ident bracketedBinder* " : " term " ↦ " term : command

open Command in
/-- Reflect the elements of a list, define the expressions and add their values. -/
syntax (name := aeLDefCmd) (docComment)? "aeL_def " ident bracketedBinder* " : " term " ↦ " term : command

open Command in
@[command_elab aeDefCmd] def elabAEDef : CommandElab := fun stx => do
  match stx with
  | `($[$doc?:docComment]? ae_def $id $bs* : $atoms ↦ $t) =>
    let ns ← getCurrNamespace
    let name := ns ++ id.getId
    liftTermElabM do
      Term.elabBinders bs fun xs => do
        let atomsE ← elabTerm atoms (some listNat)
        let tE ← elabTerm t (some (mkConst ``Nat))
        synthesizeSyntheticMVarsNoPostponing
        let atomsE ← instantiateMVars atomsE
        let tE ← instantiateMVars tE
        let res ← reflect (← listElems atomsE) 100000 tE
        if res.hasFVar || res.hasMVar then throwError "ae_def: the expression is not closed"
        let aeTy : Expr := mkConst ``AE
        addAndCompile <| Declaration.defnDecl
          { name := name, levelParams := [], type := aeTy, value := res, hints := .abbrev, safety := .safe }
        if let some doc := doc? then addDocString name (mkNullNode #[]) doc
        let lhs := mkApp2 (mkConst ``AE.eval) atomsE (mkConst name)
        let ty ← mkForallFVars xs (← mkEq lhs tE)
        let pf ← mkLambdaFVars xs (← mkEqRefl tE)
        addDecl <| Declaration.thmDecl { name := name.appendAfter "_val", levelParams := [], type := ty, value := pf }
  | _ => throwUnsupportedSyntax

open Command in
@[command_elab aeLDefCmd] def elabAELDef : CommandElab := fun stx => do
  match stx with
  | `($[$doc?:docComment]? aeL_def $id $bs* : $atoms ↦ $l) =>
    let ns ← getCurrNamespace
    let name := ns ++ id.getId
    liftTermElabM do
      Term.elabBinders bs fun xs => do
        let atomsE ← elabTerm atoms (some listNat)
        let lE ← elabTerm l (some listNat)
        synthesizeSyntheticMVarsNoPostponing
        let atomsE ← instantiateMVars atomsE
        let lE ← instantiateMVars lE
        let as ← listElems atomsE
        let mut out : Array Expr := #[]
        for t in ← listElems lE do
          out := out.push (← reflect as 100000 t)
        let res ← mkListLit (mkConst ``AE) out.toList
        if res.hasFVar || res.hasMVar then throwError "aeL_def: the expressions are not closed"
        let lTy : Expr := mkApp (mkConst ``List [Level.zero]) (mkConst ``AE)
        addAndCompile <| Declaration.defnDecl
          { name := name, levelParams := [], type := lTy, value := res, hints := .abbrev, safety := .safe }
        if let some doc := doc? then addDocString name (mkNullNode #[]) doc
        let lhs ← mkAppM ``List.map #[mkApp (mkConst ``AE.eval) atomsE, mkConst name]
        let ty ← mkForallFVars xs (← mkEq lhs lE)
        let pf ← mkLambdaFVars xs (← mkEqRefl lE)
        addDecl <| Declaration.thmDecl { name := name.appendAfter "_val", levelParams := [], type := ty, value := pf }
  | _ => throwUnsupportedSyntax

end AE

end Gen

end LinearQuerySynthesis
